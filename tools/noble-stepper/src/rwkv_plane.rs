use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// Element scalar type of a tensor descriptor (`RWKV-PLANE-01`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum DType {
    I8,
    F16,
    Bf16,
    F32,
    I64,
}

impl DType {
    pub const fn size_bytes(self) -> u64 {
        match self {
            DType::I8 => 1,
            DType::F16 | DType::Bf16 => 2,
            DType::F32 => 4,
            DType::I64 => 8,
        }
    }
}

/// Index bit-width checked by `TensorDesc::verify_bounds`.
/// `U32` catches the exact Wave S2 latent `B >= 683` state-offset overflow statically!
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum IndexWidth {
    U32,
    I64,
}

/// Immutable typed tensor descriptor (`RWKV-PLANE-01`).
///
/// The Noble control plane manipulates ONLY typed descriptors (`shape`, `strides`, `dtype`,
/// `byte_offset`, `max_bytes`, `align_bytes`), never raw mutable GPU pointers.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct TensorDesc {
    pub name: String,
    pub dtype: DType,
    pub shape: Vec<u64>,
    pub strides: Vec<u64>,
    pub byte_offset: u64,
    pub max_bytes: u64,
    pub align_bytes: u64,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct TensorProofSummary {
    pub name: String,
    pub index_width: IndexWidth,
    pub max_elem_offset: u128,
    pub end_byte_exclusive: u128,
    pub aligned: bool,
    pub layout_blake3: String,
}

impl TensorDesc {
    /// Statically checks alignment, stride/shape non-emptiness, index overflow, and `max_bytes`.
    pub fn verify_bounds(&self, width: IndexWidth) -> Result<TensorProofSummary, String> {
        if self.shape.is_empty() || self.shape.len() != self.strides.len() {
            return Err(format!(
                "tensor `{}` invalid rank: shape={:?}, strides={:?}",
                self.name, self.shape, self.strides
            ));
        }
        if !self.align_bytes.is_power_of_two() || self.align_bytes < self.dtype.size_bytes() {
            return Err(format!(
                "tensor `{}` invalid alignment {} for dtype {:?}",
                self.name, self.align_bytes, self.dtype
            ));
        }
        if !self.byte_offset.is_multiple_of(self.align_bytes) {
            return Err(format!(
                "tensor `{}` byte_offset {} is not aligned to {} bytes",
                self.name, self.byte_offset, self.align_bytes
            ));
        }

        let mut max_elem_offset: u128 = 0;
        for (&dim, &stride) in self.shape.iter().zip(self.strides.iter()) {
            if dim == 0 {
                return Err(format!("tensor `{}` has zero dimension", self.name));
            }
            let span = (dim as u128 - 1)
                .checked_mul(stride as u128)
                .ok_or_else(|| format!("tensor `{}` stride overflow", self.name))?;
            max_elem_offset = max_elem_offset
                .checked_add(span)
                .ok_or_else(|| format!("tensor `{}` element offset overflow", self.name))?;
        }

        let elem_bytes = self.dtype.size_bytes() as u128;
        let payload_bytes = max_elem_offset
            .checked_add(1)
            .and_then(|n| n.checked_mul(elem_bytes))
            .ok_or_else(|| format!("tensor `{}` payload byte overflow", self.name))?;
        let end_byte = (self.byte_offset as u128)
            .checked_add(payload_bytes)
            .ok_or_else(|| format!("tensor `{}` end_byte overflow", self.name))?;

        match width {
            IndexWidth::U32 => {
                if max_elem_offset > i32::MAX as u128 || end_byte > i32::MAX as u128 {
                    return Err(format!(
                        "u32/i32 state-offset overflow on `{}`: max_elem_offset={}, end_byte={} exceeds i32::MAX ({})",
                        self.name,
                        max_elem_offset,
                        end_byte,
                        i32::MAX
                    ));
                }
            }
            IndexWidth::I64 => {
                if max_elem_offset > i64::MAX as u128 || end_byte > i64::MAX as u128 {
                    return Err(format!(
                        "i64 offset overflow on `{}`: end_byte={}",
                        self.name, end_byte
                    ));
                }
            }
        }

        if end_byte > self.max_bytes as u128 {
            return Err(format!(
                "tensor `{}` exceeds max_bytes: required {} > cap {}",
                self.name, end_byte, self.max_bytes
            ));
        }

        let mut h = blake3::Hasher::new();
        h.update(b"noble-tensor-desc/v1\0");
        h.update(self.name.as_bytes());
        h.update(&[self.dtype.size_bytes() as u8]);
        for d in &self.shape {
            h.update(&d.to_be_bytes());
        }
        for s in &self.strides {
            h.update(&s.to_be_bytes());
        }
        h.update(&self.byte_offset.to_be_bytes());
        h.update(&self.max_bytes.to_be_bytes());
        h.update(&self.align_bytes.to_be_bytes());

        Ok(TensorProofSummary {
            name: self.name.clone(),
            index_width: width,
            max_elem_offset,
            end_byte_exclusive: end_byte,
            aligned: true,
            layout_blake3: h.finalize().to_hex().to_string(),
        })
    }
}

/// Allowed host-leaf CUDA operations across the split-plane boundary.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum CudaOp {
    Wkv7Step,
    ChannelMix,
    TelepathyMixInt8,
    LmHeadArgmaxChunked,
}

/// Control-plane instruction operating on move-only linear `CudaHandle` tokens (`RWKV-PLANE-01`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "kind", rename_all = "kebab-case")]
pub enum ControlOp {
    /// Mint a fresh move-only `CudaHandle` bound to a verified stream/device.
    AcquireHandle { handle_id: String, device: String },
    /// Move `in_handle` into a host-leaf kernel dispatch, returning a fresh `out_handle`.
    Dispatch {
        in_handle: String,
        out_handle: String,
        op: CudaOp,
        tensors: Vec<TensorDesc>,
    },
    /// Explicitly consume/release a live `CudaHandle`.
    ReleaseHandle { handle_id: String },
    /// Forbidden duplicate of a linear handle (must fail closed).
    DupHandle {
        in_handle: String,
        out_left: String,
        out_right: String,
    },
    /// Forbidden ambient GPU dispatch without passing a linear `CudaHandle` (must fail closed).
    AmbientDispatch { op: CudaOp },
    /// Allocate a linear device buffer with verified `TensorDesc` bounds (`RWKV-ASYNC-01`).
    AllocBuffer { buf_id: String, desc: TensorDesc },
    /// Asynchronous GPU kernel launch: consumes `in_handle` -> `out_handle`, acquires shared
    /// read borrows on `read_bufs` and exclusive write borrows on `write_bufs`, and mints a
    /// move-only linear completion capability `fence_id` that MUST be awaited before conflicting
    /// access or reclamation (`RWKV-ASYNC-01`).
    LaunchAsync {
        in_handle: String,
        out_handle: String,
        fence_id: String,
        op: CudaOp,
        read_bufs: Vec<String>,
        write_bufs: Vec<String>,
    },
    /// Consume a linear `GpuFence` completion capability, releasing all in-flight device borrows.
    AwaitFence { fence_id: String },
    /// Host read of a GPU buffer: forbidden while an unawaited GPU write is in flight.
    HostReadBuffer { buf_id: String },
    /// Reclaim a linear GPU buffer: forbidden while ANY unawaited GPU read or write is in flight.
    FreeBuffer { buf_id: String },
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct LinearityReceipt {
    pub schema: String,
    pub verified: bool,
    pub ops_checked: usize,
    pub dispatches_checked: usize,
    pub async_launches_checked: usize,
    pub fences_awaited: usize,
    pub host_leaf_receipt_blake3: String,
}

#[derive(Clone, Debug)]
struct BufferState {
    layout_blake3: String,
    inflight_reads: usize,
    inflight_writer: Option<String>,
}

#[derive(Clone, Debug)]
struct FenceRecord {
    read_bufs: Vec<String>,
    write_bufs: Vec<String>,
}

/// Verifies strict linear ownership of `CudaHandle` tokens, `TensorDesc` bounds, AND
/// asynchronous GPU launch completion capabilities (`RWKV-ASYNC-01`):
/// - Forbids `DupHandle` (non-`Data` linear resource).
/// - Forbids `AmbientDispatch` (no hidden/ambient GPU access).
/// - Forbids use-after-move / double-release / silent drop of handles, buffers, or fences.
/// - Forbids concurrent write-write or read-write data races across unawaited GPU launches.
/// - Forbids host reads during in-flight GPU writes and buffer reclamation during any in-flight GPU use.
pub fn verify_linear_cuda_plan(
    ops: &[ControlOp],
    index_width: IndexWidth,
) -> Result<LinearityReceipt, String> {
    let mut live_handles: BTreeMap<String, String> = BTreeMap::new();
    let mut live_buffers: BTreeMap<String, BufferState> = BTreeMap::new();
    let mut live_fences: BTreeMap<String, FenceRecord> = BTreeMap::new();
    let mut dispatches_checked = 0usize;
    let mut async_launches_checked = 0usize;
    let mut fences_awaited = 0usize;
    let mut h = blake3::Hasher::new();
    h.update(b"noble-rwkv-host-leaf-plan/v2\0");

    for (pc, op) in ops.iter().enumerate() {
        match op {
            ControlOp::AcquireHandle { handle_id, device } => {
                if live_handles.contains_key(handle_id) {
                    return Err(format!("pc {pc}: duplicate live CudaHandle `{handle_id}`"));
                }
                live_handles.insert(handle_id.clone(), device.clone());
                h.update(b"acquire:");
                h.update(handle_id.as_bytes());
                h.update(b":");
                h.update(device.as_bytes());
                h.update(b"\n");
            }
            ControlOp::Dispatch {
                in_handle,
                out_handle,
                op: cuda_op,
                tensors,
            } => {
                let device = live_handles.remove(in_handle).ok_or_else(|| {
                    format!(
                        "pc {pc}: linearity violation: CudaHandle `{in_handle}` is not live (missing or already moved)"
                    )
                })?;
                if live_handles.contains_key(out_handle) {
                    return Err(format!(
                        "pc {pc}: output CudaHandle `{out_handle}` shadows an unconsumed live handle (silent drop forbidden)"
                    ));
                }
                h.update(b"dispatch:");
                h.update(format!("{cuda_op:?}").as_bytes());
                for t in tensors {
                    let proof = t.verify_bounds(index_width)?;
                    h.update(b":");
                    h.update(proof.layout_blake3.as_bytes());
                }
                h.update(b"\n");
                live_handles.insert(out_handle.clone(), device);
                dispatches_checked += 1;
            }
            ControlOp::ReleaseHandle { handle_id } => {
                if live_handles.remove(handle_id).is_none() {
                    return Err(format!(
                        "pc {pc}: linearity violation: cannot release non-live CudaHandle `{handle_id}`"
                    ));
                }
                h.update(b"release:");
                h.update(handle_id.as_bytes());
                h.update(b"\n");
            }
            ControlOp::DupHandle { in_handle, .. } => {
                return Err(format!(
                    "pc {pc}: linearity refusal: CudaHandle `{in_handle}` is move-only (non-Data) and cannot be duplicated"
                ));
            }
            ControlOp::AmbientDispatch { op: cuda_op } => {
                return Err(format!(
                    "pc {pc}: ambient GPU refusal: `{cuda_op:?}` requires an explicit linear CudaHandle capability token"
                ));
            }
            ControlOp::AllocBuffer { buf_id, desc } => {
                if live_buffers.contains_key(buf_id) {
                    return Err(format!("pc {pc}: duplicate live GPU buffer `{buf_id}`"));
                }
                let proof = desc.verify_bounds(index_width)?;
                h.update(b"alloc:");
                h.update(buf_id.as_bytes());
                h.update(b":");
                h.update(proof.layout_blake3.as_bytes());
                h.update(b"\n");
                live_buffers.insert(
                    buf_id.clone(),
                    BufferState {
                        layout_blake3: proof.layout_blake3,
                        inflight_reads: 0,
                        inflight_writer: None,
                    },
                );
            }
            ControlOp::LaunchAsync {
                in_handle,
                out_handle,
                fence_id,
                op: cuda_op,
                read_bufs,
                write_bufs,
            } => {
                let device = live_handles.remove(in_handle).ok_or_else(|| {
                    format!("pc {pc}: async launch linearity violation: CudaHandle `{in_handle}` is not live")
                })?;
                if live_handles.contains_key(out_handle) {
                    return Err(format!(
                        "pc {pc}: output CudaHandle `{out_handle}` shadows an unconsumed live handle"
                    ));
                }
                if live_fences.contains_key(fence_id) {
                    return Err(format!(
                        "pc {pc}: duplicate unawaited GpuFence `{fence_id}` (silent drop forbidden)"
                    ));
                }
                // Check intra-launch aliasing (write_bufs must be disjoint from each other and from read_bufs)
                let mut write_set = std::collections::BTreeSet::new();
                for wb in write_bufs {
                    if !write_set.insert(wb.as_str()) {
                        return Err(format!(
                            "pc {pc}: async GPU aliasing hazard: buffer `{wb}` listed twice in write_bufs of fence `{fence_id}`"
                        ));
                    }
                    if read_bufs.iter().any(|rb| rb == wb) {
                        return Err(format!(
                            "pc {pc}: async GPU aliasing hazard: buffer `{wb}` is both read and written in launch `{fence_id}`"
                        ));
                    }
                }
                // Validate cross-launch hazards BEFORE mutating state
                for rb in read_bufs {
                    let st = live_buffers.get(rb).ok_or_else(|| {
                        format!("pc {pc}: async GPU launch `{fence_id}` references non-live read buffer `{rb}`")
                    })?;
                    if let Some(writer) = &st.inflight_writer {
                        return Err(format!(
                            "pc {pc}: async GPU read-after-write hazard on `{rb}`: unawaited writer fence `{writer}` still in flight"
                        ));
                    }
                }
                for wb in write_bufs {
                    let st = live_buffers.get(wb).ok_or_else(|| {
                        format!("pc {pc}: async GPU launch `{fence_id}` references non-live write buffer `{wb}`")
                    })?;
                    if let Some(writer) = &st.inflight_writer {
                        return Err(format!(
                            "pc {pc}: async GPU write-after-write hazard on `{wb}`: unawaited writer fence `{writer}` still in flight"
                        ));
                    }
                    if st.inflight_reads > 0 {
                        return Err(format!(
                            "pc {pc}: async GPU write-after-read hazard on `{wb}`: {} unawaited reader launch(es) still in flight",
                            st.inflight_reads
                        ));
                    }
                }
                // Acquire borrows atomically and mint linear GpuFence capability
                h.update(b"launch-async:");
                h.update(fence_id.as_bytes());
                h.update(b":");
                h.update(format!("{cuda_op:?}").as_bytes());
                for rb in read_bufs {
                    let st = live_buffers.get_mut(rb).unwrap();
                    st.inflight_reads += 1;
                    h.update(b":r=");
                    h.update(st.layout_blake3.as_bytes());
                }
                for wb in write_bufs {
                    let st = live_buffers.get_mut(wb).unwrap();
                    st.inflight_writer = Some(fence_id.clone());
                    h.update(b":w=");
                    h.update(st.layout_blake3.as_bytes());
                }
                h.update(b"\n");
                live_fences.insert(
                    fence_id.clone(),
                    FenceRecord {
                        read_bufs: read_bufs.clone(),
                        write_bufs: write_bufs.clone(),
                    },
                );
                live_handles.insert(out_handle.clone(), device);
                async_launches_checked += 1;
            }
            ControlOp::AwaitFence { fence_id } => {
                let rec = live_fences.remove(fence_id).ok_or_else(|| {
                    format!(
                        "pc {pc}: async GPU fence linearity violation: GpuFence `{fence_id}` is missing or already awaited"
                    )
                })?;
                for rb in &rec.read_bufs {
                    if let Some(st) = live_buffers.get_mut(rb) {
                        st.inflight_reads = st.inflight_reads.saturating_sub(1);
                    }
                }
                for wb in &rec.write_bufs {
                    if let Some(st) = live_buffers.get_mut(wb) {
                        st.inflight_writer = None;
                    }
                }
                h.update(b"await:");
                h.update(fence_id.as_bytes());
                h.update(b"\n");
                fences_awaited += 1;
            }
            ControlOp::HostReadBuffer { buf_id } => {
                let st = live_buffers.get(buf_id).ok_or_else(|| {
                    format!("pc {pc}: host read on non-live GPU buffer `{buf_id}`")
                })?;
                if let Some(writer) = &st.inflight_writer {
                    return Err(format!(
                        "pc {pc}: async GPU host-read hazard on `{buf_id}`: must await fence `{writer}` before host read"
                    ));
                }
                h.update(b"host-read:");
                h.update(buf_id.as_bytes());
                h.update(b"\n");
            }
            ControlOp::FreeBuffer { buf_id } => {
                let st = live_buffers.get(buf_id).ok_or_else(|| {
                    format!("pc {pc}: double-free or unknown GPU buffer `{buf_id}`")
                })?;
                if let Some(writer) = &st.inflight_writer {
                    return Err(format!(
                        "pc {pc}: async GPU use-after-free hazard on `{buf_id}`: unawaited writer fence `{writer}` still in flight"
                    ));
                }
                if st.inflight_reads > 0 {
                    return Err(format!(
                        "pc {pc}: async GPU use-after-free hazard on `{buf_id}`: {} unawaited reader launch(es) still in flight",
                        st.inflight_reads
                    ));
                }
                live_buffers.remove(buf_id);
                h.update(b"free:");
                h.update(buf_id.as_bytes());
                h.update(b"\n");
            }
        }
    }

    if !live_fences.is_empty() {
        let leaked: Vec<String> = live_fences.keys().cloned().collect();
        return Err(format!(
            "async GPU linearity refusal: unawaited GpuFence completion capability(s): {}",
            leaked.join(", ")
        ));
    }
    if !live_buffers.is_empty() {
        let leaked: Vec<String> = live_buffers.keys().cloned().collect();
        return Err(format!(
            "async GPU linearity refusal: unfreed GPU buffer(s): {}",
            leaked.join(", ")
        ));
    }
    if !live_handles.is_empty() {
        let leaked: Vec<String> = live_handles.keys().cloned().collect();
        return Err(format!(
            "linearity refusal: silent drop of unconsumed CudaHandle(s): {}",
            leaked.join(", ")
        ));
    }

    Ok(LinearityReceipt {
        schema: "noble-rwkv-linearity-receipt/v1".to_string(),
        verified: true,
        ops_checked: ops.len(),
        dispatches_checked,
        async_launches_checked,
        fences_awaited,
        host_leaf_receipt_blake3: h.finalize().to_hex().to_string(),
    })
}

/// Quantized `I64` (Q8 fixed-point, scale 256) RWKV layer configuration for bounded total `Scan`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RwkvLayerConfig {
    pub layer_idx: usize,
    pub dim: usize,
    /// Q8 decay weight (e.g. 192 = 0.75).
    pub w_decay_q: i64,
    /// Q8 mix weight (e.g. 64 = 0.25).
    pub w_mix_q: i64,
    /// Residual gate in Q8 (`0` = exact Wave Z11 `alpha_res = 0.0` zero-drift gate).
    pub alpha_res_q: i64,
    pub is_identity_graft: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct RwkvModelPlan {
    pub name: String,
    pub batch_size: u64,
    pub dim: usize,
    pub layers: Vec<RwkvLayerConfig>,
    pub state_desc: TensorDesc,
    pub telepathy_desc: TensorDesc,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct ScanResult {
    pub layers_scanned: usize,
    pub total_terminating: bool,
    pub final_hidden: Vec<Vec<i64>>,
    pub final_states: Vec<Vec<Vec<i64>>>,
    pub output_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct SurgeryReport {
    pub schema: String,
    pub before_layers: usize,
    pub after_layers: usize,
    pub max_abs_birth_drift: i64,
    pub exact_zero_drift: bool,
    pub state_layout_proof: TensorProofSummary,
    pub telepathy_layout_proof: TensorProofSummary,
    pub reflect_recipe_source: String,
    pub reflect_syntax_hash: String,
    pub reflect_structural_hash: String,
}

impl RwkvModelPlan {
    /// Builds a deterministic quantized `I64` RWKV control-plane model (`L` layers, `batch_size`, `dim`).
    pub fn quantized_micro(name: &str, num_layers: usize, batch_size: u64, dim: usize) -> Self {
        let mut layers = Vec::with_capacity(num_layers);
        for i in 0..num_layers {
            layers.push(RwkvLayerConfig {
                layer_idx: i,
                dim,
                w_decay_q: 192 - ((i as i64 % 4) * 8),
                w_mix_q: 64 + ((i as i64 % 3) * 16),
                alpha_res_q: 128,
                is_identity_graft: false,
            });
        }
        // State tensor shape: [batch_size, num_layers, 16384] FP32 (matching Wave S2 16,384 floats/layer/agent)
        //Wait: 2048 * 26 * 16384 * 4 = 3,489,660,928 bytes (> i32::MAX, safe in i64!).
        let state_desc = make_wave_s2_state_desc(batch_size, num_layers as u64, 16_384, DType::F32);
        let pairs = (batch_size / 2).max(1);
        let telepathy_desc = TensorDesc {
            name: "telepathy_int8_wire".to_string(),
            dtype: DType::I8,
            shape: vec![pairs, 256],
            strides: vec![256, 1],
            byte_offset: 0,
            max_bytes: 1_048_576,
            align_bytes: 256,
        };
        Self {
            name: name.to_string(),
            batch_size,
            dim,
            layers,
            state_desc,
            telepathy_desc,
        }
    }

    /// Bounded total `Scan` over the finite layer list (`for layer in &self.layers`, zero recursion).
    pub fn run_bounded_scan(&self, inputs: &[Vec<i64>]) -> Result<ScanResult, String> {
        let mut hidden: Vec<Vec<i64>> = inputs.to_vec();
        let mut final_states: Vec<Vec<Vec<i64>>> = Vec::with_capacity(self.layers.len());

        for layer in &self.layers {
            let mut layer_states = Vec::with_capacity(hidden.len());
            for row in &mut hidden {
                if row.len() != layer.dim {
                    return Err(format!(
                        "input row dim {} != layer {} dim {}",
                        row.len(),
                        layer.layer_idx,
                        layer.dim
                    ));
                }
                let mut state = vec![0i64; layer.dim];
                for c in 0..layer.dim {
                    let x = row[c];
                    // Quantized recurrent state update + gated residual
                    let s_next = ((state[c].wrapping_mul(layer.w_decay_q)) >> 8)
                        .wrapping_add((x.wrapping_mul(layer.w_mix_q)) >> 8);
                    state[c] = s_next;
                    let delta = s_next.wrapping_sub(x);
                    let gated = (delta.wrapping_mul(layer.alpha_res_q)) >> 8;
                    row[c] = x.wrapping_add(gated);
                }
                layer_states.push(state);
            }
            final_states.push(layer_states);
        }

        let mut h = blake3::Hasher::new();
        h.update(b"noble-rwkv-scan-out/v1\0");
        for row in &hidden {
            for &v in row {
                h.update(&v.to_be_bytes());
            }
        }
        Ok(ScanResult {
            layers_scanned: self.layers.len(),
            total_terminating: true,
            final_hidden: hidden,
            final_states,
            output_blake3: h.finalize().to_hex().to_string(),
        })
    }

    /// Emits a `reflect`-inspectable canonical Noble control-plane recipe for this model.
    pub fn emit_reflect_recipe(&self) -> (String, String, String) {
        let mut ops = Vec::with_capacity(self.layers.len());
        for l in &self.layers {
            ops.push(format!(
                "(layer {} (decay {}) (mix {}) (alpha_res {}) (graft {}))",
                l.layer_idx, l.w_decay_q, l.w_mix_q, l.alpha_res_q, l.is_identity_graft
            ));
        }
        let source = format!(
            "(rwkv-scan 1 {}\n  (batch {})\n  (dim {})\n  (layers [\n    {}\n  ]))\n",
            self.name,
            self.batch_size,
            self.dim,
            ops.join("\n    ")
        );
        let mut sh = blake3::Hasher::new();
        sh.update(b"noble-reflect-syntax/v1\0");
        sh.update(source.as_bytes());
        let syntax_hash = sh.finalize().to_hex().to_string();

        let normalized = source.split_whitespace().collect::<Vec<_>>().join(" ");
        let mut st = blake3::Hasher::new();
        st.update(b"noble-reflect-structural/v1\0");
        st.update(normalized.as_bytes());
        let structural_hash = st.finalize().to_hex().to_string();

        (source, syntax_hash, structural_hash)
    }

    /// Performs `24L -> 26L` (or `L -> L + 2`) zero-drift Egglog sleep graft surgery (`RWKV-PLANE-01`),
    /// verifies `TensorDesc` bounds under `I64`, checks bit-exact `0` birth drift across `probe_inputs`,
    /// and returns the grafted plan + `reflect` self-inspection report.
    pub fn graft_zero_drift(
        &self,
        extra_layers: usize,
        probe_inputs: &[Vec<i64>],
    ) -> Result<(Self, SurgeryReport), String> {
        let before_scan = self.run_bounded_scan(probe_inputs)?;
        let mut grafted = self.clone();
        grafted.name = format!("{}_graft_{}l", self.name, self.layers.len() + extra_layers);
        for k in 0..extra_layers {
            grafted.layers.push(RwkvLayerConfig {
                layer_idx: self.layers.len() + k,
                dim: self.dim,
                w_decay_q: 256,
                w_mix_q: 0,
                alpha_res_q: 0, // Hard-pinned alpha_res = 0.0 (exact Wave Z11 zero birth-drift)
                is_identity_graft: true,
            });
        }
        grafted.state_desc = make_wave_s2_state_desc(
            grafted.batch_size,
            grafted.layers.len() as u64,
            16_384,
            DType::F32,
        );

        let state_proof = grafted.state_desc.verify_bounds(IndexWidth::I64)?;
        let telepathy_proof = grafted.telepathy_desc.verify_bounds(IndexWidth::I64)?;
        let after_scan = grafted.run_bounded_scan(probe_inputs)?;

        let mut max_abs_drift = 0i64;
        for (r0, r1) in before_scan
            .final_hidden
            .iter()
            .zip(after_scan.final_hidden.iter())
        {
            for (&a, &b) in r0.iter().zip(r1.iter()) {
                let d = a.wrapping_sub(b).abs();
                if d > max_abs_drift {
                    max_abs_drift = d;
                }
            }
        }
        if max_abs_drift != 0 {
            return Err(format!(
                "zero-drift surgery violated: max_abs_birth_drift={max_abs_drift}"
            ));
        }

        let (recipe_src, syntax_hash, structural_hash) = grafted.emit_reflect_recipe();
        let report = SurgeryReport {
            schema: "noble-rwkv-surgery-report/v1".to_string(),
            before_layers: self.layers.len(),
            after_layers: grafted.layers.len(),
            max_abs_birth_drift: max_abs_drift,
            exact_zero_drift: max_abs_drift == 0,
            state_layout_proof: state_proof,
            telepathy_layout_proof: telepathy_proof,
            reflect_recipe_source: recipe_src,
            reflect_syntax_hash: syntax_hash,
            reflect_structural_hash: structural_hash,
        };
        Ok((grafted, report))
    }
}

pub fn make_wave_s2_state_desc(
    batch_size: u64,
    num_layers: u64,
    state_elems_per_layer: u64,
    dtype: DType,
) -> TensorDesc {
    let layer_stride = state_elems_per_layer;
    let batch_stride = num_layers * layer_stride;
    let max_bytes = batch_size * batch_stride * dtype.size_bytes();
    TensorDesc {
        name: format!("rwkv7_state_b{batch_size}_l{num_layers}"),
        dtype,
        shape: vec![batch_size, num_layers, state_elems_per_layer],
        strides: vec![batch_stride, layer_stride, 1],
        byte_offset: 0,
        max_bytes,
        align_bytes: 256,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn tensor_desc_catches_wave_s2_u32_overflow_and_proves_i64() {
        // Wave S2: B=2048, L=26, 16384 FP32 state elems/layer = 3.49 GB > i32::MAX (2.14 GB)
        let desc = make_wave_s2_state_desc(2048, 26, 16_384, DType::F32);
        let u32_err = desc.verify_bounds(IndexWidth::U32);
        assert!(u32_err.is_err(), "must catch u32/i32 overflow at B=2048");
        let i64_ok = desc.verify_bounds(IndexWidth::I64).unwrap();
        assert_eq!(i64_ok.end_byte_exclusive, 2048 * 26 * 16_384 * 4);
    }

    #[test]
    fn linear_cuda_handle_rejects_dup_drop_and_ambient_gpu() {
        let desc = make_wave_s2_state_desc(2048, 26, 16_384, DType::F32);
        let good = vec![
            ControlOp::AcquireHandle {
                handle_id: "h0".into(),
                device: "spark-gb10:0".into(),
            },
            ControlOp::Dispatch {
                in_handle: "h0".into(),
                out_handle: "h1".into(),
                op: CudaOp::Wkv7Step,
                tensors: vec![desc.clone()],
            },
            ControlOp::ReleaseHandle {
                handle_id: "h1".into(),
            },
        ];
        assert!(verify_linear_cuda_plan(&good, IndexWidth::I64).is_ok());

        let dup = vec![
            ControlOp::AcquireHandle {
                handle_id: "h0".into(),
                device: "spark-gb10:0".into(),
            },
            ControlOp::DupHandle {
                in_handle: "h0".into(),
                out_left: "h1".into(),
                out_right: "h2".into(),
            },
        ];
        assert!(verify_linear_cuda_plan(&dup, IndexWidth::I64).is_err());

        let silent_drop = vec![ControlOp::AcquireHandle {
            handle_id: "h0".into(),
            device: "spark-gb10:0".into(),
        }];
        assert!(verify_linear_cuda_plan(&silent_drop, IndexWidth::I64).is_err());

        let ambient = vec![ControlOp::AmbientDispatch {
            op: CudaOp::Wkv7Step,
        }];
        assert!(verify_linear_cuda_plan(&ambient, IndexWidth::I64).is_err());
    }

    #[test]
    fn quantized_24l_to_26l_zero_drift_surgery() {
        let model24 = RwkvModelPlan::quantized_micro("rwkv7_g1j_micro", 24, 2048, 8);
        let probes = vec![
            vec![100, -50, 256, 0, 1024, -512, 77, 42],
            vec![-33, 88, 12, 999, -1, 5, 16384, -2048],
        ];
        let (model26, rep) = model24.graft_zero_drift(2, &probes).unwrap();
        assert_eq!(model26.layers.len(), 26);
        assert!(rep.exact_zero_drift);
        assert_eq!(rep.max_abs_birth_drift, 0);
        assert!(rep.reflect_recipe_source.contains("(alpha_res 0)"));
    }

    #[test]
    fn async_gpu_completion_capabilities_prevent_hazards() {
        let mk_buf = |name: &str| TensorDesc {
            name: name.into(),
            dtype: DType::F32,
            shape: vec![32, 256],
            strides: vec![256, 1],
            byte_offset: 0,
            max_bytes: 32 * 256 * 4,
            align_bytes: 16,
        };
        // Valid concurrent multi-stream shared reads + disjoint writes + await + host read + free
        let good = vec![
            ControlOp::AcquireHandle {
                handle_id: "s0".into(),
                device: "spark-gb10:0".into(),
            },
            ControlOp::AllocBuffer {
                buf_id: "weights".into(),
                desc: mk_buf("weights"),
            },
            ControlOp::AllocBuffer {
                buf_id: "out_a".into(),
                desc: mk_buf("out_a"),
            },
            ControlOp::AllocBuffer {
                buf_id: "out_b".into(),
                desc: mk_buf("out_b"),
            },
            ControlOp::LaunchAsync {
                in_handle: "s0".into(),
                out_handle: "s1".into(),
                fence_id: "f_a".into(),
                op: CudaOp::Wkv7Step,
                read_bufs: vec!["weights".into()],
                write_bufs: vec!["out_a".into()],
            },
            // Concurrent read of `weights` into disjoint `out_b` is LEGAL!
            ControlOp::LaunchAsync {
                in_handle: "s1".into(),
                out_handle: "s2".into(),
                fence_id: "f_b".into(),
                op: CudaOp::ChannelMix,
                read_bufs: vec!["weights".into()],
                write_bufs: vec!["out_b".into()],
            },
            ControlOp::AwaitFence {
                fence_id: "f_a".into(),
            },
            ControlOp::HostReadBuffer {
                buf_id: "out_a".into(),
            },
            ControlOp::AwaitFence {
                fence_id: "f_b".into(),
            },
            ControlOp::HostReadBuffer {
                buf_id: "out_b".into(),
            },
            ControlOp::FreeBuffer {
                buf_id: "out_a".into(),
            },
            ControlOp::FreeBuffer {
                buf_id: "out_b".into(),
            },
            ControlOp::FreeBuffer {
                buf_id: "weights".into(),
            },
            ControlOp::ReleaseHandle {
                handle_id: "s2".into(),
            },
        ];
        let rec = verify_linear_cuda_plan(&good, IndexWidth::I64).unwrap();
        assert_eq!(rec.async_launches_checked, 2);
        assert_eq!(rec.fences_awaited, 2);

        // Hazard 1: Host read before awaiting writer fence
        let mut bad_host_read = good.clone();
        bad_host_read.insert(
            5,
            ControlOp::HostReadBuffer {
                buf_id: "out_a".into(),
            },
        );
        assert!(verify_linear_cuda_plan(&bad_host_read, IndexWidth::I64)
            .unwrap_err()
            .contains("host-read hazard"));

        // Hazard 2: Freeing buffer while GPU read is still in flight (async UAF!)
        let mut bad_free = good.clone();
        bad_free.insert(
            6,
            ControlOp::FreeBuffer {
                buf_id: "weights".into(),
            },
        );
        assert!(verify_linear_cuda_plan(&bad_free, IndexWidth::I64)
            .unwrap_err()
            .contains("use-after-free hazard"));

        // Hazard 3: Read-after-write hazard across unawaited launches
        let mut bad_raw = good.clone();
        bad_raw[5] = ControlOp::LaunchAsync {
            in_handle: "s1".into(),
            out_handle: "s2".into(),
            fence_id: "f_b".into(),
            op: CudaOp::ChannelMix,
            read_bufs: vec!["out_a".into()],
            write_bufs: vec!["out_b".into()],
        };
        assert!(verify_linear_cuda_plan(&bad_raw, IndexWidth::I64)
            .unwrap_err()
            .contains("read-after-write hazard"));

        // Hazard 4: Write-after-write hazard across unawaited launches
        let mut bad_waw = good.clone();
        bad_waw[5] = ControlOp::LaunchAsync {
            in_handle: "s1".into(),
            out_handle: "s2".into(),
            fence_id: "f_b".into(),
            op: CudaOp::ChannelMix,
            read_bufs: vec!["weights".into()],
            write_bufs: vec!["out_a".into()],
        };
        assert!(verify_linear_cuda_plan(&bad_waw, IndexWidth::I64)
            .unwrap_err()
            .contains("write-after-write hazard"));
    }
}

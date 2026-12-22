#![forbid(unsafe_code)]
//! Independent `noble-ssa-ast` (`StoreWorldSsaProgram`) Interpreter, Dual-Spec Dossier
//! JSON Manifest Bridge (`spec_id` BLAKE3 identity), and Automated `>= 1,000`-Input
//! Differential Fuzz Harness for Rust/C -> `.nssa` Lifted Kernels.

use serde::{Deserialize, Serialize};
use serde_json::Value;

use noble_ssa_ast::{
    parse_store_world_ssa, LoadWidth, ScalarBinOp, StoreWidth, StoreWorldSsaProgram, StoreWorldStmt,
};

use crate::ast::TranspileOutput;
use crate::dossier::{
    blake3_domain_hex, canonical_json_string, DossierError, DOMAIN_ABI_V1, DOMAIN_CONTRACT_V1,
    DOMAIN_DOSSIER_V1, DOMAIN_DUAL_SPEC_V1, DOMAIN_SPEC_V1,
};

pub const MIN_DIFF_FUZZ_CASES: usize = 1_000;
pub const DEFAULT_NSSA_MAX_STEPS: usize = 100_000;

/// Argument passed to [`eval_nssa_program`].
#[derive(Clone, Debug)]
pub enum NssaArg {
    Scalar(u64),
    Buf(Vec<u8>),
}

/// Deterministic xorshift64* PRNG for reproducible differential fuzzing.
#[derive(Clone, Debug)]
pub struct DeterministicRng {
    state: u64,
}

impl DeterministicRng {
    pub const fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x9e37_79b9_7f4a_7c15 } else { seed },
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.state = x;
        x.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn next_range(&mut self, upper_exclusive: u64) -> u64 {
        if upper_exclusive == 0 {
            0
        } else {
            self.next_u64() % upper_exclusive
        }
    }

    pub fn next_bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        while out.len() < len {
            let w = self.next_u64().to_le_bytes();
            let take = (len - out.len()).min(8);
            out.extend_from_slice(&w[..take]);
        }
        out
    }
}

enum ExecSignal {
    Continue,
    Break,
}

struct NssaEvalState {
    slots: Vec<u64>,
    bufs: Vec<Option<Vec<u8>>>,
    steps: usize,
    max_steps: usize,
}

impl NssaEvalState {
    fn step(&mut self) -> Result<(), String> {
        self.steps = self.steps.saturating_add(1);
        if self.steps > self.max_steps {
            return Err(format!("NSSA interpreter exceeded max_steps {}", self.max_steps));
        }
        Ok(())
    }

    fn slot(&self, idx: usize) -> Result<u64, String> {
        self.slots
            .get(idx)
            .copied()
            .ok_or_else(|| format!("slot {idx} out of bounds"))
    }

    fn set_slot(&mut self, idx: usize, val: u64) -> Result<(), String> {
        let s = self
            .slots
            .get_mut(idx)
            .ok_or_else(|| format!("slot {idx} out of bounds"))?;
        *s = val;
        Ok(())
    }

    fn load_bytes(&self, base_slot: usize, idx_slot: usize, width: LoadWidth, be: bool) -> Result<u64, String> {
        let off = usize::try_from(self.slot(idx_slot)?).map_err(|_| "load offset overflow")?;
        let buf = self
            .bufs
            .get(base_slot)
            .and_then(|b| b.as_ref())
            .ok_or_else(|| format!("slot {base_slot} is not a buffer"))?;
        let n = width.byte_len();
        let end = off.checked_add(n).ok_or_else(|| "load end overflow".to_string())?;
        let slice = buf
            .get(off..end)
            .ok_or_else(|| format!("OOB buffer load [{off}..{end}) on len {}", buf.len()))?;
        Ok(match (width, be) {
            (LoadWidth::U8, _) => u64::from(slice[0]),
            (LoadWidth::U16, false) => u64::from(u16::from_le_bytes([slice[0], slice[1]])),
            (LoadWidth::U16, true) => u64::from(u16::from_be_bytes([slice[0], slice[1]])),
            (LoadWidth::U32, false) => u64::from(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]])),
            (LoadWidth::U32, true) => u64::from(u32::from_be_bytes([slice[0], slice[1], slice[2], slice[3]])),
            (LoadWidth::U64, false) => u64::from_le_bytes([
                slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
            ]),
            (LoadWidth::U64, true) => u64::from_be_bytes([
                slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
            ]),
        })
    }

    fn store_bytes(
        &mut self,
        base_slot: usize,
        idx_slot: usize,
        val_slot: usize,
        width: StoreWidth,
        be: bool,
    ) -> Result<(), String> {
        let off = usize::try_from(self.slot(idx_slot)?).map_err(|_| "store offset overflow")?;
        let val = self.slot(val_slot)?;
        let buf = self
            .bufs
            .get_mut(base_slot)
            .and_then(|b| b.as_mut())
            .ok_or_else(|| format!("slot {base_slot} is not a buffer"))?;
        let n = width.byte_len();
        let end = off.checked_add(n).ok_or_else(|| "store end overflow".to_string())?;
        let slice = buf
            .get_mut(off..end)
            .ok_or_else(|| format!("OOB buffer store [{off}..{end})"))?;
        match (width, be) {
            (StoreWidth::U8, _) => slice[0] = val as u8,
            (StoreWidth::U16, false) => slice.copy_from_slice(&(val as u16).to_le_bytes()),
            (StoreWidth::U16, true) => slice.copy_from_slice(&(val as u16).to_be_bytes()),
            (StoreWidth::U32, false) => slice.copy_from_slice(&(val as u32).to_le_bytes()),
            (StoreWidth::U32, true) => slice.copy_from_slice(&(val as u32).to_be_bytes()),
            (StoreWidth::U64, false) => slice.copy_from_slice(&val.to_le_bytes()),
            (StoreWidth::U64, true) => slice.copy_from_slice(&val.to_be_bytes()),
        }
        Ok(())
    }

    fn exec_stmt(&mut self, stmt: &StoreWorldStmt) -> Result<ExecSignal, String> {
        self.step()?;
        match stmt {
            StoreWorldStmt::Nop => Ok(ExecSignal::Continue),
            StoreWorldStmt::SetConst { dst, imm } => {
                self.set_slot(*dst, *imm)?;
                Ok(ExecSignal::Continue)
            }
            StoreWorldStmt::Copy { dst, src } => {
                let v = self.slot(*src)?;
                self.set_slot(*dst, v)?;
                Ok(ExecSignal::Continue)
            }
            StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                let l = self.slot(*lhs)?;
                let r = self.slot(*rhs)?;
                let out = match op {
                    ScalarBinOp::Add => l.wrapping_add(r),
                    ScalarBinOp::Sub => l.wrapping_sub(r),
                    ScalarBinOp::Mul => l.wrapping_mul(r),
                    ScalarBinOp::Band => l & r,
                    ScalarBinOp::Bor => l | r,
                    ScalarBinOp::Bxor => l ^ r,
                    ScalarBinOp::Shl => l.wrapping_shl((r & 63) as u32),
                    ScalarBinOp::Shr => l.wrapping_shr((r & 63) as u32),
                    ScalarBinOp::Eq => u64::from(l == r),
                    ScalarBinOp::Ne => u64::from(l != r),
                    ScalarBinOp::Ult => u64::from(l < r),
                    ScalarBinOp::Ule => u64::from(l <= r),
                    ScalarBinOp::Slt => u64::from((l as i64) < (r as i64)),
                    ScalarBinOp::Sle => u64::from((l as i64) <= (r as i64)),
                };
                self.set_slot(*dst, out)?;
                Ok(ExecSignal::Continue)
            }
            StoreWorldStmt::Load { rc: _, width, dst, base, idx } => {
                let v = self.load_bytes(*base, *idx, *width, false)?;
                self.set_slot(*dst, v)?;
                Ok(ExecSignal::Continue)
            }
            StoreWorldStmt::LoadBE { rc: _, width, dst, base, idx } => {
                let v = self.load_bytes(*base, *idx, *width, true)?;
                self.set_slot(*dst, v)?;
                Ok(ExecSignal::Continue)
            }
            StoreWorldStmt::Store { rc: _, width, base, idx, val } => {
                self.store_bytes(*base, *idx, *val, *width, false)?;
                Ok(ExecSignal::Continue)
            }
            StoreWorldStmt::StoreBE { rc: _, width, base, idx, val } => {
                self.store_bytes(*base, *idx, *val, *width, true)?;
                Ok(ExecSignal::Continue)
            }
            StoreWorldStmt::IfNz { cond, then_body, else_body } => {
                if self.slot(*cond)? != 0 {
                    self.exec_stmt(then_body)
                } else {
                    self.exec_stmt(else_body)
                }
            }
            StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => {
                let count = self.slot(*count_slot)?;
                for i in 0..count {
                    self.set_slot(*iter_slot, i)?;
                    if let ExecSignal::Break = self.exec_stmt(body)? {
                        break;
                    }
                }
                Ok(ExecSignal::Continue)
            }
            StoreWorldStmt::BreakIf { cond_slot } => {
                if self.slot(*cond_slot)? != 0 {
                    Ok(ExecSignal::Break)
                } else {
                    Ok(ExecSignal::Continue)
                }
            }
            StoreWorldStmt::Pair(a, b) => match self.exec_stmt(a)? {
                ExecSignal::Break => Ok(ExecSignal::Break),
                ExecSignal::Continue => self.exec_stmt(b),
            },
            StoreWorldStmt::Call { .. } | StoreWorldStmt::CallSW { .. } => {
                Err("external calls not supported in leaf differential interpreter".to_string())
            }
        }
    }
}

/// Concrete evaluation result: return value plus post-call snapshots of each buffer argument.
pub type NssaEvalOutcome = (i64, Vec<Option<Vec<u8>>>);

/// Independently executes a TCB-parsed [`StoreWorldSsaProgram`] on concrete inputs.
pub fn eval_nssa_program(
    prog: &StoreWorldSsaProgram,
    args: &[NssaArg],
    max_steps: usize,
) -> Result<NssaEvalOutcome, String> {
    if args.len() != prog.arity() {
        return Err(format!(
            "arity mismatch: program `{}` expects {}, got {}",
            prog.fn_name(),
            prog.arity(),
            args.len()
        ));
    }
    let num_slots = prog.num_slots().max(prog.arity());
    let mut slots = vec![0u64; num_slots];
    let mut bufs = vec![None; num_slots];
    for (idx, arg) in args.iter().enumerate() {
        match arg {
            NssaArg::Scalar(v) => slots[idx] = *v,
            NssaArg::Buf(b) => {
                slots[idx] = 0;
                bufs[idx] = Some(b.clone());
            }
        }
    }
    let mut state = NssaEvalState {
        slots,
        bufs,
        steps: 0,
        max_steps,
    };
    let _ = state.exec_stmt(prog.body())?;
    let ret = state.slot(prog.ret_slot())? as i64;
    Ok((ret, state.bufs))
}

/// Auditable differential fuzz receipt proving `0` divergences across `>= 1,000` random inputs.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiffFuzzReceipt {
    pub fn_name: String,
    pub cases_run: usize,
    pub divergences: usize,
    pub seed: u64,
    pub transcript_blake3: String,
}

/// Runs `cases` randomized differential tests comparing `reference_oracle` against the
/// lifted `.nssa` parsed back through TCB `noble-ssa-ast::parse_store_world_ssa`.
pub fn run_differential_fuzz<G, R>(
    transpiled: &TranspileOutput,
    cases: usize,
    seed: u64,
    mut gen_args: G,
    mut reference_oracle: R,
) -> Result<DiffFuzzReceipt, DossierError>
where
    G: FnMut(&mut DeterministicRng) -> Vec<NssaArg>,
    R: FnMut(&[NssaArg]) -> i64,
{
    if cases < MIN_DIFF_FUZZ_CASES {
        return Err(DossierError::new(
            "E_DIFF_FUZZ_INSUFFICIENT_CASES",
            format!("differential fuzz requires >= {MIN_DIFF_FUZZ_CASES} cases, got {cases}"),
        ));
    }
    let prog = parse_store_world_ssa(&transpiled.nssa_source).map_err(|e| {
        DossierError::new(
            "E_DIFF_FUZZ_PARSE",
            format!("failed parsing lifted .nssa via noble-ssa-ast: {}: {}", e.code, e.message),
        )
    })?;

    let mut rng = DeterministicRng::new(seed);
    let mut hasher = blake3::Hasher::new();
    hasher.update(DOMAIN_DUAL_SPEC_V1.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(transpiled.ssa_blake3.as_str().as_bytes());
    hasher.update(&seed.to_le_bytes());

    for case_idx in 0..cases {
        let args = gen_args(&mut rng);
        let expected = reference_oracle(&args);
        let (actual, _) = eval_nssa_program(&prog, &args, DEFAULT_NSSA_MAX_STEPS).map_err(|e| {
            DossierError::new(
                "E_DIFF_FUZZ_EXEC",
                format!("NSSA execution failed on case {case_idx} for `{}`: {e}", transpiled.fn_name),
            )
        })?;
        if actual != expected {
            return Err(DossierError::new(
                "E_DIFF_FUZZ_DIVERGENCE",
                format!(
                    "divergence on `{}` case {case_idx}: reference={expected} vs lifted_nssa={actual}",
                    transpiled.fn_name
                ),
            ));
        }
        hasher.update(&(case_idx as u64).to_le_bytes());
        hasher.update(&expected.to_le_bytes());
    }

    Ok(DiffFuzzReceipt {
        fn_name: transpiled.fn_name.clone(),
        cases_run: cases,
        divergences: 0,
        seed,
        transcript_blake3: hasher.finalize().to_hex().to_string(),
    })
}

/// 4-Layer Content-Addressed Dual-Spec Dossier JSON Manifest for any lifted Rust/C kernel.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LiftedDossierManifest {
    pub schema: String,
    pub source_language: String,
    pub entry_symbol: String,
    pub spec_sem_id: String,
    pub spec_id: String,
    pub contract_id: String,
    pub abi_id: String,
    pub ssa_blake3: String,
    pub requires: Vec<String>,
    pub ensures: Vec<String>,
    pub invariants: Vec<String>,
    pub pre_directives: Vec<String>,
    pub ct_policy: Option<String>,
    pub differential_fuzz: DiffFuzzReceipt,
    pub verification_tier: String,
    pub dossier_blake3: String,
}

/// Synthesizes a canonical 4-layer Dual-Spec Dossier JSON manifest (`spec_id`, `contract_id`,
/// `abi_id`, `dossier_blake3`) directly from a lifted [`TranspileOutput`] + [`DiffFuzzReceipt`].
pub fn synthesize_lifted_dossier_manifest(
    transpiled: &TranspileOutput,
    source_language: &str,
    capabilities: Vec<String>,
    diff_fuzz: DiffFuzzReceipt,
) -> Result<LiftedDossierManifest, DossierError> {
    if diff_fuzz.divergences != 0 || diff_fuzz.cases_run < MIN_DIFF_FUZZ_CASES {
        return Err(DossierError::new(
            "E_DOSSIER_FUZZ_UNVERIFIED",
            "lifted dossier requires >= 1,000 differential fuzz cases with 0 divergences",
        ));
    }

    let spec_sem_id = format!("noble-lifted-{}-sem/v1", transpiled.fn_name);
    let requires: Vec<String> = transpiled.contracts.requires.iter().map(|c| c.expr.clone()).collect();
    let ensures: Vec<String> = transpiled.contracts.post.iter().map(|c| c.expr.clone()).collect();
    let invariants: Vec<String> = transpiled.contracts.inv.iter().map(|c| c.expr.clone()).collect();
    let pre_directives: Vec<String> = transpiled
        .contracts
        .pre
        .iter()
        .map(|p| p.raw_directive.clone())
        .collect();
    let ct_policy = transpiled.contracts.ct.as_ref().map(|ct| {
        format!(
            "public({}) secret({})",
            ct.public_params.join(", "),
            ct.secret_params.join(", ")
        )
    });

    let pure_spec_ast = serde_json::json!({
        "entry_symbol": transpiled.fn_name,
        "arity": transpiled.arity,
        "requires": requires,
        "ensures": ensures,
        "invariants": invariants,
        "pre_directives": pre_directives,
        "ct_policy": ct_policy,
    });
    let spec_obj = serde_json::json!({
        "pure_spec_ast": pure_spec_ast,
        "spec_sem_id": spec_sem_id,
    });
    let spec_canon = canonical_json_string(&spec_obj)?;
    let spec_id = blake3_domain_hex(DOMAIN_SPEC_V1, spec_canon.as_bytes());

    let contract_obj = serde_json::json!({
        "spec_id": spec_id,
        "arity": transpiled.arity,
        "capabilities": capabilities,
        "oom_success_region": "no_dynamic_allocation",
        "sparse_grades": {
            "termination": "total_bounded_step",
            "raw_pointers": "forbidden",
            "recursion": "forbidden",
        },
    });
    let contract_canon = canonical_json_string(&contract_obj)?;
    let contract_id = blake3_domain_hex(DOMAIN_CONTRACT_V1, contract_canon.as_bytes());

    let abi_obj = serde_json::json!({
        "contract_id": contract_id,
        "target": "x86_64-sysv-pic-so",
        "calling_conv": "sysv_amd64_storeworld",
        "max_stack_bytes": transpiled.frame_bytes.saturating_add(64),
        "allowed_clobbers": ["rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"],
    });
    let abi_canon = canonical_json_string(&abi_obj)?;
    let abi_id = blake3_domain_hex(DOMAIN_ABI_V1, abi_canon.as_bytes());

    let dossier_payload = serde_json::json!({
        "schema": "noble-lifted-dual-spec-dossier/v1",
        "source_language": source_language,
        "entry_symbol": transpiled.fn_name,
        "spec_id": spec_id,
        "contract_id": contract_id,
        "abi_id": abi_id,
        "ssa_blake3": transpiled.ssa_blake3.as_str(),
        "diff_fuzz_transcript_blake3": diff_fuzz.transcript_blake3,
        "diff_fuzz_cases": diff_fuzz.cases_run,
    });
    let dossier_canon = canonical_json_string(&dossier_payload)?;
    let dossier_blake3 = blake3_domain_hex(DOMAIN_DOSSIER_V1, dossier_canon.as_bytes());

    Ok(LiftedDossierManifest {
        schema: "noble-lifted-dual-spec-dossier/v1".to_string(),
        source_language: source_language.to_string(),
        entry_symbol: transpiled.fn_name.clone(),
        spec_sem_id,
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3: transpiled.ssa_blake3.as_str().to_string(),
        requires,
        ensures,
        invariants,
        pre_directives,
        ct_policy,
        differential_fuzz: diff_fuzz,
        verification_tier: "T1_NATIVE_BYTES".to_string(),
        dossier_blake3,
    })
}

/// Renders a canonical pretty JSON string for a [`LiftedDossierManifest`].
pub fn render_lifted_dossier_json(manifest: &LiftedDossierManifest) -> Result<String, DossierError> {
    let val: Value = serde_json::to_value(manifest)
        .map_err(|e| DossierError::new("E_DOSSIER_JSON", format!("{e}")))?;
    let canon = crate::dossier::canonicalize_json_value(&val);
    serde_json::to_string_pretty(&canon)
        .map_err(|e| DossierError::new("E_DOSSIER_JSON", format!("{e}")))
}


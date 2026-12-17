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

/// Independently executes a TCB-parsed [`StoreWorldSsaProgram`] on concrete inputs.
pub fn eval_nssa_program(
    prog: &StoreWorldSsaProgram,
    args: &[NssaArg],
    max_steps: usize,
) -> Result<(i64, Vec<Option<Vec<u8>>>), String> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c_subset::{lift_source_to_nssa, transpile_c_to_nssa};
    use crate::lower::transpile_rust_to_nssa;

    #[test]
    fn differential_fuzz_rust_crypto_quarter_mix_1500_cases_and_dossier() {
        let src = r#"
/// @pre arg_bounds 0 0 4294967295
/// @pre arg_bounds 1 0 4294967295
/// @pre arg_bounds 2 0 4294967295
/// @requires a <= 4294967295
/// @ensures ret >= 0
/// @ct public(rounds) secret(a, b, c)
pub fn chacha_quarter_mix(a: u64, b: u64, c: u64, rounds: u64) -> i64 {
    let mut x: u64 = a & 0xffffffffu64;
    let mut y: u64 = b & 0xffffffffu64;
    let mut z: u64 = c & 0xffffffffu64;
    let r: u64 = rounds & 7u64;
    for i in 0..r {
        x = (x.wrapping_add(y)) & 0xffffffffu64;
        z = rotl32(z ^ x, 16u64);
        y = (y.wrapping_add(z)) & 0xffffffffu64;
        x = rotl32(x ^ y, 12u64);
        z = (z.wrapping_add(i)) & 0xffffffffu64;
    }
    return ((x ^ y ^ z) & 0xffffffffu64) as i64;
}
"#;
        let out = transpile_rust_to_nssa(src).expect("lift rust crypto quarter mix");
        assert!(out.nssa_source.contains("// @requires a <= 4294967295"));
        assert!(out.nssa_source.contains("// @ensures ret >= 0"));

        let receipt = run_differential_fuzz(
            &out,
            1_500,
            0x0123_4567_89ab_cdef,
            |rng| {
                vec![
                    NssaArg::Scalar(rng.next_u64() & 0xffff_ffff),
                    NssaArg::Scalar(rng.next_u64() & 0xffff_ffff),
                    NssaArg::Scalar(rng.next_u64() & 0xffff_ffff),
                    NssaArg::Scalar(rng.next_range(16)),
                ]
            },
            |args| {
                let (NssaArg::Scalar(a), NssaArg::Scalar(b), NssaArg::Scalar(c), NssaArg::Scalar(rounds)) =
                    (&args[0], &args[1], &args[2], &args[3])
                else {
                    unreachable!();
                };
                let mut x = (*a as u32) as u64;
                let mut y = (*b as u32) as u64;
                let mut z = (*c as u32) as u64;
                let r = rounds & 7;
                for i in 0..r {
                    x = x.wrapping_add(y) & 0xffff_ffff;
                    z = u64::from(((z ^ x) as u32).rotate_left(16));
                    y = y.wrapping_add(z) & 0xffff_ffff;
                    x = u64::from(((x ^ y) as u32).rotate_left(12));
                    z = z.wrapping_add(i) & 0xffff_ffff;
                }
                ((x ^ y ^ z) & 0xffff_ffff) as i64
            },
        )
        .expect("1500-case differential fuzz MUST pass with 0 divergences");
        assert_eq!(receipt.cases_run, 1_500);
        assert_eq!(receipt.divergences, 0);

        let dossier = synthesize_lifted_dossier_manifest(
            &out,
            "rust-subset",
            vec!["crypto.chacha.quarter_mix".to_string()],
            receipt,
        )
        .expect("dossier manifest");
        assert_eq!(dossier.spec_id.len(), 64);
        assert_eq!(dossier.contract_id.len(), 64);
        assert_eq!(dossier.abi_id.len(), 64);
        assert_eq!(dossier.dossier_blake3.len(), 64);
        let json = render_lifted_dossier_json(&dossier).expect("dossier json");
        assert!(json.contains("\"spec_id\""));
    }

    #[test]
    fn differential_fuzz_rust_bounded_slice_mac_1500_cases() {
        let src = r#"
/// @pre readable_const 0 64
/// @pre arg_bounds 1 0 64
/// @requires len <= 64
/// @ensures ret >= 0
/// @invariant i <= len
/// @ct public(len) secret(buf, key)
pub fn ct_slice_mac64(buf: &[u8], len: u64, key: u64) -> i64 {
    let mut acc: u64 = key ^ 0x9e3779b97f4a7c15u64;
    for i in 0..len {
        let b: u64 = buf[i & 63u64] as u64;
        acc = rotl64(acc ^ b, 7u64).wrapping_add(0x517cc1b727220a95u64);
    }
    return (acc & 0x7fff_ffff_ffff_ffffu64) as i64;
}
"#;
        let out = transpile_rust_to_nssa(src).expect("lift rust slice MAC");
        assert!(out.nssa_source.contains("// @invariant i <= len"));
        let receipt = run_differential_fuzz(
            &out,
            1_500,
            0xdead_beef_cafe_1001,
            |rng| {
                let buf = rng.next_bytes(64);
                let len = rng.next_range(65);
                let key = rng.next_u64();
                vec![NssaArg::Buf(buf), NssaArg::Scalar(len), NssaArg::Scalar(key)]
            },
            |args| {
                let (NssaArg::Buf(buf), NssaArg::Scalar(len), NssaArg::Scalar(key)) =
                    (&args[0], &args[1], &args[2])
                else {
                    unreachable!();
                };
                let mut acc = key ^ 0x9e37_79b9_7f4a_7c15u64;
                for i in 0..*len {
                    let b = u64::from(buf[(i & 63) as usize]);
                    acc = (acc ^ b).rotate_left(7).wrapping_add(0x517c_c1b7_2722_0a95u64);
                }
                (acc & 0x7fff_ffff_ffff_ffffu64) as i64
            },
        )
        .expect("rust slice MAC 1500-case fuzz must pass");
        assert_eq!(receipt.divergences, 0);
    }

    #[test]
    fn differential_fuzz_c_subset_parser_and_crypto_mixer_3000_cases() {
        // Kernel 1: Safe bounded C-subset ASCII token parser/validator
        let c_parser = r#"
// @pre readable_const 0 64
// @pre arg_bounds 1 0 64
// @requires len <= 64
// @ensures ret >= 0
// @invariant i <= len
int64_t c_ascii_token_checksum(const uint8_t *buf, uint64_t len) {
    uint64_t acc = 2166136261ULL;
    uint64_t bad = 0ULL;
    for (uint64_t i = 0; i < len; i++) {
        uint64_t b = (uint64_t)buf[i & 63ULL];
        if (b < 32ULL || b > 126ULL) {
            bad = 1ULL;
            break;
        }
        acc = (acc ^ b) * 16777619ULL;
    }
    int64_t rc = 0;
    if (bad != 0ULL) {
        rc = 0;
    } else {
        rc = (int64_t)(acc & 0x7fffffffULL);
    }
    return rc;
}
"#;
        let (out_c1, lang1) = lift_source_to_nssa(c_parser).expect("lift C parser");
        assert_eq!(lang1, "c-subset");
        assert!(out_c1.nssa_source.contains("// @requires len <= 64"));
        assert!(out_c1.nssa_source.contains("// @ensures ret >= 0"));
        assert!(out_c1.nssa_source.contains("// @invariant i <= len"));

        let rec1 = run_differential_fuzz(
            &out_c1,
            1_500,
            0xaaaa_bbbb_cccc_0001,
            |rng| {
                let mut buf = rng.next_bytes(64);
                // Mix printable ASCII cases and raw binary rejection cases
                if (rng.next_u64() & 1) == 0 {
                    for b in &mut buf {
                        *b = 32 + (*b % 95);
                    }
                }
                let len = rng.next_range(65);
                vec![NssaArg::Buf(buf), NssaArg::Scalar(len)]
            },
            |args| {
                let (NssaArg::Buf(buf), NssaArg::Scalar(len)) = (&args[0], &args[1]) else {
                    unreachable!();
                };
                let mut acc: u64 = 2166136261;
                let mut bad = false;
                for i in 0..*len {
                    let b = u64::from(buf[(i & 63) as usize]);
                    if b < 32 || b > 126 {
                        bad = true;
                        break;
                    }
                    acc = (acc ^ b).wrapping_mul(16777619);
                }
                if bad {
                    0
                } else {
                    (acc & 0x7fff_ffff) as i64
                }
            },
        )
        .expect("C parser 1500-case differential fuzz");
        assert_eq!(rec1.divergences, 0);
        let d1 = synthesize_lifted_dossier_manifest(
            &out_c1,
            lang1,
            vec!["parse.ascii.token_checksum".to_string()],
            rec1,
        )
        .expect("C parser dossier");
        assert_eq!(d1.spec_id.len(), 64);

        // Kernel 2: Safe bounded C-subset bitwise crypto mixer (`~`, `rotl64`, `rotr64`, `+=`, `^=`)
        let c_crypto = r#"
// @pre arg_bounds 2 0 16
// @requires rounds <= 16
// @ensures ret >= 0
// @invariant r <= rounds
int64_t c_sip_bitmix(uint64_t a, uint64_t b, uint64_t rounds) {
    uint64_t v0 = a;
    uint64_t v1 = ~b;
    for (uint64_t r = 0; r < rounds; ++r) {
        v0 += v1;
        v1 = rotl64(v1, 13ULL) ^ v0;
        v0 = rotr64(v0, 17ULL) + r;
    }
    return (int64_t)((v0 ^ v1) & 0x7fffffffffffffffULL);
}
"#;
        let out_c2 = transpile_c_to_nssa(c_crypto).expect("lift C crypto mixer");
        let rec2 = run_differential_fuzz(
            &out_c2,
            1_500,
            0x5555_6666_7777_8888,
            |rng| {
                vec![
                    NssaArg::Scalar(rng.next_u64()),
                    NssaArg::Scalar(rng.next_u64()),
                    NssaArg::Scalar(rng.next_range(17)),
                ]
            },
            |args| {
                let (NssaArg::Scalar(a), NssaArg::Scalar(b), NssaArg::Scalar(rounds)) =
                    (&args[0], &args[1], &args[2])
                else {
                    unreachable!();
                };
                let mut v0 = *a;
                let mut v1 = !*b;
                for r in 0..*rounds {
                    v0 = v0.wrapping_add(v1);
                    v1 = v1.rotate_left(13) ^ v0;
                    v0 = v0.rotate_right(17).wrapping_add(r);
                }
                ((v0 ^ v1) & 0x7fff_ffff_ffff_ffff) as i64
            },
        )
        .expect("C crypto mixer 1500-case differential fuzz");
        assert_eq!(rec2.divergences, 0);
    }

    #[test]
    fn fail_closed_rejects_raw_pointers_recursion_unbounded_loops_and_unsafe() {
        // 1. Rust raw pointer parameter
        let rust_raw_ptr = r#"
pub fn bad_ptr(p: *const u8) -> i64 {
    return 0i64;
}
"#;
        let err = transpile_rust_to_nssa(rust_raw_ptr).expect_err("raw ptr MUST fail");
        assert_eq!(err.code, "E_R2N_RAW_POINTER_FORBIDDEN");

        // 2. Rust recursion
        let rust_rec = r#"
pub fn fact(n: u64) -> i64 {
    let x: u64 = fact(n);
    return x as i64;
}
"#;
        let err = transpile_rust_to_nssa(rust_rec).expect_err("recursion MUST fail");
        assert_eq!(err.code, "E_R2N_RECURSION_FORBIDDEN");

        // 3. Rust unbounded `while` & `loop`
        let rust_while = r#"
pub fn spin(n: u64) -> i64 {
    let mut x: u64 = n;
    while x > 0u64 {
        x -= 1u64;
    }
    return x as i64;
}
"#;
        let err = transpile_rust_to_nssa(rust_while).expect_err("while MUST fail");
        assert_eq!(err.code, "E_R2N_UNBOUNDED_LOOP_FORBIDDEN");

        let rust_loop = r#"
pub fn inf_loop(n: u64) -> i64 {
    loop {
        break;
    }
    return n as i64;
}
"#;
        let err = transpile_rust_to_nssa(rust_loop).expect_err("loop MUST fail");
        assert_eq!(err.code, "E_R2N_UNBOUNDED_LOOP_FORBIDDEN");

        // 4. Rust `unsafe` block
        let rust_unsafe = r#"
pub fn bad_unsafe(n: u64) -> i64 {
    unsafe {
        return n as i64;
    }
}
"#;
        let err = transpile_rust_to_nssa(rust_unsafe).expect_err("unsafe MUST fail");
        assert_eq!(err.code, "E_R2N_UNSAFE_FORBIDDEN");

        // 5. C raw pointer arithmetic (`buf + 1`) and dereference (`*buf`)
        let c_ptr_arith = r#"
int64_t bad_c_arith(const uint8_t *buf, uint64_t n) {
    uint64_t x = buf + 1;
    return (int64_t)x;
}
"#;
        let err = transpile_c_to_nssa(c_ptr_arith).expect_err("C ptr arith MUST fail");
        assert_eq!(err.code, "E_R2N_RAW_POINTER_FORBIDDEN");

        let c_deref = r#"
int64_t bad_c_deref(const uint8_t *buf, uint64_t n) {
    uint64_t x = *buf;
    return (int64_t)x;
}
"#;
        let err = transpile_c_to_nssa(c_deref).expect_err("C deref MUST fail");
        assert_eq!(err.code, "E_R2N_RAW_POINTER_FORBIDDEN");

        // 6. C unbounded `while` & `for (;;)`
        let c_while = r#"
int64_t bad_c_while(uint64_t n) {
    while (n > 0) {
        n -= 1;
    }
    return (int64_t)n;
}
"#;
        let err = transpile_c_to_nssa(c_while).expect_err("C while MUST fail");
        assert_eq!(err.code, "E_R2N_UNBOUNDED_LOOP_FORBIDDEN");

        let c_inf_for = r#"
int64_t bad_c_for(uint64_t n) {
    for (;;) {
        break;
    }
    return (int64_t)n;
}
"#;
        let err = transpile_c_to_nssa(c_inf_for).expect_err("C for(;;) MUST fail");
        assert_eq!(err.code, "E_R2N_UNBOUNDED_LOOP_FORBIDDEN");

        // 7. C direct recursion
        let c_rec = r#"
int64_t bad_c_rec(uint64_t n) {
    uint64_t r = bad_c_rec(n);
    return (int64_t)r;
}
"#;
        let err = transpile_c_to_nssa(c_rec).expect_err("C recursion MUST fail");
        assert_eq!(err.code, "E_R2N_RECURSION_FORBIDDEN");
    }
}

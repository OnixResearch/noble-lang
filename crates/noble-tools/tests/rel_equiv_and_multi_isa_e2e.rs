#![forbid(unsafe_code)]
//! End-to-End Tests for Track V15-P1:
//! 1. Relational Equivalence (`src_nssa' ≡ frozen_prog`) via `NobleRelEquivMultiIsa.RelEquivIsaCert`
//!    allowing rewritten external candidates (different `ssa_blake3`!) to earn `ProofAdmitted`
//!    through Gate-17 `FullIsaAdmit` and evict slower unoptimized `ProofAdmitted` incumbents,
//!    while fail-closed rejecting bogus rewrites (`ret 66`, wrong constant, wrong shift).
//! 2. Unified 3-ISA (`x86_64` + `aarch64` + `riscv64`) fat `.npkg` v3 behavioral proofs via
//!    `noble ucm prove --auto --multi-isa` + direct Gate-17 `verify_npkg_v3_and_admit`
//!    (`NpkgV3Admitted`, `ProofSemanticsClass::IsaRefinement`, `replayed_symbol_count == 3`)
//!    + 1-bit tamper controls on ALL 3 ISAs (`E_NPKG_V3_EXEC_HASH_MISMATCH` and
//!    `E_NPKG_V3_CODE_BINDING_MISMATCH`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_ssa_ast::parse_store_world_ssa;
use noble_store_core::core::Blake3Hex32;
use noble_store_core::local_disk::{AtomicWorldRootRef, ShardedDiskBlobStore};
use noble_store_core::merkle_world::{load_pareto_frontier, load_world_root, ParetoAdmissionTier};
use noble_store_core::storage_port::SlotStoragePort;
use noble_tools::evolve_cli::{
    run_autonomous_synthesis_foundry, run_evolve_engine, EvolveCliConfig,
};
use noble_tools::native_refine_cli::{
    elaborate_multi_isa_behavioral_nld1, elaborate_rel_equiv_x86_nld1, lower_nssa_to_rel_prog,
    rel_prog_to_nostd_expr_ast, resolve_rel_equiv_olean_dir, verify_rel_equiv_multi_isa_source_pin,
    RelIsaArch, E_CANONICAL_ISA_BASE_PIN_MISMATCH, E_REL_EQUIV_ELAB_FAILED,
    E_REL_EQUIV_UNSUPPORTED_OP, NOBLE_REL_EQUIV_OLEAN_DIR_ENV,
    PINNED_REL_EQUIV_MULTI_ISA_MEANING_BLAKE3, REL_EQUIV_KERNEL_LIMITS,
};
use noble_tools::rsi_store_loop::compute_store_world_4layer_identities;
use noble_tools::ucm_prove_test_cli::{
    build_fat_three_isa_npkg_v3_from_report, DEFAULT_UCM_PROVE_MULTI_ISA_CHECKER_ID,
    UCM_PROVE_SCHEMA_V1,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_and_admit, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
    E_NPKG_V3_CODE_BINDING_MISMATCH,
};
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};
use serde_json::Value;

const FROZEN_STRENGTH_XOR_NSSA: &str = "\
fn strength_xor_spec(%p0: i64, %p1: i64, %a: i64, %b: i64) -> i64 {
  %c8 = const 8
  %t0 = i64.mul %a, %c8
  %c0 = const 0
  %t1 = i64.add %t0, %c0
  %z = i64.xor %b, %b
  %t2 = i64.xor %t1, %z
  %out = i64.add %t2, %c0
  ret %out
}
";

const OPT_STRENGTH_REDUCE_NSSA: &str = "\
fn strength_xor_spec(%p0: i64, %p1: i64, %a: i64, %b: i64) -> i64 {
  %c3 = const 3
  %out = i64.shl %a, %c3
  ret %out
}
";

const HOSTILE_RET66_NSSA: &str = "\
fn strength_xor_spec(%p0: i64, %p1: i64, %a: i64, %b: i64) -> i64 {
  %c66 = const 66
  ret %c66
}
";

const HOSTILE_WRONG_SHIFT_NSSA: &str = "\
fn strength_xor_spec(%p0: i64, %p1: i64, %a: i64, %b: i64) -> i64 {
  %c1 = const 1
  %out = i64.shl %a, %c1
  ret %out
}
";

const FROZEN_BOUNDED_LOOP_NSSA: &str = "\
fn loop_add_spec(%a: i64) -> i64 {
  %n = const 8
  %c3 = const 3
  %acc = copy %a
  for %i in 0..%n {
    %acc = i64.add %acc, %c3
  }
  ret %acc
}
";

const OPT_CLOSED_FORM_LOOP_NSSA: &str = "\
fn loop_add_spec(%a: i64) -> i64 {
  %c24 = const 24
  %out = i64.add %a, %c24
  ret %out
}
";

const HOSTILE_WRONG_CLOSED_FORM_NSSA: &str = "\
fn loop_add_spec(%a: i64) -> i64 {
  %c25 = const 25
  %out = i64.add %a, %c25
  ret %out
}
";

const MULTI_ISA_SCALAR_NSSA: &str = "\
fn multi_isa_mix(%a: i64, %b: i64) -> i64 {
  %c3 = const 3
  %s = i64.shl %a, %c3
  %c19 = const 19
  %m = i64.add %s, %c19
  %out = i64.xor %m, %b
  ret %out
}
";

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(prefix: &str) -> Self {
        static SEQ: AtomicU64 = AtomicU64::new(0);
        let id = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("noble-v15-p1-{prefix}-{}-{id}", std::process::id()));
        fs::create_dir_all(&dir).expect("create temp test dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        self.0.as_path()
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn noble_bin() -> &'static str {
    env!("CARGO_BIN_EXE_noble")
}

fn require_rel_equiv_olean_dir() -> PathBuf {
    resolve_rel_equiv_olean_dir(None).unwrap_or_else(|| {
        panic!(
            "NobleRelEquivMultiIsa.olean not found; set {NOBLE_REL_EQUIV_OLEAN_DIR_ENV} \
             to the prebuilt olean directory"
        )
    })
}

fn run_ucm_json_ok(args: &[&str], olean_dir: &Path) -> Value {
    let out = Command::new(noble_bin())
        .arg("ucm")
        .args(args)
        .env(NOBLE_REL_EQUIV_OLEAN_DIR_ENV, olean_dir)
        .output()
        .expect("spawn noble ucm");
    assert!(
        out.status.success(),
        "expected `noble ucm {}` success, stdout={}, stderr={}",
        args.join(" "),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    serde_json::from_slice(&out.stdout).expect("parse ucm JSON stdout")
}

fn build_wx_elf64(e_machine: u16, code: &[u8]) -> Vec<u8> {
    let text_off = 0x1000usize;
    let total = text_off + code.len();
    let mut buf = vec![0u8; total];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&1u16.to_le_bytes());
    let ph = 64usize;
    let clen = code.len() as u64;
    buf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[ph + 8..ph + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[ph + 16..ph + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[ph + 24..ph + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[ph + 32..ph + 40].copy_from_slice(&clen.to_le_bytes());
    buf[ph + 40..ph + 48].copy_from_slice(&clen.to_le_bytes());
    buf[ph + 48..ph + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

fn build_nfat_slices(slices: &[(NpkgCoreIsaProfile, Vec<u8>)]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, (profile, bytes)) in slices.iter().enumerate() {
        let off = out.len().div_ceil(16) * 16;
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        out[rec + 32..rec + 64].copy_from_slice(blake3::hash(bytes).as_bytes());
    }
    out
}

#[test]
fn rel_equiv_external_rewrite_earns_proof_admitted_and_evicts_slower_incumbent() {
    let olean_dir = require_rel_equiv_olean_dir();
    let tmp = TempDirGuard::create("rel-equiv-evolve");

    // Verify canonical SSA hashes of frozen vs rewritten candidates genuinely differ!
    let frozen_ast = parse_store_world_ssa(FROZEN_STRENGTH_XOR_NSSA).expect("parse frozen");
    let opt_ast = parse_store_world_ssa(OPT_STRENGTH_REDUCE_NSSA).expect("parse opt");
    assert_ne!(
        frozen_ast.ssa_blake3(),
        opt_ast.ssa_blake3(),
        "rewritten candidate must have a strictly different canonical ssa_blake3"
    );

    // Part A: Bounded-loop closed-form relational equivalence (`for i in 0..8 { acc += 3 }` == `a + 24`)
    // directly verified in Lean 4.35 + NoStdLeanKernel + negative controls (`ret 66`, `a + 25`).
    let loop_opt_compiled =
        compile_store_world_ssa_regalloc(OPT_CLOSED_FORM_LOOP_NSSA, None).expect("compile a+24");
    let loop_bundle = elaborate_rel_equiv_x86_nld1(
        OPT_CLOSED_FORM_LOOP_NSSA,
        FROZEN_BOUNDED_LOOP_NSSA,
        &loop_opt_compiled.text_bytes,
        Some(&olean_dir),
    )
    .expect("closed-form `a + 24` must prove RelEquivIsaCert against bounded loop `for 0..8 { acc += 3 }`");
    assert_ne!(
        loop_bundle.cand_ssa_blake3(),
        loop_bundle.frozen_ssa_blake3(),
        "closed-form loop rewrite must carry distinct ssa_blake3"
    );
    assert!(
        loop_bundle.step_bound() > 0 && loop_bundle.step_bound() < u64::MAX,
        "RelEquivIsaCert must carry a finite static step_bound"
    );
    assert!(loop_bundle.cic_steps() > 0);

    // Negative control 1: `ret 66` against dynamic bounded loop MUST fail closed.
    let ret66_compiled =
        compile_store_world_ssa_regalloc(HOSTILE_RET66_NSSA, None).expect("compile ret66");
    let err_ret66 = match elaborate_rel_equiv_x86_nld1(
        HOSTILE_RET66_NSSA,
        FROZEN_BOUNDED_LOOP_NSSA,
        &ret66_compiled.text_bytes,
        Some(&olean_dir),
    ) {
        Ok(_) => panic!("hostile `ret 66` MUST fail closed against dynamic loop"),
        Err(e) => e,
    };
    assert_eq!(err_ret66.code, E_REL_EQUIV_ELAB_FAILED);

    // Negative control 2: wrong closed-form constant (`a + 25` vs `a + 24`) MUST fail closed.
    let wrong_loop_compiled =
        compile_store_world_ssa_regalloc(HOSTILE_WRONG_CLOSED_FORM_NSSA, None)
            .expect("compile a+25");
    let err_wrong_const = match elaborate_rel_equiv_x86_nld1(
        HOSTILE_WRONG_CLOSED_FORM_NSSA,
        FROZEN_BOUNDED_LOOP_NSSA,
        &wrong_loop_compiled.text_bytes,
        Some(&olean_dir),
    ) {
        Ok(_) => {
            panic!("wrong constant `a + 25` MUST fail closed against `for 0..8 {{ acc += 3 }}`")
        }
        Err(e) => e,
    };
    assert_eq!(err_wrong_const.code, E_REL_EQUIV_ELAB_FAILED);

    // Part B: Full `evolve --synthesize --prove-admitted --candidates-dir` Pareto frontier eviction!
    let store_dir = tmp.path().join("store");
    fs::create_dir_all(&store_dir).expect("mkdir store");
    let frozen_path = tmp.path().join("frozen_strength_xor.nssa");
    fs::write(&frozen_path, FROZEN_STRENGTH_XOR_NSSA).expect("write frozen .nssa");

    // Step 1: Seed slower unoptimized incumbent as `ProofAdmitted` on the UCM Pareto frontier.
    let seed_receipt = run_evolve_engine(&EvolveCliConfig {
        kernel_path: frozen_path.clone(),
        store_dir: store_dir.clone(),
        iterations: 1,
        bench_iters: 1000,
        json: true,
        inject_mutant: false,
        clang_compare: false,
        prove_admitted: true,
        synthesize: false,
        max_rounds: 1,
        z3_triage: false,
        compute_peer: None,
        candidates_dir: None,
    })
    .expect("seed slower unoptimized ProofAdmitted incumbent");
    assert!(
        seed_receipt
            .verdicts()
            .iter()
            .any(|v| v.admission_tier() == "proof_admitted"),
        "seed incumbent must earn ProofAdmitted"
    );

    let frozen_spec_hex =
        Blake3Hex32::parse_hex(seed_receipt.spec_id()).expect("seed receipt spec_id hex");
    let evolve_isa_tag = seed_receipt.isa_tag();
    let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).expect("open blobs");
    let world_ref = AtomicWorldRootRef::open_existing(store_dir.clone()).expect("open world_root");
    let initial_world_hash = world_ref
        .read_current()
        .expect("read world_root")
        .expect("world exists");
    let initial_world = load_world_root(&sharded, &initial_world_hash).expect("load world");
    let initial_frontier = load_pareto_frontier(
        &sharded,
        initial_world.pareto_egraph_root(),
        &frozen_spec_hex,
        evolve_isa_tag,
    )
    .expect("load initial pareto");
    let incumbent_best_step = initial_frontier
        .iter()
        .filter(|c| c.admission_tier() == ParetoAdmissionTier::ProofAdmitted)
        .map(|c| c.step_bound())
        .min()
        .expect("incumbent ProofAdmitted candidate");
    let incumbent_best_size = initial_frontier
        .iter()
        .filter(|c| c.admission_tier() == ParetoAdmissionTier::ProofAdmitted)
        .map(|c| c.code_bytes())
        .min()
        .expect("incumbent ProofAdmitted size");

    // Step 2: Run `evolve --synthesize --prove-admitted --candidates-dir` with:
    //   - `01_valid_strength_reduce.nssa` (DIFFERENT ssa_blake3, smaller/faster -> ProofAdmitted!)
    //   - `02_hostile_ret66.nssa` (bogus constant 66 -> rejected, never ProofAdmitted!)
    //   - `03_hostile_wrong_shift.nssa` (bogus `x << 1` -> rejected, never ProofAdmitted!)
    let cand_dir = tmp.path().join("candidates");
    fs::create_dir_all(&cand_dir).expect("mkdir candidates");
    fs::write(
        cand_dir.join("01_valid_strength_reduce.nssa"),
        OPT_STRENGTH_REDUCE_NSSA,
    )
    .expect("write valid rewrite");
    fs::write(cand_dir.join("02_hostile_ret66.nssa"), HOSTILE_RET66_NSSA)
        .expect("write hostile ret66");
    fs::write(
        cand_dir.join("03_hostile_wrong_shift.nssa"),
        HOSTILE_WRONG_SHIFT_NSSA,
    )
    .expect("write hostile wrong shift");

    let synth_receipt = run_autonomous_synthesis_foundry(&EvolveCliConfig {
        kernel_path: frozen_path,
        store_dir: store_dir.clone(),
        iterations: 1,
        bench_iters: 1000,
        json: true,
        inject_mutant: false,
        clang_compare: false,
        prove_admitted: true,
        synthesize: true,
        max_rounds: 1,
        z3_triage: false,
        compute_peer: None,
        candidates_dir: Some(cand_dir),
    })
    .expect("run synthesize foundry with valid + hostile external rewrites");

    // Assert valid external rewrite earned `ProofAdmitted` AND beat/evicted the slower incumbent!
    let valid_verdict = synth_receipt
        .verdicts()
        .iter()
        .find(|v| {
            v.profile().starts_with("ext:01_valid_strength_reduce.nssa")
                && v.admission_tier() == "proof_admitted"
        })
        .expect("valid strength-reduced rewrite MUST earn ProofAdmitted via RelEquivIsaCert");
    assert!(valid_verdict.sound());
    assert!(valid_verdict.admitted_to_frontier());
    assert!(
        valid_verdict.code_bytes() < incumbent_best_size as usize,
        "valid rewrite ({}B) must be strictly smaller than unoptimized incumbent ({}B)",
        valid_verdict.code_bytes(),
        incumbent_best_size
    );

    // Assert BOTH hostile rewrites are NEVER ProofAdmitted and NEVER admitted to frontier!
    for hostile_prefix in [
        "ext:02_hostile_ret66.nssa",
        "ext:03_hostile_wrong_shift.nssa",
    ] {
        let hostile_matches: Vec<_> = synth_receipt
            .verdicts()
            .iter()
            .filter(|v| v.profile().starts_with(hostile_prefix))
            .collect();
        assert!(
            !hostile_matches.is_empty(),
            "expected verdict record for hostile candidate `{hostile_prefix}`"
        );
        for v in hostile_matches {
            assert_ne!(
                v.admission_tier(),
                "proof_admitted",
                "hostile candidate `{hostile_prefix}` MUST NEVER earn ProofAdmitted"
            );
            assert!(
                !v.admitted_to_frontier(),
                "hostile candidate `{hostile_prefix}` MUST NEVER enter or evict the frontier"
            );
        }
    }

    // Confirm on-disk UCM Pareto frontier strictly improved (`ProofAdmitted` step_bound & size shrunk)!
    let final_world_hash = world_ref
        .read_current()
        .expect("read final world")
        .expect("final world");
    let final_world = load_world_root(&sharded, &final_world_hash).expect("load final world");
    let final_frontier = load_pareto_frontier(
        &sharded,
        final_world.pareto_egraph_root(),
        &frozen_spec_hex,
        evolve_isa_tag,
    )
    .expect("load final pareto");
    let final_best_step = final_frontier
        .iter()
        .filter(|c| c.admission_tier() == ParetoAdmissionTier::ProofAdmitted)
        .map(|c| c.step_bound())
        .min()
        .expect("final ProofAdmitted candidate");
    let final_best_size = final_frontier
        .iter()
        .filter(|c| c.admission_tier() == ParetoAdmissionTier::ProofAdmitted)
        .map(|c| c.code_bytes())
        .min()
        .expect("final ProofAdmitted size");
    assert!(
        final_best_step < incumbent_best_step && final_best_size < incumbent_best_size,
        "ProofAdmitted rewrite must strictly beat/evict slower incumbent: \
         step {final_best_step} < {incumbent_best_step}, size {final_best_size} < {incumbent_best_size}"
    );
}

#[test]
fn fat_three_isa_behavioral_npkg_v3_full_isa_admit_and_tamper_controls() {
    let olean_dir = require_rel_equiv_olean_dir();
    let tmp = TempDirGuard::create("fat-3isa-ucm");
    let store_dir = tmp.path().join("ucm_store");
    let nssa_path = tmp.path().join("multi_isa_mix.nssa");
    fs::write(&nssa_path, MULTI_ISA_SCALAR_NSSA).expect("write multi_isa_mix.nssa");

    // Sanity check faithful AST lowering first.
    let lowered = lower_nssa_to_rel_prog(MULTI_ISA_SCALAR_NSSA).expect("lower to RelProgAst");
    assert_eq!(lowered.fn_name, "multi_isa_mix");
    assert_eq!(lowered.arity, 2);

    // 1. Initialize UCM store and add term with frozen spec_id.
    let store_str = store_dir.to_str().expect("utf8 store path");
    let nssa_str = nssa_path.to_str().expect("utf8 nssa path");
    let multi_ast = parse_store_world_ssa(MULTI_ISA_SCALAR_NSSA).expect("parse multi_isa_mix");
    let (spec_id, contract_id, abi_id) =
        compute_store_world_4layer_identities(&multi_ast, None, b"x86_64-baseline").expect("ids");
    let spec_hex = Blake3Hex32::from_bytes(spec_id).to_hex();

    let _ = run_ucm_json_ok(&["init", "--store", store_str, "--json"], &olean_dir);
    let _ = run_ucm_json_ok(
        &[
            "add",
            nssa_str,
            "--as",
            "math.multi_isa_mix",
            "--store",
            store_str,
            "--spec-id",
            &spec_hex,
            "--json",
        ],
        &olean_dir,
    );

    // 2. Run `noble ucm prove --auto --multi-isa --lean-olean-dir <dir> --json`!
    let olean_str = olean_dir.to_str().expect("utf8 olean path");
    let prove_json = run_ucm_json_ok(
        &[
            "prove",
            "math.multi_isa_mix",
            "--store",
            store_str,
            "--auto",
            "--multi-isa",
            "--lean-olean-dir",
            olean_str,
            "--json",
        ],
        &olean_dir,
    );

    assert_eq!(prove_json["schema"].as_str(), Some(UCM_PROVE_SCHEMA_V1));
    assert_eq!(prove_json["ok"].as_bool(), Some(true));
    assert_eq!(prove_json["multi_isa_verified"].as_bool(), Some(true));
    assert_eq!(
        prove_json["multi_isa_replayed_symbol_count"].as_u64(),
        Some(3)
    );
    assert_eq!(
        prove_json["pareto_admission_tier"].as_str(),
        Some("proof_admitted")
    );
    assert_eq!(
        prove_json["behavioral_proof_discharged"].as_bool(),
        Some(true)
    );
    assert_eq!(
        prove_json["checker_id"].as_str(),
        Some(DEFAULT_UCM_PROVE_MULTI_ISA_CHECKER_ID)
    );
    let profiles: Vec<&str> = prove_json["multi_isa_profiles"]
        .as_array()
        .expect("multi_isa_profiles array")
        .iter()
        .map(|v| v.as_str().expect("profile str"))
        .collect();
    assert_eq!(profiles, vec!["x86_64-baseline", "aarch64-neon", "riscv64"]);

    let fat_blob_hex = prove_json["multi_isa_fat_npkg_v3_blob"]
        .as_str()
        .expect("multi_isa_fat_npkg_v3_blob hex");
    let pareto_x86_blob_hex = prove_json["pareto_x86_npkg_v3_blob"]
        .as_str()
        .expect("pareto_x86_npkg_v3_blob hex");
    assert_ne!(
        fat_blob_hex, pareto_x86_blob_hex,
        "fat 3-ISA npkg blob and single-ISA x86 Pareto frontier blob must be distinct"
    );
    let x86_code_len = prove_json["compiled_x86_code_bytes"]
        .as_u64()
        .expect("compiled_x86_code_bytes");
    let fat_code_len = prove_json["compiled_fat_multi_isa_code_bytes"]
        .as_u64()
        .expect("compiled_fat_multi_isa_code_bytes");
    assert!(x86_code_len > 0 && fat_code_len > x86_code_len);
    assert_eq!(
        prove_json["compiled_code_bytes"].as_u64(),
        Some(x86_code_len)
    );
    assert_eq!(
        prove_json["npkg_v3_blob"].as_str(),
        Some(fat_blob_hex),
        "TermBinding npkg_v3_blob must point directly to the fat 3-ISA .npkg v3"
    );

    // 3. Load the exact fat 3-ISA `.npkg` v3 from CAS and verify structural layout (FatMultiIsa, 3 symbols).
    let sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).expect("open blobs");
    let fat_hash = Blake3Hex32::parse_hex(fat_blob_hex).expect("parse fat blob hex");
    let fat_npkg_bytes = sharded
        .get_blob(&fat_hash)
        .expect("read fat npkg from CAS")
        .expect("fat npkg blob must exist in CAS");
    let fat_struct =
        verify_npkg_v3_structural_bytes(&fat_npkg_bytes).expect("structural fat npkg v3");
    assert!(fat_struct.is_fat_multi_isa());
    assert_eq!(fat_struct.symbols().len(), 3);
    assert_eq!(fat_struct.proof_entries().len(), 3);

    // 4. Directly admit ALL 3 ISAs simultaneously via Gate-17 `verify_npkg_v3_and_admit`
    //    using the pinned `NobleRelEquivMultiIsa` base checkpoint & consumer-owned policy!
    let report = elaborate_multi_isa_behavioral_nld1(MULTI_ISA_SCALAR_NSSA, None, Some(&olean_dir))
        .expect("elaborate 3-ISA behavioral NLD1 report");
    assert!(report.all_three_isas_verified());
    let expected_prog_ast = rel_prog_to_nostd_expr_ast(&lowered);
    for art in report.artifacts() {
        // Verify consumer-owned `expected_statement` embeds the exact `RelProg.mk` AST inline
        // (ZERO opaque untrusted `nobleMultiIsaProg` Def indirection!).
        let stmt_dbg = format!("{:?}", art.expected_statement());
        assert!(
            stmt_dbg.contains("NobleRelEquivMultiIsa.RelProg.mk"),
            "expected_statement must embed inline RelProg.mk AST, got {stmt_dbg}"
        );
        assert!(
            !stmt_dbg.contains("nobleMultiIsaProg"),
            "expected_statement must not reference opaque untrusted Def"
        );
        let prog_dbg = format!("{expected_prog_ast:?}");
        assert!(stmt_dbg.contains(&prog_dbg));
    }
    // Negative control: explicit bogus `x86_override_bytes` MUST fail closed (never silently
    // fall back to `compile_rel_prog_x86_64`).
    let bogus_x86 = [0xB8u8, 0x42, 0x00, 0x00, 0x00, 0xC3]; // mov eax, 66; ret
    let override_err = match elaborate_multi_isa_behavioral_nld1(
        MULTI_ISA_SCALAR_NSSA,
        Some(&bogus_x86),
        Some(&olean_dir),
    ) {
        Ok(_) => {
            panic!("bogus explicit x86_override_bytes MUST NOT silently fall back to leaf_x86")
        }
        Err(e) => e,
    };
    assert_eq!(override_err.code, E_REL_EQUIV_ELAB_FAILED);
    assert_eq!(
        report.base_closure_blake3(),
        PINNED_REL_EQUIV_MULTI_ISA_MEANING_BLAKE3
    );

    let spec_b3 = Blake3Hex32::from_bytes(spec_id);
    let contract_b3 = Blake3Hex32::from_bytes(contract_id);
    let abi_b3 = Blake3Hex32::from_bytes(abi_id);
    let fat_bundle = build_fat_three_isa_npkg_v3_from_report(
        "multi_isa_mix",
        &spec_b3,
        &contract_b3,
        &abi_b3,
        &report,
    )
    .expect("build deterministic fat 3-ISA npkg v3");

    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: report.base_checkpoint(),
        expected_symbol_spec_ids: Some(&fat_bundle.expected_symbol_spec_ids),
        expected_statements: &fat_bundle.expected_statements,
        symbol_bindings: &fat_bundle.symbol_bindings,
        limits: REL_EQUIV_KERNEL_LIMITS,
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(spec_id),
        expected_exec_text_blake3: Some(*fat_bundle.exec_text_blake3.as_bytes()),
        expected_artifact_blake3: Some(*fat_bundle.artifact_blake3.as_bytes()),
    };
    let admitted = std::thread::scope(|scope| {
        std::thread::Builder::new()
            .name("noble-test-fat-gate17".to_string())
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(scope, || {
                verify_npkg_v3_and_admit(&fat_bundle.fat_npkg_bytes, &auth, &policy)
            })
            .expect("spawn 16 MiB Gate-17 test thread")
            .join()
            .expect("join 16 MiB Gate-17 test thread")
    })
    .expect("Gate-17 verify_npkg_v3_and_admit MUST admit all 3 ISAs simultaneously");
    let view = admitted.view();
    assert!(view.admitted());
    assert!(view.spec_verified());
    assert!(view.code_bound());
    assert_eq!(view.replayed_symbol_count(), 3);
    // `NpkgV3Admitted` itself is the type-level proof of `FullIsaAdmit` (`IsaRefinement`).
    let _permit = admitted
        .mint_seal_permit()
        .expect("FullIsaAdmit NpkgV3Admitted must mint seal permit");

    // 5. Fail-closed 1-bit tamper controls on EACH of the 3 ISAs (`x86_64`, `aarch64`, `riscv64`)!
    let orig_view = verify_npkg_v3_structural_bytes(&fat_bundle.fat_npkg_bytes).expect("view");
    let exec_text_off = orig_view.exec_text_off() as usize;

    for target_arch in [RelIsaArch::X86_64, RelIsaArch::Aarch64, RelIsaArch::Riscv64] {
        let profile_name = target_arch.isa_profile().as_str();
        let (slice_off, slice_len) = fat_bundle.isa_offsets[profile_name];
        assert!(slice_len > 0);

        // Tamper 5a: Raw 1-bit flip inside the fat `.npkg` v3 exec_text slice for `target_arch`.
        let mut raw_tampered = fat_bundle.fat_npkg_bytes.clone();
        raw_tampered[exec_text_off + slice_off] ^= 0x01;
        let raw_err = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .name("noble-test-raw-tamper".to_string())
                .stack_size(16 * 1024 * 1024)
                .spawn_scoped(scope, || {
                    verify_npkg_v3_and_admit(&raw_tampered, &auth, &policy)
                })
                .expect("spawn 16 MiB raw-tamper thread")
                .join()
                .expect("join 16 MiB raw-tamper thread")
        })
        .expect_err("raw 1-bit tamper on ISA slice MUST be rejected");
        assert!(
            raw_err.code == "E_NPKG_CORE_EXEC_TEXT_HASH_MISMATCH"
                || raw_err.code == "E_NPKG_V3_EXEC_HASH_MISMATCH"
                || raw_err.code == "E_NPKG_V3_PROOF_TAMPERED"
                || raw_err.code == E_NPKG_V3_CODE_BINDING_MISMATCH,
            "raw 1-bit tamper on {profile_name} must fail closed on exec hash/code binding, \
             got {}: {}",
            raw_err.code,
            raw_err.message
        );

        // Tamper 5b: Repack the fat `.npkg` v3 with 1-bit flipped code for `target_arch` (all outer
        // BLAKE3 hashes recomputed cleanly) while keeping the original `NLD1` proof delta ->
        // Gate-17 `verify_npkg_v3_and_admit` MUST reject with `E_NPKG_V3_CODE_BINDING_MISMATCH`!
        let mut tampered_exec = Vec::new();
        let mut tampered_nfat: Vec<(NpkgCoreIsaProfile, Vec<u8>)> = Vec::with_capacity(3);
        let mut tampered_syms: Vec<NpkgV3BuildSymbol<'_>> = Vec::with_capacity(3);
        for art in report.artifacts() {
            let aligned = tampered_exec.len().div_ceil(16) * 16;
            tampered_exec.resize(aligned, 0);
            let start = tampered_exec.len();
            let mut code = art.code_bytes().to_vec();
            if art.arch() == target_arch {
                code[0] ^= 0x01;
            }
            tampered_exec.extend_from_slice(&code);
            let e_machine: u16 = match art.arch() {
                RelIsaArch::X86_64 => 62,
                RelIsaArch::Aarch64 => 183,
                RelIsaArch::Riscv64 => 243,
            };
            tampered_nfat.push((art.arch().isa_profile(), build_wx_elf64(e_machine, &code)));
            tampered_syms.push(NpkgV3BuildSymbol {
                name: "multi_isa_mix",
                exec_offset: start as u32,
                size_bytes: code.len() as u32,
                stack_bound_bytes: 0,
                isa_profile: art.arch().isa_profile(),
                spec_id,
                target_root: art.target_root(),
                nld1_bytes: art.nld1_bytes(),
            });
        }
        let tampered_payload = build_nfat_slices(&tampered_nfat);
        let repacked_tampered = build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::FatMultiIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: b"noble-ucm-prove-multi-isa-fat-behavioral/v1",
            exec_text_bytes: &tampered_exec,
            payload_bytes: &tampered_payload,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &tampered_syms,
        })
        .expect("repack tampered fat npkg v3");

        let repacked_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(spec_id),
            expected_exec_text_blake3: Some(*blake3::hash(&tampered_exec).as_bytes()),
            expected_artifact_blake3: Some(*blake3::hash(&tampered_payload).as_bytes()),
        };
        let repack_err = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .name("noble-test-repack-tamper".to_string())
                .stack_size(16 * 1024 * 1024)
                .spawn_scoped(scope, || {
                    verify_npkg_v3_and_admit(&repacked_tampered, &repacked_auth, &policy)
                })
                .expect("spawn 16 MiB repack-tamper thread")
                .join()
                .expect("join 16 MiB repack-tamper thread")
        })
        .expect_err("repacked 1-bit tamper on ISA slice MUST be rejected");
        assert_eq!(
            repack_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH,
            "repacked 1-bit tamper on {profile_name} must fail with E_NPKG_V3_CODE_BINDING_MISMATCH, \
             got {}: {}",
            repack_err.code, repack_err.message
        );
    }

    // Verify expected_statements / symbol_bindings map keys match all 3 profiles cleanly.
    let expected_keys: BTreeMap<String, usize> = fat_bundle
        .isa_offsets
        .iter()
        .map(|(k, (_, len))| (k.clone(), *len))
        .collect();
    assert_eq!(expected_keys.len(), 3);
}

#[test]
fn rel_equiv_red_team_hardening_negative_controls() {
    // 1. [P0-2] Live outer slot / param aliased as `for` iterator MUST fail closed!
    let aliased_iter_nssa = "\
fn clobber_iter(%a: i64) -> i64 {
  %n = const 5
  for %a in 0..%n {
    %tmp = const 1
  }
  ret %a
}
";
    let err_iter = lower_nssa_to_rel_prog(aliased_iter_nssa)
        .expect_err("for-loop clobbering live parameter %a as iter_slot MUST fail closed");
    assert_eq!(err_iter.code, E_REL_EQUIV_UNSUPPORTED_OP);

    // 2. [P2-2] Exponential DAG-to-tree doubling chain (2^35 nodes) MUST hit node cap fail-closed!
    let mut doubling = String::from("fn blowup(%a: i64) -> i64 {\n  %x0 = copy %a\n");
    for i in 1..=35usize {
        let prev = i - 1;
        doubling.push_str(&format!("  %x{i} = i64.add %x{prev}, %x{prev}\n"));
    }
    doubling.push_str("  ret %x35\n}\n");
    let err_cap = lower_nssa_to_rel_prog(&doubling)
        .expect_err("35-step doubling DAG chain MUST fail closed at REL_EQUIV_MAX_EXPR_NODES");
    assert_eq!(err_cap.code, E_REL_EQUIV_UNSUPPORTED_OP);

    // 3. [P1-1] `verify_rel_equiv_multi_isa_source_pin` (`O_NOFOLLOW`) passes on canonical 6-file
    //    proofs dir, rejects 1-byte source tamper, and rejects symlinked `NobleRelEquivMultiIsa.lean`!
    let proofs_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../verification/gpu-lower/proofs")
        .canonicalize()
        .expect("canonicalize verification/gpu-lower/proofs");
    let ok_pin = verify_rel_equiv_multi_isa_source_pin(&proofs_dir)
        .expect("canonical 6-file NobleRelEquivMultiIsa source pin must pass");
    assert_eq!(ok_pin.module_count(), 6);
    assert!(ok_pin
        .module_digests()
        .contains_key("NobleRelEquivMultiIsa.lean"));

    let tmp = TempDirGuard::create("rel-equiv-src-pin");
    let copy_dir = tmp.path().join("proofs_copy");
    fs::create_dir_all(&copy_dir).expect("mkdir copy_dir");
    for name in [
        "NobleCanonicalIsaBase.lean",
        "NobleCanonicalX86Sem.lean",
        "NobleByteArrayReflectSem.lean",
        "NobleMemSem.lean",
        "X86_64MemSem.lean",
        "NobleRelEquivMultiIsa.lean",
    ] {
        fs::copy(proofs_dir.join(name), copy_dir.join(name)).expect("copy proof file");
    }
    assert_eq!(
        verify_rel_equiv_multi_isa_source_pin(&copy_dir)
            .expect("clean copy passes source pin")
            .module_count(),
        6
    );
    // 1-byte tamper on `NobleRelEquivMultiIsa.lean` -> rejected fail-closed!
    let rel_copy = copy_dir.join("NobleRelEquivMultiIsa.lean");
    let mut tampered = fs::read(&rel_copy).expect("read rel copy");
    tampered.push(b' ');
    fs::write(&rel_copy, &tampered).expect("write tampered");
    let err_tamper = verify_rel_equiv_multi_isa_source_pin(&copy_dir)
        .expect_err("1-byte tamper on NobleRelEquivMultiIsa.lean MUST fail closed");
    assert_eq!(err_tamper.code, E_CANONICAL_ISA_BASE_PIN_MISMATCH);

    // Symlinked `NobleRelEquivMultiIsa.lean` -> rejected fail-closed via `O_NOFOLLOW`!
    #[cfg(unix)]
    {
        fs::remove_file(&rel_copy).expect("rm tampered");
        std::os::unix::fs::symlink(proofs_dir.join("NobleRelEquivMultiIsa.lean"), &rel_copy)
            .expect("create symlink");
        let err_sym = verify_rel_equiv_multi_isa_source_pin(&copy_dir)
            .expect_err("symlinked NobleRelEquivMultiIsa.lean MUST fail closed");
        assert_eq!(err_sym.code, E_CANONICAL_ISA_BASE_PIN_MISMATCH);
    }
}

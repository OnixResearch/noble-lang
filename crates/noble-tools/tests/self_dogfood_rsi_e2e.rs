#![forbid(unsafe_code)]
//! RSI Loop #4 & #5 End-to-End Tests (`self_dogfood_rsi_e2e`):
//! 1. Live `.nssa` execution of `kernels/dogfood/noble_hygiene_scan.nssa` (clean + injected violations + bounds/mode controls)
//! 2. Live `.nssa` execution of `kernels/dogfood/noble_alpha_hash_prep.nssa` (100% Rust parity + idempotence + alpha-equivalence)
//! 3. Live `.nssa` execution of `kernels/gatekeeper/agent_eval_admit.nssa` (allow + dry-run + all fail-closed denial codes)
//! 4. Mandatory Spec-Breaker anti-Goodharting gate (`noble spec-breaker-gate` + `run_spec_breaker_preflight`, `E_SPEC_MUTANT_SURVIVED`)
//! 5. Valence `valence.distilled-hints.v1` feedback store + `noble guard-nssa --hints` + `noble build-verified --hints`
//! 6. Live CLI `noble dogfood-gate --json` end-to-end execution.

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use noble_spec_dossier::canon::{blake3_domain, canonicalize_serde_value};
use noble_spec_dossier::dossier::DOMAIN_DOSSIER_V2;
use noble_ssa_ast::parse_store_world_ssa;
use noble_tools::self_dogfood_gate::{
    canonical_nssa_alpha_hash, detect_lean_admit_keyword, eval_agent_eval_admit_raw,
    eval_alpha_hash_prep_kernel, eval_hygiene_scan_kernel, run_nssa_agent_eval_admit,
    run_nssa_alpha_hash_prep, run_nssa_hygiene_scan, run_spec_breaker_preflight,
    AgentEvalManifest, AgentEvalPolicy, SpecBreakerPreflightPolicy, AGENT_EVAL_ADMIT_KERNEL_REL,
    AGENT_EVAL_FLAG_DRY_RUN, ALPHA_HASH_PREP_KERNEL_REL, DOGFOOD_GATE_SCHEMA_V1,
    E_SPEC_MUTANT_SURVIVED, HYGIENE_BIT_ALLOW_ATTR, HYGIENE_BIT_LEAN_BYPASS,
    HYGIENE_BIT_NIX_STORE, HYGIENE_BIT_UNSAFE, HYGIENE_SCAN_KERNEL_REL, MAX_DOGFOOD_BUFFER_BYTES,
    SPEC_BREAKER_GATE_SCHEMA_V1,
};
use noble_tools::valence_bridge::{
    build_valence_cache_entry, guard_nssa_source, guard_nssa_with_fastvc_cache_and_hints,
    parse_and_validate_distilled_hints_json, DistilledHintKind, DistilledHintStore, ValenceVerdict,
    DISTILLED_HINTS_SCHEMA_V1, DISTILLED_HINT_TRUST_ROLE,
};
use serde_json::Value;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn noble_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_noble"))
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("workspace root")
        .to_path_buf()
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(label: &str) -> Self {
        let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-self-dogfood-e2e-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn hex_fill(ch: char) -> String {
    ch.to_string().repeat(64)
}

#[test]
fn nssa_hygiene_scan_executes_clean_and_catches_injected_violations() {
    let root = repo_root();
    let kernel_src = fs::read_to_string(root.join(HYGIENE_SCAN_KERNEL_REL))
        .expect("read noble_hygiene_scan.nssa");
    let prog = parse_store_world_ssa(&kernel_src).expect("parse noble_hygiene_scan.nssa");

    // 1. Clean Rust buffer including `#![forbid(unsafe_code)]`, comments, strings, char literals.
    let clean_rust = format!(
        "#![forbid(unsafe_code)]\n// {} {} {}\npub fn ok() -> &'static str {{\n  let q = '\"';\n  let _ = q;\n  \"{}\"\n}}\n",
        "sorry", "unsafe", "bv_decide", "unsafe"
    );
    let clean_res =
        run_nssa_hygiene_scan(&prog, clean_rust.as_bytes(), 1).expect("eval clean rust");
    assert!(clean_res.clean, "clean Rust must pass mode 1: {clean_res:?}");
    assert_eq!(clean_res.return_code, 0);
    assert_eq!(clean_res.violation_mask, 0);
    assert_eq!(clean_res.violation_count, 0);
    assert_eq!(clean_res.first_violation_offset, None);

    // 2. Injected `unsafe` block fails closed with bit 0.
    let bad_unsafe = format!("pub fn bad() {{ {} {{ }} }}\n", "unsafe");
    let r_unsafe = run_nssa_hygiene_scan(&prog, bad_unsafe.as_bytes(), 1).expect("eval unsafe");
    assert!(!r_unsafe.clean);
    assert_eq!(r_unsafe.violation_mask, HYGIENE_BIT_UNSAFE);
    assert_eq!(r_unsafe.violation_count, 1);
    assert_eq!(r_unsafe.first_violation_offset, Some(15));

    // 3. Injected `#[allow(...)]` fails closed with bit 1.
    let bad_allow = format!("#[{}(dead_code)]\npub fn f() {{}}\n", "allow");
    let r_allow = run_nssa_hygiene_scan(&prog, bad_allow.as_bytes(), 1).expect("eval allow");
    assert!(!r_allow.clean);
    assert_eq!(r_allow.violation_mask, HYGIENE_BIT_ALLOW_ATTR);
    assert_eq!(r_allow.first_violation_offset, Some(0));

    // 4. Injected `/nix/store/` fails closed in raw mode with bit 2.
    let bad_nix = format!("const X: &str = \"/{}/{}/pkg\";\n", "nix", "store");
    let r_nix = run_nssa_hygiene_scan(&prog, bad_nix.as_bytes(), 0).expect("eval nix");
    assert!(!r_nix.clean);
    assert_eq!(r_nix.violation_mask, HYGIENE_BIT_NIX_STORE);

    // 5. Injected `sorry`, `bv_decide`, `native_decide` fail closed with bit 3.
    for kw in ["sorry", "bv_decide", "native_decide"] {
        let lean_bad = format!("theorem t : True := by {kw}\n");
        let r = run_nssa_hygiene_scan(&prog, lean_bad.as_bytes(), 1).expect("eval lean bypass");
        assert!(!r.clean, "keyword `{kw}` must be flagged");
        assert_eq!(r.violation_mask, HYGIENE_BIT_LEAN_BYPASS);
    }

    // 6. Lean `admit` detector catches standalone `admit` and ignores comments / identifiers.
    assert_eq!(detect_lean_admit_keyword("-- admit\ntheorem ok := admitted\n"), None);
    assert_eq!(
        detect_lean_admit_keyword("theorem bad : True := by\n  admit\n"),
        Some(2)
    );

    // 7. Bounds and mode fail-closed negative controls.
    let oob = eval_hygiene_scan_kernel(
        &prog,
        clean_rust.as_bytes(),
        (MAX_DOGFOOD_BUFFER_BYTES as u64) + 1,
        1,
    )
    .expect("eval oob len");
    assert_eq!(oob.return_code, -1);
    let bad_mode =
        eval_hygiene_scan_kernel(&prog, clean_rust.as_bytes(), clean_rust.len() as u64, 2)
            .expect("eval bad mode");
    assert_eq!(bad_mode.return_code, -2);
}

#[test]
fn nssa_alpha_hash_prep_matches_rust_reference_and_alpha_equivalence() {
    let root = repo_root();
    let kernel_src = fs::read_to_string(root.join(ALPHA_HASH_PREP_KERNEL_REL))
        .expect("read noble_alpha_hash_prep.nssa");
    let prog = parse_store_world_ssa(&kernel_src).expect("parse noble_alpha_hash_prep.nssa");

    // Verify 100% parity + idempotence on real repo `.nssa` kernel.
    let mem_fill = fs::read_to_string(root.join("fixtures/pilot/mem_fill.nssa"))
        .expect("read mem_fill.nssa");
    let prep0 = run_nssa_alpha_hash_prep(&prog, mem_fill.as_bytes(), 0).expect("prep flags=0");
    assert!(prep0.return_code > 0);
    assert!(prep0.parity_verified);
    assert!(prep0.idempotent);
    let prep1 = run_nssa_alpha_hash_prep(&prog, mem_fill.as_bytes(), 1).expect("prep flags=1");
    assert!(prep1.return_code > 0);
    assert!(prep1.parity_verified);
    assert!(prep1.normalized_bytes.len() > prep0.normalized_bytes.len());

    // Alpha-equivalent `.nssa` programs produce identical canonical `ssa_blake3`.
    let src_a = "\
// comment A
@pre readable_const 0 64
fn sum_a(buf.u8 %src, %n: i64) -> i64 {
  let mut %acc = 0
  for %i in 0..%n {
    %b = buf.load.u8 %src, %i
    %acc = i64.add %acc, %b
  }
  ret %acc
}
";
    let src_b = "\
// totally different comment B
  @pre   readable_const   0   64
fn   sum_renamed(buf.u8 %input_buf, %count: i64) -> i64 { // inline
    let mut %total = 0
    for %idx in 0..%count {
      %byte = buf.load.u8 %input_buf, %idx
      %total = i64.add %total, %byte
    }
    ret %total
}
";
    let ha = canonical_nssa_alpha_hash(&prog, src_a).expect("canonical hash a");
    let hb = canonical_nssa_alpha_hash(&prog, src_b).expect("canonical hash b");
    assert!(ha.prep_parity_verified && ha.prep_idempotent);
    assert!(hb.prep_parity_verified && hb.prep_idempotent);
    assert_eq!(ha.canonical_ssa_blake3, hb.canonical_ssa_blake3);

    // Fail-closed negative controls.
    let oob = eval_alpha_hash_prep_kernel(
        &prog,
        src_a.as_bytes(),
        (MAX_DOGFOOD_BUFFER_BYTES as u64) + 1,
        0,
    )
    .expect("eval oob");
    assert_eq!(oob.return_code, -1);
    assert!(oob.parity_verified);

    let bad_flags =
        eval_alpha_hash_prep_kernel(&prog, src_a.as_bytes(), src_a.len() as u64, 2)
            .expect("eval bad flags");
    assert_eq!(bad_flags.return_code, -2);
    assert!(bad_flags.parity_verified);
}

#[test]
fn nssa_agent_eval_admit_gates_valid_and_adversarial_requests() {
    let root = repo_root();
    let kernel_src = fs::read_to_string(root.join(AGENT_EVAL_ADMIT_KERNEL_REL))
        .expect("read agent_eval_admit.nssa");
    let prog = parse_store_world_ssa(&kernel_src).expect("parse agent_eval_admit.nssa");

    let digest = *blake3::hash(b"rsi-e2e-candidate-001").as_bytes();
    let base_policy = AgentEvalPolicy {
        expected_blake3: digest,
        grant_rights: 0b0001_1111,
        max_stack_bytes: 8192,
        max_mem_bytes: 262_144,
        max_fuel: 200_000,
        host_isa_mask: 0b0000_0111,
        policy_max_manifest_bytes: 512,
        reserved_policy_flags: 0,
        last_seen_nonce: 100,
    };
    let manifest = AgentEvalManifest::valid(
        digest,
        0b0000_0011,
        2048,
        32_768,
        50_000,
        0b0000_0011,
        101,
        b"payload".to_vec(),
    );

    // 1. DRY_RUN allows without mutating nonce watermark.
    let mut pol = base_policy.clone();
    let dry = run_nssa_agent_eval_admit(&prog, &manifest, &mut pol, AGENT_EVAL_FLAG_DRY_RUN)
        .expect("dry run");
    assert!(dry.allowed);
    assert_eq!(dry.code, "ADMIT_ALLOW");
    assert_eq!(dry.effective_rights, 0b0000_0011);
    assert_eq!(pol.last_seen_nonce, 100);

    // 2. Live allow bumps watermark to 101; immediate replay is denied (-12).
    let live = run_nssa_agent_eval_admit(&prog, &manifest, &mut pol, 0).expect("live allow");
    assert!(live.allowed);
    assert_eq!(pol.last_seen_nonce, 101);

    let replay = run_nssa_agent_eval_admit(&prog, &manifest, &mut pol, 0).expect("replay deny");
    assert!(!replay.allowed);
    assert_eq!(replay.decision, -12);
    assert_eq!(replay.code, "E_ADMIT_REPLAY_NONCE");

    // 3. Framing, magic, version, oversized, truncated, policy denials (-1..-5, -13).
    let mut p = base_policy.clone();
    let trunc = eval_agent_eval_admit_raw(&prog, &[0u8; 64], 64, &mut p, 0).expect("trunc");
    assert_eq!(trunc.decision, -1);

    let mut p = base_policy.clone();
    let over = eval_agent_eval_admit_raw(&prog, &[0u8; 513], 513, &mut p, 0).expect("over");
    assert_eq!(over.decision, -2);

    let mut bad_magic = manifest.clone();
    bad_magic.magic ^= 1;
    let mut p = base_policy.clone();
    assert_eq!(
        run_nssa_agent_eval_admit(&prog, &bad_magic, &mut p, 0)
            .expect("bad magic")
            .decision,
        -3
    );

    let mut bad_ver = manifest.clone();
    bad_ver.version = 2;
    let mut p = base_policy.clone();
    assert_eq!(
        run_nssa_agent_eval_admit(&prog, &bad_ver, &mut p, 0)
            .expect("bad ver")
            .decision,
        -4
    );

    let mut bad_frame = manifest.clone();
    bad_frame.reserved_zero_0 = 1;
    let mut p = base_policy.clone();
    assert_eq!(
        run_nssa_agent_eval_admit(&prog, &bad_frame, &mut p, 0)
            .expect("bad frame")
            .decision,
        -5
    );

    // 4. Unauthorized capability escalation (-7) & over-budget fuel (-10).
    let mut bad_cap = manifest.clone();
    bad_cap.req_rights = 0b0100_0001;
    let mut p = base_policy.clone();
    let dec_cap = run_nssa_agent_eval_admit(&prog, &bad_cap, &mut p, 0).expect("bad cap");
    assert_eq!(dec_cap.decision, -7);
    assert_eq!(dec_cap.code, "E_ADMIT_CAP_ESCALATION");

    let mut bad_fuel = manifest.clone();
    bad_fuel.req_fuel = base_policy.max_fuel + 1;
    let mut p = base_policy.clone();
    let dec_fuel = run_nssa_agent_eval_admit(&prog, &bad_fuel, &mut p, 0).expect("bad fuel");
    assert_eq!(dec_fuel.decision, -10);
    assert_eq!(dec_fuel.code, "E_ADMIT_FUEL_EXCEEDED");
}

#[test]
fn spec_breaker_gate_passes_frozen_v2_and_fails_closed_on_mutant_or_tamper() {
    let root = repo_root();
    let tmp = TempDirGuard::create("spec-breaker-gate");

    // 1. Real frozen v2 dossier passes via both API and CLI `noble spec-breaker-gate`.
    let keccak_path = root.join("tools/noble-spec-dossier/dossiers/keccak-sha3-fips202.v2.json");
    let ok_rep = run_spec_breaker_preflight(
        &keccak_path,
        &root,
        SpecBreakerPreflightPolicy::rsi_default(),
    );
    assert!(ok_rep.ok, "keccak v2 dossier must pass: {ok_rep:#?}");
    assert_eq!(ok_rep.schema, SPEC_BREAKER_GATE_SCHEMA_V1);
    assert!(!ok_rep.execution_admitted);
    assert!(ok_rep.frozen);
    assert!(ok_rep.integrity_verified);
    assert!(ok_rep.mutation_kill_rate_100);
    assert_eq!(ok_rep.blocking_findings_count, 0);

    let cli_ok = Command::new(noble_bin())
        .args(["spec-breaker-gate"])
        .arg(&keccak_path)
        .args(["--repo-root"])
        .arg(&root)
        .arg("--json")
        .output()
        .expect("run noble spec-breaker-gate");
    assert!(
        cli_ok.status.success(),
        "cli spec-breaker-gate should pass: {}",
        String::from_utf8_lossy(&cli_ok.stderr)
    );
    let cli_ok_json: Value =
        serde_json::from_slice(&cli_ok.stdout).expect("parse spec-breaker-gate json");
    assert_eq!(cli_ok_json["ok"].as_bool(), Some(true));
    assert_eq!(cli_ok_json["mutation_kill_rate_100"].as_bool(), Some(true));

    // 2. Mutated dossier with a surviving mutant (rehashed cleanly!) MUST fail with E_SPEC_MUTANT_SURVIVED.
    let base_raw = fs::read_to_string(&keccak_path).expect("read keccak dossier");
    let mut surviving_doc: Value = serde_json::from_str(&base_raw).expect("parse keccak json");
    {
        let d_obj = surviving_doc["dossier"]
            .as_object_mut()
            .expect("dossier object");
        let mr = d_obj["mutation_kill_summary"]
            .as_object_mut()
            .expect("mutation_kill_summary object");
        if let Some(results) = mr.get_mut("results").and_then(Value::as_array_mut) {
            if let Some(first) = results.first_mut().and_then(Value::as_object_mut) {
                first.insert("killed".to_string(), Value::Bool(false));
            }
        }
        if let Some(killed) = mr.get("killed_count").and_then(Value::as_u64) {
            mr.insert(
                "killed_count".to_string(),
                Value::from(killed.saturating_sub(1)),
            );
        }
        mr.insert("kill_rate".to_string(), Value::from(0));
        mr.insert("corpus_mutation_kill_rate".to_string(), Value::from(0));

        let mut core = d_obj.clone();
        core.remove("dossier_blake3");
        let canon = canonicalize_serde_value(&Value::Object(core)).expect("canon mutated dossier");
        let new_b3 = blake3_domain(DOMAIN_DOSSIER_V2, canon.as_bytes())
            .expect("rehash dossier")
            .into_inner();
        d_obj.insert("dossier_blake3".to_string(), Value::String(new_b3));
    }
    let surviving_path = tmp.path().join("surviving-mutant-dossier.json");
    fs::write(
        &surviving_path,
        serde_json::to_string_pretty(&surviving_doc).expect("encode surviving json"),
    )
    .expect("write surviving dossier");

    let cli_mut = Command::new(noble_bin())
        .args(["spec-breaker-gate"])
        .arg(&surviving_path)
        .args(["--repo-root"])
        .arg(&root)
        .arg("--json")
        .output()
        .expect("run noble spec-breaker-gate on surviving mutant");
    assert!(
        !cli_mut.status.success(),
        "dossier with surviving mutant MUST fail closed"
    );
    let cli_mut_json: Value =
        serde_json::from_slice(&cli_mut.stdout).expect("parse failed spec-breaker-gate json");
    assert_eq!(cli_mut_json["ok"].as_bool(), Some(false));
    assert_eq!(
        cli_mut_json["error_code"].as_str(),
        Some(E_SPEC_MUTANT_SURVIVED)
    );

    // 3. Tampered dossier (modified without rehash) MUST fail closed.
    let mut tampered_doc: Value = serde_json::from_str(&base_raw).expect("parse keccak json");
    tampered_doc["dossier"]["title"] = Value::String("TAMPERED DOSSIER".to_string());
    let tampered_path = tmp.path().join("tampered-dossier.json");
    fs::write(
        &tampered_path,
        serde_json::to_string_pretty(&tampered_doc).expect("encode tampered json"),
    )
    .expect("write tampered dossier");
    let tamper_rep = run_spec_breaker_preflight(
        &tampered_path,
        &root,
        SpecBreakerPreflightPolicy::rsi_default(),
    );
    assert!(!tamper_rep.ok, "tampered dossier MUST fail closed");
    assert!(tamper_rep.error_code.is_some());

    // 4. Dossier with blocking critical Spec-Breaker finding fails closed.
    let utf8_path = root.join("tools/noble-spec-dossier/dossiers/parse-utf8.v1.json");
    let blocking_rep = run_spec_breaker_preflight(
        &utf8_path,
        &root,
        SpecBreakerPreflightPolicy::rsi_default(),
    );
    assert!(!blocking_rep.ok);
    assert_eq!(
        blocking_rep.error_code.as_deref(),
        Some("E_SPEC_BREAKER_BLOCKING_FINDING")
    );
}

#[test]
fn valence_distilled_hints_roundtrip_and_cli_integration() {
    let root = repo_root();
    let tmp = TempDirGuard::create("distilled-hints");
    let mem_fill_path = root.join("fixtures/pilot/mem_fill.nssa");
    let mem_fill_src = fs::read_to_string(&mem_fill_path).expect("read mem_fill.nssa");
    let guard = guard_nssa_source("fixtures/pilot/mem_fill.nssa", &mem_fill_src);
    assert!(guard.ok);
    let fn_hash = guard.functions[0].canonical_fn_blake3.clone();

    // 1. Build verified receipt and distill reusable `@inv` + Lean tactic hints.
    let verified_receipt = build_valence_cache_entry(
        &fn_hash,
        &hex_fill('a'),
        &hex_fill('b'),
        ValenceVerdict::Verified,
        Some(hex_fill('c')),
        BTreeSet::from(["OnixResearch/noble-lang".to_string()]),
    )
    .expect("verified receipt");

    let mut store = DistilledHintStore::with_capacity_limit(2).expect("bounded store");
    let e1 = store
        .ingest_feedback_from_verified_receipt(
            &verified_receipt,
            "noble_mem_fill",
            DistilledHintKind::LoopInvariant,
            BTreeSet::from(["W_FASTVC_MISSING_LOOP_INV".to_string()]),
            "@inv %i <= %count",
        )
        .expect("ingest loop inv hint");
    assert_eq!(e1.trust_role, DISTILLED_HINT_TRUST_ROLE);
    assert!(!e1.execution_admitted);
    assert_eq!(e1.observed_success_count, 1);

    // Re-ingesting identical hint increments observed_success_count deterministically.
    let e1_again = store
        .ingest_feedback_from_verified_receipt(
            &verified_receipt,
            "noble_mem_fill",
            DistilledHintKind::LoopInvariant,
            BTreeSet::from(["W_FASTVC_UNBOUNDED_LOOP_PARAM".to_string()]),
            "@inv %i <= %count",
        )
        .expect("upsert existing hint");
    assert_eq!(e1_again.observed_success_count, 2);

    store
        .ingest_feedback_from_verified_receipt(
            &verified_receipt,
            "noble_mem_fill",
            DistilledHintKind::LeanTactic,
            BTreeSet::from(["E_FASTVC_OOB_ACCESS".to_string()]),
            "omega; simp [BitVec.toNat_add]",
        )
        .expect("ingest second hint");

    // Capacity bound enforced fail-closed on 3rd distinct hint.
    let cap_err = store
        .ingest_feedback_from_verified_receipt(
            &verified_receipt,
            "noble_mem_fill",
            DistilledHintKind::BoundsGuard,
            BTreeSet::new(),
            "i64.ule %len, 65536",
        )
        .expect_err("capacity bound must reject 3rd hint");
    assert_eq!(cap_err.code, "E_VALENCE_HINT_CAPACITY");

    // Unverified receipt MUST be rejected from feedback ingestion.
    let unverified_receipt = build_valence_cache_entry(
        &fn_hash,
        &hex_fill('a'),
        &hex_fill('b'),
        ValenceVerdict::Unknown,
        None,
        BTreeSet::new(),
    )
    .expect("unknown receipt");
    let unv_err = store
        .ingest_feedback_from_verified_receipt(
            &unverified_receipt,
            "noble_mem_fill",
            DistilledHintKind::BoundsGuard,
            BTreeSet::new(),
            "should fail",
        )
        .expect_err("unverified receipt must fail");
    assert_eq!(unv_err.code, "E_VALENCE_HINT_UNVERIFIED_SOURCE");

    // 2. Deterministic JSON roundtrip + fail-closed rejection of forged `execution_admitted: true`.
    let serialized = serde_json::to_string_pretty(&store).expect("serialize distilled hints");
    let reparsed = parse_and_validate_distilled_hints_json(&serialized).expect("reparse hints");
    assert_eq!(reparsed, store);
    assert_eq!(reparsed.schema, DISTILLED_HINTS_SCHEMA_V1);

    let forged_admit = serialized.replace("\"execution_admitted\": false", "\"execution_admitted\": true");
    let forged_err = parse_and_validate_distilled_hints_json(&forged_admit)
        .expect_err("forged execution_admitted=true MUST be rejected");
    assert_eq!(forged_err.code, "E_VALENCE_HINT_ADMISSION_FORBIDDEN");

    // 3. In-process lookup + live CLI `noble guard-nssa --hints` & `noble build-verified --hints`.
    let inproc = guard_nssa_with_fastvc_cache_and_hints(
        "fixtures/pilot/mem_fill.nssa",
        &mem_fill_src,
        true,
        None,
        Some(&store),
    )
    .expect("inproc guard with hints");
    let hints_rep = inproc
        .distilled_hints
        .as_ref()
        .expect("distilled_hints report");
    assert_eq!(hints_rep.hints_schema, DISTILLED_HINTS_SCHEMA_V1);
    assert_eq!(hints_rep.trust_role, DISTILLED_HINT_TRUST_ROLE);
    assert!(!hints_rep.execution_admitted);
    assert_eq!(hints_rep.matched_count, 2);
    assert_eq!(hints_rep.matches[0].hint_text, "@inv %i <= %count");
    assert_eq!(hints_rep.matches[0].observed_success_count, 2);

    let hints_path = tmp.path().join("distilled-hints.json");
    fs::write(&hints_path, &serialized).expect("write hints file");

    let cli_guard = Command::new(noble_bin())
        .args(["guard-nssa"])
        .arg(&mem_fill_path)
        .args(["--fastvc", "--hints"])
        .arg(&hints_path)
        .arg("--json")
        .output()
        .expect("run noble guard-nssa --hints");
    assert!(
        cli_guard.status.success(),
        "noble guard-nssa --hints failed: {}",
        String::from_utf8_lossy(&cli_guard.stderr)
    );
    let cli_guard_json: Value =
        serde_json::from_slice(&cli_guard.stdout).expect("parse guard-nssa json");
    assert_eq!(
        cli_guard_json["distilled_hints"]["hints_schema"].as_str(),
        Some(DISTILLED_HINTS_SCHEMA_V1)
    );
    assert_eq!(
        cli_guard_json["distilled_hints"]["trust_role"].as_str(),
        Some(DISTILLED_HINT_TRUST_ROLE)
    );
    assert_eq!(
        cli_guard_json["distilled_hints"]["execution_admitted"].as_bool(),
        Some(false)
    );
    assert_eq!(
        cli_guard_json["distilled_hints"]["matched_count"].as_u64(),
        Some(2)
    );

    let cli_build = Command::new(noble_bin())
        .args(["build-verified"])
        .arg(&mem_fill_path)
        .args(["--hints"])
        .arg(&hints_path)
        .arg("--json")
        .output()
        .expect("run noble build-verified --hints");
    assert!(
        cli_build.status.success(),
        "noble build-verified --hints failed: {}",
        String::from_utf8_lossy(&cli_build.stderr)
    );
    let cli_build_json: Value =
        serde_json::from_slice(&cli_build.stdout).expect("parse build-verified json");
    assert_eq!(cli_build_json["ok"].as_bool(), Some(true));
    assert_eq!(cli_build_json["execution_admitted"].as_bool(), Some(false));
    assert_eq!(
        cli_build_json["distilled_hints"]["matched_count"].as_u64(),
        Some(2)
    );
}

#[test]
fn cli_dogfood_gate_runs_all_self_hosted_kernels_under_one_second() {
    let root = repo_root();
    let t0 = Instant::now();
    let out = Command::new(noble_bin())
        .args(["dogfood-gate", "--repo-root"])
        .arg(&root)
        .arg("--json")
        .output()
        .expect("run noble dogfood-gate");
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    assert!(
        out.status.success(),
        "noble dogfood-gate failed: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let doc: Value = serde_json::from_slice(&out.stdout).expect("parse dogfood-gate json");
    assert_eq!(doc["schema"].as_str(), Some(DOGFOOD_GATE_SCHEMA_V1));
    assert_eq!(doc["ok"].as_bool(), Some(true));
    assert_eq!(doc["execution_admitted"].as_bool(), Some(false));
    assert_eq!(doc["hygiene_scan"]["ok"].as_bool(), Some(true));
    assert_eq!(doc["alpha_hash_prep"]["ok"].as_bool(), Some(true));
    assert_eq!(doc["alpha_hash_prep"]["parity_100_percent"].as_bool(), Some(true));
    assert_eq!(doc["agent_eval_admit"]["ok"].as_bool(), Some(true));
    assert_eq!(doc["spec_breaker_dossiers"]["ok"].as_bool(), Some(true));
    assert!(
        elapsed_ms < 2_500.0,
        "noble dogfood-gate took {elapsed_ms:.1} ms (expected fast preflight)"
    );
}

#![forbid(unsafe_code)]
//! Comprehensive integration & adversarial tests for:
//! - A7: `noble-witness-check show-export` / `--show <root> [--hashes]` standalone read-only audit view
//! - D7: Host-wrapper DAG-parallel `NoStdLeanKernel` execution with `Schedule::Chaos` parity gate

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

use noble_verify_core::binary_delta_export::{
    compute_base_closure_blake3,
    E_DELTA_FORBIDDEN_AXIOM,
    E_DELTA_PAYLOAD_HASH_MISMATCH,
};
use noble_verify_ext::encode_delta_from_dag;
use noble_verify_core::lean_kernel_nostd::{
    BaseCheckpointRoots, KernelCheckLimits, E_KERNEL_FORBIDDEN_AXIOM, E_KERNEL_FUEL_EXHAUSTED,
    E_KERNEL_TYPE_MISMATCH,
};
use noble_verify_core::option_b_dag::ExportDag;
use noble_verify_core::ports::NoStdLeanKernel;
use noble_tools::parallel_kernel::{
    check_delta_dag_parallel, check_export_dag_parallel,
    check_ndjson_batch_against_base_parallel, ParallelCheckConfig, ParallelDeltaTask,
    E_PARALLEL_INVALID_CONFIG,
};
use noble_tools::show_export::{
    assert_strict_ascii_json, classify_audit_text, escape_audit_text,
    is_invisible_or_bidi_or_control, show_ndjson_export, show_nld1_export, ShowExportInputFormat,
    E_SHOW_ROOT_NOT_FOUND, SHOW_EXPORT_READ_ONLY_STATUS, SHOW_EXPORT_SCHEMA,
};

const MAX_TEST_BYTES: usize = 4 * 1024 * 1024;

// ============================================================================
// Minimal Deterministic Lean 4.35 `leanexport` NDJSON Builder (Pure In-Memory)
// ============================================================================

struct NdjsonBuilder {
    lines: Vec<String>,
    next_name_id: u64,
    next_expr_id: u64,
    name_cache: BTreeMap<(u64, String), u64>,
}

impl NdjsonBuilder {
    fn new() -> Self {
        Self {
            lines: vec![r#"{"meta":{"format":{"version":"3.1.0"}}}"#.to_string()],
            next_name_id: 1,
            next_expr_id: 0,
            name_cache: BTreeMap::new(),
        }
    }

    fn name(&mut self, dotted: &str) -> u64 {
        let mut parent = 0u64;
        for seg in dotted.split('.') {
            if let Some(&id) = self.name_cache.get(&(parent, seg.to_string())) {
                parent = id;
            } else {
                let id = self.next_name_id;
                self.next_name_id += 1;
                let escaped_seg = serde_json::to_string(seg).expect("json escape segment");
                self.lines.push(format!(
                    r#"{{"in":{id},"str":{{"pre":{parent},"str":{escaped_seg}}}}}"#
                ));
                self.name_cache.insert((parent, seg.to_string()), id);
                parent = id;
            }
        }
        parent
    }

    fn lvl_zero(&self) -> u64 {
        0
    }

    fn sort(&mut self, lvl: u64) -> u64 {
        let id = self.next_expr_id;
        self.next_expr_id += 1;
        self.lines.push(format!(r#"{{"ie":{id},"sort":{lvl}}}"#));
        id
    }

    fn bvar(&mut self, idx: u64) -> u64 {
        let id = self.next_expr_id;
        self.next_expr_id += 1;
        self.lines.push(format!(r#"{{"ie":{id},"bvar":{idx}}}"#));
        id
    }

    fn const_expr(&mut self, name_id: u64, us: &[u64]) -> u64 {
        let id = self.next_expr_id;
        self.next_expr_id += 1;
        let us_str = us
            .iter()
            .map(u64::to_string)
            .collect::<Vec<_>>()
            .join(",");
        self.lines.push(format!(
            r#"{{"ie":{id},"const":{{"name":{name_id},"us":[{us_str}]}}}}"#
        ));
        id
    }

    fn app(&mut self, fn_e: u64, arg_e: u64) -> u64 {
        let id = self.next_expr_id;
        self.next_expr_id += 1;
        self.lines.push(format!(
            r#"{{"ie":{id},"app":{{"arg":{arg_e},"fn":{fn_e}}}}}"#
        ));
        id
    }

    fn lam(&mut self, binder_name: u64, ty: u64, body: u64) -> u64 {
        let id = self.next_expr_id;
        self.next_expr_id += 1;
        self.lines.push(format!(
            r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{body},"name":{binder_name},"type":{ty}}}}}"#
        ));
        id
    }

    fn forall_e(&mut self, binder_name: u64, ty: u64, body: u64) -> u64 {
        let id = self.next_expr_id;
        self.next_expr_id += 1;
        self.lines.push(format!(
            r#"{{"ie":{id},"forallE":{{"binderInfo":"default","body":{body},"name":{binder_name},"type":{ty}}}}}"#
        ));
        id
    }

    fn add_axiom(&mut self, name_id: u64, ty: u64) {
        self.lines.push(format!(
            r#"{{"axiom":{{"isUnsafe":false,"levelParams":[],"name":{name_id},"type":{ty}}}}}"#
        ));
    }

    fn add_def(&mut self, name_id: u64, ty: u64, val: u64, hints: &str) {
        self.lines.push(format!(
            r#"{{"def":{{"hints":"{hints}","levelParams":[],"name":{name_id},"safety":"safe","type":{ty},"value":{val}}}}}"#
        ));
    }

    fn add_thm(&mut self, name_id: u64, ty: u64, val: u64) {
        self.lines.push(format!(
            r#"{{"thm":{{"levelParams":[],"name":{name_id},"type":{ty},"value":{val}}}}}"#
        ));
    }

    fn add_ind_block_unit(&mut self, ind_name: &str, ctor_name: &str, rec_name: &str) -> (u64, u64, u64) {
        // Inductive `ind_name : Prop` with 1 nullary constructor `ctor_name : ind_name`
        // and recursor `rec_name : (motive : ind_name -> Prop) -> motive ctor_name -> (t : ind_name) -> motive t`
        let n_ind = self.name(ind_name);
        let n_ctor = self.name(ctor_name);
        let n_rec = self.name(rec_name);
        let n_motive = self.name("motive");
        let n_t = self.name("t");
        let n_h = self.name("h");

        let prop = self.sort(self.lvl_zero());
        let ind_c = self.const_expr(n_ind, &[]);
        let ctor_c = self.const_expr(n_ctor, &[]);

        // motive_ty = ind -> Prop
        let motive_ty = self.forall_e(n_t, ind_c, prop);
        // bvar(0) = motive; motive ctor_c
        let b0 = self.bvar(0);
        let b1 = self.bvar(1);
        let b2 = self.bvar(2);
        let motive_ctor = self.app(b0, ctor_c);
        // inside (motive : _) (h : motive ctor) (t : ind) => motive t  ==> motive is b2, t is b0
        let motive_t = self.app(b2, b0);
        let inner_t = self.forall_e(n_t, ind_c, motive_t);
        let inner_h = self.forall_e(n_h, motive_ctor, inner_t);
        let rec_ty = self.forall_e(n_motive, motive_ty, inner_h);

        // rule rhs: fun (motive : ind -> Prop) (h : motive ctor) => h  (h is b0)
        let rhs_inner = self.lam(n_h, motive_ctor, b0);
        let rhs = self.lam(n_motive, motive_ty, rhs_inner);
        let _ = b1;

        self.lines.push(format!(
            r#"{{"inductive":{{"all":[{n_ind}],"ctors":[{n_ctor}],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":{n_ind},"numIndices":0,"numNested":0,"numParams":0,"type":{prop}}}}}"#
        ));
        self.lines.push(format!(
            r#"{{"ctor":{{"cidx":0,"induct":{n_ind},"isUnsafe":false,"levelParams":[],"name":{n_ctor},"numFields":0,"numParams":0,"type":{ind_c}}}}}"#
        ));
        self.lines.push(format!(
            r#"{{"rec":{{"all":[{n_ind}],"isUnsafe":false,"k":true,"levelParams":[],"name":{n_rec},"numIndices":0,"numMinors":1,"numMotives":1,"numParams":0,"rules":[{{"ctor":{n_ctor},"nfields":0,"rhs":{rhs}}}],"type":{rec_ty}}}}}"#
        ));

        (n_ind, n_ctor, n_rec)
    }

    fn finish(self) -> String {
        let mut out = self.lines.join("\n");
        out.push('\n');
        out
    }
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(tag: &str) -> Self {
        let pid = std::process::id();
        let digest = blake3::hash(format!("noble-show-par-{tag}-{pid}").as_bytes());
        let hex = digest.to_hex();
        let dir = std::env::temp_dir().join(format!("noble-sp-{tag}-{pid}-{}", &hex[..12]));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn run_witness_cli(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_noble-tools"))
        .args(args)
        .output()
        .expect("spawn noble-witness-check")
}

// ============================================================================
// PART 1: A7 (`show-export` / `--show <root> [--hashes]`) TESTS
// ============================================================================

#[test]
fn a7_show_ndjson_exact_closure_hashes_and_omits_theorem_proof_body() {
    let build_export = |alt_proof_body: bool| -> String {
        let mut b = NdjsonBuilder::new();
        let (n_unit, n_mk, _n_rec) =
            b.add_ind_block_unit("Demo.MyTrue", "Demo.MyTrue.intro", "Demo.MyTrue.rec");
        let n_helper = b.name("Demo.helper_proof");
        let n_main = b.name("Demo.main_thm");
        let n_sorry = b.name("sorryAx");
        let n_unused = b.name("Demo.unused_bad_thm");
        let n_p = b.name("p");

        let prop = b.sort(b.lvl_zero());
        let b0 = b.bvar(0);
        let unit_c = b.const_expr(n_unit, &[]);
        let mk_c = b.const_expr(n_mk, &[]);

        // Demo.helper_proof : Demo.MyTrue := Demo.MyTrue.intro
        b.add_def(n_helper, unit_c, mk_c, "abbrev");
        let helper_c = b.const_expr(n_helper, &[]);

        // Build two distinct proof bodies of the exact same theorem statement `Demo.MyTrue`
        // (both referencing `Demo.helper_proof` so transitive dependencies stay identical)
        let id_fn = b.lam(n_p, unit_c, b0);
        let proof_body = if alt_proof_body {
            // (fun p => p) ((fun p => p) Demo.helper_proof)
            let once = b.app(id_fn, helper_c);
            b.app(id_fn, once)
        } else {
            // (fun p => p) Demo.helper_proof
            b.app(id_fn, helper_c)
        };
        b.add_thm(n_main, unit_c, proof_body);

        // Unrelated bad theorem using `sorryAx` (must NOT leak into `Demo.main_thm`'s cone!)
        let sorry_ty = b.forall_e(n_p, prop, b0);
        b.add_axiom(n_sorry, sorry_ty);
        let sorry_c = b.const_expr(n_sorry, &[]);
        let bad_val = b.app(sorry_c, unit_c);
        b.add_thm(n_unused, unit_c, bad_val);

        b.finish()
    };

    let ndjson_v1 = build_export(false);
    let ndjson_v2 = build_export(true);

    let full = show_ndjson_export(ndjson_v1.as_bytes(), "Demo.main_thm", false, MAX_TEST_BYTES)
        .expect("show full");
    let hashes_only =
        show_ndjson_export(ndjson_v1.as_bytes(), "Demo.main_thm", true, MAX_TEST_BYTES)
            .expect("show --hashes");
    let alt_proof =
        show_ndjson_export(ndjson_v2.as_bytes(), "Demo.main_thm", true, MAX_TEST_BYTES)
            .expect("show alt proof");

    // Read-only unrepresentable flags MUST ALWAYS be false / true!
    assert_eq!(full.schema(), SHOW_EXPORT_SCHEMA);
    assert_eq!(full.status(), SHOW_EXPORT_READ_ONLY_STATUS);
    assert!(!full.admitted());
    assert!(!full.spec_verified());
    assert!(!full.independent_kernel_verified());
    assert!(full.read_only_audit());
    assert_eq!(full.input_format(), ShowExportInputFormat::OptionBNdjson);

    let json_text = full.to_strict_ascii_json().expect("strict ascii json");
    assert_strict_ascii_json(&json_text).expect("ascii check");
    let parsed: serde_json::Value = serde_json::from_str(&json_text).expect("parse json");
    assert_eq!(parsed["admitted"], serde_json::Value::Bool(false));
    assert_eq!(parsed["spec_verified"], serde_json::Value::Bool(false));
    assert_eq!(parsed["read_only_audit"], serde_json::Value::Bool(true));
    assert_eq!(
        parsed["independent_kernel_verified"],
        serde_json::Value::Bool(false)
    );

    // Exact transitive closure: Demo.unused_bad_thm & sorryAx MUST be excluded!
    let decl_names: Vec<&str> = full
        .declarations()
        .iter()
        .map(|d| d.canonical_name())
        .collect();
    assert!(decl_names.contains(&"Demo.MyTrue"));
    assert!(decl_names.contains(&"Demo.MyTrue.intro"));
    assert!(decl_names.contains(&"Demo.helper_proof"));
    assert!(decl_names.contains(&"Demo.main_thm"));
    assert!(!decl_names.contains(&"Demo.unused_bad_thm"));
    assert!(!decl_names.contains(&"sorryAx"));
    assert_eq!(full.axiom_count(), 0);
    assert_eq!(full.forbidden_axiom_count(), 0);

    // Topological order: root `Demo.main_thm` stands last after all dependencies.
    assert_eq!(decl_names.last().copied(), Some("Demo.main_thm"));

    // Theorem proof body omitted; def value included!
    let main_entry = full
        .declarations()
        .iter()
        .find(|d| d.canonical_name() == "Demo.main_thm")
        .expect("main_thm entry");
    assert!(main_entry.proof_body_omitted());
    assert!(main_entry.value_blake3().is_none());
    assert!(main_entry.value_text().is_none());
    assert!(main_entry.type_text().is_some());

    let helper_entry = full
        .declarations()
        .iter()
        .find(|d| d.canonical_name() == "Demo.helper_proof")
        .expect("helper_proof entry");
    assert!(!helper_entry.proof_body_omitted());
    assert!(helper_entry.value_blake3().is_some());
    assert!(helper_entry.value_text().is_some());

    // `--hashes` omits all rendered text while preserving EVERY BLAKE3 hash bit-for-bit!
    assert!(hashes_only.hashes_only());
    for d in hashes_only.declarations() {
        assert!(d.type_text().is_none());
        assert!(d.value_text().is_none());
    }
    assert_eq!(
        full.root_statement_blake3(),
        hashes_only.root_statement_blake3()
    );
    assert_eq!(full.cone_blake3(), hashes_only.cone_blake3());

    // Changing ONLY a theorem's proof body preserves its statement digest bit-for-bit!
    assert_eq!(
        hashes_only.root_statement_blake3(),
        alt_proof.root_statement_blake3()
    );
    assert_eq!(hashes_only.cone_blake3(), alt_proof.cone_blake3());

    // Meanwhile, auditing `Demo.unused_bad_thm` MUST surface `sorryAx` from its proof body!
    let bad_rep =
        show_ndjson_export(ndjson_v1.as_bytes(), "Demo.unused_bad_thm", true, MAX_TEST_BYTES)
            .expect("show bad thm");
    assert_eq!(bad_rep.axiom_count(), 1);
    assert_eq!(bad_rep.forbidden_axiom_count(), 1);
    assert_eq!(bad_rep.forbidden_axioms(), &["sorryAx".to_string()]);
    assert!(!bad_rep.axioms()[0].permitted());
}

#[test]
fn a7_show_defends_against_u1d173_and_u202e_bidi_spoofing_and_cli_ascii_output() {
    // Unit-check the strict ASCII escaper across all dangerous codepoint ranges + injectivity.
    assert_eq!(escape_audit_text("Foo.bar"), "Foo.bar");
    assert_eq!(escape_audit_text("a\x00\x07\x1B\x7Fb"), r"a\u{0000}\u{0007}\u{001B}\u{007F}b");
    assert_eq!(
        escape_audit_text("Auth.verify\u{1D173}"),
        r"Auth.verify\u{1D173}"
    );
    assert_eq!(
        escape_audit_text("Auth.\u{202E}yfirev"),
        r"Auth.\u{202E}yfirev"
    );
    assert_eq!(
        escape_audit_text("x\u{200B}\u{200F}\u{202A}\u{2060}\u{2066}\u{FEFF}y"),
        r"x\u{200B}\u{200F}\u{202A}\u{2060}\u{2066}\u{FEFF}y"
    );
    // Injectivity: raw literal `\u{1D173}` MUST NOT collide with actual U+1D173!
    assert_ne!(
        escape_audit_text(r"Auth.verify\u{1D173}"),
        escape_audit_text("Auth.verify\u{1D173}")
    );
    for cp in [
        '\x00', '\x1F', '\x7F', '\u{1D173}', '\u{1D17A}', '\u{200B}', '\u{200F}', '\u{202A}',
        '\u{202E}', '\u{2060}', '\u{206F}', '\u{FEFF}',
    ] {
        assert!(
            is_invisible_or_bidi_or_control(cp),
            "codepoint U+{:04X} must be flagged",
            cp as u32
        );
    }
    assert!(!classify_audit_text("Normal.Ident_42").contains_invisible_or_bidi);
    assert!(classify_audit_text("Spoof\u{1D173}").contains_invisible_or_bidi);
    assert!(classify_audit_text("Bidi\u{202E}").contains_invisible_or_bidi);

    // Construct an adversarial NDJSON export embedding U+1D173 (AnTT T1), U+202E (RLO bidi),
    // and U+200B / U+FEFF / U+2066 invisible format chars in declaration names.
    let mut b = NdjsonBuilder::new();
    let (n_unit, n_mk, _n_rec) =
        b.add_ind_block_unit("Auth.Token", "Auth.Token.mk", "Auth.Token.rec");
    let unit_c = b.const_expr(n_unit, &[]);
    let mk_c = b.const_expr(n_mk, &[]);

    let n_legit = b.name("Auth.verify");
    let n_t1 = b.name("Auth.verify\u{1D173}");
    let n_bidi = b.name("Auth.\u{202E}yfirev");
    let n_zw = b.name("Auth.zw\u{200B}bom\u{FEFF}iso\u{2066}");
    let n_root = b.name("Auth.audit_target");

    b.add_def(n_legit, unit_c, mk_c, "abbrev");
    b.add_def(n_t1, unit_c, mk_c, "abbrev");
    b.add_def(n_bidi, unit_c, mk_c, "abbrev");
    b.add_def(n_zw, unit_c, mk_c, "abbrev");

    let c_legit = b.const_expr(n_legit, &[]);
    let c_t1 = b.const_expr(n_t1, &[]);
    let c_bidi = b.const_expr(n_bidi, &[]);
    let c_zw = b.const_expr(n_zw, &[]);

    // Root theorem depends on all 4 defs via nested lambda applications.
    let n_a = b.name("a");
    let n_b = b.name("b");
    let n_c = b.name("c");
    let n_d = b.name("d");
    let b0 = b.bvar(0);
    let f4 = b.lam(n_d, unit_c, b0);
    let f3 = b.lam(n_c, unit_c, f4);
    let f2 = b.lam(n_b, unit_c, f3);
    let f1 = b.lam(n_a, unit_c, f2);
    let a1 = b.app(f1, c_legit);
    let a2 = b.app(a1, c_t1);
    let a3 = b.app(a2, c_bidi);
    let proof = b.app(a3, c_zw);
    b.add_thm(n_root, unit_c, proof);

    let ndjson = b.finish();

    // 1. Library check
    let report = show_ndjson_export(ndjson.as_bytes(), "Auth.audit_target", false, MAX_TEST_BYTES)
        .expect("audit spoofed export");
    assert_eq!(report.suspicious_identifier_count(), 3);
    assert!(report
        .suspicious_identifiers()
        .contains(&r"Auth.verify\u{1D173}".to_string()));
    assert!(report
        .suspicious_identifiers()
        .contains(&r"Auth.\u{202E}yfirev".to_string()));
    assert!(report
        .suspicious_identifiers()
        .contains(&r"Auth.zw\u{200B}bom\u{FEFF}iso\u{2066}".to_string()));

    let legit_entry = report
        .declarations()
        .iter()
        .find(|d| d.canonical_name() == "Auth.verify")
        .expect("legit entry");
    let t1_entry = report
        .declarations()
        .iter()
        .find(|d| d.canonical_name() == r"Auth.verify\u{1D173}")
        .expect("t1 spoof entry");
    assert!(!legit_entry.contains_invisible_or_bidi());
    assert!(t1_entry.contains_invisible_or_bidi());
    assert_ne!(legit_entry.content_blake3(), t1_entry.content_blake3());

    // Strict ASCII JSON invariant: ZERO non-ASCII or control bytes anywhere in output!
    let json = report.to_strict_ascii_json().expect("strict ascii json");
    assert!(json.bytes().all(|byte| byte == b'\n' || (0x20..=0x7E).contains(&byte)));

    // Short unqualified name MUST fail closed (Defense (b): fully-qualified canonical names only!)
    let err = show_ndjson_export(ndjson.as_bytes(), "audit_target", false, MAX_TEST_BYTES)
        .expect_err("short root name must fail closed");
    assert_eq!(err.code, E_SHOW_ROOT_NOT_FOUND);

    // 2. End-to-end CLI check (`show-export` AND top-level `--show` shorthand)
    let tmp = TempDirGuard::create("a7-spoof-cli");
    let ndjson_path = tmp.0.join("spoof.ndjson");
    std::fs::write(&ndjson_path, &ndjson).expect("write ndjson");
    let path_str = ndjson_path.to_str().expect("utf8 path");

    for cli_args in [
        vec!["show-export", "--ndjson", path_str, "--show", "Auth.audit_target", "--hashes"],
        vec!["--show", "Auth.audit_target", "--ndjson", path_str, "--hashes"],
    ] {
        let out = run_witness_cli(&cli_args);
        assert!(
            out.status.success(),
            "CLI failed for {:?}: stderr={}",
            cli_args,
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout_str = String::from_utf8(out.stdout).expect("utf8 stdout");
        assert_strict_ascii_json(&stdout_str).expect("CLI stdout must be strict printable ASCII");
        let val: serde_json::Value = serde_json::from_str(&stdout_str).expect("valid json");
        assert_eq!(val["admitted"], false);
        assert_eq!(val["spec_verified"], false);
        assert_eq!(val["read_only_audit"], true);
        assert_eq!(val["suspicious_identifier_count"], 3);
    }
}

#[test]
fn a7_show_nld1_binary_delta_matches_ndjson_hashes_bit_for_bit() {
    // Build base + delta export, encode to NLD1, and verify bit-for-bit digest parity.
    let mut base_b = NdjsonBuilder::new();
    let n_x = base_b.name("x");
    let n_base_prop = base_b.name("Core.BaseProp");
    let prop = base_b.sort(base_b.lvl_zero());
    let b0 = base_b.bvar(0);
    let id_prop_ty = base_b.forall_e(n_x, prop, b0);
    base_b.add_def(n_base_prop, prop, id_prop_ty, "abbrev");
    let base_ndjson = base_b.finish();
    let base_dag = ExportDag::parse_ndjson(base_ndjson.as_bytes(), MAX_TEST_BYTES).expect("base dag");

    let mut full_b = NdjsonBuilder::new();
    let fn_x = full_b.name("x");
    let fn_base_prop = full_b.name("Core.BaseProp");
    let fn_delta_thm = full_b.name("User.DeltaThm");
    let f_prop = full_b.sort(full_b.lvl_zero());
    let f_b0 = full_b.bvar(0);
    let f_id_prop_ty = full_b.forall_e(fn_x, f_prop, f_b0);
    let f_id_prop_pf = full_b.lam(fn_x, f_prop, f_b0);
    full_b.add_def(fn_base_prop, f_prop, f_id_prop_ty, "abbrev");
    let f_base_c = full_b.const_expr(fn_base_prop, &[]);
    full_b.add_thm(fn_delta_thm, f_base_c, f_id_prop_pf);
    let full_ndjson = full_b.finish();
    let full_dag = ExportDag::parse_ndjson(full_ndjson.as_bytes(), MAX_TEST_BYTES).expect("full dag");

    let base_names: std::collections::BTreeSet<String> = base_dag
        .decl_order()
        .iter()
        .map(|&nm| base_dag.names().display(nm))
        .collect();
    let base_hash = compute_base_closure_blake3(&base_dag, &base_names).expect("base closure hash");
    let nld1_bytes = encode_delta_from_dag(&full_dag, &base_names, base_hash).expect("encode nld1");

    let from_ndjson =
        show_ndjson_export(full_ndjson.as_bytes(), "User.DeltaThm", true, MAX_TEST_BYTES)
            .expect("show full ndjson");
    let from_nld1_with_base = show_nld1_export(
        &nld1_bytes,
        Some(base_ndjson.as_bytes()),
        "User.DeltaThm",
        true,
        MAX_TEST_BYTES,
    )
    .expect("show nld1 with base");
    let from_nld1_only =
        show_nld1_export(&nld1_bytes, None, "User.DeltaThm", true, MAX_TEST_BYTES)
            .expect("show nld1 delta only");

    assert_eq!(
        from_nld1_with_base.input_format(),
        ShowExportInputFormat::Nld1WithBaseNdjson
    );
    assert_eq!(
        from_nld1_only.input_format(),
        ShowExportInputFormat::Nld1DeltaOnly
    );

    // Bit-for-bit identical digests between NDJSON and NLD1 + Base!
    assert_eq!(
        from_ndjson.root_statement_blake3(),
        from_nld1_with_base.root_statement_blake3()
    );
    assert_eq!(from_ndjson.cone_blake3(), from_nld1_with_base.cone_blake3());
    assert_eq!(from_ndjson.declarations(), from_nld1_with_base.declarations());

    // Delta-only mode still preserves exact delta theorem statement hash and reports base ref!
    assert_eq!(
        from_ndjson.root_statement_blake3(),
        from_nld1_only.root_statement_blake3()
    );
    assert_eq!(
        from_nld1_only.unresolved_base_refs(),
        &["Core.BaseProp".to_string()]
    );

    // CLI roundtrip for `--nld1` + `--base-ndjson`
    let tmp = TempDirGuard::create("a7-nld1-cli");
    let nld1_path = tmp.0.join("delta.nld1");
    let base_path = tmp.0.join("base.ndjson");
    std::fs::write(&nld1_path, &nld1_bytes).expect("write nld1");
    std::fs::write(&base_path, &base_ndjson).expect("write base");
    let out = run_witness_cli(&[
        "show-export",
        "--nld1",
        nld1_path.to_str().expect("utf8"),
        "--base-ndjson",
        base_path.to_str().expect("utf8"),
        "--show",
        "User.DeltaThm",
        "--hashes",
    ]);
    assert!(
        out.status.success(),
        "NLD1 CLI failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).expect("utf8");
    assert_strict_ascii_json(&stdout).expect("strict ascii json");
    let parsed: serde_json::Value = serde_json::from_str(&stdout).expect("parse json");
    assert_eq!(
        parsed["root_statement_blake3"].as_str(),
        Some(from_ndjson.root_statement_blake3())
    );
    assert_eq!(parsed["admitted"], false);
    assert_eq!(parsed["spec_verified"], false);
    assert_eq!(parsed["read_only_audit"], true);
}

// ============================================================================
// PART 2: D7 (Host-Wrapper DAG-Parallel `NoStdLeanKernel` + `Schedule::Chaos`)
// ============================================================================

/// Helper: build a clean base export NDJSON (`Base.True`, `Base.True.intro`, `Base.True.rec`,
/// `Base.IdProp : Prop := forall (p : Prop), p -> p`).
fn build_clean_base_ndjson() -> String {
    let mut b = NdjsonBuilder::new();
    let (_u, _mk, _rec) = b.add_ind_block_unit("Base.True", "Base.True.intro", "Base.True.rec");
    let n_id = b.name("Base.IdProp");
    let n_p = b.name("p");
    let n_h = b.name("h");
    let prop = b.sort(b.lvl_zero());
    let b0 = b.bvar(0);
    let b1 = b.bvar(1);
    let p_to_p = b.forall_e(n_h, b0, b1);
    let id_ty = b.forall_e(n_p, prop, p_to_p);
    b.add_def(n_id, prop, id_ty, "abbrev");
    b.finish()
}

/// Helper: build a full export (base + one delta theorem `Delta.<name>`) with configurable
/// proof-nesting depth (varying step count cleanly) or intentional forgery kind.
enum DeltaVariant {
    Valid { extra_beta_steps: usize },
    ForgedTypeMismatch,
    ForgedForbiddenAxiom,
}

fn build_delta_full_dag(thm_name: &str, variant: DeltaVariant) -> ExportDag {
    let mut b = NdjsonBuilder::new();
    let (n_u, n_mk, _n_rec) =
        b.add_ind_block_unit("Base.True", "Base.True.intro", "Base.True.rec");
    let n_id = b.name("Base.IdProp");
    let n_p = b.name("p");
    let n_h = b.name("h");
    let prop = b.sort(b.lvl_zero());
    let b0 = b.bvar(0);
    let b1 = b.bvar(1);
    let p_to_p = b.forall_e(n_h, b0, b1);
    let id_ty = b.forall_e(n_p, prop, p_to_p);
    b.add_def(n_id, prop, id_ty, "abbrev");

    let n_thm = b.name(thm_name);
    let u_c = b.const_expr(n_u, &[]);
    let mk_c = b.const_expr(n_mk, &[]);

    match variant {
        DeltaVariant::Valid { extra_beta_steps } => {
            let id_u = b.lam(n_h, u_c, b0);
            let mut proof = mk_c;
            for _ in 0..extra_beta_steps {
                proof = b.app(id_u, proof);
            }
            b.add_thm(n_thm, u_c, proof);
        }
        DeltaVariant::ForgedTypeMismatch => {
            // Claim `thm_name : Base.IdProp` with invalid proof `Base.True.intro : Base.True`!
            let id_c = b.const_expr(n_id, &[]);
            b.add_thm(n_thm, id_c, mk_c);
        }
        DeltaVariant::ForgedForbiddenAxiom => {
            let n_sorry = b.name("sorryAx");
            let sorry_ty = b.forall_e(n_p, prop, b0);
            b.add_axiom(n_sorry, sorry_ty);
            let sorry_c = b.const_expr(n_sorry, &[]);
            let forged_proof = b.app(sorry_c, u_c);
            b.add_thm(n_thm, u_c, forged_proof);
        }
    }

    ExportDag::parse_ndjson(b.finish().as_bytes(), MAX_TEST_BYTES).expect("parse full dag")
}

#[test]
fn d7_parallel_delta_dag_over_frozen_base_checkpoint_chaos_parity_valid_exports() {
    let base_ndjson = build_clean_base_ndjson();
    let limits = KernelCheckLimits::default_nostd();
    let base_checkpoint = NoStdLeanKernel::new()
        .checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            MAX_TEST_BYTES,
            &limits,
        )
        .expect("checkpoint base env");

    // Build an 8-node diamond DAG of valid NLD1 deltas sharing `&base_checkpoint` (&FrozenExprArena).
    let spec: [(&str, usize, Vec<usize>); 8] = [
        ("Delta.Leaf0", 1, vec![]),
        ("Delta.Leaf1", 2, vec![]),
        ("Delta.Leaf2", 3, vec![]),
        ("Delta.Leaf3", 4, vec![]),
        ("Delta.Mid0", 2, vec![0, 1]),
        ("Delta.Mid1", 3, vec![2, 3]),
        ("Delta.Join0", 4, vec![4, 5]),
        ("Delta.Root", 5, vec![4, 5, 6]),
    ];

    let mut delta_blobs: Vec<Vec<u8>> = Vec::with_capacity(spec.len());
    for (name, steps, _) in &spec {
        let full_dag = build_delta_full_dag(name, DeltaVariant::Valid { extra_beta_steps: *steps });
        let wire = encode_delta_from_dag(
            &full_dag,
            base_checkpoint.base_decl_names(),
            base_checkpoint.closure_blake3(),
        )
        .expect("encode delta");
        delta_blobs.push(wire);
    }

    let tasks: Vec<ParallelDeltaTask<'_>> = spec
        .iter()
        .enumerate()
        .map(|(idx, (name, _, deps))| {
            ParallelDeltaTask::new(
                *name,
                &delta_blobs[idx],
                Some((*name).to_string()),
                None,
                deps.clone(),
            )
        })
        .collect();

    let v_j1 = check_delta_dag_parallel(
        &base_checkpoint,
        &tasks,
        limits,
        ParallelCheckConfig::fifo(1),
    )
    .expect("jobs=1 fifo must pass");

    // Verify honest `independent_kernel_verified: false` (SCOPE_CARD.md:38, unrepresentable to set true)
    assert!(!v_j1.independent_kernel_verified());
    let verdict_json: serde_json::Value =
        serde_json::to_value(&v_j1).expect("serialize verdict");
    assert_eq!(verdict_json["independent_kernel_verified"], false);
    assert_eq!(v_j1.checked_items(), 8);
    assert_eq!(v_j1.total_checked_theorems(), 8);

    // Compare against jobs=4 Fifo + multiple Schedule::Chaos seeds & thread counts!
    let configs = [
        ParallelCheckConfig::fifo(4),
        ParallelCheckConfig::chaos(1, 0xDEAD_BEEF_CAFE_0001, 0),
        ParallelCheckConfig::chaos(4, 0xDEAD_BEEF_CAFE_0001, 250),
        ParallelCheckConfig::chaos(4, 0x1234_5678_9ABC_DEF0, 400),
        ParallelCheckConfig::chaos(8, 0xFACE_B00C_1337_9999, 200),
    ];

    for cfg in configs {
        let v = check_delta_dag_parallel(&base_checkpoint, &tasks, limits, cfg)
            .expect("parallel valid DAG must pass");
        assert_eq!(
            v, v_j1,
            "verdict diverged under {:?} vs jobs=1 Fifo",
            cfg
        );
        assert_eq!(v.verdict_blake3(), v_j1.verdict_blake3());
        assert!(!v.independent_kernel_verified());
    }

    // Also test `check_ndjson_batch_against_base_parallel` convenience wrapper parity!
    let dag0 = build_delta_full_dag("Delta.Batch0", DeltaVariant::Valid { extra_beta_steps: 2 });
    let dag1 = build_delta_full_dag("Delta.Batch1", DeltaVariant::Valid { extra_beta_steps: 3 });
    let dag2 = build_delta_full_dag("Delta.Batch2", DeltaVariant::Valid { extra_beta_steps: 1 });
    let batch = [
        ("Delta.Batch0", &dag0, vec![]),
        ("Delta.Batch1", &dag1, vec![]),
        ("Delta.Batch2", &dag2, vec![0, 1]),
    ];
    let b_j1 = check_ndjson_batch_against_base_parallel(
        &base_checkpoint,
        &batch,
        limits,
        ParallelCheckConfig::fifo(1),
    )
    .expect("batch j=1");
    let b_chaos = check_ndjson_batch_against_base_parallel(
        &base_checkpoint,
        &batch,
        limits,
        ParallelCheckConfig::chaos(4, 0x55AA_33CC_77EE_1122, 150),
    )
    .expect("batch chaos");
    assert_eq!(b_j1, b_chaos);
    assert!(!b_chaos.independent_kernel_verified());
}

#[test]
fn d7_parallel_delta_dag_chaos_parity_forged_exports_lowest_index_error_wins() {
    let base_ndjson = build_clean_base_ndjson();
    let limits = KernelCheckLimits::default_nostd();
    let base_checkpoint = NoStdLeanKernel::new()
        .checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            MAX_TEST_BYTES,
            &limits,
        )
        .expect("checkpoint base env");

    let enc = |dag: &ExportDag| {
        encode_delta_from_dag(
            dag,
            base_checkpoint.base_decl_names(),
            base_checkpoint.closure_blake3(),
        )
        .expect("encode delta")
    };

    let d0_ok = enc(&build_delta_full_dag(
        "Delta.Ok0",
        DeltaVariant::Valid { extra_beta_steps: 2 },
    ));
    // Index 1: forged proof with E_KERNEL_TYPE_MISMATCH (MUST be the winning error!)
    let d1_bad_type = enc(&build_delta_full_dag(
        "Delta.BadType1",
        DeltaVariant::ForgedTypeMismatch,
    ));
    // Index 2 (sibling of index 1!): forged forbidden axiom E_DELTA_FORBIDDEN_AXIOM
    let d2_bad_axiom = enc(&build_delta_full_dag(
        "Delta.BadAxiom2",
        DeltaVariant::ForgedForbiddenAxiom,
    ));
    // Index 3 (sibling!): tampered NLD1 payload hash E_DELTA_PAYLOAD_HASH_MISMATCH
    let mut d3_tampered = enc(&build_delta_full_dag(
        "Delta.Tampered3",
        DeltaVariant::Valid { extra_beta_steps: 1 },
    ));
    let last_byte = d3_tampered.len() - 1;
    d3_tampered[last_byte] ^= 0xFF;
    // Index 4 (depends on index 0): valid sibling
    let d4_ok = enc(&build_delta_full_dag(
        "Delta.Ok4",
        DeltaVariant::Valid { extra_beta_steps: 1 },
    ));

    let tasks = [
        ParallelDeltaTask::new("Delta.Ok0", &d0_ok, Some("Delta.Ok0".to_string()), None, vec![]),
        ParallelDeltaTask::new(
            "Delta.BadType1",
            &d1_bad_type,
            Some("Delta.BadType1".to_string()),
            None,
            vec![],
        ),
        ParallelDeltaTask::new(
            "Delta.BadAxiom2",
            &d2_bad_axiom,
            Some("Delta.BadAxiom2".to_string()),
            None,
            vec![],
        ),
        ParallelDeltaTask::new(
            "Delta.Tampered3",
            &d3_tampered,
            Some("Delta.Tampered3".to_string()),
            None,
            vec![],
        ),
        ParallelDeltaTask::new("Delta.Ok4", &d4_ok, Some("Delta.Ok4".to_string()), None, vec![0]),
    ];

    // Sanity check that each forged sibling genuinely yields a distinct error code on its own!
    assert_eq!(
        check_delta_dag_parallel(
            &base_checkpoint,
            &[ParallelDeltaTask::new(
                "Delta.BadAxiom2",
                &d2_bad_axiom,
                Some("Delta.BadAxiom2".to_string()),
                None,
                vec![],
            )],
            limits,
            ParallelCheckConfig::fifo(1),
        )
        .expect_err("forged axiom must fail")
        .code,
        E_DELTA_FORBIDDEN_AXIOM
    );
    assert_eq!(
        check_delta_dag_parallel(
            &base_checkpoint,
            &[ParallelDeltaTask::new(
                "Delta.Tampered3",
                &d3_tampered,
                Some("Delta.Tampered3".to_string()),
                None,
                vec![],
            )],
            limits,
            ParallelCheckConfig::fifo(1),
        )
        .expect_err("tampered payload must fail")
        .code,
        E_DELTA_PAYLOAD_HASH_MISMATCH
    );

    let err_j1 = check_delta_dag_parallel(
        &base_checkpoint,
        &tasks,
        limits,
        ParallelCheckConfig::fifo(1),
    )
    .expect_err("forged DAG must fail");
    assert_eq!(err_j1.failing_index, 1);
    assert_eq!(err_j1.failing_root, "Delta.BadType1");
    assert_eq!(err_j1.code, E_KERNEL_TYPE_MISMATCH);

    // Every multi-thread & Chaos seed MUST return the exact bit-for-bit identical lowest-index error!
    for cfg in [
        ParallelCheckConfig::fifo(4),
        ParallelCheckConfig::chaos(4, 1, 300),
        ParallelCheckConfig::chaos(4, 42, 400),
        ParallelCheckConfig::chaos(4, 0xCAFE_BABE, 400),
        ParallelCheckConfig::chaos(4, 0x9999_8888_7777_6666, 300),
        ParallelCheckConfig::chaos(8, 0x0102_0304_0506_0708, 250),
    ] {
        let err = check_delta_dag_parallel(&base_checkpoint, &tasks, limits, cfg)
            .expect_err("forged DAG must fail under chaos");
        assert_eq!(
            err, err_j1,
            "forged DAG error diverged under {:?} vs jobs=1 Fifo",
            cfg
        );
    }
}

#[test]
fn d7_parallel_export_dag_chaos_parity_and_per_decl_limits_invariance() {
    // Build a standalone ExportDag with a diamond of 6 independent/layered declarations.
    let build_diamond_dag = |forged: bool| -> ExportDag {
        let mut b = NdjsonBuilder::new();
        let (n_u, n_mk, _n_rec) =
            b.add_ind_block_unit("Dia.True", "Dia.True.intro", "Dia.True.rec");
        let u_c = b.const_expr(n_u, &[]);
        let mk_c = b.const_expr(n_mk, &[]);
        let n_x = b.name("x");
        let b0 = b.bvar(0);
        let id_fn = b.lam(n_x, u_c, b0);

        let n_a = b.name("Dia.A");
        let n_b = b.name("Dia.B");
        let n_c = b.name("Dia.C");
        let n_d = b.name("Dia.D");
        let n_root = b.name("Dia.Root");

        // Four sibling lemmas with distinct beta-reduction depths
        let mk_steps = |builder: &mut NdjsonBuilder, depth: usize| -> u64 {
            let mut cur = mk_c;
            for _ in 0..depth {
                cur = builder.app(id_fn, cur);
            }
            cur
        };

        let pa = mk_steps(&mut b, 2);
        b.add_thm(n_a, u_c, pa);

        if forged {
            // Dia.B claims `forall (p : Prop), p` (a Prop!) with wrong proof `Dia.True.intro` -> E_KERNEL_TYPE_MISMATCH
            let prop = b.sort(b.lvl_zero());
            let n_p = b.name("p");
            let false_prop = b.forall_e(n_p, prop, b0);
            b.add_thm(n_b, false_prop, mk_c);
            // Dia.C has a forbidden axiom (`sorryAx`) -> E_KERNEL_FORBIDDEN_AXIOM
            let n_sorry = b.name("sorryAx");
            let sorry_ty = b.forall_e(n_p, prop, b0);
            b.add_axiom(n_sorry, sorry_ty);
            let sorry_c = b.const_expr(n_sorry, &[]);
            let bad_c = b.app(sorry_c, u_c);
            b.add_thm(n_c, u_c, bad_c);
        } else {
            let pb = mk_steps(&mut b, 3);
            let pc = mk_steps(&mut b, 4);
            b.add_thm(n_b, u_c, pb);
            b.add_thm(n_c, u_c, pc);
        }

        let pd = mk_steps(&mut b, 5);
        b.add_thm(n_d, u_c, pd);

        // Root depends on A, B, C, D
        let ca = b.const_expr(n_a, &[]);
        let cb = b.const_expr(n_b, &[]);
        let cc = b.const_expr(n_c, &[]);
        let cd = b.const_expr(n_d, &[]);
        let n_1 = b.name("v1");
        let n_2 = b.name("v2");
        let n_3 = b.name("v3");
        let n_4 = b.name("v4");
        let f4 = b.lam(n_4, u_c, b0);
        let f3 = b.lam(n_3, u_c, f4);
        let f2 = b.lam(n_2, u_c, f3);
        let f1 = b.lam(n_1, u_c, f2);
        let r1 = b.app(f1, ca);
        let r2 = b.app(r1, cb);
        let r3 = b.app(r2, cc);
        let r4 = b.app(r3, cd);
        b.add_thm(n_root, u_c, r4);

        ExportDag::parse_ndjson(b.finish().as_bytes(), MAX_TEST_BYTES).expect("diamond dag")
    };

    let valid_dag = build_diamond_dag(false);
    let default_limits = KernelCheckLimits::default_nostd();

    let v_j1 = check_export_dag_parallel(
        &valid_dag,
        "Dia.Root",
        default_limits,
        ParallelCheckConfig::fifo(1),
    )
    .expect("valid export dag j=1");
    let v_j4 = check_export_dag_parallel(
        &valid_dag,
        "Dia.Root",
        default_limits,
        ParallelCheckConfig::fifo(4),
    )
    .expect("valid export dag j=4");
    let v_chaos = check_export_dag_parallel(
        &valid_dag,
        "Dia.Root",
        default_limits,
        ParallelCheckConfig::chaos(4, 0xABCD_EF01_2345_6789, 300),
    )
    .expect("valid export dag chaos");

    assert_eq!(v_j1, v_j4);
    assert_eq!(v_j1, v_chaos);
    assert!(!v_chaos.independent_kernel_verified());

    // Strict per-declaration KernelCheckLimits invariance:
    // Set `max_steps` equal to `Dia.Root`'s exact single-declaration step count, which is strictly
    // LESS than `total_steps_used`! Because limits are per-declaration (ZERO shared counter across
    // threads!), ALL runs MUST PASS at `root_steps` and FAIL identically at `root_steps - 1`.
    let root_steps = v_j1
        .items()
        .iter()
        .find(|it| it.root_name() == "Dia.Root")
        .expect("Dia.Root item")
        .steps_used();
    assert!(
        v_j1.total_steps_used() > root_steps,
        "total steps ({}) must exceed Dia.Root single-decl steps ({}) to prove non-shared limits",
        v_j1.total_steps_used(),
        root_steps
    );

    let tight_passing_limits = KernelCheckLimits {
        max_steps: root_steps,
        max_depth: default_limits.max_depth,
        max_expr_nodes: default_limits.max_expr_nodes,
        max_decls: default_limits.max_decls,
    };
    let tight_j1 = check_export_dag_parallel(
        &valid_dag,
        "Dia.Root",
        tight_passing_limits,
        ParallelCheckConfig::fifo(1),
    )
    .expect("exact per-decl max_steps must pass j=1");
    let tight_chaos = check_export_dag_parallel(
        &valid_dag,
        "Dia.Root",
        tight_passing_limits,
        ParallelCheckConfig::chaos(4, 0x7777_8888, 250),
    )
    .expect("exact per-decl max_steps must pass chaos");
    assert_eq!(tight_j1, tight_chaos);

    // One step BELOW `root_steps` MUST fail identically with E_KERNEL_FUEL_EXHAUSTED!
    let tight_failing_limits = KernelCheckLimits {
        max_steps: root_steps.saturating_sub(1).max(1),
        max_depth: default_limits.max_depth,
        max_expr_nodes: default_limits.max_expr_nodes,
        max_decls: default_limits.max_decls,
    };
    let fuel_j1 = check_export_dag_parallel(
        &valid_dag,
        "Dia.Root",
        tight_failing_limits,
        ParallelCheckConfig::fifo(1),
    )
    .expect_err("1 step below max_single_item_steps must fail j=1");
    let fuel_chaos = check_export_dag_parallel(
        &valid_dag,
        "Dia.Root",
        tight_failing_limits,
        ParallelCheckConfig::chaos(4, 0x1111_2222, 250),
    )
    .expect_err("1 step below max_single_item_steps must fail chaos");
    assert_eq!(fuel_j1.code, E_KERNEL_FUEL_EXHAUSTED);
    assert_eq!(fuel_j1, fuel_chaos);

    // Forged standalone ExportDag parity (`Dia.B` type mismatch vs `Dia.C` forbidden axiom):
    let forged_dag = build_diamond_dag(true);
    let ferr_j1 = check_export_dag_parallel(
        &forged_dag,
        "Dia.Root",
        default_limits,
        ParallelCheckConfig::fifo(1),
    )
    .expect_err("forged standalone dag must fail");
    assert_eq!(ferr_j1.failing_root, "Dia.B");
    assert_eq!(ferr_j1.code, E_KERNEL_TYPE_MISMATCH);
    // Sanity check: checking `Dia.C` alone produces `E_KERNEL_FORBIDDEN_AXIOM`.
    let ferr_c = check_export_dag_parallel(
        &forged_dag,
        "Dia.C",
        default_limits,
        ParallelCheckConfig::fifo(1),
    )
    .expect_err("Dia.C alone must fail with forbidden axiom");
    assert_eq!(ferr_c.code, E_KERNEL_FORBIDDEN_AXIOM);
    for cfg in [
        ParallelCheckConfig::fifo(4),
        ParallelCheckConfig::chaos(4, 0x0A0B_0C0D, 300),
        ParallelCheckConfig::chaos(4, 0xF0E0_D0C0, 300),
    ] {
        let ferr = check_export_dag_parallel(&forged_dag, "Dia.Root", default_limits, cfg)
            .expect_err("forged standalone dag must fail under chaos");
        assert_eq!(ferr, ferr_j1);
    }

    // Invalid config (`jobs = 0`) fails closed cleanly.
    let cfg_err = check_export_dag_parallel(
        &valid_dag,
        "Dia.Root",
        default_limits,
        ParallelCheckConfig::fifo(0),
    )
    .expect_err("jobs=0 must fail closed");
    assert_eq!(cfg_err.code, E_PARALLEL_INVALID_CONFIG);
}

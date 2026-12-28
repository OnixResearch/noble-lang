#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use xtask::admission_gate::{
    check_sites, check_types, item_attributes, item_text, AdmissionEntryPoint, AttackTests,
    CfgGatedItem, CompileFailProof, Ledger, ReviewedSite, TypeTripwire,
};
use xtask::hygiene::{scan_lean_forbidden_tokens, strip_lean_comments as hygiene_strip_lean};
use xtask::ouroboros_gate::strip_lean_comments_and_strings;
use xtask::ratchet::{check_ledger_monotonic, load_ratchet_ledger, load_ratchet_ledger_at_git_ref};
use xtask::tools_wiring::{
    audit_all_workflows_lattice_692_primitives, audit_flake_store_dag_composition_wiring,
    audit_workflow_dag_source, audit_workflow_lattice_692_source,
    REQUIRED_STORE_DAG_FLAKE_THEOREMS,
};
use xtask::util::{strip_hash_line_comments, strip_lean_comments};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask sits directly under repo root")
        .to_path_buf()
}

fn empty_ledger<'a>(tripwires: &'a [TypeTripwire]) -> Ledger<'a> {
    const NO_EP: &[AdmissionEntryPoint] = &[];
    const NO_SITES: &[ReviewedSite] = &[];
    const NO_CFG: &[CfgGatedItem] = &[];
    const NO_PROOFS: &[CompileFailProof] = &[];
    const _NO_TESTS: &[AttackTests] = &[];
    Ledger {
        entry_points: NO_EP,
        replay_sites: NO_SITES,
        seal_sites: NO_SITES,
        embed_legacy_npkg_sites: NO_SITES,
        os_seal_mint_sites: NO_SITES,
        os_region_mint_sites: NO_SITES,
        wx_seal_sites: NO_SITES,
        wx_flush_sites: NO_SITES,
        mint_authority_sites: NO_SITES,
        raw_mprotect_exec_sites: NO_SITES,
        tripwires,
        cfg_gated_items: NO_CFG,
        proofs: NO_PROOFS,
    }
}

#[test]
fn p1_2_flake_store_dag_wiring_live_and_rejects_commented_out_theorems() {
    let root = repo_root();
    let flake_src = fs::read_to_string(root.join("flake.nix")).expect("read flake.nix");
    let live = audit_flake_store_dag_composition_wiring(&flake_src);
    assert!(
        live.ok,
        "live flake.nix must pass store-dag theorem audit: {:?}",
        live.failures
    );
    assert!(REQUIRED_STORE_DAG_FLAKE_THEOREMS
        .contains(&"NobleStoreDagCompositionProof.dep_cut_unaffected_iff_land_eq_zero"));
    assert!(REQUIRED_STORE_DAG_FLAKE_THEOREMS
        .contains(&"NobleStoreDagCompositionProof.dep_cut_unaffected_u64_iff"));
    assert!(REQUIRED_STORE_DAG_FLAKE_THEOREMS
        .contains(&"NobleStoreDagCompositionProof.store_first_admitted_iff"));

    // Full-line `#` comment must NOT satisfy theorem wiring.
    let commented_line = flake_src.replacen(
        "\"NobleStoreDagCompositionProof.dep_cut_unaffected_iff_land_eq_zero\"",
        "# \"NobleStoreDagCompositionProof.dep_cut_unaffected_iff_land_eq_zero\"",
        1,
    );
    let fail_line = audit_flake_store_dag_composition_wiring(&commented_line);
    assert!(!fail_line.ok, "commented-out theorem line must fail closed");
    assert!(fail_line
        .failures
        .iter()
        .any(|f| f.contains("dep_cut_unaffected_iff_land_eq_zero")));

    // Inline trailing `#` comment must NOT satisfy theorem wiring.
    let inline_comment = flake_src.replacen(
        "\"NobleStoreDagCompositionProof.pareto_dominates_trans\"",
        "\"\" # \"NobleStoreDagCompositionProof.pareto_dominates_trans\"",
        1,
    );
    let fail_inline = audit_flake_store_dag_composition_wiring(&inline_comment);
    assert!(
        !fail_inline.ok,
        "inline trailing `#` comment must not satisfy theorem wiring"
    );

    // Nix block comment `/* ... */` must NOT satisfy theorem wiring.
    let block_comment = flake_src.replacen(
        "\"NobleStoreDagCompositionProof.merkle_equal_root_zero_transfer\"",
        "/* \"NobleStoreDagCompositionProof.merkle_equal_root_zero_transfer\" */",
        1,
    );
    let fail_block = audit_flake_store_dag_composition_wiring(&block_comment);
    assert!(!fail_block.ok, "block-commented theorem must fail closed");

    // Verify `#` inside quoted strings is preserved while trailing `#` comments are stripped.
    let stripped = strip_hash_line_comments("let x = \"keep # inside\"; # drop_outside\n");
    assert!(stripped.contains("\"keep # inside\""));
    assert!(!stripped.contains("drop_outside"));

    // Workflow DAG passes live and rejects trailing `#` comment decoy.
    let wf_src = fs::read_to_string(root.join("workflows/noble-self-dogfood-100x-rsi.ncl"))
        .expect("read workflow");
    let wf_live = audit_workflow_dag_source(&wf_src);
    assert!(
        wf_live.ok,
        "live RSI workflow must pass: {:?}",
        wf_live.failures
    );

    // Repo-wide Lattice workflow primitive gate passes live and rejects regressions.
    let lattice_live = audit_all_workflows_lattice_692_primitives(&root);
    assert!(
        lattice_live.ok,
        "all workflows/**/*.ncl must enforce MergePolicy::Collect fan-ins and json_eq+else: {:?}",
        lattice_live.failures
    );
    let settled_fanin_hits = audit_workflow_lattice_692_source(
        "workflows/fake.ncl",
        "merge_node 4 \"merge_dst_gates\" 16 [\"a\", \"b\"] 1 0,\nsettled_merge 4 [\"a\", \"b\"],\n",
    );
    assert!(
        settled_fanin_hits
            .iter()
            .any(|f| f.contains("E_TOOLS_WIRING_SETTLED_FANIN_COLLECTOR")),
        "settled_merge on fan-in collector must fail closed: {settled_fanin_hits:?}"
    );
    let multiline_settled_hits = audit_workflow_lattice_692_source(
        "workflows/fake.ncl",
        "node 4 \"collect-gates\"\nmerge_policy =\n  \"settled\",\n",
    );
    assert!(
        multiline_settled_hits
            .iter()
            .any(|f| f.contains("E_TOOLS_WIRING_SETTLED_FANIN_COLLECTOR")),
        "multi-line merge_policy = \"settled\" on collect-* node must fail closed: {multiline_settled_hits:?}"
    );
    let legacy_contains_hits = audit_workflow_lattice_692_source(
        "workflows/fake.ncl",
        "{ label = \"pass\", predicate = \"contains:GATE_PASS\" },\n",
    );
    assert!(
        legacy_contains_hits
            .iter()
            .any(|f| f.contains("E_TOOLS_WIRING_LEGACY_PREDICATE_CONTAINS")),
        "single-line `predicate = \"contains:...\"` must fail closed: {legacy_contains_hits:?}"
    );
    let multiline_contains_hits = audit_workflow_lattice_692_source(
        "workflows/fake.ncl",
        "{\n  label = \"pass\",\n  predicate =\n    \"contains:GATE_PASS\",\n}\n",
    );
    assert!(
        multiline_contains_hits
            .iter()
            .any(|f| f.contains("E_TOOLS_WIRING_LEGACY_PREDICATE_CONTAINS")),
        "multi-line `predicate =\\n  \"contains:GATE_PASS\"` must fail closed: {multiline_contains_hits:?}"
    );
    let comment_only_hits = audit_workflow_lattice_692_source(
        "workflows/fake.ncl",
        "# merge_policy = \"settled\" predicate = \"contains:PASS\"\nmerge_policy = \"collect\",\n",
    );
    assert!(
        comment_only_hits.is_empty(),
        "comments must not trigger false positives: {comment_only_hits:?}"
    );
}

#[test]
fn p1_3_admission_gate_blocks_decoy_multiline_attrs_multiline_impl_pub_and_aliases() {
    let tripwires = [TypeTripwire {
        file: "src/sealed.rs",
        item: "pub struct SealedReceipt",
        must_contain: &["digest: [u8; 32],"],
        must_not_contain: &["pub ", "Deserialize", "Default", "pub fn new("],
        why: "test sealed receipt",
    }];
    let ledger = empty_ledger(&tripwires);

    // 1. String-literal decoy before real struct + pub(crate) field + multi-line Deserialize derive.
    let decoy_src = r#"
const DECOY: &str = "pub struct SealedReceipt { digest: [u8; 32], }";
#[derive(
    Debug,
    Deserialize,
)]
/// doc comment
/* block comment */
pub struct SealedReceipt {
    pub(crate) digest: [u8; 32],
}
"#;
    let item = item_text(decoy_src, "pub struct SealedReceipt").expect("real struct found");
    assert!(
        item.contains("pub(crate)"),
        "item_text must skip string decoy and find real struct, got: {item}"
    );
    let attrs = item_attributes(decoy_src, "pub struct SealedReceipt").expect("attrs found");
    assert!(
        attrs.iter().any(|a| a.contains("Deserialize")),
        "item_attributes must collect multi-line derive across doc/block comments: {attrs:?}"
    );

    let mut files = BTreeMap::new();
    files.insert("src/sealed.rs".to_string(), decoy_src.to_string());
    let hits = check_types(&files, &ledger);
    assert!(
        hits.iter().any(|h| h.contains("contains `pub `")),
        "pub(crate) must be caught by `pub ` tripwire: {hits:?}"
    );
    assert!(
        hits.iter().any(|h| h.contains("contains `Deserialize`")),
        "multi-line Deserialize derive must be caught: {hits:?}"
    );

    // 2. Multi-line `impl Default\nfor SealedReceipt` and `pub\nfield` and same-line attribute.
    let multiline_impl_src = r#"
#[derive(Debug)] pub struct SealedReceipt {
    pub
    digest: [u8; 32],
}
impl core::default::Default
for
    SealedReceipt
{
    fn default() -> Self {
        Self { digest: [0u8; 32] }
    }
}
"#;
    let mut files2 = BTreeMap::new();
    files2.insert("src/sealed.rs".to_string(), multiline_impl_src.to_string());
    let hits2 = check_types(&files2, &ledger);
    assert!(
        hits2.iter().any(|h| h.contains("contains `pub `")),
        "newline-separated `pub\\n` field must be caught: {hits2:?}"
    );
    assert!(
        hits2.iter().any(|h| h.contains("contains `Default`")),
        "multi-line `impl Default\\nfor SealedReceipt` must be caught: {hits2:?}"
    );

    // 3. Import rename of `Deserialize` or `Default` is caught by `check_sites`.
    let alias_src = r#"
use serde::Deserialize as SneakyDe;
use core::default::Default as SneakyDef;
pub fn ok() {}
"#;
    let mut alias_files = BTreeMap::new();
    alias_files.insert("crates/foo/src/lib.rs".to_string(), alias_src.to_string());
    let alias_hits = check_sites(&alias_files, &ledger);
    assert!(
        alias_hits
            .iter()
            .any(|h| h.contains("E_ADMISSION_ALIAS") && h.contains("`Deserialize`")),
        "Deserialize alias must be caught: {alias_hits:?}"
    );
    assert!(
        alias_hits
            .iter()
            .any(|h| h.contains("E_ADMISSION_ALIAS") && h.contains("`Default`")),
        "Default alias must be caught: {alias_hits:?}"
    );

    // 4. MINTS allows `ParetoCandidate::validated` (inherent `Self { .. }`) and rejects
    //    rogue `Self { .. }` or rogue free-function construction of `WorldRootSnapshot`.
    let mints_ok_src = r#"
pub struct ParetoCandidate { inner: u8 }
impl ParetoCandidate {
    pub fn validated(x: u8) -> Self { Self { inner: x } }
}
pub struct WorldRootSnapshot { generation: u64 }
pub struct Holder { snap: WorldRootSnapshot }
impl Holder {
    pub const fn snapshot(&self) -> &WorldRootSnapshot { &self.snap }
}
"#;
    let mut mints_ok = BTreeMap::new();
    mints_ok.insert(
        "crates/noble-store-core/src/merkle_world.rs".to_string(),
        mints_ok_src.to_string(),
    );
    let ok_hits = check_types(&mints_ok, &empty_ledger(&[]));
    assert!(
        ok_hits.is_empty(),
        "ParetoCandidate::validated must be allowed: {ok_hits:?}"
    );

    let mints_bad_src = r#"
pub struct ParetoCandidate { inner: u8 }
impl ParetoCandidate {
    pub fn forge(x: u8) -> Self { Self { inner: x } }
}
pub struct WorldRootSnapshot { generation: u64 }
pub fn forge_world() -> WorldRootSnapshot { WorldRootSnapshot { generation: 1 } }
"#;
    let mut mints_bad = BTreeMap::new();
    mints_bad.insert(
        "crates/noble-store-core/src/merkle_world.rs".to_string(),
        mints_bad_src.to_string(),
    );
    let bad_hits = check_types(&mints_bad, &empty_ledger(&[]));
    assert!(
        bad_hits
            .iter()
            .any(|h| h.contains("E_ADMISSION_FORGEABLE") && h.contains("ParetoCandidate")),
        "rogue Self {{ .. }} in impl ParetoCandidate must fail: {bad_hits:?}"
    );
    assert!(
        bad_hits
            .iter()
            .any(|h| h.contains("E_ADMISSION_FORGEABLE") && h.contains("WorldRootSnapshot")),
        "rogue WorldRootSnapshot literal must fail: {bad_hits:?}"
    );
}

#[test]
fn p1_4_lean_scanners_catch_block_comment_glue_char_quote_and_interpolated_sorry() {
    // 1. Block-comment token gluing: `by/-c-/sorry` must NEVER concatenate into `bysorry`.
    let glued = "theorem t : False := by/-c-/sorry\n";
    let util_stripped = strip_lean_comments(glued, true);
    assert!(
        !util_stripped.contains("bysorry"),
        "util::strip_lean_comments must separate block comments with space: {util_stripped:?}"
    );
    let hygiene_stripped = hygiene_strip_lean(glued);
    assert!(
        !hygiene_stripped.contains("bysorry"),
        "hygiene::strip_lean_comments must not glue tokens: {hygiene_stripped:?}"
    );
    assert_eq!(
        scan_lean_forbidden_tokens(glued),
        vec!["sorry".to_string()],
        "Gate 6 must catch `by/-c-/sorry`"
    );
    assert!(
        strip_lean_comments_and_strings(glued).contains("sorry"),
        "Gate 23 scanner must preserve `sorry` in `by/-c-/sorry`"
    );

    // 2. Char literal `'"'` must NOT start an unclosed string and hide subsequent `sorry`.
    let char_quote = "def q : Char := '\"'\ntheorem t : False := by sorry\n";
    assert_eq!(
        scan_lean_forbidden_tokens(char_quote),
        vec!["sorry".to_string()],
        "Gate 6 must catch `sorry` after char literal `'\"'`"
    );
    assert!(
        strip_lean_comments_and_strings(char_quote).contains("sorry"),
        "Gate 23 scanner must catch `sorry` after char literal `'\"'`"
    );

    // 3. Interpolated string `s!"...{sorry}..."` must expose `{sorry}` as live Lean code.
    let interp = "def msg : String := s!\"prefix {sorry} suffix\"\n";
    assert_eq!(
        scan_lean_forbidden_tokens(interp),
        vec!["sorry".to_string()],
        "Gate 6 must catch `sorry` inside interpolated string `s!\"...{{sorry}}...\"`"
    );
    assert!(
        strip_lean_comments_and_strings(interp).contains("sorry"),
        "Gate 23 scanner must preserve `sorry` inside `s!\"...{{sorry}}...\"`"
    );

    // 4. Negative controls: regular string, raw string, and nested block comments stay ignored.
    let clean = concat!(
        "/- outer /- inner -/ sorry -/\n",
        "-- admit\n",
        "def s1 : String := \"sorry admit\"\n",
        "def s2 : String := r#\"native_decide bv_decide\"#\n",
    );
    assert!(
        scan_lean_forbidden_tokens(clean).is_empty(),
        "comments and non-interpolated strings must not false-positive"
    );
}

#[test]
fn p2_d_ratchet_git_ref_fails_closed_and_head_is_monotonic() {
    let root = repo_root();
    let err = load_ratchet_ledger_at_git_ref(&root, "refs/heads/does-not-exist-999999")
        .expect_err("nonexistent git ref must fail closed");
    assert!(
        err.contains("E_RATCHET_GIT_REF"),
        "expected E_RATCHET_GIT_REF, got: {err}"
    );

    let prev = load_ratchet_ledger_at_git_ref(&root, "HEAD").expect("HEAD ratchet ledger");
    let curr = load_ratchet_ledger(&root).expect("current ratchet ledger");
    assert!(
        check_ledger_monotonic(&prev, &curr).is_ok(),
        "current docs/ratchet-ledger.json must be strictly monotonic against HEAD"
    );
}

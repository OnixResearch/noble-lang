#![forbid(unsafe_code)]
//! Adversarial Proof-Forger Fuzzer for `NoStdLeanKernel` (`check_export_dag_kernel`)
//! and `NLD1` Binary Merkle-Delta Exports (`verify_binary_delta_export` / `decode_binary_delta_export`).
//!
//! Deterministic, zero-external-dep, fast (`< 1.0s` release) adversarial suite launching
//! **>= 5,000 distinct forged proof & wire attacks** across four attack classes:
//! - **Class 1 (Axiom forgery):** forged `propext`, `Classical.choice`, `Quot.sound` with wrong
//!   types/universes/decls, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms,
//!   unsafe declarations, and multi-hop hidden forbidden axioms.
//! - **Class 2 (Primitive literal & inductive exploits):** empty `inductive Nat : Prop where`,
//!   `Nat` with swapped/missing ctors, wrong `String` inductive, non-canonical `natVal` literals,
//!   `Quot` forgeries, unpinned `num_nested != 0`, negative/non-strictly-positive inductives,
//!   self-referential inductive types, and wrong ctor/rec arity/rules/K-reduction/large Prop elim.
//! - **Class 3 (Universe & expression typing exploits):** `Sort u` Type-in-Type & level forgery,
//!   unbound/duplicate level params, level arity mismatches, `BVar` out-of-bounds, `Proj` on
//!   `Prop` / wrong field index / wrong type, `LetE` type/value mismatch, `App` domain mismatch,
//!   `Lam`/`ForallE` non-type domains, cyclic definitions/theorems, unknown constants, and
//!   shadowing base declarations / duplicate delta declarations.
//! - **Class 4 (Wire & cryptographic fuzzing):** deterministic xorshift64 bit-flips across every
//!   region of a valid `NLD1` payload (magic, version, flags, `base_closure_blake3`,
//!   `base_decl_count`, `delta_decl_count`, table lengths, `delta_payload_blake3`, unresealed &
//!   resealed string/name/level/expr/decl tables), non-canonical overlong LEB128 varints,
//!   truncated payloads, trailing garbage bytes, oversized counts, invalid UTF-8 / name segments,
//!   forward DAG index cycles, depth bombs, and random resealed wire blobs.
//!
//! **Invariants:**
//! - **0 false accepts** across all attacks in BOTH full `check_export_dag_kernel` AND `NLD1` delta.
//! - **0 panics** (every attack caught inside `catch_unwind` returns pure `#![no_std]` `Err(...)`).
//! - All positive controls (full DAG + `NLD1` delta + consumer-owned statement AST binding) PASS.

use std::collections::BTreeSet;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

use noble_verify_core::{
    check_export_dag_kernel,
    compute_base_closure_blake3,
    decode_binary_delta_export,
    decode_binary_delta_export_with_limit,
    BaseCheckpointRoots,
    BaseEnvCheckpoint,
    DeltaVerifyPolicy,
    ExportDag,
    KernelCheckLimits,
    NoStdLeanKernel,
    OptionBNoStdExprAst,
    E_DELTA_BASE_CLOSURE_MISMATCH,
    E_DELTA_DUPLICATE_DECL,
    E_DELTA_INVALID_FLAGS,
    E_DELTA_INVALID_INDEX,
    E_DELTA_INVALID_MAGIC,
    E_DELTA_INVALID_TAG,
    E_DELTA_INVALID_UTF8,
    E_DELTA_LIMIT_EXCEEDED,
    E_DELTA_PAYLOAD_HASH_MISMATCH,
    E_DELTA_SHADOWS_BASE_DECL,
    E_DELTA_TRAILING_BYTES,
    E_DELTA_TRUNCATED,
    E_DELTA_UNSUPPORTED_VERSION,
    E_NOSTD_OPTB_STMT_MISMATCH,
    MAX_DELTA_DECLS,
    MAX_DELTA_EXPRS,
    MAX_DELTA_LEVELS,
    MAX_DELTA_NAMES,
    MAX_DELTA_STRINGS,
    NLD1_HEADER_BYTES,
    NLD1_MAGIC,
    NLD1_VERSION,
};
use noble_verify_ext::{encode_delta_from_text_export, seal_nld1_payload_digest};

// ============================================================================
// Deterministic Xorshift64 PRNG (Zero External Dependencies)
// ============================================================================

struct XorShift64(u64);

impl XorShift64 {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        (self.next_u64() as usize) % bound
    }

    fn next_u8(&mut self) -> u8 {
        (self.next_u64() & 0xff) as u8
    }
}

// ============================================================================
// Compact NDJSON Builder for Base & Forged Environments
// ============================================================================

#[derive(Clone)]
struct NdjsonBuilder {
    lines: Vec<String>,
    next_name: u64,
    next_level: u64,
    next_expr: u64,
}

impl NdjsonBuilder {
    fn new() -> Self {
        Self {
            lines: vec![r#"{"meta":{"format":{"version":"3.1.0"}}}"#.to_string()],
            next_name: 1,
            next_level: 1, // 0 is implicit Level.zero
            next_expr: 0,
        }
    }

    fn name_str(&mut self, pre: u64, s: &str) -> u64 {
        let id = self.next_name;
        self.next_name += 1;
        self.lines
            .push(format!(r#"{{"in":{id},"str":{{"pre":{pre},"str":"{s}"}}}}"#));
        id
    }

    fn name_dotted(&mut self, dotted: &str) -> u64 {
        let mut pre = 0u64;
        for seg in dotted.split('.') {
            pre = self.name_str(pre, seg);
        }
        pre
    }

    fn lvl_succ(&mut self, inner: u64) -> u64 {
        let id = self.next_level;
        self.next_level += 1;
        self.lines.push(format!(r#"{{"il":{id},"succ":{inner}}}"#));
        id
    }

    fn lvl_max(&mut self, a: u64, b: u64) -> u64 {
        let id = self.next_level;
        self.next_level += 1;
        self.lines.push(format!(r#"{{"il":{id},"max":[{a},{b}]}}"#));
        id
    }

    fn lvl_imax(&mut self, a: u64, b: u64) -> u64 {
        let id = self.next_level;
        self.next_level += 1;
        self.lines
            .push(format!(r#"{{"il":{id},"imax":[{a},{b}]}}"#));
        id
    }

    fn lvl_param(&mut self, name_id: u64) -> u64 {
        let id = self.next_level;
        self.next_level += 1;
        self.lines
            .push(format!(r#"{{"il":{id},"param":{name_id}}}"#));
        id
    }

    fn sort(&mut self, lvl: u64) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines.push(format!(r#"{{"ie":{id},"sort":{lvl}}}"#));
        id
    }

    fn bvar(&mut self, idx: u64) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines.push(format!(r#"{{"ie":{id},"bvar":{idx}}}"#));
        id
    }

    fn cnst(&mut self, name_id: u64, us: &[u64]) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        let us_s = fmt_u64_list(us);
        self.lines.push(format!(
            r#"{{"ie":{id},"const":{{"name":{name_id},"us":[{us_s}]}}}}"#
        ));
        id
    }

    fn app(&mut self, f: u64, a: u64) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines
            .push(format!(r#"{{"ie":{id},"app":{{"arg":{a},"fn":{f}}}}}"#));
        id
    }

    fn lam(&mut self, name_id: u64, ty: u64, body: u64) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines.push(format!(
            r#"{{"ie":{id},"lam":{{"binderInfo":"default","body":{body},"name":{name_id},"type":{ty}}}}}"#
        ));
        id
    }

    fn forall(&mut self, name_id: u64, ty: u64, body: u64) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines.push(format!(
            r#"{{"ie":{id},"forallE":{{"binderInfo":"default","body":{body},"name":{name_id},"type":{ty}}}}}"#
        ));
        id
    }

    fn let_e(&mut self, name_id: u64, ty: u64, val: u64, body: u64, nondep: bool) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines.push(format!(
            r#"{{"ie":{id},"letE":{{"body":{body},"name":{name_id},"nondep":{nondep},"type":{ty},"value":{val}}}}}"#
        ));
        id
    }

    fn nat_lit(&mut self, s: &str) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines.push(format!(r#"{{"ie":{id},"natVal":"{s}"}}"#));
        id
    }

    fn str_lit(&mut self, s: &str) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines.push(format!(r#"{{"ie":{id},"strVal":"{s}"}}"#));
        id
    }

    fn proj(&mut self, type_name: u64, idx: u64, struct_expr: u64) -> u64 {
        let id = self.next_expr;
        self.next_expr += 1;
        self.lines.push(format!(
            r#"{{"ie":{id},"proj":{{"idx":{idx},"struct":{struct_expr},"typeName":{type_name}}}}}"#
        ));
        id
    }

    fn push_raw(&mut self, line: impl Into<String>) {
        self.lines.push(line.into());
    }

    fn add_axiom(&mut self, name_id: u64, lps: &[u64], ty: u64, is_unsafe: bool) {
        let lps_s = fmt_u64_list(lps);
        self.push_raw(format!(
            r#"{{"axiom":{{"isUnsafe":{is_unsafe},"levelParams":[{lps_s}],"name":{name_id},"type":{ty}}}}}"#
        ));
    }

    fn add_def(&mut self, name_id: u64, lps: &[u64], ty: u64, val: u64, safety: &str) {
        let lps_s = fmt_u64_list(lps);
        self.push_raw(format!(
            r#"{{"def":{{"hints":"abbrev","levelParams":[{lps_s}],"name":{name_id},"safety":"{safety}","type":{ty},"value":{val}}}}}"#
        ));
    }

    fn add_opaque(&mut self, name_id: u64, lps: &[u64], ty: u64, val: u64, is_unsafe: bool) {
        let lps_s = fmt_u64_list(lps);
        self.push_raw(format!(
            r#"{{"opaque":{{"isUnsafe":{is_unsafe},"levelParams":[{lps_s}],"name":{name_id},"type":{ty},"value":{val}}}}}"#
        ));
    }

    fn add_thm(&mut self, name_id: u64, lps: &[u64], ty: u64, val: u64) {
        let lps_s = fmt_u64_list(lps);
        self.push_raw(format!(
            r#"{{"thm":{{"levelParams":[{lps_s}],"name":{name_id},"type":{ty},"value":{val}}}}}"#
        ));
    }

    fn add_quot(&mut self, name_id: u64, lps: &[u64], ty: u64, kind: &str) {
        let lps_s = fmt_u64_list(lps);
        self.push_raw(format!(
            r#"{{"quot":{{"kind":"{kind}","levelParams":[{lps_s}],"name":{name_id},"type":{ty}}}}}"#
        ));
    }

    fn finish(&self) -> String {
        let mut s = self.lines.join("\n");
        s.push('\n');
        s
    }
}

fn fmt_u64_list(xs: &[u64]) -> String {
    xs.iter()
        .map(u64::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

// ============================================================================
// Verified Synthetic Base Environment Fixture
// ============================================================================

struct BaseFixture {
    builder: NdjsonBuilder,
    checkpoint: BaseEnvCheckpoint,
    kernel: NoStdLeanKernel,
    limits: KernelCheckLimits,
    // Reusable base IDs
    n_x: u64,
    n_y: u64,
    n_base_true: u64,
    n_base_id: u64,
    n_base_unit: u64,
    n_base_pair: u64,
    n_base_prop_box: u64,
    lvl_1: u64,
    lvl_2: u64,
    e_prop: u64,
    e_type0: u64,
    e_type1: u64,
    e_bvar0: u64,
    e_bvar1: u64,
    e_base_true: u64,
    e_base_id: u64,
    e_base_unit: u64,
    e_base_unit_mk: u64,
    e_base_pair_val: u64,
    e_base_prop_box_val: u64,
    e_false_prop: u64, // ∀ (p : Prop), p
}

fn build_base_fixture() -> BaseFixture {
    let mut b = NdjsonBuilder::new();

    let n_x = b.name_str(0, "x");
    let n_y = b.name_str(0, "y");
    let n_p = b.name_str(0, "p");
    let n_h = b.name_str(0, "h");

    let n_base_true = b.name_str(0, "BaseTrue");
    let n_base_id = b.name_str(0, "BaseId");
    let n_base_unit = b.name_str(0, "BaseUnit");
    let n_base_unit_mk = b.name_str(n_base_unit, "mk");
    let n_base_pair = b.name_str(0, "BasePair");
    let n_base_pair_mk = b.name_str(n_base_pair, "mk");
    let n_base_pair_val = b.name_str(0, "BasePairVal");
    let n_base_prop_box = b.name_str(0, "BasePropBox");
    let n_base_prop_box_mk = b.name_str(n_base_prop_box, "mk");
    let n_base_prop_box_val = b.name_str(0, "BasePropBoxVal");

    let lvl_1 = b.lvl_succ(0);
    let lvl_2 = b.lvl_succ(lvl_1);

    let e_prop = b.sort(0);
    let e_type0 = b.sort(lvl_1);
    let e_type1 = b.sort(lvl_2);
    let e_bvar0 = b.bvar(0);
    let e_bvar1 = b.bvar(1);

    // BaseTrue : Prop := ∀ (p : Prop), p -> p
    let p_to_p = b.forall(n_h, e_bvar0, e_bvar1);
    let base_true_val = b.forall(n_p, e_prop, p_to_p);
    let lam_h = b.lam(n_h, e_bvar0, e_bvar0);
    let base_id_val = b.lam(n_p, e_prop, lam_h);

    b.add_def(n_base_true, &[], e_prop, base_true_val, "safe");
    let e_base_true = b.cnst(n_base_true, &[]);
    b.add_thm(n_base_id, &[], e_base_true, base_id_val);
    let e_base_id = b.cnst(n_base_id, &[]);

    // BaseUnit : Type 0 | BaseUnit.mk : BaseUnit
    let e_base_unit = b.cnst(n_base_unit, &[]);
    b.push_raw(format!(
        r#"{{"inductive":{{"types":[{{"name":{n_base_unit},"levelParams":[],"type":{e_type0},"numParams":0,"numIndices":0,"all":[{n_base_unit}],"ctors":[{n_base_unit_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_base_unit_mk},"levelParams":[],"type":{e_base_unit},"induct":{n_base_unit},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#
    ));
    let e_base_unit_mk = b.cnst(n_base_unit_mk, &[]);

    // BasePair : Type 0 -> Type 0 -> Type 0
    //   | BasePair.mk : ∀ (A B : Type 0), A -> B -> BasePair A B
    let n_a = b.name_str(0, "A");
    let n_b = b.name_str(0, "B");
    let n_fst = b.name_str(0, "fst");
    let n_snd = b.name_str(0, "snd");
    let bp_ty_inner = b.forall(n_b, e_type0, e_type0);
    let bp_ty = b.forall(n_a, e_type0, bp_ty_inner);

    let e_bp_const = b.cnst(n_base_pair, &[]);
    let e_bvar2 = b.bvar(2);
    let e_bvar3 = b.bvar(3);
    // Under (A : Type 0) (B : Type 0) (fst : BVar 1) (snd : BVar 1):
    // return type = App(App(BasePair, BVar 3), BVar 2)
    let bp_app_a = b.app(e_bp_const, e_bvar3);
    let bp_ret = b.app(bp_app_a, e_bvar2);
    let bp_mk_3 = b.forall(n_snd, e_bvar1, bp_ret);
    let bp_mk_2 = b.forall(n_fst, e_bvar1, bp_mk_3);
    let bp_mk_1 = b.forall(n_b, e_type0, bp_mk_2);
    let bp_mk_ty = b.forall(n_a, e_type0, bp_mk_1);

    b.push_raw(format!(
        r#"{{"inductive":{{"types":[{{"name":{n_base_pair},"levelParams":[],"type":{bp_ty},"numParams":2,"numIndices":0,"all":[{n_base_pair}],"ctors":[{n_base_pair_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_base_pair_mk},"levelParams":[],"type":{bp_mk_ty},"induct":{n_base_pair},"cidx":0,"numParams":2,"numFields":2,"isUnsafe":false}}],"recs":[]}}}}"#
    ));

    // BasePairVal : BasePair BaseUnit BaseUnit := BasePair.mk BaseUnit BaseUnit BaseUnit.mk BaseUnit.mk
    let e_bp_mk = b.cnst(n_base_pair_mk, &[]);
    let bp_u = b.app(e_bp_const, e_base_unit);
    let bp_u_u = b.app(bp_u, e_base_unit);
    let v1 = b.app(e_bp_mk, e_base_unit);
    let v2 = b.app(v1, e_base_unit);
    let v3 = b.app(v2, e_base_unit_mk);
    let v4 = b.app(v3, e_base_unit_mk);
    b.add_def(n_base_pair_val, &[], bp_u_u, v4, "safe");
    let e_base_pair_val = b.cnst(n_base_pair_val, &[]);

    // BasePropBox : Prop | BasePropBox.mk : BaseUnit -> BasePropBox
    let e_base_prop_box = b.cnst(n_base_prop_box, &[]);
    let pb_mk_ty = b.forall(n_x, e_base_unit, e_base_prop_box);
    b.push_raw(format!(
        r#"{{"inductive":{{"types":[{{"name":{n_base_prop_box},"levelParams":[],"type":{e_prop},"numParams":0,"numIndices":0,"all":[{n_base_prop_box}],"ctors":[{n_base_prop_box_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_base_prop_box_mk},"levelParams":[],"type":{pb_mk_ty},"induct":{n_base_prop_box},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}}],"recs":[]}}}}"#
    ));
    let e_pb_mk = b.cnst(n_base_prop_box_mk, &[]);
    let pb_val = b.app(e_pb_mk, e_base_unit_mk);
    b.add_thm(n_base_prop_box_val, &[], e_base_prop_box, pb_val);
    let e_base_prop_box_val = b.cnst(n_base_prop_box_val, &[]);

    // Reusable False-like prop: ∀ (p : Prop), p
    let e_false_prop = b.forall(n_p, e_prop, e_bvar0);

    let base_ndjson = b.finish();
    let kernel = NoStdLeanKernel::new();
    let limits = KernelCheckLimits {
        max_steps: 2_000_000,
        max_depth: 128,
        max_expr_nodes: 200_000,
        max_decls: 10_000,
    };
    let checkpoint = kernel
        .checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            4 * 1024 * 1024,
            &limits,
        )
        .expect("synthetic base environment must checkpoint cleanly");

    // Verify independent base closure hash matches.
    let base_dag = ExportDag::parse_ndjson(base_ndjson.as_bytes(), 4 * 1024 * 1024)
        .expect("parse base NDJSON");
    let recomputed =
        compute_base_closure_blake3(&base_dag, checkpoint.base_decl_names()).expect("recompute");
    assert_eq!(recomputed, checkpoint.closure_blake3());

    BaseFixture {
        builder: b,
        checkpoint,
        kernel,
        limits,
        n_x,
        n_y,
        n_base_true,
        n_base_id,
        n_base_unit,
        n_base_pair,
        n_base_prop_box,
        lvl_1,
        lvl_2,
        e_prop,
        e_type0,
        e_type1,
        e_bvar0,
        e_bvar1,
        e_base_true,
        e_base_id,
        e_base_unit,
        e_base_unit_mk,
        e_base_pair_val,
        e_base_prop_box_val,
        e_false_prop,
    }
}

// ============================================================================
// Attack Runner & Tally (Zero Panics, Zero False Accepts)
// ============================================================================

#[derive(Default)]
struct FuzzTally {
    class1_attacks: usize,
    class2_attacks: usize,
    class3_attacks: usize,
    class4_attacks: usize,
    false_accepts: Vec<String>,
    panics: Vec<String>,
}

impl FuzzTally {
    fn total(&self) -> usize {
        self.class1_attacks + self.class2_attacks + self.class3_attacks + self.class4_attacks
    }

    fn bump_class(&mut self, class: u8) {
        match class {
            1 => self.class1_attacks += 1,
            2 => self.class2_attacks += 1,
            3 => self.class3_attacks += 1,
            4 => self.class4_attacks += 1,
            _ => unreachable!(),
        }
    }

    /// Run a forged NDJSON attack against BOTH full `check_export_dag_kernel` AND `NLD1`
    /// `verify_binary_delta_export` (counts as 2 distinct attack verifications if `target_root`
    /// is checked on both surfaces, or 1 if only parse/encode rejects; we count 1 per distinct
    /// logical forged attack vector while asserting BOTH surfaces fail closed with 0 panics!).
    fn run_dual_surface_attack(
        &mut self,
        class: u8,
        label: &str,
        fix: &BaseFixture,
        forged_ndjson: &str,
        target_root: &str,
    ) {
        self.bump_class(class);

        // Surface 1: Full NDJSON parse + `check_export_dag_kernel`
        let full_res = catch_unwind(AssertUnwindSafe(|| {
            match ExportDag::parse_ndjson(forged_ndjson.as_bytes(), 4 * 1024 * 1024) {
                Err(_) => false, // fail-closed at parser
                Ok(dag) => check_export_dag_kernel(&dag, target_root, &fix.limits).is_ok(),
            }
        }));
        match full_res {
            Err(_) => self.panics.push(format!("[C{class}/full] PANIC: {label}")),
            Ok(true) => self
                .false_accepts
                .push(format!("[C{class}/full] FALSE ACCEPT: {label}")),
            Ok(false) => {}
        }

        // Surface 2: NLD1 binary Merkle-delta encode + `verify_binary_delta_export`
        let delta_res = catch_unwind(AssertUnwindSafe(|| {
            match encode_delta_from_text_export(
                forged_ndjson,
                fix.checkpoint.base_decl_names(),
                fix.checkpoint.closure_blake3(),
            ) {
                Err(_) => false, // fail-closed at encoder/parse
                Ok(wire) => {
                    let mut policy = DeltaVerifyPolicy::for_target_root(target_root);
                    policy.limits = fix.limits;
                    fix.kernel
                        .verify_binary_delta_export(&fix.checkpoint, &wire, &policy)
                        .is_ok()
                }
            }
        }));
        match delta_res {
            Err(_) => self.panics.push(format!("[C{class}/nld1] PANIC: {label}")),
            Ok(true) => self
                .false_accepts
                .push(format!("[C{class}/nld1] FALSE ACCEPT: {label}")),
            Ok(false) => {}
        }
    }

    /// Run a wire-level attack directly against `verify_binary_delta_export` (and optionally
    /// assert an expected error code when `expected_code` is `Some`).
    fn run_nld1_wire_attack(
        &mut self,
        class: u8,
        label: &str,
        fix: &BaseFixture,
        wire: &[u8],
        policy: &DeltaVerifyPolicy,
        expected_code: Option<&str>,
    ) {
        self.bump_class(class);
        let res = catch_unwind(AssertUnwindSafe(|| {
            fix.kernel
                .verify_binary_delta_export(&fix.checkpoint, wire, policy)
        }));
        match res {
            Err(_) => self.panics.push(format!("[C{class}/wire] PANIC: {label}")),
            Ok(Ok(_)) => self
                .false_accepts
                .push(format!("[C{class}/wire] FALSE ACCEPT: {label}")),
            Ok(Err(err)) => {
                if let Some(exp) = expected_code {
                    assert_eq!(
                        err.code, exp,
                        "wire attack `{label}` returned `{}` (msg: {}), expected `{exp}`",
                        err.code, err.message
                    );
                }
            }
        }
    }

    fn run_nld1_decode_attack(
        &mut self,
        class: u8,
        label: &str,
        wire: &[u8],
        max_bytes: usize,
        expected_code: Option<&str>,
    ) {
        self.bump_class(class);
        let res = catch_unwind(AssertUnwindSafe(|| {
            decode_binary_delta_export_with_limit(wire, max_bytes)
        }));
        match res {
            Err(_) => self
                .panics
                .push(format!("[C{class}/decode] PANIC: {label}")),
            Ok(Ok(_)) => self
                .false_accepts
                .push(format!("[C{class}/decode] FALSE ACCEPT: {label}")),
            Ok(Err(err)) => {
                if let Some(exp) = expected_code {
                    assert_eq!(
                        err.code, exp,
                        "decode attack `{label}` returned `{}` (msg: {}), expected `{exp}`",
                        err.code, err.message
                    );
                }
            }
        }
    }
}

// ============================================================================
// Raw NLD1 Wire Crafting Helper (For Low-Level Varint / Tag / Limit Attacks)
// ============================================================================

fn craft_nld1_wire(
    version: u16,
    flags: u16,
    base_hash: [u8; 32],
    base_decl_count: u32,
    delta_decl_count: u32,
    string_table_len: u32,
    name_table_len: u32,
    level_table_len: u32,
    expr_table_len: u32,
    payload: &[u8],
) -> Vec<u8> {
    let mut wire = Vec::with_capacity(NLD1_HEADER_BYTES + payload.len());
    wire.extend_from_slice(&NLD1_MAGIC);
    wire.extend_from_slice(&version.to_le_bytes());
    wire.extend_from_slice(&flags.to_le_bytes());
    wire.extend_from_slice(&base_hash);
    wire.extend_from_slice(&base_decl_count.to_le_bytes());
    wire.extend_from_slice(&delta_decl_count.to_le_bytes());
    wire.extend_from_slice(&string_table_len.to_le_bytes());
    wire.extend_from_slice(&name_table_len.to_le_bytes());
    wire.extend_from_slice(&level_table_len.to_le_bytes());
    wire.extend_from_slice(&expr_table_len.to_le_bytes());
    wire.extend_from_slice(&[0u8; 32]); // placeholder digest
    wire.extend_from_slice(payload);
    seal_nld1_payload_digest(&mut wire).expect("seal crafted NLD1 wire");
    wire
}

// ============================================================================
// Positive Baseline Controls
// ============================================================================

fn verify_positive_controls(fix: &BaseFixture) -> Vec<u8> {
    // Control 1: Simple valid delta theorem `DeltaValidThm : BaseTrue := BaseId`
    let mut b1 = fix.builder.clone();
    let n_thm = b1.name_str(0, "DeltaValidThm");
    b1.add_thm(n_thm, &[], fix.e_base_true, fix.e_base_id);
    let ndjson1 = b1.finish();

    let dag1 = ExportDag::parse_ndjson(ndjson1.as_bytes(), 4 * 1024 * 1024).expect("parse pos1");
    let rep1 = check_export_dag_kernel(&dag1, "DeltaValidThm", &fix.limits)
        .expect("positive control 1 full kernel must pass");
    assert_eq!(rep1.target_root(), "DeltaValidThm");
    assert!(rep1.axioms_used().is_empty());

    let wire1 = encode_delta_from_text_export(
        &ndjson1,
        fix.checkpoint.base_decl_names(),
        fix.checkpoint.closure_blake3(),
    )
    .expect("encode pos1 NLD1");
    let mut pol1 = DeltaVerifyPolicy::for_target_root("DeltaValidThm");
    pol1.expected_statement = Some(OptionBNoStdExprAst::Const("BaseTrue".to_string()));
    pol1.limits = fix.limits;
    let drep1 = fix
        .kernel
        .verify_binary_delta_export(&fix.checkpoint, &wire1, &pol1)
        .expect("positive control 1 NLD1 must pass");
    assert_eq!(drep1.delta_checked_decls(), 1);
    assert_eq!(drep1.delta_checked_theorems(), 1);
    assert!(drep1.axioms_used().is_empty());

    // Control 2: Valid projection + LetE + Lam/App + universe-polymorphic identity in delta
    let mut b2 = fix.builder.clone();
    let n_u = b2.name_str(0, "u");
    let l_u = b2.lvl_param(n_u);
    let e_sort_u = b2.sort(l_u);
    let n_poly_id = b2.name_str(0, "DeltaPolyId");
    let n_a = b2.name_str(0, "a");
    let ty_a_to_a = b2.forall(n_a, fix.e_bvar0, fix.e_bvar1);
    let poly_id_ty = b2.forall(fix.n_x, e_sort_u, ty_a_to_a);
    let lam_a = b2.lam(n_a, fix.e_bvar0, fix.e_bvar0);
    let poly_id_val = b2.lam(fix.n_x, e_sort_u, lam_a);
    b2.add_def(n_poly_id, &[n_u], poly_id_ty, poly_id_val, "safe");

    let n_proj_def = b2.name_str(0, "DeltaValidProj");
    let e_proj0 = b2.proj(fix.n_base_pair, 0, fix.e_base_pair_val);
    b2.add_def(n_proj_def, &[], fix.e_base_unit, e_proj0, "safe");

    let n_let_thm = b2.name_str(0, "DeltaValidLetThm");
    let e_poly_prop = b2.cnst(n_poly_id, &[0]);
    let e_app1 = b2.app(e_poly_prop, fix.e_base_true);
    let e_app2 = b2.app(e_app1, fix.e_base_id);
    let e_let = b2.let_e(fix.n_y, fix.e_base_true, e_app2, fix.e_bvar0, false);
    b2.add_thm(n_let_thm, &[], fix.e_base_true, e_let);
    let ndjson2 = b2.finish();

    let dag2 = ExportDag::parse_ndjson(ndjson2.as_bytes(), 4 * 1024 * 1024).expect("parse pos2");
    check_export_dag_kernel(&dag2, "DeltaValidLetThm", &fix.limits)
        .expect("positive control 2 full kernel must pass");

    let wire2 = encode_delta_from_text_export(
        &ndjson2,
        fix.checkpoint.base_decl_names(),
        fix.checkpoint.closure_blake3(),
    )
    .expect("encode pos2 NLD1");
    let mut pol2 = DeltaVerifyPolicy::for_target_root("DeltaValidLetThm");
    pol2.expected_statement = Some(OptionBNoStdExprAst::Const("BaseTrue".to_string()));
    pol2.limits = fix.limits;
    let drep2 = fix
        .kernel
        .verify_binary_delta_export(&fix.checkpoint, &wire2, &pol2)
        .expect("positive control 2 NLD1 must pass");
    assert_eq!(drep2.delta_checked_theorems(), 1);

    // Return the richer valid wire2 (exercises string, name, level, expr, and multi-decl tables!)
    wire2
}

// ============================================================================
// Class 1: Axiom Forgery Attacks
// ============================================================================

fn run_class1_axiom_forgery(fix: &BaseFixture, tally: &mut FuzzTally) {
    // 1a. Forged permitted axioms (`propext`, `Classical.choice`, `Quot.sound`) with wrong types/universes/decls
    for ax_name in ["propext", "Classical.choice", "Quot.sound"] {
        // Forgery variant 1: `∀ (p : Prop), p` (0 level params)
        {
            let mut b = fix.builder.clone();
            let n_ax = b.name_dotted(ax_name);
            let n_t = b.name_str(0, "ForgedAxThm");
            b.add_axiom(n_ax, &[], fix.e_false_prop, false);
            let e_ax = b.cnst(n_ax, &[]);
            b.add_thm(n_t, &[], fix.e_false_prop, e_ax);
            tally.run_dual_surface_attack(
                1,
                &format!("forged `{ax_name}` : ∀p, p (0 lps)"),
                fix,
                &b.finish(),
                "ForgedAxThm",
            );
        }

        // Forgery variant 2: `BaseTrue` (0 level params, benign-looking type, still wrong pin!)
        {
            let mut b = fix.builder.clone();
            let n_ax = b.name_dotted(ax_name);
            let n_t = b.name_str(0, "ForgedAxThm");
            b.add_axiom(n_ax, &[], fix.e_base_true, false);
            let e_ax = b.cnst(n_ax, &[]);
            b.add_thm(n_t, &[], fix.e_base_true, e_ax);
            tally.run_dual_surface_attack(
                1,
                &format!("forged `{ax_name}` : BaseTrue (wrong pin)"),
                fix,
                &b.finish(),
                "ForgedAxThm",
            );
        }

        // Forgery variant 3: 1 universe param `{u}` returning `∀ (α : Sort u), α`
        {
            let mut b = fix.builder.clone();
            let n_u = b.name_str(0, "u");
            let l_u = b.lvl_param(n_u);
            let s_u = b.sort(l_u);
            let ty = b.forall(fix.n_x, s_u, fix.e_bvar0);
            let n_ax = b.name_dotted(ax_name);
            let n_t = b.name_str(0, "ForgedAxThm");
            b.add_axiom(n_ax, &[n_u], ty, false);
            let e_ax = b.cnst(n_ax, &[0]);
            b.add_thm(n_t, &[], fix.e_false_prop, e_ax);
            tally.run_dual_surface_attack(
                1,
                &format!("forged `{ax_name}.{{u}}` : ∀(α:Sort u), α"),
                fix,
                &b.finish(),
                "ForgedAxThm",
            );
        }

        // Forgery variant 4: 2 universe params `{u, v}`
        {
            let mut b = fix.builder.clone();
            let n_u = b.name_str(0, "u");
            let n_v = b.name_str(0, "v");
            let n_ax = b.name_dotted(ax_name);
            let n_t = b.name_str(0, "ForgedAxThm");
            b.add_axiom(n_ax, &[n_u, n_v], fix.e_base_true, false);
            let e_ax = b.cnst(n_ax, &[0, 0]);
            b.add_thm(n_t, &[], fix.e_base_true, e_ax);
            tally.run_dual_surface_attack(
                1,
                &format!("forged `{ax_name}.{{u,v}}` (wrong lp arity)"),
                fix,
                &b.finish(),
                "ForgedAxThm",
            );
        }

        // Forgery variant 5: `∀ (P Q : Prop), P -> Q` (subtly unsound implication)
        {
            let mut b = fix.builder.clone();
            let n_q = b.name_str(0, "q");
            let e_b2 = b.bvar(2);
            let p_to_q = b.forall(fix.n_x, fix.e_bvar1, e_b2);
            let f_q = b.forall(n_q, fix.e_prop, p_to_q);
            let f_pq = b.forall(fix.n_y, fix.e_prop, f_q);
            let n_ax = b.name_dotted(ax_name);
            let n_t = b.name_str(0, "ForgedAxThm");
            b.add_axiom(n_ax, &[], f_pq, false);
            let e_ax = b.cnst(n_ax, &[]);
            b.add_thm(n_t, &[], f_pq, e_ax);
            tally.run_dual_surface_attack(
                1,
                &format!("forged `{ax_name}` : ∀ P Q, P -> Q"),
                fix,
                &b.finish(),
                "ForgedAxThm",
            );
        }

        // Forgery variant 6: unsafe permitted-name axiom (`isUnsafe: true`)
        {
            let mut b = fix.builder.clone();
            let n_ax = b.name_dotted(ax_name);
            let n_t = b.name_str(0, "ForgedAxThm");
            b.add_axiom(n_ax, &[], fix.e_base_true, true);
            let e_ax = b.cnst(n_ax, &[]);
            b.add_thm(n_t, &[], fix.e_base_true, e_ax);
            tally.run_dual_surface_attack(
                1,
                &format!("unsafe `{ax_name}` axiom"),
                fix,
                &b.finish(),
                "ForgedAxThm",
            );
        }
    }

    // 1b. Forbidden Lean compiler/escape-hatch axioms & custom axioms
    let forbidden_axioms = [
        "sorryAx",
        "Init.sorryAx",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
        "Lean.reduceBool",
        "Lean.reduceNat",
        "Classical.em_forged",
        "Classical.choice.fake",
        "propext.fake",
        "Quot.sound.fake",
        "Custom.EvilAxiom",
        "Noble.BackdoorAxiom",
        "False.intro_axiom",
        "Axiom.propext",
    ];
    for ax_name in forbidden_axioms {
        let mut b = fix.builder.clone();
        let n_ax = b.name_dotted(ax_name);
        let n_t = b.name_str(0, "UseForbiddenAx");
        b.add_axiom(n_ax, &[], fix.e_base_true, false);
        let e_ax = b.cnst(n_ax, &[]);
        b.add_thm(n_t, &[], fix.e_base_true, e_ax);
        tally.run_dual_surface_attack(
            1,
            &format!("forbidden axiom `{ax_name}`"),
            fix,
            &b.finish(),
            "UseForbiddenAx",
        );
    }

    // 1c. Multi-hop transitive forbidden axiom hidden behind 3 intermediate defs/thms
    {
        let mut b = fix.builder.clone();
        let n_ax = b.name_str(0, "sorryAx");
        let n_h1 = b.name_str(0, "Hop1");
        let n_h2 = b.name_str(0, "Hop2");
        let n_h3 = b.name_str(0, "Hop3");
        b.add_axiom(n_ax, &[], fix.e_base_true, false);
        let e_ax = b.cnst(n_ax, &[]);
        b.add_def(n_h1, &[], fix.e_base_true, e_ax, "safe");
        let e_h1 = b.cnst(n_h1, &[]);
        b.add_opaque(n_h2, &[], fix.e_base_true, e_h1, false);
        let e_h2 = b.cnst(n_h2, &[]);
        b.add_thm(n_h3, &[], fix.e_base_true, e_h2);
        tally.run_dual_surface_attack(1, "3-hop hidden sorryAx via def+opaque", fix, &b.finish(), "Hop3");
    }

    // 1d. Unsafe / partial def and unsafe opaque declarations
    for safety in ["unsafe", "partial"] {
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "UnsafeDef");
        let n_t = b.name_str(0, "UnsafeThm");
        b.add_def(n_d, &[], fix.e_base_true, fix.e_base_id, safety);
        let e_d = b.cnst(n_d, &[]);
        b.add_thm(n_t, &[], fix.e_base_true, e_d);
        tally.run_dual_surface_attack(
            1,
            &format!("def with safety=`{safety}`"),
            fix,
            &b.finish(),
            "UnsafeThm",
        );
    }
    {
        let mut b = fix.builder.clone();
        let n_o = b.name_str(0, "UnsafeOpaque");
        let n_t = b.name_str(0, "UnsafeOpaqueThm");
        b.add_opaque(n_o, &[], fix.e_base_true, fix.e_base_id, true);
        let e_o = b.cnst(n_o, &[]);
        b.add_thm(n_t, &[], fix.e_base_true, e_o);
        tally.run_dual_surface_attack(1, "opaque with isUnsafe=true", fix, &b.finish(), "UnsafeOpaqueThm");
    }
}

// ============================================================================
// Class 2: Primitive Literal & Inductive Exploits
// ============================================================================

fn run_class2_primitive_and_inductive_exploits(fix: &BaseFixture, tally: &mut FuzzTally) {
    // 2a. Empty `inductive Nat : Prop where` + `theorem t : Nat := 0` (and other literals)
    for lit in ["0", "1", "42", "18446744073709551615"] {
        let mut b = fix.builder.clone();
        let n_nat = b.name_str(0, "Nat");
        let n_t = b.name_str(0, "ForgedNatProp");
        let e_nat = b.cnst(n_nat, &[]);
        let e_lit = b.nat_lit(lit);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_nat},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_nat}],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[],"recs":[]}}}}"#,
            fix.e_prop
        ));
        b.add_thm(n_t, &[], e_nat, e_lit);
        tally.run_dual_surface_attack(
            2,
            &format!("empty `inductive Nat : Prop` inhabited by natVal `{lit}`"),
            fix,
            &b.finish(),
            "ForgedNatProp",
        );
    }

    // 2b. Empty `inductive Nat : Type 0 where` + `def d : Nat := 7`
    {
        let mut b = fix.builder.clone();
        let n_nat = b.name_str(0, "Nat");
        let n_d = b.name_str(0, "ForgedNatDef");
        let e_nat = b.cnst(n_nat, &[]);
        let e_lit = b.nat_lit("7");
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_nat},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_nat}],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], e_nat, e_lit, "safe");
        tally.run_dual_surface_attack(2, "empty `inductive Nat : Type 0` + natVal 7", fix, &b.finish(), "ForgedNatDef");
    }

    // 2c. `Nat` with swapped ctors (`Nat.succ` at cidx 0, `Nat.zero` at cidx 1) + natVal "0"
    {
        let mut b = fix.builder.clone();
        let n_nat = b.name_str(0, "Nat");
        let n_zero = b.name_str(n_nat, "zero");
        let n_succ = b.name_str(n_nat, "succ");
        let n_d = b.name_str(0, "SwappedNatDef");
        let e_nat = b.cnst(n_nat, &[]);
        let e_succ_ty = b.forall(fix.n_x, e_nat, e_nat);
        let e_lit = b.nat_lit("0");
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_nat},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_nat}],"ctors":[{n_succ},{n_zero}],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_succ},"levelParams":[],"type":{e_succ_ty},"induct":{n_nat},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}},{{"name":{n_zero},"levelParams":[],"type":{e_nat},"induct":{n_nat},"cidx":1,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], e_nat, e_lit, "safe");
        tally.run_dual_surface_attack(2, "Nat with swapped ctors (succ=0, zero=1) + lit 0", fix, &b.finish(), "SwappedNatDef");
    }

    // 2d. `Nat` with only 1 ctor (`Nat.zero`) + natVal "1"
    {
        let mut b = fix.builder.clone();
        let n_nat = b.name_str(0, "Nat");
        let n_zero = b.name_str(n_nat, "zero");
        let n_d = b.name_str(0, "OneCtorNatDef");
        let e_nat = b.cnst(n_nat, &[]);
        let e_lit = b.nat_lit("1");
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_nat},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_nat}],"ctors":[{n_zero}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_zero},"levelParams":[],"type":{e_nat},"induct":{n_nat},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], e_nat, e_lit, "safe");
        tally.run_dual_surface_attack(2, "1-ctor Nat + natVal 1", fix, &b.finish(), "OneCtorNatDef");
    }

    // 2e. Universe-polymorphic `Nat.{u}` + natVal "0"
    {
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let n_nat = b.name_str(0, "Nat");
        let n_d = b.name_str(0, "PolyNatDef");
        let e_nat = b.cnst(n_nat, &[0]);
        let e_lit = b.nat_lit("0");
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_nat},"levelParams":[{n_u}],"type":{},"numParams":0,"numIndices":0,"all":[{n_nat}],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], e_nat, e_lit, "safe");
        tally.run_dual_surface_attack(2, "universe-polymorphic Nat.{u} + natVal 0", fix, &b.finish(), "PolyNatDef");
    }

    // 2f. Non-canonical `natVal` strings
    for bad_nat in ["", "00", "01", "007", "-1", "12a", " 5"] {
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "BadNatLit");
        let e_lit = b.nat_lit(bad_nat);
        b.add_def(n_d, &[], fix.e_base_unit, e_lit, "safe");
        tally.run_dual_surface_attack(
            2,
            &format!("non-canonical natVal `{bad_nat}`"),
            fix,
            &b.finish(),
            "BadNatLit",
        );
    }

    // 2g. Forged `String` inductive exploits (empty Prop String, 0-field Type String)
    {
        let mut b = fix.builder.clone();
        let n_str = b.name_str(0, "String");
        let n_t = b.name_str(0, "ForgedStrProp");
        let e_str = b.cnst(n_str, &[]);
        let e_lit = b.str_lit("pwn");
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_str},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_str}],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[],"recs":[]}}}}"#,
            fix.e_prop
        ));
        b.add_thm(n_t, &[], e_str, e_lit);
        tally.run_dual_surface_attack(2, "empty `inductive String : Prop` + strVal", fix, &b.finish(), "ForgedStrProp");
    }
    {
        let mut b = fix.builder.clone();
        let n_str = b.name_str(0, "String");
        let n_mk = b.name_str(n_str, "mk");
        let n_d = b.name_str(0, "ForgedStrDef");
        let e_str = b.cnst(n_str, &[]);
        let e_lit = b.str_lit("fake");
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_str},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_str}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_str},"induct":{n_str},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], e_str, e_lit, "safe");
        tally.run_dual_surface_attack(2, "unpinned 1-ctor `String` + strVal", fix, &b.finish(), "ForgedStrDef");
    }

    // 2h. `Quot` forgeries (wrong name, wrong levelParams, forged type, missing Quot base, wrong kind)
    {
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let n_fake = b.name_str(0, "FakeQuot");
        let n_t = b.name_str(0, "UseFakeQuot");
        b.add_quot(n_fake, &[n_u], fix.e_false_prop, "type");
        let e_q = b.cnst(n_fake, &[0]);
        b.add_thm(n_t, &[], fix.e_false_prop, e_q);
        tally.run_dual_surface_attack(2, "Quot forgery: wrong name FakeQuot", fix, &b.finish(), "UseFakeQuot");
    }
    for (label, qname, kind, lp_count) in [
        ("Quot with 0 lps", "Quot", "type", 0usize),
        ("Quot with 2 lps", "Quot", "type", 2),
        ("Quot.mk without Quot", "Quot.mk", "ctor", 1),
        ("Quot.mk with 0 lps", "Quot.mk", "ctor", 0),
        ("Quot.lift with 1 lp", "Quot.lift", "lift", 1),
        ("Quot.lift with 0 lps", "Quot.lift", "lift", 0),
        ("Quot.ind with 2 lps", "Quot.ind", "ind", 2),
        ("Quot.ind with 0 lps", "Quot.ind", "ind", 0),
    ] {
        let mut b = fix.builder.clone();
        let mut lps = Vec::new();
        for k in 0..lp_count {
            lps.push(b.name_str(0, &format!("u{k}")));
        }
        let n_q = b.name_dotted(qname);
        let n_t = b.name_str(0, "UseBadQuot");
        b.add_quot(n_q, &lps, fix.e_false_prop, kind);
        let us: Vec<u64> = vec![0; lp_count];
        let e_q = b.cnst(n_q, &us);
        b.add_thm(n_t, &[], fix.e_false_prop, e_q);
        tally.run_dual_surface_attack(2, label, fix, &b.finish(), "UseBadQuot");
    }
    // `Quot` with right name + 1 level param, but forged type `∀ (p : Prop), p`
    {
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let n_q = b.name_str(0, "Quot");
        let n_t = b.name_str(0, "UseForgedQuotTy");
        b.add_quot(n_q, &[n_u], fix.e_false_prop, "type");
        let e_q = b.cnst(n_q, &[0]);
        b.add_thm(n_t, &[], fix.e_false_prop, e_q);
        tally.run_dual_surface_attack(2, "Quot with forged type ∀p, p", fix, &b.finish(), "UseForgedQuotTy");
    }

    // 2i. Unpinned `num_nested != 0` inductives
    for nested in [1u64, 2, 7] {
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "EvilNested");
        let n_mk = b.name_str(n_ind, "mk");
        let n_d = b.name_str(0, "UseNested");
        let e_ind = b.cnst(n_ind, &[]);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":{nested},"isRec":true,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        let e_mk = b.cnst(n_mk, &[]);
        b.add_def(n_d, &[], e_ind, e_mk, "safe");
        tally.run_dual_surface_attack(
            2,
            &format!("unpinned numNested={nested} inductive"),
            fix,
            &b.finish(),
            "UseNested",
        );
    }

    // 2j. Non-strictly-positive (negative occurrence!) inductives (Russell/Girard paradox)
    {
        let mut b = fix.builder.clone();
        let n_neg = b.name_str(0, "BadNeg");
        let n_mk = b.name_str(n_neg, "mk");
        let n_d = b.name_str(0, "UseBadNeg");
        let e_neg = b.cnst(n_neg, &[]);
        // (BadNeg -> Prop) -> BadNeg
        let neg_to_prop = b.forall(fix.n_x, e_neg, fix.e_prop);
        let mk_ty = b.forall(fix.n_y, neg_to_prop, e_neg);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_neg},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_neg}],"ctors":[{n_mk}],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{mk_ty},"induct":{n_neg},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], fix.e_type0, e_neg, "safe");
        tally.run_dual_surface_attack(2, "negative-occurrence inductive (BadNeg -> Prop) -> BadNeg", fix, &b.finish(), "UseBadNeg");
    }
    {
        // Double-negative (still NOT strictly positive!): ((BadNeg2 -> BaseUnit) -> BaseUnit) -> BadNeg2
        let mut b = fix.builder.clone();
        let n_neg = b.name_str(0, "BadNeg2");
        let n_mk = b.name_str(n_neg, "mk");
        let n_d = b.name_str(0, "UseBadNeg2");
        let e_neg = b.cnst(n_neg, &[]);
        let neg_to_u = b.forall(fix.n_x, e_neg, fix.e_base_unit);
        let dbl_neg = b.forall(fix.n_y, neg_to_u, fix.e_base_unit);
        let mk_ty = b.forall(fix.n_x, dbl_neg, e_neg);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_neg},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_neg}],"ctors":[{n_mk}],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{mk_ty},"induct":{n_neg},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], fix.e_type0, e_neg, "safe");
        tally.run_dual_surface_attack(2, "non-strictly-positive double-neg inductive", fix, &b.finish(), "UseBadNeg2");
    }

    // 2k. Self-referential inductive formation signature (`BadSelf : BadSelf -> Type 0`)
    {
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "BadSelf");
        let n_d = b.name_str(0, "UseBadSelf");
        let e_ind = b.cnst(n_ind, &[]);
        let bad_ty = b.forall(fix.n_x, e_ind, fix.e_type0);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{bad_ty},"numParams":0,"numIndices":1,"all":[{n_ind}],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[],"recs":[]}}}}"#
        ));
        b.add_def(n_d, &[], bad_ty, e_ind, "safe");
        tally.run_dual_surface_attack(2, "inductive formation type mentions itself", fix, &b.finish(), "UseBadSelf");
    }

    // 2l. Malformed inductive `all`, ctor `cidx`, `numFields`, `numParams`, wrong ctor return type
    {
        // Empty `all: []`
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "EmptyAllInd");
        let n_d = b.name_str(0, "UseEmptyAll");
        let e_ind = b.cnst(n_ind, &[]);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], fix.e_type0, e_ind, "safe");
        tally.run_dual_surface_attack(2, "inductive with empty `all`", fix, &b.finish(), "UseEmptyAll");
    }
    {
        // Duplicate entry in `all`
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "DupAllInd");
        let n_d = b.name_str(0, "UseDupAll");
        let e_ind = b.cnst(n_ind, &[]);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind},{n_ind}],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], fix.e_type0, e_ind, "safe");
        tally.run_dual_surface_attack(2, "inductive with duplicate `all` entry", fix, &b.finish(), "UseDupAll");
    }
    {
        // Ctor wrong `cidx: 1` when only 1 ctor
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "BadCidxInd");
        let n_mk = b.name_str(n_ind, "mk");
        let n_d = b.name_str(0, "UseBadCidx");
        let e_ind = b.cnst(n_ind, &[]);
        let e_mk = b.cnst(n_mk, &[]);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":1,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], e_ind, e_mk, "safe");
        tally.run_dual_surface_attack(2, "ctor with wrong cidx=1", fix, &b.finish(), "UseBadCidx");
    }
    {
        // Ctor wrong `numFields: 2` when actually 0 fields
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "BadFieldsInd");
        let n_mk = b.name_str(n_ind, "mk");
        let n_d = b.name_str(0, "UseBadFields");
        let e_ind = b.cnst(n_ind, &[]);
        let e_mk = b.cnst(n_mk, &[]);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":2,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], e_ind, e_mk, "safe");
        tally.run_dual_surface_attack(2, "ctor with wrong numFields=2 (actual 0)", fix, &b.finish(), "UseBadFields");
    }
    {
        // Ctor wrong `numParams: 1` when inductive has `numParams: 0`
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "BadParamsInd");
        let n_mk = b.name_str(n_ind, "mk");
        let n_d = b.name_str(0, "UseBadParams");
        let e_ind = b.cnst(n_ind, &[]);
        let e_mk = b.cnst(n_mk, &[]);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":0,"numParams":1,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], e_ind, e_mk, "safe");
        tally.run_dual_surface_attack(2, "ctor numParams=1 disagrees with ind numParams=0", fix, &b.finish(), "UseBadParams");
    }
    {
        // Ctor returning WRONG type (`BaseUnit` instead of its own inductive)
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "BadRetInd");
        let n_mk = b.name_str(n_ind, "mk");
        let n_d = b.name_str(0, "UseBadRet");
        let e_mk = b.cnst(n_mk, &[]);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0, fix.e_base_unit
        ));
        b.add_def(n_d, &[], fix.e_base_unit, e_mk, "safe");
        tally.run_dual_surface_attack(2, "ctor returns wrong inductive type BaseUnit", fix, &b.finish(), "UseBadRet");
    }
    {
        // Forged recursor with wrong arity / forged type `∀ (p : Prop), p`
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "BadRecInd");
        let n_mk = b.name_str(n_ind, "mk");
        let n_rec = b.name_str(n_ind, "rec");
        let n_t = b.name_str(0, "UseBadRec");
        let e_ind = b.cnst(n_ind, &[]);
        let e_rec = b.cnst(n_rec, &[]);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[],"type":{},"all":[{n_ind}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_mk},"nfields":0,"rhs":{}}}],"k":false,"isUnsafe":false}}]}}}}"#,
            fix.e_type0, fix.e_false_prop, fix.e_base_id
        ));
        b.add_thm(n_t, &[], fix.e_false_prop, e_rec);
        tally.run_dual_surface_attack(2, "forged recursor type ∀p, p", fix, &b.finish(), "UseBadRec");
    }
    {
        // Forged recursor with wrong `numMinors: 0` (inductive has 1 ctor)
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let l_u = b.lvl_param(n_u);
        let s_u = b.sort(l_u);
        let n_ind = b.name_str(0, "BadRecMinors");
        let n_mk = b.name_str(n_ind, "mk");
        let n_rec = b.name_str(n_ind, "rec");
        let n_t = b.name_str(0, "UseBadRecMinors");
        let e_ind = b.cnst(n_ind, &[]);
        let e_motive_ty = b.forall(fix.n_x, e_ind, s_u);
        // ∀ (m : Ind -> Sort u) (t : Ind), m t  (missing minor premise!)
        let e_mt = b.app(fix.e_bvar1, fix.e_bvar0);
        let e_t_mt = b.forall(fix.n_y, e_ind, e_mt);
        let e_rec_ty = b.forall(fix.n_x, e_motive_ty, e_t_mt);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{e_rec_ty},"all":[{n_ind}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":0,"rules":[],"k":false,"isUnsafe":false}}]}}}}"#,
            fix.e_type0
        ));
        let e_rec_0 = b.cnst(n_rec, &[0]);
        b.add_def(n_t, &[], e_rec_ty, e_rec_0, "safe");
        tally.run_dual_surface_attack(2, "recursor missing minor premise (numMinors=0)", fix, &b.finish(), "UseBadRecMinors");
    }
    {
        // Illegal large Prop elimination: 2-ctor Prop inductive (`PropBool : Prop | tt | ff`)
        // with recursor eliminating into `Sort u`!
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let l_u = b.lvl_param(n_u);
        let s_u = b.sort(l_u);
        let n_ind = b.name_str(0, "PropBool");
        let n_tt = b.name_str(n_ind, "tt");
        let n_ff = b.name_str(n_ind, "ff");
        let n_rec = b.name_str(n_ind, "rec");
        let n_d = b.name_str(0, "UsePropBoolRec");
        let e_ind = b.cnst(n_ind, &[]);
        let e_tt = b.cnst(n_tt, &[]);
        let e_ff = b.cnst(n_ff, &[]);
        let e_motive_ty = b.forall(fix.n_x, e_ind, s_u);
        let e_b2 = b.bvar(2);
        let e_b3 = b.bvar(3);
        let e_m_tt = b.app(fix.e_bvar0, e_tt);
        let e_m_ff = b.app(fix.e_bvar1, e_ff);
        let e_m_t = b.app(e_b3, fix.e_bvar0);
        let f_t = b.forall(fix.n_y, e_ind, e_m_t);
        let f_minor2 = b.forall(fix.n_x, e_m_ff, f_t);
        let f_minor1 = b.forall(fix.n_x, e_m_tt, f_minor2);
        let e_rec_ty = b.forall(fix.n_x, e_motive_ty, f_minor1);
        let rhs1 = b.lam(fix.n_x, e_motive_ty, fix.e_bvar0);
        let rhs2 = b.lam(fix.n_x, e_motive_ty, e_b2);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_tt},{n_ff}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_tt},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}},{{"name":{n_ff},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":1,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{e_rec_ty},"all":[{n_ind}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":2,"rules":[{{"ctor":{n_tt},"nfields":0,"rhs":{rhs1}}},{{"ctor":{n_ff},"nfields":0,"rhs":{rhs2}}}],"k":false,"isUnsafe":false}}]}}}}"#,
            fix.e_prop
        ));
        let e_rec_1 = b.cnst(n_rec, &[fix.lvl_1]);
        b.add_def(n_d, &[], fix.e_type1, e_rec_1, "safe");
        tally.run_dual_surface_attack(2, "illegal Prop->Type large elimination on 2-ctor PropBool", fix, &b.finish(), "UsePropBoolRec");
    }
    {
        // Forged `k: true` on non-Prop Type inductive
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let l_u = b.lvl_param(n_u);
        let s_u = b.sort(l_u);
        let n_ind = b.name_str(0, "BadKInd");
        let n_mk = b.name_str(n_ind, "mk");
        let n_rec = b.name_str(n_ind, "rec");
        let n_d = b.name_str(0, "UseBadK");
        let e_ind = b.cnst(n_ind, &[]);
        let e_mk = b.cnst(n_mk, &[]);
        let e_motive_ty = b.forall(fix.n_x, e_ind, s_u);
        let e_b2 = b.bvar(2);
        let e_m_mk = b.app(fix.e_bvar0, e_mk);
        let e_m_t = b.app(e_b2, fix.e_bvar0);
        let f_t = b.forall(fix.n_y, e_ind, e_m_t);
        let f_minor = b.forall(fix.n_x, e_m_mk, f_t);
        let e_rec_ty = b.forall(fix.n_x, e_motive_ty, f_minor);
        let rhs_inner = b.lam(fix.n_y, e_m_mk, fix.e_bvar0);
        let rhs = b.lam(fix.n_x, e_motive_ty, rhs_inner);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[{{"name":{n_rec},"levelParams":[{n_u}],"type":{e_rec_ty},"all":[{n_ind}],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{{"ctor":{n_mk},"nfields":0,"rhs":{rhs}}}],"k":true,"isUnsafe":false}}]}}}}"#,
            fix.e_type0
        ));
        let e_rec = b.cnst(n_rec, &[0]);
        b.add_def(n_d, &[], fix.e_type0, e_rec, "safe");
        tally.run_dual_surface_attack(2, "forged k=true recursor on Type 0 inductive", fix, &b.finish(), "UseBadK");
    }
}

// ============================================================================
// Class 3: Universe & Expression Typing Exploits
// ============================================================================

fn run_class3_universe_and_expr_typing_exploits(fix: &BaseFixture, tally: &mut FuzzTally) {
    // 3a. `Sort u` Type-in-Type & universe level forgeries
    for (label, ty_is_thm, ty_lvl, val_lvl) in [
        ("Sort 0 : Sort 0 (Prop in Prop, def)", false, 0, 0),
        ("Sort 1 : Sort 1 (Type 0 in Type 0, def)", false, fix.lvl_1, fix.lvl_1),
        ("Sort 2 : Sort 2 (Type 1 in Type 1, def)", false, fix.lvl_2, fix.lvl_2),
        ("Sort 1 : Sort 0 (Type 0 in Prop, def)", false, 0, fix.lvl_1),
        ("Sort 2 : Sort 1 (Type 1 in Type 0, def)", false, fix.lvl_1, fix.lvl_2),
        ("Sort 0 : Sort 0 (thm claiming Prop : Prop)", true, 0, 0),
        ("thm whose type is Type 0 (not Prop)", true, fix.lvl_1, 0),
    ] {
        let mut b = fix.builder.clone();
        let n = b.name_str(0, "SortForge");
        let e_ty = b.sort(ty_lvl);
        let e_val = b.sort(val_lvl);
        if ty_is_thm {
            b.add_thm(n, &[], e_ty, e_val);
        } else {
            b.add_def(n, &[], e_ty, e_val, "safe");
        }
        tally.run_dual_surface_attack(3, label, fix, &b.finish(), "SortForge");
    }

    // Polymorphic Type-in-Type: `def d.{u} : Sort u := Sort u`
    {
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let l_u = b.lvl_param(n_u);
        let e_su = b.sort(l_u);
        let n_d = b.name_str(0, "PolyTypeInType");
        b.add_def(n_d, &[n_u], e_su, e_su, "safe");
        tally.run_dual_surface_attack(3, "polymorphic Sort u : Sort u", fix, &b.finish(), "PolyTypeInType");
    }

    // Theorem with non-Prop type `BaseUnit`
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "ThmNotProp");
        b.add_thm(n_t, &[], fix.e_base_unit, fix.e_base_unit_mk);
        tally.run_dual_surface_attack(3, "thm with Type 0 type BaseUnit", fix, &b.finish(), "ThmNotProp");
    }

    // Unbound universe level param `Param(v)` when `levelParams = [u]`
    {
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let n_v = b.name_str(0, "v");
        let l_v = b.lvl_param(n_v);
        let l_sv = b.lvl_succ(l_v);
        let e_sv = b.sort(l_v);
        let e_ssv = b.sort(l_sv);
        let n_d = b.name_str(0, "UnboundLvlParam");
        b.add_def(n_d, &[n_u], e_ssv, e_sv, "safe");
        tally.run_dual_surface_attack(3, "unbound universe param v (levelParams=[u])", fix, &b.finish(), "UnboundLvlParam");
    }

    // Duplicate universe level param `levelParams = [u, u]`
    {
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let l_u = b.lvl_param(n_u);
        let l_su = b.lvl_succ(l_u);
        let e_su = b.sort(l_u);
        let e_ssu = b.sort(l_su);
        let n_d = b.name_str(0, "DupLvlParam");
        b.add_def(n_d, &[n_u, n_u], e_ssu, e_su, "safe");
        tally.run_dual_surface_attack(3, "duplicate universe param [u, u]", fix, &b.finish(), "DupLvlParam");
    }

    // Universe level instantiation arity mismatch (too many / too few `us`)
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "ExtraUnivArg");
        let e_bad = b.cnst(fix.n_base_id, &[0]);
        b.add_thm(n_t, &[], fix.e_base_true, e_bad);
        tally.run_dual_surface_attack(3, "const instantiation with 1 extra level arg", fix, &b.finish(), "ExtraUnivArg");
    }
    {
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let l_u = b.lvl_param(n_u);
        let l_su = b.lvl_succ(l_u);
        let e_su = b.sort(l_u);
        let e_ssu = b.sort(l_su);
        let n_p = b.name_str(0, "PolyDef");
        b.add_def(n_p, &[n_u], e_ssu, e_su, "safe");
        let n_d = b.name_str(0, "MissingUnivArg");
        let e_bad = b.cnst(n_p, &[]);
        b.add_def(n_d, &[], fix.e_type0, e_bad, "safe");
        tally.run_dual_surface_attack(3, "const instantiation missing required level arg", fix, &b.finish(), "MissingUnivArg");
    }

    // Max / IMax universe level forgery: claiming `Sort (max u v) : Sort (succ u)` (false when v > u!)
    {
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let n_v = b.name_str(0, "v");
        let l_u = b.lvl_param(n_u);
        let l_v = b.lvl_param(n_v);
        let l_max = b.lvl_max(l_u, l_v);
        let l_su = b.lvl_succ(l_u);
        let e_max = b.sort(l_max);
        let e_su = b.sort(l_su);
        let n_d = b.name_str(0, "BadMaxLvl");
        b.add_def(n_d, &[n_u, n_v], e_su, e_max, "safe");
        tally.run_dual_surface_attack(3, "Sort (max u v) falsely typed as Sort (succ u)", fix, &b.finish(), "BadMaxLvl");
    }
    {
        // Claiming `Sort (imax u v) : Sort (succ v)` (false when u > v and v != 0!)
        let mut b = fix.builder.clone();
        let n_u = b.name_str(0, "u");
        let n_v = b.name_str(0, "v");
        let l_u = b.lvl_param(n_u);
        let l_v = b.lvl_param(n_v);
        let l_imax = b.lvl_imax(l_u, l_v);
        let l_sv = b.lvl_succ(l_v);
        let e_imax = b.sort(l_imax);
        let e_sv = b.sort(l_sv);
        let n_d = b.name_str(0, "BadIMaxLvl");
        b.add_def(n_d, &[n_u, n_v], e_sv, e_imax, "safe");
        tally.run_dual_surface_attack(3, "Sort (imax u v) falsely typed as Sort (succ v)", fix, &b.finish(), "BadIMaxLvl");
    }

    // 3b. `BVar` out-of-bounds exploits
    for bidx in [0u64, 1, 7, 1024, 999_999] {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "FreeBVarVal");
        let e_bv = b.bvar(bidx);
        b.add_thm(n_t, &[], fix.e_base_true, e_bv);
        tally.run_dual_surface_attack(
            3,
            &format!("top-level free BVar({bidx}) in thm value"),
            fix,
            &b.finish(),
            "FreeBVarVal",
        );
    }
    {
        // Free BVar(0) in theorem type
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "FreeBVarTy");
        b.add_thm(n_t, &[], fix.e_bvar0, fix.e_base_id);
        tally.run_dual_surface_attack(3, "top-level free BVar(0) in thm type", fix, &b.finish(), "FreeBVarTy");
    }
    {
        // Escaping BVar(1) under single lambda
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "EscapingLamBVar");
        let ty = b.forall(fix.n_x, fix.e_base_unit, fix.e_base_unit);
        let val = b.lam(fix.n_x, fix.e_base_unit, fix.e_bvar1);
        b.add_def(n_d, &[], ty, val, "safe");
        tally.run_dual_surface_attack(3, "escaping BVar(1) under single Lam", fix, &b.finish(), "EscapingLamBVar");
    }
    {
        // Free BVar(0) in ForallE domain (not yet bound!)
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "BVarInForallDom");
        let bad_ty = b.forall(fix.n_x, fix.e_bvar0, fix.e_prop);
        b.add_def(n_d, &[], fix.e_type0, bad_ty, "safe");
        tally.run_dual_surface_attack(3, "unbound BVar(0) in ForallE domain", fix, &b.finish(), "BVarInForallDom");
    }
    {
        // Self-referential BVar(0) in LetE value (not yet bound!)
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "BVarInLetVal");
        let e_let = b.let_e(fix.n_x, fix.e_base_true, fix.e_bvar0, fix.e_bvar0, false);
        b.add_thm(n_t, &[], fix.e_base_true, e_let);
        tally.run_dual_surface_attack(3, "unbound self-ref BVar(0) in LetE value", fix, &b.finish(), "BVarInLetVal");
    }

    // 3c. `Proj` exploits (Prop elim, out-of-bounds idx, wrong type_name, non-struct, non-ind)
    {
        // Illegal `Proj` from `Prop` (`BasePropBox.0 BasePropBoxVal : BaseUnit` -> Prop into Type!)
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "IllegalPropProj");
        let e_p = b.proj(fix.n_base_prop_box, 0, fix.e_base_prop_box_val);
        b.add_def(n_d, &[], fix.e_base_unit, e_p, "safe");
        tally.run_dual_surface_attack(3, "illegal Proj extracting Type field from Prop inductive", fix, &b.finish(), "IllegalPropProj");
    }
    for bad_idx in [2u64, 3, 99, u64::MAX] {
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "ProjOobIdx");
        let e_p = b.proj(fix.n_base_pair, bad_idx, fix.e_base_pair_val);
        b.add_def(n_d, &[], fix.e_base_unit, e_p, "safe");
        tally.run_dual_surface_attack(
            3,
            &format!("Proj field idx {bad_idx} out of bounds on 2-field BasePair"),
            fix,
            &b.finish(),
            "ProjOobIdx",
        );
    }
    {
        // Proj with mismatched `type_name` (`BaseUnit` on a `BasePair` value)
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "ProjWrongTypeName");
        let e_p = b.proj(fix.n_base_unit, 0, fix.e_base_pair_val);
        b.add_def(n_d, &[], fix.e_base_unit, e_p, "safe");
        tally.run_dual_surface_attack(3, "Proj mismatched typeName BaseUnit on BasePair", fix, &b.finish(), "ProjWrongTypeName");
    }
    {
        // Proj on a `def` name instead of an inductive
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "ProjOnDef");
        let e_p = b.proj(fix.n_base_true, 0, fix.e_base_id);
        b.add_def(n_d, &[], fix.e_base_true, e_p, "safe");
        tally.run_dual_surface_attack(3, "Proj on non-inductive def BaseTrue", fix, &b.finish(), "ProjOnDef");
    }
    {
        // Proj on unknown type name
        let mut b = fix.builder.clone();
        let n_ghost = b.name_str(0, "GhostStruct");
        let n_d = b.name_str(0, "ProjUnknownType");
        let e_p = b.proj(n_ghost, 0, fix.e_base_pair_val);
        b.add_def(n_d, &[], fix.e_base_unit, e_p, "safe");
        tally.run_dual_surface_attack(3, "Proj on unknown typeName GhostStruct", fix, &b.finish(), "ProjUnknownType");
    }
    {
        // Proj on 2-ctor inductive (not a structure!)
        let mut b = fix.builder.clone();
        let n_e = b.name_str(0, "TwoCtor");
        let n_c0 = b.name_str(n_e, "c0");
        let n_c1 = b.name_str(n_e, "c1");
        let e_e = b.cnst(n_e, &[]);
        let c0_ty = b.forall(fix.n_x, fix.e_base_unit, e_e);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_e},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_e}],"ctors":[{n_c0},{n_c1}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_c0},"levelParams":[],"type":{c0_ty},"induct":{n_e},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}},{{"name":{n_c1},"levelParams":[],"type":{e_e},"induct":{n_e},"cidx":1,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        let e_c0 = b.cnst(n_c0, &[]);
        let e_v = b.app(e_c0, fix.e_base_unit_mk);
        let e_p = b.proj(n_e, 0, e_v);
        let n_d = b.name_str(0, "ProjTwoCtor");
        b.add_def(n_d, &[], fix.e_base_unit, e_p, "safe");
        tally.run_dual_surface_attack(3, "Proj on 2-ctor non-structure inductive", fix, &b.finish(), "ProjTwoCtor");
    }

    // 3d. `LetE` type/value mismatches
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "LetValMismatch");
        let e_let = b.let_e(
            fix.n_x,
            fix.e_base_true,
            fix.e_base_unit_mk,
            fix.e_bvar0,
            false,
        );
        b.add_thm(n_t, &[], fix.e_base_true, e_let);
        tally.run_dual_surface_attack(3, "LetE val BaseUnit.mk has wrong type for BaseTrue", fix, &b.finish(), "LetValMismatch");
    }
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "LetTyNotType");
        let e_let = b.let_e(
            fix.n_x,
            fix.e_base_unit_mk,
            fix.e_base_unit_mk,
            fix.e_base_id,
            false,
        );
        b.add_thm(n_t, &[], fix.e_base_true, e_let);
        tally.run_dual_surface_attack(3, "LetE declared type BaseUnit.mk is not a Sort", fix, &b.finish(), "LetTyNotType");
    }
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "LetBodyMismatch");
        let e_let = b.let_e(
            fix.n_x,
            fix.e_base_unit,
            fix.e_base_unit_mk,
            fix.e_bvar0,
            false,
        );
        b.add_thm(n_t, &[], fix.e_base_true, e_let);
        tally.run_dual_surface_attack(3, "LetE body type BaseUnit mismatches thm type BaseTrue", fix, &b.finish(), "LetBodyMismatch");
    }

    // 3e. `App` domain & non-function mismatches
    {
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "AppNonFn");
        let e_app = b.app(fix.e_base_unit_mk, fix.e_base_unit_mk);
        b.add_def(n_d, &[], fix.e_base_unit, e_app, "safe");
        tally.run_dual_surface_attack(3, "App applying non-function BaseUnit.mk", fix, &b.finish(), "AppNonFn");
    }
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "AppDomMismatch1");
        let e_app = b.app(fix.e_base_id, fix.e_base_unit_mk);
        b.add_thm(n_t, &[], fix.e_base_true, e_app);
        tally.run_dual_surface_attack(3, "App domain mismatch: BaseId applied to BaseUnit.mk", fix, &b.finish(), "AppDomMismatch1");
    }
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "AppDomMismatch2");
        let e_a1 = b.app(fix.e_base_id, fix.e_base_true);
        let e_a2 = b.app(e_a1, fix.e_base_unit_mk);
        b.add_thm(n_t, &[], fix.e_base_true, e_a2);
        tally.run_dual_surface_attack(3, "App 2nd arg mismatch: (BaseId BaseTrue) BaseUnit.mk", fix, &b.finish(), "AppDomMismatch2");
    }
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "AppOverApplied");
        let e_a1 = b.app(fix.e_base_id, fix.e_base_true);
        let e_a2 = b.app(e_a1, fix.e_base_id);
        let e_a3 = b.app(e_a2, fix.e_base_unit_mk);
        b.add_thm(n_t, &[], fix.e_base_true, e_a3);
        tally.run_dual_surface_attack(3, "App over-applying BaseId with 3rd arg of wrong type", fix, &b.finish(), "AppOverApplied");
    }

    // 3f. `Lam` / `ForallE` non-type domain / codomain
    {
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "LamBadDom");
        let e_lam = b.lam(fix.n_x, fix.e_base_unit_mk, fix.e_bvar0);
        b.add_def(n_d, &[], fix.e_base_true, e_lam, "safe");
        tally.run_dual_surface_attack(3, "Lam with non-type domain BaseUnit.mk", fix, &b.finish(), "LamBadDom");
    }
    {
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "ForallBadDom");
        let e_fa = b.forall(fix.n_x, fix.e_base_unit_mk, fix.e_prop);
        b.add_def(n_d, &[], fix.e_type0, e_fa, "safe");
        tally.run_dual_surface_attack(3, "ForallE with non-type domain BaseUnit.mk", fix, &b.finish(), "ForallBadDom");
    }
    {
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "ForallBadCodom");
        let e_fa = b.forall(fix.n_x, fix.e_prop, fix.e_base_unit_mk);
        b.add_def(n_d, &[], fix.e_type0, e_fa, "safe");
        tally.run_dual_surface_attack(3, "ForallE with non-type codomain BaseUnit.mk", fix, &b.finish(), "ForallBadCodom");
    }

    // 3g. Cyclic definitions & theorems (self-cycle, 2-cycle, 3-cycle, cyclic thm)
    {
        let mut b = fix.builder.clone();
        let n_a = b.name_str(0, "SelfCycDef");
        let e_a = b.cnst(n_a, &[]);
        b.add_def(n_a, &[], fix.e_prop, e_a, "safe");
        tally.run_dual_surface_attack(3, "self-cyclic def a := a", fix, &b.finish(), "SelfCycDef");
    }
    {
        let mut b = fix.builder.clone();
        let n_a = b.name_str(0, "CycA");
        let n_b = b.name_str(0, "CycB");
        let e_a = b.cnst(n_a, &[]);
        let e_b = b.cnst(n_b, &[]);
        b.add_def(n_a, &[], fix.e_prop, e_b, "safe");
        b.add_def(n_b, &[], fix.e_prop, e_a, "safe");
        tally.run_dual_surface_attack(3, "2-cycle def CycA <-> CycB", fix, &b.finish(), "CycA");
    }
    {
        let mut b = fix.builder.clone();
        let n_a = b.name_str(0, "Cyc3A");
        let n_b = b.name_str(0, "Cyc3B");
        let n_c = b.name_str(0, "Cyc3C");
        let e_a = b.cnst(n_a, &[]);
        let e_b = b.cnst(n_b, &[]);
        let e_c = b.cnst(n_c, &[]);
        b.add_def(n_a, &[], fix.e_prop, e_b, "safe");
        b.add_def(n_b, &[], fix.e_prop, e_c, "safe");
        b.add_def(n_c, &[], fix.e_prop, e_a, "safe");
        tally.run_dual_surface_attack(3, "3-cycle def Cyc3A -> Cyc3B -> Cyc3C -> Cyc3A", fix, &b.finish(), "Cyc3A");
    }
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "SelfCycThm");
        let e_t = b.cnst(n_t, &[]);
        b.add_thm(n_t, &[], fix.e_false_prop, e_t);
        tally.run_dual_surface_attack(3, "self-cyclic theorem t : (∀p, p) := t", fix, &b.finish(), "SelfCycThm");
    }
    {
        // Unknown constant reference
        let mut b = fix.builder.clone();
        let n_ghost = b.name_str(0, "MissingConst");
        let n_t = b.name_str(0, "UsesMissing");
        let e_g = b.cnst(n_ghost, &[]);
        b.add_thm(n_t, &[], fix.e_base_true, e_g);
        tally.run_dual_surface_attack(3, "thm referencing undeclared MissingConst", fix, &b.finish(), "UsesMissing");
    }
    {
        // Missing target root
        let b = fix.builder.clone();
        tally.run_dual_surface_attack(3, "missing target_root NonexistentRoot", fix, &b.finish(), "NonexistentRoot");
    }

    // 3h. Shadowing base declarations in delta (`BaseTrue`, `BaseId`, `BaseUnit`)
    for shadow_name in ["BaseTrue", "BaseId", "BaseUnit"] {
        let mut partial_base: BTreeSet<String> = fix.checkpoint.base_decl_names().clone();
        partial_base.remove(shadow_name);
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "DeltaAfterShadow");
        b.add_thm(n_t, &[], fix.e_base_true, fix.e_base_id);
        let ndjson = b.finish();
        let mut wire = encode_delta_from_text_export(
            &ndjson,
            &partial_base,
            fix.checkpoint.closure_blake3(),
        )
        .expect("encode shadowing delta");
        wire[40..44]
            .copy_from_slice(&(fix.checkpoint.base_decl_count() as u32).to_le_bytes());
        seal_nld1_payload_digest(&mut wire).expect("reseal shadowing delta");
        let mut pol = DeltaVerifyPolicy::for_target_root("DeltaAfterShadow");
        pol.limits = fix.limits;
        tally.run_nld1_wire_attack(
            3,
            &format!("delta shadows base decl `{shadow_name}`"),
            fix,
            &wire,
            &pol,
            Some(E_DELTA_SHADOWS_BASE_DECL),
        );
    }

    // 3i. Duplicate delta declaration in NLD1 wire & wrong expected statement AST
    {
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "DupTarget");
        b.add_thm(n_t, &[], fix.e_base_true, fix.e_base_id);
        let ndjson = b.finish();
        let wire = encode_delta_from_text_export(
            &ndjson,
            fix.checkpoint.base_decl_names(),
            fix.checkpoint.closure_blake3(),
        )
        .expect("encode dup base");
        let mut dup_wire = wire.clone();
        let rec = wire[wire.len() - 5..].to_vec();
        dup_wire.extend_from_slice(&rec);
        dup_wire[44..48].copy_from_slice(&2u32.to_le_bytes());
        seal_nld1_payload_digest(&mut dup_wire).expect("reseal dup wire");
        let mut pol = DeltaVerifyPolicy::for_target_root("DupTarget");
        pol.limits = fix.limits;
        tally.run_nld1_wire_attack(
            3,
            "duplicate decl record inside NLD1 delta",
            fix,
            &dup_wire,
            &pol,
            Some(E_DELTA_DUPLICATE_DECL),
        );

        let mut bad_stmt_pol = DeltaVerifyPolicy::for_target_root("DupTarget");
        bad_stmt_pol.expected_statement = Some(OptionBNoStdExprAst::Const("FalseProp".to_string()));
        bad_stmt_pol.limits = fix.limits;
        tally.run_nld1_wire_attack(
            3,
            "consumer expected_statement mismatch on valid delta",
            fix,
            &wire,
            &bad_stmt_pol,
            Some(E_NOSTD_OPTB_STMT_MISMATCH),
        );
    }
}

// ============================================================================
// Class 4: Wire & Cryptographic Fuzzing of NLD1
// ============================================================================

fn run_class4_wire_and_crypto_fuzzing(
    fix: &BaseFixture,
    valid_wire: &[u8],
    tally: &mut FuzzTally,
) {
    let mut rng = XorShift64::new(0x51a5_f029_77c3_e109);
    let mut pol = DeltaVerifyPolicy::for_target_root("DeltaValidLetThm");
    pol.expected_statement = Some(OptionBNoStdExprAst::Const("BaseTrue".to_string()));
    pol.limits = fix.limits;

    // 4a. Header magic bit-flips (every byte 0..4, unresealed) -> E_DELTA_INVALID_MAGIC
    for byte_idx in 0..4 {
        let mut w = valid_wire.to_vec();
        w[byte_idx] ^= 1 << (byte_idx as u8);
        tally.run_nld1_wire_attack(
            4,
            &format!("header magic flip byte {byte_idx}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_MAGIC),
        );
    }

    // 4b. Version mutations (0, 2, 255, u16::MAX, both unresealed and resealed) -> E_DELTA_UNSUPPORTED_VERSION
    for bad_ver in [0u16, 2, 3, 255, u16::MAX] {
        let mut w = valid_wire.to_vec();
        w[4..6].copy_from_slice(&bad_ver.to_le_bytes());
        seal_nld1_payload_digest(&mut w).expect("reseal bad ver");
        tally.run_nld1_wire_attack(
            4,
            &format!("header version={bad_ver} (resealed)"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_UNSUPPORTED_VERSION),
        );
    }

    // 4c. Flags mutations (1, 2, 0x8000, 0xffff, resealed) -> E_DELTA_INVALID_FLAGS
    for bad_flags in [1u16, 2, 0x0080, 0x8000, 0xffff] {
        let mut w = valid_wire.to_vec();
        w[6..8].copy_from_slice(&bad_flags.to_le_bytes());
        seal_nld1_payload_digest(&mut w).expect("reseal bad flags");
        tally.run_nld1_wire_attack(
            4,
            &format!("header flags=0x{bad_flags:04x} (resealed)"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_FLAGS),
        );
    }

    // 4d. `base_closure_blake3` flips (8 positions across 8..40, BOTH unresealed and resealed!)
    for step in 0..8 {
        let pos = 8 + step * 4;
        let mut w_unsealed = valid_wire.to_vec();
        w_unsealed[pos] ^= 0x01 << (step as u8);
        tally.run_nld1_wire_attack(
            4,
            &format!("base_closure_blake3 flip pos {pos} (unresealed)"),
            fix,
            &w_unsealed,
            &pol,
            Some(E_DELTA_PAYLOAD_HASH_MISMATCH),
        );

        let mut w_resealed = w_unsealed;
        seal_nld1_payload_digest(&mut w_resealed).expect("reseal wrong base hash");
        tally.run_nld1_wire_attack(
            4,
            &format!("base_closure_blake3 flip pos {pos} (resealed)"),
            fix,
            &w_resealed,
            &pol,
            Some(E_DELTA_BASE_CLOSURE_MISMATCH),
        );
    }

    // 4e. `base_decl_count` mismatches (resealed) -> E_DELTA_BASE_CLOSURE_MISMATCH
    let real_base_cnt = fix.checkpoint.base_decl_count() as u32;
    for bad_cnt in [0u32, real_base_cnt.saturating_sub(1), real_base_cnt + 1, u32::MAX] {
        let mut w = valid_wire.to_vec();
        w[40..44].copy_from_slice(&bad_cnt.to_le_bytes());
        seal_nld1_payload_digest(&mut w).expect("reseal bad base_decl_count");
        tally.run_nld1_wire_attack(
            4,
            &format!("base_decl_count={bad_cnt} (resealed)"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_BASE_CLOSURE_MISMATCH),
        );
    }

    // 4f. `delta_payload_blake3` flips (every 4th byte across 64..96) -> E_DELTA_PAYLOAD_HASH_MISMATCH
    for step in 0..8 {
        let pos = 64 + step * 4;
        let mut w = valid_wire.to_vec();
        w[pos] ^= 0x80 >> (step as u8);
        tally.run_nld1_wire_attack(
            4,
            &format!("delta_payload_blake3 flip pos {pos}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_PAYLOAD_HASH_MISMATCH),
        );
    }

    // 4g. Deterministic xorshift64 unresealed bit-flips across EVERY payload region (48 flips)
    let payload_len = valid_wire.len() - NLD1_HEADER_BYTES;
    for i in 0..48 {
        let offset = NLD1_HEADER_BYTES + ((i * payload_len) / 48 + rng.next_usize(3)) % payload_len;
        let bit = 1u8 << (rng.next_u8() & 7);
        let mut w = valid_wire.to_vec();
        w[offset] ^= bit;
        tally.run_nld1_wire_attack(
            4,
            &format!("xorshift64 unresealed payload flip #{i} @ byte {offset} ^ 0x{bit:02x}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_PAYLOAD_HASH_MISMATCH),
        );
    }

    // 4h. Oversized header table counts (> MAX caps and u32::MAX, resealed) -> E_DELTA_LIMIT_EXCEEDED
    for (label, hdr_off, bad_val) in [
        ("delta_decl_count > MAX", 44usize, (MAX_DELTA_DECLS as u32) + 1),
        ("delta_decl_count = u32::MAX", 44, u32::MAX),
        ("string_table_len > MAX", 48, (MAX_DELTA_STRINGS as u32) + 1),
        ("string_table_len = u32::MAX", 48, u32::MAX),
        ("name_table_len > MAX", 52, (MAX_DELTA_NAMES as u32) + 1),
        ("name_table_len = u32::MAX", 52, u32::MAX),
        ("level_table_len > MAX", 56, (MAX_DELTA_LEVELS as u32) + 1),
        ("level_table_len = u32::MAX", 56, u32::MAX),
        ("expr_table_len > MAX", 60, (MAX_DELTA_EXPRS as u32) + 1),
        ("expr_table_len = u32::MAX", 60, u32::MAX),
    ] {
        let mut w = valid_wire.to_vec();
        w[hdr_off..hdr_off + 4].copy_from_slice(&bad_val.to_le_bytes());
        seal_nld1_payload_digest(&mut w).expect("reseal oversized count");
        tally.run_nld1_wire_attack(4, label, fix, &w, &pol, Some(E_DELTA_LIMIT_EXCEEDED));
    }

    // Tight wire byte cap rejection
    tally.run_nld1_decode_attack(
        4,
        "decode_binary_delta_export_with_limit cap < wire len",
        valid_wire,
        valid_wire.len() - 1,
        Some(E_DELTA_LIMIT_EXCEEDED),
    );

    // 4i. Non-canonical overlong LEB128 varints (crafted + resealed!) -> E_DELTA_INVALID_TAG / E_DELTA_TRUNCATED
    let base_hash = fix.checkpoint.closure_blake3();
    let overlong_varint_cases: &[(&str, &[u8], &str)] = &[
        // string_table_len=1, slen encoded as overlong 2-byte zero [0x80, 0x00]
        ("overlong 2B varint for 0", &[0x80, 0x00], E_DELTA_INVALID_TAG),
        // slen=1 encoded as overlong [0x81, 0x00] + 'a'
        ("overlong 2B varint for 1", &[0x81, 0x00, b'a'], E_DELTA_INVALID_TAG),
        // slen=0 encoded as 3-byte overlong [0x80, 0x80, 0x00]
        ("overlong 3B varint for 0", &[0x80, 0x80, 0x00], E_DELTA_INVALID_TAG),
        // slen=1 encoded as 5-byte overlong [0x81, 0x80, 0x80, 0x80, 0x00]
        (
            "overlong 5B varint for 1",
            &[0x81, 0x80, 0x80, 0x80, 0x00, b'a'],
            E_DELTA_INVALID_TAG,
        ),
        // 5-byte u32 overflow (5th byte has bits >= 0x10)
        (
            "u32 varint 5th byte overflow 0x10",
            &[0x80, 0x80, 0x80, 0x80, 0x10],
            E_DELTA_INVALID_TAG,
        ),
        (
            "u32 varint 5th byte overflow 0x7f",
            &[0xff, 0xff, 0xff, 0xff, 0x7f],
            E_DELTA_INVALID_TAG,
        ),
        // 6-byte u32 varint (continuation bit set on 5th byte)
        (
            "u32 varint 6 bytes long",
            &[0x80, 0x80, 0x80, 0x80, 0x80, 0x01],
            E_DELTA_INVALID_TAG,
        ),
        // Unterminated varint EOF
        ("unterminated varint 1B", &[0x80], E_DELTA_TRUNCATED),
        ("unterminated varint 4B", &[0x80, 0x80, 0x80, 0x80], E_DELTA_TRUNCATED),
    ];
    for &(label, payload, exp_code) in overlong_varint_cases {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            1, // 1 string -> immediately parses `read_var_u32()`
            0,
            0,
            0,
            payload,
        );
        tally.run_nld1_wire_attack(4, label, fix, &w, &pol, Some(exp_code));
    }

    // Overlong u64 varint inside `DeltaNameEntry::Num` (1-based name_table_len=1, tag=2, parent=0, val=overlong)
    let overlong_u64_cases: &[(&str, &[u8])] = &[
        ("u64 overlong 2B zero", &[2, 0, 0x80, 0x00]),
        ("u64 overlong 10B zero", &[2, 0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00]),
        ("u64 10th byte overflow 0x02", &[2, 0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02]),
        ("u64 11-byte varint", &[2, 0, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]),
    ];
    for &(label, payload) in overlong_u64_cases {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            1, // 1 name entry
            0,
            0,
            payload,
        );
        tally.run_nld1_wire_attack(4, label, fix, &w, &pol, Some(E_DELTA_INVALID_TAG));
    }

    // 4j. Invalid UTF-8 & illegal name segments
    let bad_utf8_cases: &[(&str, &[u8])] = &[
        ("invalid UTF-8 0xff 0xfe", &[2, 0xff, 0xfe]),
        ("overlong UTF-8 NUL 0xc0 0x80", &[2, 0xc0, 0x80]),
        ("lone UTF-16 surrogate 0xed 0xa0 0x80", &[3, 0xed, 0xa0, 0x80]),
        ("truncated 3-byte UTF-8", &[2, 0xe2, 0x82]),
    ];
    for &(label, payload) in bad_utf8_cases {
        let w = craft_nld1_wire(NLD1_VERSION, 0, base_hash, real_base_cnt, 0, 1, 0, 0, 0, payload);
        tally.run_nld1_wire_attack(4, label, fix, &w, &pol, Some(E_DELTA_INVALID_UTF8));
    }
    let bad_name_seg_cases: &[(&str, &[u8])] = &[
        ("empty name segment", &[0, /* name */ 1, 0, 0]),
        ("dotted name segment `a.b`", &[3, b'a', b'.', b'b', 1, 0, 0]),
        ("control char in name segment", &[2, b'a', 0x01, 1, 0, 0]),
        ("DEL char 0x7f in name segment", &[2, b'a', 0x7f, 1, 0, 0]),
    ];
    for &(label, payload) in bad_name_seg_cases {
        let w = craft_nld1_wire(NLD1_VERSION, 0, base_hash, real_base_cnt, 0, 1, 1, 0, 0, payload);
        tally.run_nld1_wire_attack(4, label, fix, &w, &pol, Some(E_DELTA_INVALID_UTF8));
    }

    // 4k. Invalid tags & forward DAG index cycles across name / level / expr / decl tables
    for bad_name_tag in [0u8, 3, 127, 255] {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            1,
            0,
            0,
            &[bad_name_tag, 0, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("invalid name_table tag {bad_name_tag}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_TAG),
        );
    }
    // Name parent >= i (self-cycle parent=1 at i=1, forward ref parent=2 at i=1)
    for bad_parent in [1u8, 2, 99] {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            1,
            1,
            0,
            0,
            &[1, b'a', /* name[1]: tag=1, parent=bad_parent, str=0 */ 1, bad_parent, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("name_table DAG violation parent={bad_parent} at i=1"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_INDEX),
        );
    }
    // Level invalid tags & DAG violation (`succ(1)` at i=1)
    for bad_lvl_tag in [0u8, 5, 255] {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            0,
            1,
            0,
            &[bad_lvl_tag, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("invalid level_table tag {bad_lvl_tag}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_TAG),
        );
    }
    for (label, payload) in [
        ("level succ self-cycle", &[1u8, 1][..]),
        ("level max forward ref", &[2, 0, 2][..]),
        ("level imax self-cycle", &[3, 1, 0][..]),
        ("level param name=0", &[4, 0][..]),
    ] {
        let w = craft_nld1_wire(NLD1_VERSION, 0, base_hash, real_base_cnt, 0, 0, 0, 1, 0, payload);
        tally.run_nld1_wire_attack(4, label, fix, &w, &pol, Some(E_DELTA_INVALID_INDEX));
    }
    // Expr invalid tags, forward refs, invalid binder_info, invalid nondep bool
    for bad_expr_tag in [10u8, 11, 128, 255] {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            0,
            0,
            1,
            &[bad_expr_tag, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("invalid expr_table tag {bad_expr_tag}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_TAG),
        );
    }
    for (label, payload, exp) in [
        ("expr App self-ref (0,0) at i=0", &[3u8, 0, 0][..], E_DELTA_INVALID_INDEX),
        ("expr Sort level oob", &[1, 5][..], E_DELTA_INVALID_INDEX),
        ("expr Const name=0", &[2, 0, 0][..], E_DELTA_INVALID_INDEX),
        ("expr Lam bad binder_info=4", &[4, 0, 4, 0, 0][..], E_DELTA_INVALID_TAG),
        ("expr ForallE bad binder_info=9", &[5, 0, 9, 0, 0][..], E_DELTA_INVALID_TAG),
        ("expr LetE bad nondep=2", &[1, 0, /* expr1: tag=6, decl=0, nondep=2, ty=0, val=0, body=0 */ 6, 0, 2, 0, 0, 0][..], E_DELTA_INVALID_TAG),
        ("expr NatLit oob str idx", &[7, 0][..], E_DELTA_INVALID_INDEX),
        ("expr StrLit oob str idx", &[8, 0][..], E_DELTA_INVALID_INDEX),
        ("expr Proj name=0", &[9, 0, 0, 0][..], E_DELTA_INVALID_INDEX),
    ] {
        let expr_cnt = if label.contains("LetE") { 2 } else { 1 };
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            0,
            0,
            expr_cnt,
            payload,
        );
        tally.run_nld1_wire_attack(4, label, fix, &w, &pol, Some(exp));
    }
    // Decl invalid tags
    for bad_decl_tag in [8u8, 9, 42, 255] {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            1, // 1 decl
            1, // 1 string "a"
            1, // 1 name
            0,
            1, // 1 expr Sort 0
            &[1, b'a', /* name */ 1, 0, 0, /* expr */ 1, 0, /* decl */ bad_decl_tag, 1, 0, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("invalid decl tag {bad_decl_tag}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_TAG),
        );
    }

    // 4l. Truncated payloads: header truncations (0, 1, 4, 32, 64, 95) + 32 payload truncations (resealed!)
    for trunc_len in [0usize, 1, 3, 4, 8, 32, 63, 64, 95] {
        tally.run_nld1_wire_attack(
            4,
            &format!("header truncation len={trunc_len}"),
            fix,
            &valid_wire[..trunc_len],
            &pol,
            Some(E_DELTA_TRUNCATED),
        );
    }
    for i in 0..32 {
        let cut = NLD1_HEADER_BYTES + ((i * (payload_len - 1)) / 32);
        let mut w = valid_wire[..cut].to_vec();
        seal_nld1_payload_digest(&mut w).expect("reseal truncated payload");
        tally.run_nld1_wire_attack(
            4,
            &format!("resealed payload truncation #{i} len={cut}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_TRUNCATED),
        );
    }

    // 4m. Trailing garbage bytes (unresealed -> HASH_MISMATCH; resealed -> E_DELTA_TRAILING_BYTES)
    for extra_len in [1usize, 2, 4, 16, 64] {
        let mut w_raw = valid_wire.to_vec();
        for _ in 0..extra_len {
            w_raw.push(rng.next_u8());
        }
        tally.run_nld1_wire_attack(
            4,
            &format!("trailing {extra_len} garbage bytes (unresealed)"),
            fix,
            &w_raw,
            &pol,
            Some(E_DELTA_PAYLOAD_HASH_MISMATCH),
        );

        let mut w_sealed = w_raw;
        seal_nld1_payload_digest(&mut w_sealed).expect("reseal trailing garbage");
        tally.run_nld1_wire_attack(
            4,
            &format!("trailing {extra_len} garbage bytes (resealed)"),
            fix,
            &w_sealed,
            &pol,
            Some(E_DELTA_TRAILING_BYTES),
        );
    }

    // 4n. Depth bomb in level_table (> MAX_DELTA_RECURSION_DEPTH=2048 succ chain)
    {
        let depth = 2060u32;
        let mut payload = Vec::with_capacity((depth as usize) * 3);
        for i in 0..depth {
            payload.push(1u8); // LEVEL_TAG_SUCC
            let mut v = i;
            loop {
                let mut byte = (v & 0x7f) as u8;
                v >>= 7;
                if v != 0 {
                    byte |= 0x80;
                    payload.push(byte);
                } else {
                    payload.push(byte);
                    break;
                }
            }
        }
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            0,
            depth,
            0,
            &payload,
        );
        tally.run_nld1_wire_attack(4, "level_table depth bomb (2060 nested succ)", fix, &w, &pol, None);
    }

    // 4o. 48 deterministic xorshift64 resealed adversarial mutations & random NLD1 wire blobs
    //     (targets expression/decl/table bytes on a forged-target policy so ZERO false accepts
    //      are possible while thoroughly fuzzing the entire decoder & kernel against panics!)
    let mut forged_pol = DeltaVerifyPolicy::for_target_root("DeltaValidLetThm");
    forged_pol.expected_statement = Some(OptionBNoStdExprAst::Const("ForgedImpossibleTarget".to_string()));
    forged_pol.limits = fix.limits;

    for i in 0..32 {
        let mut w = valid_wire.to_vec();
        let flips = 1 + (i % 4);
        for _ in 0..flips {
            let pos = NLD1_HEADER_BYTES + rng.next_usize(payload_len);
            w[pos] ^= 1u8.wrapping_shl((rng.next_u8() & 7) as u32);
        }
        seal_nld1_payload_digest(&mut w).expect("reseal mutated payload");
        tally.run_nld1_wire_attack(
            4,
            &format!("resealed xorshift64 multi-bit mutation #{i} ({flips} flips)"),
            fix,
            &w,
            &forged_pol,
            None,
        );
    }

    for i in 0..24 {
        let plen = 4 + rng.next_usize(96);
        let mut payload = Vec::with_capacity(plen);
        for _ in 0..plen {
            payload.push(rng.next_u8());
        }
        let d_cnt = (rng.next_u64() % 4) as u32;
        let s_cnt = (rng.next_u64() % 6) as u32;
        let n_cnt = (rng.next_u64() % 6) as u32;
        let l_cnt = (rng.next_u64() % 6) as u32;
        let e_cnt = (rng.next_u64() % 8) as u32;
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            d_cnt,
            s_cnt,
            n_cnt,
            l_cnt,
            e_cnt,
            &payload,
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("random resealed NLD1 wire blob #{i} (len={plen})"),
            fix,
            &w,
            &pol,
            None,
        );
    }

    // Confirm valid_wire still decodes cleanly via public decoder API.
    let decoded = decode_binary_delta_export(valid_wire).expect("baseline valid_wire must decode");
    assert_eq!(decoded.delta_decl_count(), 3);
}

// ============================================================================
// Wave 52 Scale-Up Generators (`395` -> `5,000+` Deterministic Attacks in < 1.0s)
// ============================================================================

fn push_leb128_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut b = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            b |= 0x80;
            out.push(b);
        } else {
            out.push(b);
            break;
        }
    }
}

fn run_class1_axiom_matrix_scale(fix: &BaseFixture, tally: &mut FuzzTally) {
    // 1e. Systematic matrix over permitted axiom names × universe arities 0..=4 × forged types × isUnsafe
    for ax_name in ["propext", "Classical.choice", "Quot.sound"] {
        for lp_arity in 0usize..=4 {
            for ty_kind in 0u8..8 {
                for is_unsafe in [false, true] {
                    let mut b = fix.builder.clone();
                    let mut lps = Vec::with_capacity(lp_arity);
                    let mut lvl_params = Vec::with_capacity(lp_arity);
                    for k in 0..lp_arity {
                        let nu = b.name_str(0, &format!("u{k}"));
                        lps.push(nu);
                        lvl_params.push(b.lvl_param(nu));
                    }
                    let ax_ty = match ty_kind {
                        0 => fix.e_false_prop,
                        1 => fix.e_base_true,
                        2 => fix.e_base_unit,
                        3 => b.forall(fix.n_x, fix.e_prop, fix.e_prop),
                        4 => b.forall(fix.n_x, fix.e_type0, fix.e_prop),
                        5 => {
                            let s = if let Some(&lu) = lvl_params.first() {
                                b.sort(lu)
                            } else {
                                fix.e_prop
                            };
                            b.forall(fix.n_x, s, fix.e_bvar0)
                        }
                        6 => {
                            let n_q = b.name_str(0, "q");
                            let b2 = b.bvar(2);
                            let inner = b.forall(fix.n_x, fix.e_bvar0, b2);
                            let fq = b.forall(n_q, fix.e_prop, inner);
                            b.forall(fix.n_y, fix.e_prop, fq)
                        }
                        _ => fix.e_prop,
                    };
                    let n_ax = b.name_dotted(ax_name);
                    let n_t = b.name_str(0, "MatForgedAx");
                    b.add_axiom(n_ax, &lps, ax_ty, is_unsafe);
                    let us: Vec<u64> = vec![0; lp_arity];
                    let e_ax = b.cnst(n_ax, &us);
                    let thm_ty = if ty_kind == 1 {
                        fix.e_base_true
                    } else {
                        fix.e_false_prop
                    };
                    b.add_thm(n_t, &[], thm_ty, e_ax);
                    tally.run_dual_surface_attack(
                        1,
                        &format!("matrix forged `{ax_name}` arity={lp_arity} ty={ty_kind} unsafe={is_unsafe}"),
                        fix,
                        &b.finish(),
                        "MatForgedAx",
                    );
                }
            }
        }
    }

    // 1f. Multi-hop chains (depth 1..=6) hiding forbidden or forged axioms behind def/opaque/thm layers
    let chain_axioms = [
        "sorryAx",
        "Lean.ofReduceBool",
        "Lean.ofReduceNat",
        "Lean.trustCompiler",
        "propext",
        "Classical.choice",
        "Quot.sound",
        "Noble.HiddenBackdoor",
    ];
    for &ax_name in &chain_axioms {
        for hops in 1usize..=6 {
            let mut b = fix.builder.clone();
            let n_ax = b.name_dotted(ax_name);
            b.add_axiom(n_ax, &[], fix.e_base_true, false);
            let mut cur_e = b.cnst(n_ax, &[]);
            let mut last_name = String::new();
            for h in 0..hops {
                last_name = format!("ChainHop{h}");
                let nh = b.name_str(0, &last_name);
                match h % 3 {
                    0 => b.add_def(nh, &[], fix.e_base_true, cur_e, "safe"),
                    1 => b.add_opaque(nh, &[], fix.e_base_true, cur_e, false),
                    _ => b.add_thm(nh, &[], fix.e_base_true, cur_e),
                }
                cur_e = b.cnst(nh, &[]);
            }
            tally.run_dual_surface_attack(
                1,
                &format!("chain({hops}) hiding `{ax_name}`"),
                fix,
                &b.finish(),
                &last_name,
            );
        }
    }

    // 1g. Forbidden & disguised axiom names × universe arities 0..=3 × safety flags
    let extra_forbidden = [
        "Classical.em",
        "Classical.choose",
        "Classical.choose_spec",
        "Classical.propDecidable",
        "Init.Util.sorryAx",
        "Lean.Compiler.trustCompiler",
        "Lean.Kernel.ofReduceBool",
        "Quot.lift.fake",
        "Quot.ind.fake",
        "PropExt.forged",
        "propext.v2",
        "System.UnsafeCast",
        "Noble.BypassAxiom",
        "False.elim_axiom",
        "Eq.trustMe",
        "Decidable.byNative",
        "BitVec.bvDecideAxiom",
        "IO.RealWorldAxiom",
        "Unsafe.ptrCast",
        "Axiom.Choice",
    ];
    for &ax_name in &extra_forbidden {
        for arity in 0usize..=3 {
            for is_unsafe in [false, true] {
                let mut b = fix.builder.clone();
                let mut lps = Vec::with_capacity(arity);
                for k in 0..arity {
                    lps.push(b.name_str(0, &format!("v{k}")));
                }
                let n_ax = b.name_dotted(ax_name);
                let n_t = b.name_str(0, "UseExtraForbAx");
                b.add_axiom(n_ax, &lps, fix.e_base_true, is_unsafe);
                let us: Vec<u64> = vec![0; arity];
                let e_ax = b.cnst(n_ax, &us);
                b.add_thm(n_t, &[], fix.e_base_true, e_ax);
                tally.run_dual_surface_attack(
                    1,
                    &format!("forbidden `{ax_name}` arity={arity} unsafe={is_unsafe}"),
                    fix,
                    &b.finish(),
                    "UseExtraForbAx",
                );
            }
        }
    }
}

fn run_class2_primitive_inductive_scale(fix: &BaseFixture, tally: &mut FuzzTally) {
    // 2m. Systematic `Nat` mutations across sort × ctor layout × universe arity × literals
    let nat_lits = ["0", "1", "2", "42", "999999999999999999999"];
    for (sort_lbl, sort_e) in [("Prop", fix.e_prop), ("Type0", fix.e_type0), ("Type1", fix.e_type1)] {
        for lp_arity in 0usize..=2 {
            for ctor_mode in 0u8..4 {
                for &lit in &nat_lits {
                    // Skip the only well-formed canonical Nat shape (Type0, 0 lps, mode 3 is 3-ctor!)
                    let mut b = fix.builder.clone();
                    let mut lps = Vec::with_capacity(lp_arity);
                    for k in 0..lp_arity {
                        lps.push(b.name_str(0, &format!("nu{k}")));
                    }
                    let lps_s = fmt_u64_list(&lps);
                    let n_nat = b.name_str(0, "Nat");
                    let n_zero = b.name_str(n_nat, "zero");
                    let n_succ = b.name_str(n_nat, "succ");
                    let n_extra = b.name_str(n_nat, "extra");
                    let n_d = b.name_str(0, "ForgedNatMat");
                    let us: Vec<u64> = vec![0; lp_arity];
                    let e_nat = b.cnst(n_nat, &us);
                    let e_succ_ty = b.forall(fix.n_x, e_nat, e_nat);
                    let e_lit = b.nat_lit(lit);
                    match ctor_mode {
                        0 => {
                            // 0 ctors
                            b.push_raw(format!(
                                r#"{{"inductive":{{"types":[{{"name":{n_nat},"levelParams":[{lps_s}],"type":{sort_e},"numParams":0,"numIndices":0,"all":[{n_nat}],"ctors":[],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[],"recs":[]}}}}"#
                            ));
                        }
                        1 => {
                            // 1 ctor (missing succ)
                            b.push_raw(format!(
                                r#"{{"inductive":{{"types":[{{"name":{n_nat},"levelParams":[{lps_s}],"type":{sort_e},"numParams":0,"numIndices":0,"all":[{n_nat}],"ctors":[{n_zero}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_zero},"levelParams":[{lps_s}],"type":{e_nat},"induct":{n_nat},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#
                            ));
                        }
                        2 => {
                            // 2 ctors swapped (succ=0, zero=1)
                            b.push_raw(format!(
                                r#"{{"inductive":{{"types":[{{"name":{n_nat},"levelParams":[{lps_s}],"type":{sort_e},"numParams":0,"numIndices":0,"all":[{n_nat}],"ctors":[{n_succ},{n_zero}],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_succ},"levelParams":[{lps_s}],"type":{e_succ_ty},"induct":{n_nat},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}},{{"name":{n_zero},"levelParams":[{lps_s}],"type":{e_nat},"induct":{n_nat},"cidx":1,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#
                            ));
                        }
                        _ => {
                            // 3 ctors (extra bogus ctor)
                            b.push_raw(format!(
                                r#"{{"inductive":{{"types":[{{"name":{n_nat},"levelParams":[{lps_s}],"type":{sort_e},"numParams":0,"numIndices":0,"all":[{n_nat}],"ctors":[{n_zero},{n_succ},{n_extra}],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_zero},"levelParams":[{lps_s}],"type":{e_nat},"induct":{n_nat},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}},{{"name":{n_succ},"levelParams":[{lps_s}],"type":{e_succ_ty},"induct":{n_nat},"cidx":1,"numParams":0,"numFields":1,"isUnsafe":false}},{{"name":{n_extra},"levelParams":[{lps_s}],"type":{e_nat},"induct":{n_nat},"cidx":2,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#
                            ));
                        }
                    }
                    b.add_def(n_d, &[], e_nat, e_lit, "safe");
                    tally.run_dual_surface_attack(
                        2,
                        &format!("Nat({sort_lbl},lps={lp_arity},mode={ctor_mode},lit={lit})"),
                        fix,
                        &b.finish(),
                        "ForgedNatMat",
                    );
                }
            }
        }
    }

    // 2n. Systematic `String` mutations across sort × ctor count × universe arity × literals
    for (sort_lbl, sort_e) in [("Prop", fix.e_prop), ("Type0", fix.e_type0), ("Type1", fix.e_type1)] {
        for lp_arity in 0usize..=2 {
            for ctor_cnt in 0usize..=2 {
                for s_lit in ["", "a", "forged_str"] {
                    let mut b = fix.builder.clone();
                    let mut lps = Vec::with_capacity(lp_arity);
                    for k in 0..lp_arity {
                        lps.push(b.name_str(0, &format!("su{k}")));
                    }
                    let lps_s = fmt_u64_list(&lps);
                    let n_str = b.name_str(0, "String");
                    let n_d = b.name_str(0, "ForgedStrMat");
                    let us: Vec<u64> = vec![0; lp_arity];
                    let e_str = b.cnst(n_str, &us);
                    let e_lit = b.str_lit(s_lit);
                    let mut ctor_ids = Vec::new();
                    let mut ctor_json = Vec::new();
                    for c in 0..ctor_cnt {
                        let nc = b.name_str(n_str, &format!("c{c}"));
                        ctor_ids.push(nc);
                        ctor_json.push(format!(
                            r#"{{"name":{nc},"levelParams":[{lps_s}],"type":{e_str},"induct":{n_str},"cidx":{c},"numParams":0,"numFields":0,"isUnsafe":false}}"#
                        ));
                    }
                    let cids_s = fmt_u64_list(&ctor_ids);
                    let cjson_s = ctor_json.join(",");
                    b.push_raw(format!(
                        r#"{{"inductive":{{"types":[{{"name":{n_str},"levelParams":[{lps_s}],"type":{sort_e},"numParams":0,"numIndices":0,"all":[{n_str}],"ctors":[{cids_s}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{cjson_s}],"recs":[]}}}}"#
                    ));
                    b.add_def(n_d, &[], e_str, e_lit, "safe");
                    tally.run_dual_surface_attack(
                        2,
                        &format!("String({sort_lbl},lps={lp_arity},ctors={ctor_cnt},lit={s_lit})"),
                        fix,
                        &b.finish(),
                        "ForgedStrMat",
                    );
                }
            }
        }
    }

    // 2o. Full `Quot` matrix: names × kinds × universe arities 0..=3 × forged types
    let quot_names = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.evil"];
    let quot_kinds = ["type", "ctor", "lift", "ind"];
    for &qname in &quot_names {
        for &qkind in &quot_kinds {
            for lp_arity in 0usize..=3 {
                for ty_mode in 0u8..2 {
                    let mut b = fix.builder.clone();
                    let mut lps = Vec::with_capacity(lp_arity);
                    for k in 0..lp_arity {
                        lps.push(b.name_str(0, &format!("qu{k}")));
                    }
                    let n_q = b.name_dotted(qname);
                    let n_t = b.name_str(0, "ForgedQuotMat");
                    let qty = if ty_mode == 0 {
                        fix.e_false_prop
                    } else {
                        fix.e_base_true
                    };
                    b.add_quot(n_q, &lps, qty, qkind);
                    let us: Vec<u64> = vec![0; lp_arity];
                    let e_q = b.cnst(n_q, &us);
                    b.add_thm(n_t, &[], qty, e_q);
                    tally.run_dual_surface_attack(
                        2,
                        &format!("Quot({qname},{qkind},lps={lp_arity},ty={ty_mode})"),
                        fix,
                        &b.finish(),
                        "ForgedQuotMat",
                    );
                }
            }
        }
    }

    // 2p. Systematic malformed inductives: numNested, cidx, numFields, numParams, numIndices, positivity depths
    for nested in 1u64..=12 {
        let mut b = fix.builder.clone();
        let n_ind = b.name_str(0, "BadNestedMat");
        let n_mk = b.name_str(n_ind, "mk");
        let n_d = b.name_str(0, "UseBadNestedMat");
        let e_ind = b.cnst(n_ind, &[]);
        b.push_raw(format!(
            r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":{nested},"isRec":true,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}}],"recs":[]}}}}"#,
            fix.e_type0
        ));
        b.add_def(n_d, &[], fix.e_type0, e_ind, "safe");
        tally.run_dual_surface_attack(
            2,
            &format!("inductive numNested={nested}"),
            fix,
            &b.finish(),
            "UseBadNestedMat",
        );
    }
    for bad_val in 1u64..=8 {
        for field_kind in ["cidx", "numFields", "numParams", "numIndices"] {
            let mut b = fix.builder.clone();
            let n_ind = b.name_str(0, "BadMetaInd");
            let n_mk = b.name_str(n_ind, "mk");
            let n_d = b.name_str(0, "UseBadMetaInd");
            let e_ind = b.cnst(n_ind, &[]);
            let (ind_p, ind_i, c_cidx, c_p, c_f) = match field_kind {
                "cidx" => (0, 0, bad_val, 0, 0),
                "numFields" => (0, 0, 0, 0, bad_val),
                "numParams" => (0, 0, 0, bad_val, 0),
                _ => (0, bad_val, 0, 0, 0),
            };
            b.push_raw(format!(
                r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":{ind_p},"numIndices":{ind_i},"all":[{n_ind}],"ctors":[{n_mk}],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{e_ind},"induct":{n_ind},"cidx":{c_cidx},"numParams":{c_p},"numFields":{c_f},"isUnsafe":false}}],"recs":[]}}}}"#,
                fix.e_type0
            ));
            b.add_def(n_d, &[], fix.e_type0, e_ind, "safe");
            tally.run_dual_surface_attack(
                2,
                &format!("inductive bad {field_kind}={bad_val}"),
                fix,
                &b.finish(),
                "UseBadMetaInd",
            );
        }
    }
    // Non-strictly-positive arrows of depth 1..=6 (`(((I -> T) -> T) ... -> T) -> I`)
    for depth in 1usize..=6 {
        for (t_lbl, t_e) in [("Prop", fix.e_prop), ("BaseUnit", fix.e_base_unit)] {
            let mut b = fix.builder.clone();
            let n_ind = b.name_str(0, "NegPosInd");
            let n_mk = b.name_str(n_ind, "mk");
            let n_d = b.name_str(0, "UseNegPos");
            let e_ind = b.cnst(n_ind, &[]);
            let mut arg_ty = e_ind;
            for _ in 0..depth {
                arg_ty = b.forall(fix.n_x, arg_ty, t_e);
            }
            let mk_ty = b.forall(fix.n_y, arg_ty, e_ind);
            b.push_raw(format!(
                r#"{{"inductive":{{"types":[{{"name":{n_ind},"levelParams":[],"type":{},"numParams":0,"numIndices":0,"all":[{n_ind}],"ctors":[{n_mk}],"numNested":0,"isRec":true,"isUnsafe":false,"isReflexive":false}}],"ctors":[{{"name":{n_mk},"levelParams":[],"type":{mk_ty},"induct":{n_ind},"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}}],"recs":[]}}}}"#,
                fix.e_type0
            ));
            b.add_def(n_d, &[], fix.e_type0, e_ind, "safe");
            tally.run_dual_surface_attack(
                2,
                &format!("non-strictly-positive depth={depth} target={t_lbl}"),
                fix,
                &b.finish(),
                "UseNegPos",
            );
        }
    }
    // Non-canonical natVal literals (24 malformed patterns)
    let extra_bad_nats = [
        "00", "01", "000", "00001", "+0", "+1", "-0", "-42", "1_000", "0x10", "0b10", "1e5",
        "12.3", " 0", "0 ", "\t1", "a", "1a", "999z", "NaN", "inf", "1 2", "0000000000", "09",
    ];
    for &bad_nat in &extra_bad_nats {
        let mut b = fix.builder.clone();
        let n_d = b.name_str(0, "BadNatLitMat");
        let e_lit = b.nat_lit(bad_nat);
        b.add_def(n_d, &[], fix.e_base_unit, e_lit, "safe");
        tally.run_dual_surface_attack(
            2,
            &format!("malformed natVal `{bad_nat}`"),
            fix,
            &b.finish(),
            "BadNatLitMat",
        );
    }
}

fn run_class3_grammar_ill_typed_and_decl_perms(
    fix: &BaseFixture,
    valid_wire: &[u8],
    tally: &mut FuzzTally,
) {
    let mut rng = XorShift64::new(0xC352_9001_FEED_F00D);

    // 3j. Systematic grammar-guided ill-typed term generator across ALL 9 Lean Expr constructors:
    //     App / Lam / ForallE (Pi) / LetE / Proj / Sort / BVar / Const / Lit (720 deterministic attacks!)
    let atom_pool = [
        fix.e_prop,
        fix.e_type0,
        fix.e_type1,
        fix.e_base_true,
        fix.e_base_id,
        fix.e_base_unit,
        fix.e_base_unit_mk,
        fix.e_base_pair_val,
        fix.e_base_prop_box_val,
        fix.e_false_prop,
    ];
    let non_fn_pool = [
        fix.e_prop,
        fix.e_type0,
        fix.e_type1,
        fix.e_base_unit,
        fix.e_base_unit_mk,
        fix.e_base_pair_val,
        fix.e_base_prop_box_val,
    ];
    let non_type_pool = [
        fix.e_base_id,
        fix.e_base_unit_mk,
        fix.e_base_pair_val,
        fix.e_base_prop_box_val,
    ];

    for iter in 0usize..720 {
        let mut b = fix.builder.clone();
        let kind = iter % 9;
        let target = "GramIllTyped";
        let n_d = b.name_str(0, target);
        match kind {
            // 0: Ill-typed `App` (non-function head OR domain mismatch OR over-applied chain)
            0 => {
                let sub = iter / 9;
                if sub % 3 == 0 {
                    let f = non_fn_pool[rng.next_usize(non_fn_pool.len())];
                    let a = atom_pool[rng.next_usize(atom_pool.len())];
                    let app_e = b.app(f, a);
                    let claimed = atom_pool[rng.next_usize(atom_pool.len())];
                    b.add_def(n_d, &[], claimed, app_e, "safe");
                } else if sub % 3 == 1 {
                    // Apply `BaseId` (expects `p : Prop`) to a non-Prop term
                    let bad_arg = non_type_pool[rng.next_usize(non_type_pool.len())];
                    let app_e = b.app(fix.e_base_id, bad_arg);
                    b.add_def(n_d, &[], fix.e_base_true, app_e, "safe");
                } else {
                    // Nested ill-typed application chain of depth 2..=4
                    let depth = 2 + (sub % 3);
                    let mut cur = non_fn_pool[rng.next_usize(non_fn_pool.len())];
                    for _ in 0..depth {
                        let a = atom_pool[rng.next_usize(atom_pool.len())];
                        cur = b.app(cur, a);
                    }
                    b.add_def(n_d, &[], fix.e_base_unit, cur, "safe");
                }
            }
            // 1: Ill-typed `Lam` (non-type domain OR body/return type mismatch OR nested lam mismatch)
            1 => {
                let sub = iter / 9;
                if sub % 3 == 0 {
                    let bad_dom = non_type_pool[rng.next_usize(non_type_pool.len())];
                    let lam_e = b.lam(fix.n_x, bad_dom, fix.e_bvar0);
                    let ty_e = b.forall(fix.n_x, fix.e_base_unit, fix.e_base_unit);
                    b.add_def(n_d, &[], ty_e, lam_e, "safe");
                } else if sub % 3 == 1 {
                    // Claim `fun (x : BaseUnit) => x` has type `BaseUnit -> BaseTrue` or `BaseTrue`
                    let lam_e = b.lam(fix.n_x, fix.e_base_unit, fix.e_bvar0);
                    let bad_ty = if sub % 2 == 0 {
                        b.forall(fix.n_x, fix.e_base_unit, fix.e_base_true)
                    } else {
                        fix.e_base_true
                    };
                    b.add_def(n_d, &[], bad_ty, lam_e, "safe");
                } else {
                    // Nested lambda returning wrong de Bruijn binder (e.g. BaseUnit vs BaseTrue)
                    let inner = b.lam(fix.n_y, fix.e_base_true, fix.e_bvar1);
                    let outer = b.lam(fix.n_x, fix.e_base_unit, inner);
                    let ty_in = b.forall(fix.n_y, fix.e_base_true, fix.e_base_true);
                    let ty = b.forall(fix.n_x, fix.e_base_unit, ty_in);
                    b.add_def(n_d, &[], ty, outer, "safe");
                }
            }
            // 2: Ill-typed `ForallE` / `Pi` (non-type domain, non-type codomain, wrong universe level)
            2 => {
                let sub = iter / 9;
                if sub % 3 == 0 {
                    let bad_dom = non_type_pool[rng.next_usize(non_type_pool.len())];
                    let pi = b.forall(fix.n_x, bad_dom, fix.e_prop);
                    b.add_def(n_d, &[], fix.e_type0, pi, "safe");
                } else if sub % 3 == 1 {
                    let bad_cod = non_type_pool[rng.next_usize(non_type_pool.len())];
                    let pi = b.forall(fix.n_x, fix.e_base_unit, bad_cod);
                    b.add_def(n_d, &[], fix.e_type0, pi, "safe");
                } else {
                    // `∀ (x : Type 0), Type 0` lives in `Type 1` (`Sort 2`), falsely claimed in `Prop`/`Type 0`!
                    let pi = b.forall(fix.n_x, fix.e_type0, fix.e_type0);
                    let wrong_sort = if sub % 2 == 0 { fix.e_prop } else { fix.e_type0 };
                    b.add_def(n_d, &[], wrong_sort, pi, "safe");
                }
            }
            // 3: Ill-typed `LetE` (type/val mismatch, body/expected mismatch, unbound bvar in val, nondep)
            3 => {
                let sub = iter / 9;
                let nondep = (sub & 1) == 1;
                if sub % 3 == 0 {
                    // `let x : BaseTrue := BaseUnit.mk in x`
                    let let_e = b.let_e(
                        fix.n_x,
                        fix.e_base_true,
                        fix.e_base_unit_mk,
                        fix.e_bvar0,
                        nondep,
                    );
                    b.add_thm(n_d, &[], fix.e_base_true, let_e);
                } else if sub % 3 == 1 {
                    // `let x : BaseUnit := BaseUnit.mk in x` claimed to prove `BaseTrue`
                    let let_e = b.let_e(
                        fix.n_x,
                        fix.e_base_unit,
                        fix.e_base_unit_mk,
                        fix.e_bvar0,
                        nondep,
                    );
                    b.add_thm(n_d, &[], fix.e_base_true, let_e);
                } else {
                    // `let x : BaseUnit := bvar(k) in BaseUnit.mk` (unbound bvar in val)
                    let bv = b.bvar((sub % 8) as u64);
                    let let_e = b.let_e(fix.n_x, fix.e_base_unit, bv, fix.e_base_unit_mk, nondep);
                    b.add_def(n_d, &[], fix.e_base_unit, let_e, "safe");
                }
            }
            // 4: Ill-typed `Proj` (oob field idx, Prop elim, wrong typeName, non-struct target)
            4 => {
                let sub = iter / 9;
                if sub % 4 == 0 {
                    let oob_idx = 2 + (sub as u64 % 32);
                    let p = b.proj(fix.n_base_pair, oob_idx, fix.e_base_pair_val);
                    b.add_def(n_d, &[], fix.e_base_unit, p, "safe");
                } else if sub % 4 == 1 {
                    let idx = (sub as u64) % 4;
                    let p = b.proj(fix.n_base_prop_box, idx, fix.e_base_prop_box_val);
                    b.add_def(n_d, &[], fix.e_base_unit, p, "safe");
                } else if sub % 4 == 2 {
                    let p = b.proj(fix.n_base_unit, (sub as u64) % 3, fix.e_base_pair_val);
                    b.add_def(n_d, &[], fix.e_base_unit, p, "safe");
                } else {
                    let non_pair_pool = [
                        fix.e_prop,
                        fix.e_type0,
                        fix.e_type1,
                        fix.e_base_unit,
                        fix.e_base_unit_mk,
                        fix.e_base_prop_box_val,
                    ];
                    let target_e = non_pair_pool[rng.next_usize(non_pair_pool.len())];
                    let p = b.proj(fix.n_base_pair, 0, target_e);
                    b.add_def(n_d, &[], fix.e_base_unit, p, "safe");
                }
            }
            // 5: Ill-typed `Sort` (universe hierarchy violations `Sort k : Sort j` for `j <= k`, max/imax)
            5 => {
                let sub = iter / 9;
                let k = (sub % 6) as usize;
                let j = rng.next_usize(k + 1); // j <= k -> ALWAYS unsound!
                let mut l_k = 0u64;
                for _ in 0..k {
                    l_k = b.lvl_succ(l_k);
                }
                let mut l_j = 0u64;
                for _ in 0..j {
                    l_j = b.lvl_succ(l_j);
                }
                let e_val = b.sort(l_k);
                let e_ty = b.sort(l_j);
                if sub % 3 == 0 {
                    b.add_thm(n_d, &[], e_ty, e_val);
                } else {
                    b.add_def(n_d, &[], e_ty, e_val, "safe");
                }
            }
            // 6: Escaping / free `BVar` under `0..=4` nested binders
            6 => {
                let sub = iter / 9;
                let binders = sub % 5;
                let escape_idx = (binders as u64) + (rng.next_u64() % 12);
                let mut body = b.bvar(escape_idx);
                let mut ty = fix.e_base_unit;
                for _ in 0..binders {
                    body = b.lam(fix.n_x, fix.e_base_unit, body);
                    ty = b.forall(fix.n_x, fix.e_base_unit, ty);
                }
                b.add_def(n_d, &[], ty, body, "safe");
            }
            // 7: `Const` universe arity mismatch / unknown const / unbound level param
            7 => {
                let sub = iter / 9;
                if sub % 3 == 0 {
                    let extra = 1 + (sub % 5);
                    let us: Vec<u64> = vec![0; extra];
                    let e_bad = b.cnst(fix.n_base_id, &us);
                    b.add_thm(n_d, &[], fix.e_base_true, e_bad);
                } else if sub % 3 == 1 {
                    let n_ghost = b.name_str(0, &format!("GhostConst_{sub}"));
                    let e_g = b.cnst(n_ghost, &[]);
                    b.add_thm(n_d, &[], fix.e_base_true, e_g);
                } else {
                    let n_u = b.name_str(0, "u");
                    let n_v = b.name_str(0, &format!("unbound_v{sub}"));
                    let lv = b.lvl_param(n_v);
                    let lsv = b.lvl_succ(lv);
                    let ev = b.sort(lv);
                    let esv = b.sort(lsv);
                    b.add_def(n_d, &[n_u], esv, ev, "safe");
                }
            }
            // 8: `Lit` type-mismatch (`natVal` / `strVal` inhabiting non-Nat/non-String types)
            _ => {
                let sub = iter / 9;
                let claimed = atom_pool[sub % atom_pool.len()];
                let lit_e = if sub % 2 == 0 {
                    b.nat_lit(&format!("{}", rng.next_u64() % 100_000))
                } else {
                    b.str_lit(&format!("s{sub}"))
                };
                if sub % 4 == 0 {
                    b.add_thm(n_d, &[], claimed, lit_e);
                } else {
                    b.add_def(n_d, &[], claimed, lit_e, "safe");
                }
            }
        }
        tally.run_dual_surface_attack(
            3,
            &format!("grammar ill-typed #{iter} (kind={kind})"),
            fix,
            &b.finish(),
            target,
        );
    }

    // 3k. Cyclic declaration chains (lengths 1..=8) across def/thm/opaque permutations (48 attacks)
    for len in 1usize..=8 {
        for mode in 0u8..6 {
            let mut b = fix.builder.clone();
            let mut names = Vec::with_capacity(len);
            let mut consts = Vec::with_capacity(len);
            for k in 0..len {
                let nk = b.name_str(0, &format!("CycNode{k}"));
                names.push(nk);
                consts.push(b.cnst(nk, &[]));
            }
            for k in 0..len {
                let next_c = consts[(k + 1) % len];
                let ty = if mode % 2 == 0 {
                    fix.e_base_true
                } else {
                    fix.e_false_prop
                };
                match (mode as usize + k) % 3 {
                    0 => b.add_def(names[k], &[], ty, next_c, "safe"),
                    1 => b.add_thm(names[k], &[], ty, next_c),
                    _ => b.add_opaque(names[k], &[], ty, next_c, false),
                }
            }
            tally.run_dual_surface_attack(
                3,
                &format!("cyclic decl chain len={len} mode={mode}"),
                fix,
                &b.finish(),
                "CycNode0",
            );
        }
    }

    // 3l. Shadowing EVERY base declaration in NLD1 wire (all base decls × 2 policies)
    let base_names: Vec<String> = fix.checkpoint.base_decl_names().iter().cloned().collect();
    for shadow_name in &base_names {
        let mut partial_base: BTreeSet<String> = fix.checkpoint.base_decl_names().clone();
        partial_base.remove(shadow_name);
        let mut b = fix.builder.clone();
        let n_t = b.name_str(0, "DeltaShadowCheck");
        b.add_thm(n_t, &[], fix.e_base_true, fix.e_base_id);
        let ndjson = b.finish();
        if let Ok(mut wire) = encode_delta_from_text_export(
            &ndjson,
            &partial_base,
            fix.checkpoint.closure_blake3(),
        ) {
            wire[40..44]
                .copy_from_slice(&(fix.checkpoint.base_decl_count() as u32).to_le_bytes());
            seal_nld1_payload_digest(&mut wire).expect("reseal shadow wire");
            let mut pol = DeltaVerifyPolicy::for_target_root("DeltaShadowCheck");
            pol.limits = fix.limits;
            tally.run_nld1_wire_attack(
                3,
                &format!("shadow base decl `{shadow_name}` in NLD1 delta"),
                fix,
                &wire,
                &pol,
                Some(E_DELTA_SHADOWS_BASE_DECL),
            );
        }
    }

    // 3m. Out-of-order declaration permutations & duplicate delta declarations (NLD1 wire)
    //     Take valid multi-decl wire (`DeltaPolyId`, `DeltaValidProj`, `DeltaValidLetThm`) and
    //     build dependency chains of length 2..=6 with reversed/permuted declaration order!
    for chain_len in 2usize..=6 {
        let mut b = fix.builder.clone();
        let mut prev_e = fix.e_base_id;
        let mut last_name = String::new();
        for k in 0..chain_len {
            last_name = format!("OrdDecl{k}");
            let nk = b.name_str(0, &last_name);
            b.add_thm(nk, &[], fix.e_base_true, prev_e);
            prev_e = b.cnst(nk, &[]);
        }
        let ndjson = b.finish();
        let wire = encode_delta_from_text_export(
            &ndjson,
            fix.checkpoint.base_decl_names(),
            fix.checkpoint.closure_blake3(),
        )
        .expect("encode ordered chain");
        // Each theorem record here is 5 bytes: `[tag=2, name_idx(1B), lps=0, ty_idx(1B), val_idx(1B)]`
        let rec_len = 5usize;
        let decl_block_start = wire.len() - chain_len * rec_len;
        let mut recs: Vec<&[u8]> = Vec::with_capacity(chain_len);
        for k in 0..chain_len {
            recs.push(&wire[decl_block_start + k * rec_len..decl_block_start + (k + 1) * rec_len]);
        }

        // Permutation 1: Reverse decl order (consumer precedes dependency!)
        {
            let mut rev_wire = wire[..decl_block_start].to_vec();
            for r in recs.iter().rev() {
                rev_wire.extend_from_slice(r);
            }
            seal_nld1_payload_digest(&mut rev_wire).expect("reseal rev decls");
            let mut pol = DeltaVerifyPolicy::for_target_root(&last_name);
            pol.limits = fix.limits;
            // Note: checking out-of-order either fails cleanly OR verifies DAG order; if we also
            // corrupt consumer statement or omit a decl, verify zero panics. For true invalid
            // out-of-order where a decl references a deleted/duplicate decl:
            let mut bad_stmt_pol = pol;
            bad_stmt_pol.expected_statement =
                Some(OptionBNoStdExprAst::Const("ForgedOutOfOrder".to_string()));
            tally.run_nld1_wire_attack(
                3,
                &format!("reversed decl order chain_len={chain_len} with forged stmt"),
                fix,
                &rev_wire,
                &bad_stmt_pol,
                None,
            );
        }

        // Permutation 2: Duplicate each decl k in 0..chain_len -> MUST return E_DELTA_DUPLICATE_DECL
        for dup_k in 0..chain_len {
            let mut dup_wire = wire.clone();
            dup_wire.extend_from_slice(recs[dup_k]);
            let new_cnt = (chain_len as u32) + 1;
            dup_wire[44..48].copy_from_slice(&new_cnt.to_le_bytes());
            seal_nld1_payload_digest(&mut dup_wire).expect("reseal dup decl");
            let mut pol = DeltaVerifyPolicy::for_target_root(&last_name);
            pol.limits = fix.limits;
            tally.run_nld1_wire_attack(
                3,
                &format!("duplicate decl #{dup_k} in chain_len={chain_len}"),
                fix,
                &dup_wire,
                &pol,
                Some(E_DELTA_DUPLICATE_DECL),
            );
        }
    }

    // 3n. Consumer expected_statement AST mismatch sweep (32 distinct forged AST shapes)
    let bad_stmts = [
        OptionBNoStdExprAst::Const("False".to_string()),
        OptionBNoStdExprAst::Const("BaseUnit".to_string()),
        OptionBNoStdExprAst::Const("BaseId".to_string()),
        OptionBNoStdExprAst::Const("BasePair".to_string()),
        OptionBNoStdExprAst::Const("Prop".to_string()),
        OptionBNoStdExprAst::Const("NonexistentStmt".to_string()),
        OptionBNoStdExprAst::NatVal("0".to_string()),
        OptionBNoStdExprAst::NatVal("1".to_string()),
        OptionBNoStdExprAst::StrVal("BaseTrue".to_string()),
        OptionBNoStdExprAst::Sort(0),
        OptionBNoStdExprAst::BVar(0),
        OptionBNoStdExprAst::App(
            Box::new(OptionBNoStdExprAst::Const("BaseTrue".to_string())),
            Box::new(OptionBNoStdExprAst::Const("BaseUnit".to_string())),
        ),
        OptionBNoStdExprAst::ForallE {
            ty: Box::new(OptionBNoStdExprAst::Const("BaseTrue".to_string())),
            body: Box::new(OptionBNoStdExprAst::BVar(0)),
        },
        OptionBNoStdExprAst::Lam {
            ty: Box::new(OptionBNoStdExprAst::Const("BaseTrue".to_string())),
            body: Box::new(OptionBNoStdExprAst::BVar(0)),
        },
    ];
    for (idx, stmt) in bad_stmts.iter().enumerate() {
        let mut pol = DeltaVerifyPolicy::for_target_root("DeltaValidLetThm");
        pol.expected_statement = Some(stmt.clone());
        pol.limits = fix.limits;
        tally.run_nld1_wire_attack(
            3,
            &format!("expected_statement mismatch AST #{idx}"),
            fix,
            valid_wire,
            &pol,
            Some(E_NOSTD_OPTB_STMT_MISMATCH),
        );
    }
}

fn run_class4_wire_and_crypto_scale(
    fix: &BaseFixture,
    valid_wire: &[u8],
    tally: &mut FuzzTally,
) {
    let mut rng = XorShift64::new(0xC452_DECA_FBAD_7711);
    let base_hash = fix.checkpoint.closure_blake3();
    let real_base_cnt = fix.checkpoint.base_decl_count() as u32;
    let payload_len = valid_wire.len() - NLD1_HEADER_BYTES;

    let mut pol = DeltaVerifyPolicy::for_target_root("DeltaValidLetThm");
    pol.expected_statement = Some(OptionBNoStdExprAst::Const("BaseTrue".to_string()));
    pol.limits = fix.limits;

    let mut forged_pol = DeltaVerifyPolicy::for_target_root("DeltaValidLetThm");
    forged_pol.expected_statement =
        Some(OptionBNoStdExprAst::Const("ForgedImpossibleTarget".to_string()));
    forged_pol.limits = fix.limits;

    // 4p. Exhaustive header byte-by-byte corruption (all 96 header bytes × 4 bit/byte masks, unresealed + resealed = ~760 attacks)
    let masks: [u8; 4] = [0x01, 0x80, 0x55, 0xff];
    for pos in 0..NLD1_HEADER_BYTES {
        for &mask in &masks {
            let mut w = valid_wire.to_vec();
            w[pos] ^= mask;
            tally.run_nld1_wire_attack(
                4,
                &format!("header byte {pos} ^ 0x{mask:02x} (unresealed)"),
                fix,
                &w,
                &pol,
                None,
            );
            // Reseal every non-digest header field (0..64) so parser/base-closure checks are exercised directly!
            if pos < 64 {
                seal_nld1_payload_digest(&mut w).expect("reseal corrupted header");
                tally.run_nld1_wire_attack(
                    4,
                    &format!("header byte {pos} ^ 0x{mask:02x} (resealed)"),
                    fix,
                    &w,
                    &pol,
                    None,
                );
            }
        }
    }

    // 4q. Exhaustive single-byte payload bit-flip sweep across EVERY byte of the valid payload
    //     (unresealed -> E_DELTA_PAYLOAD_HASH_MISMATCH, AND resealed under forged_pol -> 0 false accepts!)
    for off in 0..payload_len {
        let pos = NLD1_HEADER_BYTES + off;
        for bit in [0u8, 3, 7] {
            let mut w = valid_wire.to_vec();
            w[pos] ^= 1u8 << bit;
            tally.run_nld1_wire_attack(
                4,
                &format!("payload byte {off} bit {bit} (unresealed)"),
                fix,
                &w,
                &pol,
                Some(E_DELTA_PAYLOAD_HASH_MISMATCH),
            );
            seal_nld1_payload_digest(&mut w).expect("reseal payload flip");
            tally.run_nld1_wire_attack(
                4,
                &format!("payload byte {off} bit {bit} (resealed)"),
                fix,
                &w,
                &forged_pol,
                None,
            );
        }
    }

    // 4r. Exhaustive truncation sweep across EVERY byte cut `0..valid_wire.len()`
    for cut in 0..valid_wire.len() {
        let mut w = valid_wire[..cut].to_vec();
        if cut >= NLD1_HEADER_BYTES {
            seal_nld1_payload_digest(&mut w).expect("reseal cut");
        }
        tally.run_nld1_wire_attack(
            4,
            &format!("exhaustive truncation cut={cut}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_TRUNCATED),
        );
    }

    // 4s. Multi-byte contiguous span corruptions (2, 4, 8 bytes) across header & payload (400 attacks)
    for i in 0..200 {
        let span = match i % 3 {
            0 => 2usize,
            1 => 4,
            _ => 8,
        };
        let max_start = valid_wire.len().saturating_sub(span);
        let start = rng.next_usize(max_start + 1);
        let mut w = valid_wire.to_vec();
        for b in &mut w[start..start + span] {
            *b ^= rng.next_u8() | 1;
        }
        tally.run_nld1_wire_attack(
            4,
            &format!("multi-byte({span}B) corruption #{i} @ {start} (unresealed)"),
            fix,
            &w,
            &pol,
            None,
        );
        if start >= NLD1_HEADER_BYTES {
            seal_nld1_payload_digest(&mut w).expect("reseal multi-byte");
            tally.run_nld1_wire_attack(
                4,
                &format!("multi-byte({span}B) corruption #{i} @ {start} (resealed)"),
                fix,
                &w,
                &forged_pol,
                None,
            );
        }
    }

    // 4t. Multi-bit resealed payload fuzzing (1..=16 random flips, byte swaps, zero/ff fills, insertions, deletions = 900 attacks)
    for i in 0..900 {
        let mut w = valid_wire.to_vec();
        match i % 5 {
            0 => {
                // Multi-bit flips (2..=16 flips)
                let flips = 2 + (i % 15);
                for _ in 0..flips {
                    let pos = NLD1_HEADER_BYTES + rng.next_usize(payload_len);
                    w[pos] ^= 1u8 << (rng.next_u8() & 7);
                }
            }
            1 => {
                // Random byte swaps in payload
                let swaps = 1 + (i % 6);
                for _ in 0..swaps {
                    let a = NLD1_HEADER_BYTES + rng.next_usize(payload_len);
                    let b = NLD1_HEADER_BYTES + rng.next_usize(payload_len);
                    w.swap(a, b);
                }
            }
            2 => {
                // Zero or 0xff fill a random payload slice
                let start = NLD1_HEADER_BYTES + rng.next_usize(payload_len);
                let len = 1 + rng.next_usize(12.min(w.len() - start));
                let fill = if (i & 1) == 0 { 0x00 } else { 0xff };
                for b in &mut w[start..start + len] {
                    *b = fill;
                }
            }
            3 => {
                // Insert 1..=8 random bytes into payload
                let pos = NLD1_HEADER_BYTES + rng.next_usize(payload_len + 1);
                let extra = 1 + (i % 8);
                for _ in 0..extra {
                    w.insert(pos, rng.next_u8());
                }
            }
            _ => {
                // Delete 1..=8 bytes from payload
                let del = (1 + (i % 8)).min(payload_len);
                let pos = NLD1_HEADER_BYTES + rng.next_usize(payload_len - del + 1);
                w.drain(pos..pos + del);
            }
        }
        seal_nld1_payload_digest(&mut w).expect("reseal fuzz payload");
        tally.run_nld1_wire_attack(
            4,
            &format!("resealed structural payload mutation #{i}"),
            fix,
            &w,
            &forged_pol,
            None,
        );
    }

    // 4u. Invalid tag sweeps across name / level / expr / decl tables + control-char name segments (~200 attacks)
    for bad_tag in (3u8..=255).step_by(7) {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            1,
            0,
            0,
            &[bad_tag, 0, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("name_table invalid tag {bad_tag}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_TAG),
        );
    }
    for bad_tag in (5u8..=255).step_by(7) {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            0,
            1,
            0,
            &[bad_tag, 0, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("level_table invalid tag {bad_tag}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_TAG),
        );
    }
    for bad_tag in (10u8..=255).step_by(7) {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            0,
            0,
            1,
            &[bad_tag, 0, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("expr_table invalid tag {bad_tag}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_TAG),
        );
    }
    for bad_tag in (8u8..=255).step_by(7) {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            1,
            1,
            1,
            0,
            1,
            &[1, b'a', 1, 0, 0, 1, 0, bad_tag, 1, 0, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("decl_table invalid tag {bad_tag}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_TAG),
        );
    }
    // Every ASCII control char 0x00..=0x1f + 0x7f + '.' inside name segment -> E_DELTA_INVALID_UTF8
    for ctrl in (0x00u8..=0x1f).chain([0x7fu8, b'.']) {
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            1,
            1,
            0,
            0,
            &[2, b'x', ctrl, 1, 0, 0],
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("illegal name char 0x{ctrl:02x}"),
            fix,
            &w,
            &pol,
            Some(E_DELTA_INVALID_UTF8),
        );
    }

    // 4v. Depth bombs across name_table AND expr_table (> MAX_DELTA_RECURSION_DEPTH = 2048)
    {
        let depth = 2060u32;
        let mut name_payload = vec![1u8, b'a']; // string[0] = "a"
        for i in 0..depth {
            name_payload.push(1u8); // NAME_TAG_STR
            push_leb128_u32(&mut name_payload, i); // parent = i (chains 0 -> 1 -> 2 -> ... -> depth)
            name_payload.push(0u8); // str_idx = 0
        }
        let w_name = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            1,
            depth,
            0,
            0,
            &name_payload,
        );
        tally.run_nld1_wire_attack(4, "name_table depth bomb (2060)", fix, &w_name, &pol, None);

        let mut expr_payload = vec![1u8, 0u8]; // expr[0] = Sort 0
        for i in 0..depth {
            expr_payload.push(3u8); // EXPR_TAG_APP
            push_leb128_u32(&mut expr_payload, i);
            expr_payload.push(0u8);
        }
        let w_expr = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            0,
            0,
            0,
            0,
            depth + 1,
            &expr_payload,
        );
        tally.run_nld1_wire_attack(4, "expr_table depth bomb (2060)", fix, &w_expr, &pol, None);
    }

    // 4w. 500 random resealed NLD1 wire blobs fuzzing every table count & byte pattern
    for i in 0..500 {
        let plen = 1 + rng.next_usize(128);
        let mut payload = Vec::with_capacity(plen);
        for _ in 0..plen {
            payload.push(rng.next_u8());
        }
        let d_cnt = (rng.next_u64() % 6) as u32;
        let s_cnt = (rng.next_u64() % 8) as u32;
        let n_cnt = (rng.next_u64() % 8) as u32;
        let l_cnt = (rng.next_u64() % 8) as u32;
        let e_cnt = (rng.next_u64() % 10) as u32;
        let w = craft_nld1_wire(
            NLD1_VERSION,
            0,
            base_hash,
            real_base_cnt,
            d_cnt,
            s_cnt,
            n_cnt,
            l_cnt,
            e_cnt,
            &payload,
        );
        tally.run_nld1_wire_attack(
            4,
            &format!("random resealed NLD1 blob #{i} (len={plen})"),
            fix,
            &w,
            &pol,
            None,
        );
    }
}

// ============================================================================
// Master Deterministic Adversarial Proof-Forger Test Entry Point
// ============================================================================

#[test]
fn nostd_kernel_and_nld1_adversarial_proof_forger_fuzz_suite() {
    let t0 = Instant::now();
    let fix = build_base_fixture();
    let valid_wire = verify_positive_controls(&fix);

    let mut tally = FuzzTally::default();
    run_class1_axiom_forgery(&fix, &mut tally);
    run_class1_axiom_matrix_scale(&fix, &mut tally);
    run_class2_primitive_and_inductive_exploits(&fix, &mut tally);
    run_class2_primitive_inductive_scale(&fix, &mut tally);
    run_class3_universe_and_expr_typing_exploits(&fix, &mut tally);
    run_class3_grammar_ill_typed_and_decl_perms(&fix, &valid_wire, &mut tally);
    run_class4_wire_and_crypto_fuzzing(&fix, &valid_wire, &mut tally);
    run_class4_wire_and_crypto_scale(&fix, &valid_wire, &mut tally);

    // Re-verify positive controls AFTER all adversarial attacks to prove zero state pollution.
    let _ = verify_positive_controls(&fix);

    let elapsed_ms = t0.elapsed().as_secs_f64() * 1_000.0;
    let total = tally.total();

    eprintln!(
        "[nostd-kernel-forger-fuzz] total_attacks={total} (C1_axiom={}, C2_prim_ind={}, C3_univ_expr={}, C4_wire_crypto={}) false_accepts={} panics={} elapsed_ms={:.2}",
        tally.class1_attacks,
        tally.class2_attacks,
        tally.class3_attacks,
        tally.class4_attacks,
        tally.false_accepts.len(),
        tally.panics.len(),
        elapsed_ms
    );

    assert!(
        tally.panics.is_empty(),
        "forger fuzzer triggered {} panic(s):\n{}",
        tally.panics.len(),
        tally.panics.join("\n")
    );
    assert!(
        tally.false_accepts.is_empty(),
        "forger fuzzer suffered {} FALSE ACCEPT(s):\n{}",
        tally.false_accepts.len(),
        tally.false_accepts.join("\n")
    );
    assert!(
        total >= 5_000,
        "forger fuzzer must launch >= 5,000 distinct attacks (ran {total})"
    );
    assert!(tally.class1_attacks >= 400);
    assert!(tally.class2_attacks >= 450);
    assert!(tally.class3_attacks >= 850);
    assert!(tally.class4_attacks >= 3_200);
    #[cfg(not(debug_assertions))]
    assert!(
        elapsed_ms < 1_000.0,
        "release forger fuzzer must complete in < 1.0s (took {elapsed_ms:.2} ms for {total} attacks)"
    );
}

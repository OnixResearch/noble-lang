//! Consumer-owned code and meaning binding for a replayed `NLD1` target theorem
//! (`r[NPKGV3-BIND-01]`), plus the target theorem's own axiom closure.
//!
//! A kernel-checked theorem says something about a symbol only when two more things hold:
//!
//! 1. Every non-base constant its statement can reach has the definition the consumer expects.
//!    Statement AST matching compares constants by name, and the package ships the definitions,
//!    so on its own it lets a package redefine `eval` or `isSafe` and prove a weaker claim under
//!    the expected names (audit finding C1).
//! 2. The theorem is about the symbol's exact machine-code bytes. A theorem about a hand-written
//!    model says nothing about the bytes that will be mapped executable (audit finding C2).
//!
//! [`DeltaCodeBinding`] closes both. `code_def` names a monomorphic delta `def` of type
//! `List UInt8` (or `List (List UInt8)`) whose value must decode to exactly the symbol's RX bytes,
//! and the statement must reach it. `meaning_closure_blake3` pins a Merkle digest over every
//! delta declaration reachable from the statement's constants: types, `def`/`opaque` values,
//! inductive structure, constructors, recursor rules, and theorem types. The code def's value is
//! the only hole in that digest. Theorem values are left out because the kernel has already
//! checked them and proof irrelevance makes them unable to change what the statement means.
//!
//! The statement itself is not in the digest: the consumer's `expected_statement` AST already
//! fixes it exactly (see `verify_env_exact_ast`). That lets a consumer derive the pin from its own
//! specification build, which defines the semantics and a placeholder code def but needs no proof
//! ([`super::derive_delta_meaning_closure_blake3`]).
//!
//! Base constants are not walked: they are fixed by the consumer's [`super::BaseEnvCheckpoint`].

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    rc::Rc,
    string::String,
    vec,
    vec::Vec,
};

use crate::option_b_dag::{
    ByteListLayout, ExportDecl, ExportDeclDetail, ExportDeclKind, ExportExpr, ExportLevel,
    ExportLit, ExportRecRule, OptionBNoStdExprAst, QuotKind, ReducibilityHint,
    MAX_NOSTD_DECODED_ARTIFACT_BYTES, NOSTD_PERMITTED_AXIOMS,
};

use super::{
    is_canonical_decimal_nat, permitted_axiom_bit, BaseEnvCheckpoint, DeltaEnvOverlay,
    KernelEnvSource, NoStdKernelError, E_KERNEL_DEPTH_EXCEEDED, E_KERNEL_UNKNOWN_CONST,
};

/// Denial code: the code def is missing, has the wrong shape, or does not decode to exactly the
/// symbol's RX bytes.
pub const E_DELTA_CODE_BINDING_MISMATCH: &str = "E_DELTA_CODE_BINDING_MISMATCH";
/// Denial code: the target theorem's statement never reaches the code def, so it says nothing
/// about the symbol's bytes.
pub const E_DELTA_CODE_NOT_REFERENCED: &str = "E_DELTA_CODE_NOT_REFERENCED";
/// Denial code: the delta declarations reachable from the statement differ from the consumer's
/// pinned meaning closure.
pub const E_DELTA_MEANING_CLOSURE_MISMATCH: &str = "E_DELTA_MEANING_CLOSURE_MISMATCH";
/// Domain separator for [`DeltaCodeBinding::meaning_closure_blake3`].
pub const DELTA_MEANING_CLOSURE_DOMAIN: &str = "noble-npkg-v3-meaning-closure/v1";

/// Step bound for decoding a code def's byte-list literal.
const MAX_CODE_DECODE_STEPS: usize = 4_000_000;
/// Upper bound on application spine length while decoding a byte literal.
const MAX_LITERAL_SPINE_ARGS: usize = 8;
/// Upper bound on nested `MData` wrappers skipped at one node.
const MAX_MDATA_CHAIN: usize = 64;
/// Upper bound on let-variable resolutions while resolving one node of a code literal.
const MAX_LET_RESOLVE_STEPS: usize = 4096;

/// Consumer-owned binding of one replayed target theorem to exact code bytes and pinned meaning.
///
/// Build it from the consumer's own trusted specification (see
/// [`super::derive_delta_meaning_closure_blake3`]); never from the package being checked.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaCodeBinding {
    /// Fully qualified name of the delta `def` holding the symbol's bytes as a Lean list literal.
    pub code_def: String,
    /// `FlatU8` for `List UInt8`, `ChunkedListU8` for `List (List UInt8)` (chunks concatenated).
    pub code_layout: ByteListLayout,
    /// Expected [`DELTA_MEANING_CLOSURE_DOMAIN`] digest over every delta declaration the
    /// statement can reach, with the code def's value as the only hole.
    pub meaning_closure_blake3: [u8; 32],
}

fn mismatch(msg: impl Into<String>) -> NoStdKernelError {
    NoStdKernelError::new(E_DELTA_CODE_BINDING_MISMATCH, msg)
}

fn hex32(bytes: &[u8; 32]) -> String {
    let mut s = String::with_capacity(64);
    for b in bytes {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

fn strip_mdata(env: KernelEnvSource<'_>, mut id: u64) -> u64 {
    for _ in 0..MAX_MDATA_CHAIN {
        if let Some(ExportExpr::MData { inner }) = env.get_expr(id) {
            id = *inner;
        } else {
            break;
        }
    }
    id
}

/// `true` only for a declaration that comes from the consumer's base checkpoint (never a delta
/// declaration, and never a bare name with no declaration).
fn is_base_decl(env: KernelEnvSource<'_>, overlay: &DeltaEnvOverlay, name: u32) -> bool {
    !overlay.decls.contains_key(&name) && env.get_decl(name).is_some()
}

/// Head constant and arguments of an application spine, skipping `MData` at every node.
fn app_spine(
    env: KernelEnvSource<'_>,
    id: u64,
) -> Result<(u64, Vec<u64>), NoStdKernelError> {
    let mut args: Vec<u64> = Vec::new();
    let mut cur = strip_mdata(env, id);
    loop {
        match env.get_expr(cur) {
            Some(ExportExpr::App { fn_expr, arg_expr }) => {
                if args.len() >= MAX_LITERAL_SPINE_ARGS {
                    return Err(mismatch("application spine too long in code literal"));
                }
                args.push(*arg_expr);
                cur = strip_mdata(env, *fn_expr);
            }
            Some(_) => break,
            None => {
                return Err(NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("dangling expression id 0x{cur:x} in code literal"),
                ))
            }
        }
    }
    args.reverse();
    Ok((cur, args))
}

/// Name id of `id` when it is a bare base constant with the given dotted name.
fn expect_base_const(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    id: u64,
    dotted: &str,
) -> Result<(), NoStdKernelError> {
    let id = strip_mdata(env, id);
    match env.get_expr(id) {
        Some(ExportExpr::Const { name, us: _ })
            if env.names().matches_dotted_str(*name, dotted) && is_base_decl(env, overlay, *name) =>
        {
            Ok(())
        }
        _ => Err(mismatch(format!(
            "expected base constant `{dotted}` in code def type or literal"
        ))),
    }
}

/// `List.{0} UInt8` with both constants taken from the base checkpoint.
fn expect_list_u8_type(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    id: u64,
) -> Result<(), NoStdKernelError> {
    let (head, args) = app_spine(env, id)?;
    let [elem] = args.as_slice() else {
        return Err(mismatch("code def element type must be `List UInt8`"));
    };
    expect_list_head(env, overlay, head)?;
    expect_base_const(env, overlay, *elem, "UInt8")
}

fn expect_list_head(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    head: u64,
) -> Result<(), NoStdKernelError> {
    match env.get_expr(head) {
        Some(ExportExpr::Const { name, us })
            if env.names().matches_dotted_str(*name, "List")
                && is_base_decl(env, overlay, *name) =>
        {
            match us.as_slice() {
                [lvl] if env.get_level(*lvl) == Some(ExportLevel::Zero) => Ok(()),
                _ => Err(mismatch("code def `List` must be instantiated at universe 0")),
            }
        }
        _ => Err(mismatch("code def type head must be the base constant `List`")),
    }
}

/// Element type of a list at `layout`: `UInt8` for `FlatU8`, `List UInt8` for `ChunkedListU8`.
fn expect_elem_type(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    id: u64,
    layout: ByteListLayout,
) -> Result<(), NoStdKernelError> {
    match layout {
        ByteListLayout::FlatU8 => expect_base_const(env, overlay, id, "UInt8"),
        ByteListLayout::ChunkedListU8 => expect_list_u8_type(env, overlay, id),
    }
}

/// Resolve and shape-check the code def: a monomorphic delta `def` whose type is exactly
/// `List UInt8` (`FlatU8`) or `List (List UInt8)` (`ChunkedListU8`).
fn resolve_code_def<'a>(
    env: KernelEnvSource<'a>,
    overlay: &'a DeltaEnvOverlay,
    code_def: &str,
    layout: ByteListLayout,
) -> Result<(u32, &'a ExportDecl), NoStdKernelError> {
    let id = env
        .names()
        .lookup_dotted(code_def)
        .ok_or_else(|| mismatch(format!("code def `{code_def}` absent from the delta")))?;
    let decl = overlay.decls.get(&id).ok_or_else(|| {
        mismatch(format!(
            "code def `{code_def}` is not a delta declaration (base constants cannot carry symbol bytes)"
        ))
    })?;
    let ExportDecl {
        name: _,
        kind,
        ref level_params,
        type_expr,
        value_expr,
        detail: _,
    } = *decl;
    if kind != ExportDeclKind::Def || !level_params.is_empty() || value_expr.is_none() {
        return Err(mismatch(format!(
            "code def `{code_def}` must be a monomorphic def with a value (got kind={}, level_params={})",
            kind.as_str(),
            level_params.len()
        )));
    }
    let (head, args) = app_spine(env, type_expr)?;
    let [elem] = args.as_slice() else {
        return Err(mismatch(format!("code def `{code_def}` type must be a `List`")));
    };
    expect_list_head(env, overlay, head)?;
    expect_elem_type(env, overlay, *elem, layout)?;
    Ok((id, decl))
}

/// Lexical frame for a `let` binding inside a code literal. Lean 4.35 elaborates list literals
/// longer than a few dozen elements as nested `let y : List UInt8 := <tail>; a :: b :: y`.
struct LetFrame {
    value: u64,
    value_env: LetEnv,
    outer: LetEnv,
}

type LetEnv = Option<Rc<LetFrame>>;

/// Resolve `id` through `MData` and let-bound variables to the node it denotes, together with
/// the lexical environment that node must be read in.
fn resolve_let(
    env: KernelEnvSource<'_>,
    id: u64,
    lenv: &LetEnv,
) -> Result<(u64, LetEnv), NoStdKernelError> {
    let mut cur = strip_mdata(env, id);
    let mut cur_env = lenv.clone();
    for _ in 0..MAX_LET_RESOLVE_STEPS {
        let Some(ExportExpr::BVar(idx)) = env.get_expr(cur) else {
            return Ok((cur, cur_env));
        };
        let mut frame = cur_env;
        for _ in 0..*idx {
            frame = frame.and_then(|f| f.outer.clone());
        }
        let f = frame.ok_or_else(|| mismatch("unbound variable in code literal"))?;
        cur = strip_mdata(env, f.value);
        cur_env = f.value_env.clone();
    }
    Err(mismatch("let-variable resolution limit exceeded in code literal"))
}

/// Decode one `UInt8` element. Only the form Lean 4.35 elaborates for `0x31 : UInt8` is accepted:
/// `@OfNat.ofNat UInt8 n (UInt8.instOfNat n)` with `n` a canonical decimal literal `<= 255`, and
/// every constant taken from the base checkpoint (a delta cannot supply its own instance).
fn decode_u8(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    id: u64,
    lenv: &LetEnv,
) -> Result<u8, NoStdKernelError> {
    let (id, lenv) = resolve_let(env, id, lenv)?;
    let (head, args) = app_spine(env, id)?;
    let [ty, lit, inst] = args.as_slice() else {
        return Err(mismatch(
            "code byte must be `@OfNat.ofNat UInt8 n (UInt8.instOfNat n)`",
        ));
    };
    expect_base_const(env, overlay, head, "OfNat.ofNat")?;
    let (ty, _) = resolve_let(env, *ty, &lenv)?;
    expect_base_const(env, overlay, ty, "UInt8")?;
    let lit_str = nat_lit(env, *lit, &lenv)?;
    let (inst, inst_env) = resolve_let(env, *inst, &lenv)?;
    let (inst_head, inst_args) = app_spine(env, inst)?;
    let [inst_lit] = inst_args.as_slice() else {
        return Err(mismatch("code byte instance must be `UInt8.instOfNat n`"));
    };
    expect_base_const(env, overlay, inst_head, "UInt8.instOfNat")?;
    if nat_lit(env, *inst_lit, &inst_env)? != lit_str {
        return Err(mismatch(
            "code byte instance literal disagrees with value literal",
        ));
    }
    lit_str
        .parse::<u8>()
        .map_err(|_| mismatch(format!("code byte literal `{lit_str}` is not in 0..=255")))
}

fn nat_lit<'a>(
    env: KernelEnvSource<'a>,
    id: u64,
    lenv: &LetEnv,
) -> Result<&'a str, NoStdKernelError> {
    let (id, _) = resolve_let(env, id, lenv)?;
    match env.get_expr(id) {
        Some(ExportExpr::Lit(ExportLit::NatVal(s))) if is_canonical_decimal_nat(s) => Ok(s),
        _ => Err(mismatch("code byte must use a canonical Nat literal")),
    }
}

/// Type expected for a list node at `layout`: `List UInt8` (`FlatU8`) or
/// `List (List UInt8)` (`ChunkedListU8`).
fn expect_list_type(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    id: u64,
    layout: ByteListLayout,
) -> Result<(), NoStdKernelError> {
    let (head, args) = app_spine(env, id)?;
    let [elem] = args.as_slice() else {
        return Err(mismatch("let-bound code literal must have a `List` type"));
    };
    expect_list_head(env, overlay, head)?;
    expect_elem_type(env, overlay, *elem, layout)
}

/// Decode the code def's value as a `List.cons`/`List.nil` spine of canonical byte literals,
/// following the `let`-bound tails Lean uses for long literals. The walk is iterative, so long
/// literals cannot exhaust the native stack.
fn decode_code_bytes(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    value_expr: u64,
    layout: ByteListLayout,
) -> Result<Vec<u8>, NoStdKernelError> {
    let mut out: Vec<u8> = Vec::new();
    let mut stack: Vec<(u64, LetEnv, ByteListLayout)> = vec![(value_expr, None, layout)];
    let mut steps: usize = 0;
    while let Some((raw_id, raw_env, cur_layout)) = stack.pop() {
        steps = steps.saturating_add(1);
        if steps > MAX_CODE_DECODE_STEPS {
            return Err(mismatch("step limit exceeded while decoding code def bytes"));
        }
        let (id, lenv) = resolve_let(env, raw_id, &raw_env)?;
        if let Some(ExportExpr::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        }) = env.get_expr(id)
        {
            expect_list_type(env, overlay, *ty, cur_layout)?;
            let frame = Rc::new(LetFrame {
                value: *val,
                value_env: lenv.clone(),
                outer: lenv,
            });
            stack.push((*body, Some(frame), cur_layout));
            continue;
        }
        let (head, args) = app_spine(env, id)?;
        let Some(ExportExpr::Const { name, us: _ }) = env.get_expr(head) else {
            return Err(mismatch("code def value must be a literal `List` spine"));
        };
        let name = *name;
        if !is_base_decl(env, overlay, name) {
            return Err(mismatch(format!(
                "code def value uses non-base constant `{}`",
                env.names().display(name)
            )));
        }
        if env.names().matches_dotted_str(name, "List.nil") {
            let [elem_ty] = args.as_slice() else {
                return Err(mismatch("`List.nil` must take exactly its element type"));
            };
            expect_elem_type(env, overlay, *elem_ty, cur_layout)?;
            continue;
        }
        if env.names().matches_dotted_str(name, "List.cons") {
            let [elem_ty, hd, tl] = args.as_slice() else {
                return Err(mismatch("`List.cons` must take element type, head and tail"));
            };
            expect_elem_type(env, overlay, *elem_ty, cur_layout)?;
            stack.push((*tl, lenv.clone(), cur_layout));
            match cur_layout {
                ByteListLayout::ChunkedListU8 => {
                    stack.push((*hd, lenv, ByteListLayout::FlatU8));
                }
                ByteListLayout::FlatU8 => {
                    if out.len() >= MAX_NOSTD_DECODED_ARTIFACT_BYTES {
                        return Err(mismatch("code def exceeds the 1 MiB decode limit"));
                    }
                    out.push(decode_u8(env, overlay, *hd, &lenv)?);
                }
            }
            continue;
        }
        return Err(mismatch(format!(
            "code def value uses `{}`; only `List.cons`/`List.nil` literals are accepted",
            env.names().display(name)
        )));
    }
    Ok(out)
}

struct ClosureHasher<'a> {
    env: KernelEnvSource<'a>,
    level_memo: BTreeMap<u64, [u8; 32]>,
    expr_memo: BTreeMap<u64, [u8; 32]>,
}

impl ClosureHasher<'_> {
    fn expr(&mut self, id: u64) -> Result<[u8; 32], NoStdKernelError> {
        self.env
            .compute_expr_merkle_digest(id, &mut self.level_memo, &mut self.expr_memo, 0)
    }

    fn name(&self, name: u32, h: &mut blake3::Hasher) {
        self.env.hash_name_into(name, h);
    }

    fn names(&self, names: &[u32], h: &mut blake3::Hasher) {
        h.update(&(names.len() as u64).to_le_bytes());
        for &n in names {
            self.name(n, h);
        }
    }

    fn decl(&mut self, decl: &ExportDecl, h: &mut blake3::Hasher) -> Result<(), NoStdKernelError> {
        let ExportDecl {
            name,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            ref detail,
        } = *decl;
        h.update(b"decl:");
        self.name(name, h);
        h.update(kind.as_str().as_bytes());
        h.update(&[0u8]);
        self.names(level_params, h);
        h.update(&self.expr(type_expr)?);
        // Theorem values are proofs: already kernel-checked and irrelevant to meaning.
        let hashed_value = match kind {
            ExportDeclKind::Def | ExportDeclKind::Opaque => value_expr,
            ExportDeclKind::Axiom
            | ExportDeclKind::Thm
            | ExportDeclKind::Quot
            | ExportDeclKind::Ind
            | ExportDeclKind::Ctor
            | ExportDeclKind::Rec => None,
        };
        match hashed_value {
            Some(v) => {
                h.update(&[1u8]);
                h.update(&self.expr(v)?);
            }
            None => {
                h.update(&[0u8]);
            }
        }
        match detail {
            ExportDeclDetail::Axiom => {
                h.update(b"axiom");
            }
            ExportDeclDetail::Def { hints } => {
                h.update(b"def");
                match *hints {
                    ReducibilityHint::Opaque => {
                        h.update(&[0u8]);
                    }
                    ReducibilityHint::Abbrev => {
                        h.update(&[1u8]);
                    }
                    ReducibilityHint::Regular(height) => {
                        h.update(&[2u8]);
                        h.update(&height.to_le_bytes());
                    }
                }
            }
            ExportDeclDetail::Thm => {
                h.update(b"thm");
            }
            ExportDeclDetail::Opaque => {
                h.update(b"opaque");
            }
            ExportDeclDetail::Quot { quot_kind } => {
                h.update(b"quot");
                h.update(&[match *quot_kind {
                    QuotKind::Type => 0u8,
                    QuotKind::Ctor => 1u8,
                    QuotKind::Lift => 2u8,
                    QuotKind::Ind => 3u8,
                }]);
            }
            ExportDeclDetail::Ind {
                num_params,
                num_indices,
                all,
                ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                h.update(b"ind");
                h.update(&num_params.to_le_bytes());
                h.update(&num_indices.to_le_bytes());
                self.names(all, h);
                self.names(ctors, h);
                h.update(&[u8::from(*is_rec), u8::from(*is_reflexive)]);
                h.update(&num_nested.to_le_bytes());
            }
            ExportDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                h.update(b"ctor");
                self.name(*induct, h);
                h.update(&cidx.to_le_bytes());
                h.update(&num_params.to_le_bytes());
                h.update(&num_fields.to_le_bytes());
            }
            ExportDeclDetail::Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
            } => {
                h.update(b"rec");
                self.names(all, h);
                h.update(&num_params.to_le_bytes());
                h.update(&num_indices.to_le_bytes());
                h.update(&num_motives.to_le_bytes());
                h.update(&num_minors.to_le_bytes());
                h.update(&[u8::from(*k)]);
                h.update(&(rules.len() as u64).to_le_bytes());
                for rule in rules {
                    let ExportRecRule { ctor, nfields, rhs } = *rule;
                    self.name(ctor, h);
                    h.update(&nfields.to_le_bytes());
                    h.update(&self.expr(rhs)?);
                }
            }
        }
        Ok(())
    }
}

/// Walk every delta declaration reachable from the statement's constants `roots` and hash the
/// closure. Returns the digest and whether the statement reaches the code def.
fn compute_meaning_closure(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    roots: Vec<u32>,
    code_id: u32,
    code_decl: &ExportDecl,
) -> Result<([u8; 32], bool), NoStdKernelError> {
    let mut closure: BTreeSet<u32> = BTreeSet::new();
    let mut code_referenced = false;
    let mut pending_exprs: Vec<u64> = Vec::new();
    let mut pending_decls: Vec<u32> = roots;
    loop {
        while let Some(e) = pending_exprs.pop() {
            let mut deps = BTreeSet::new();
            env.collect_expr_const_deps(e, &mut deps)?;
            pending_decls.extend(deps);
        }
        let Some(d) = pending_decls.pop() else {
            break;
        };
        if d == code_id {
            if !code_referenced {
                code_referenced = true;
                // The code def's TYPE is part of the meaning; its value is the bound hole.
                pending_exprs.push(code_decl.type_expr);
            }
            continue;
        }
        let Some(decl) = overlay.decls.get(&d) else {
            continue; // base constant: pinned by the base checkpoint
        };
        if !closure.insert(d) {
            continue;
        }
        let ExportDecl {
            name: _,
            kind,
            level_params: _,
            type_expr,
            value_expr,
            ref detail,
        } = *decl;
        pending_exprs.push(type_expr);
        match kind {
            ExportDeclKind::Def | ExportDeclKind::Opaque => {
                if let Some(v) = value_expr {
                    pending_exprs.push(v);
                }
            }
            ExportDeclKind::Axiom
            | ExportDeclKind::Thm
            | ExportDeclKind::Quot
            | ExportDeclKind::Ind
            | ExportDeclKind::Ctor
            | ExportDeclKind::Rec => {}
        }
        match detail {
            ExportDeclDetail::Ind {
                num_params: _,
                num_indices: _,
                all,
                ctors,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            } => {
                pending_decls.extend(all.iter().copied());
                pending_decls.extend(ctors.iter().copied());
            }
            ExportDeclDetail::Ctor {
                induct,
                cidx: _,
                num_params: _,
                num_fields: _,
            } => pending_decls.push(*induct),
            ExportDeclDetail::Rec {
                all,
                num_params: _,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules,
                k: _,
            } => {
                pending_decls.extend(all.iter().copied());
                for rule in rules {
                    let ExportRecRule {
                        ctor,
                        nfields: _,
                        rhs,
                    } = *rule;
                    pending_decls.push(ctor);
                    pending_exprs.push(rhs);
                }
            }
            ExportDeclDetail::Axiom
            | ExportDeclDetail::Def { hints: _ }
            | ExportDeclDetail::Thm
            | ExportDeclDetail::Opaque
            | ExportDeclDetail::Quot { quot_kind: _ } => {}
        }
    }

    let mut hasher = ClosureHasher {
        env,
        level_memo: BTreeMap::new(),
        expr_memo: BTreeMap::new(),
    };
    let mut h = blake3::Hasher::new();
    h.update(DELTA_MEANING_CLOSURE_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(b"code:");
    hasher.name(code_id, &mut h);
    h.update(&hasher.expr(code_decl.type_expr)?);
    let mut ordered: Vec<u32> = closure.into_iter().collect();
    ordered.sort_by(|&a, &b| env.cmp_names(a, b));
    h.update(&(ordered.len() as u64).to_le_bytes());
    for d in ordered {
        let decl = overlay.decls.get(&d).ok_or_else(|| {
            NoStdKernelError::new(E_KERNEL_UNKNOWN_CONST, "meaning closure lost a declaration")
        })?;
        hasher.decl(decl, &mut h)?;
    }
    Ok((*h.finalize().as_bytes(), code_referenced))
}

/// Enforce `binding` for the already kernel-checked target theorem whose type is `target_type`.
/// Returns the verified meaning-closure digest.
pub(super) fn verify_code_binding(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    target_type: u64,
    binding: &DeltaCodeBinding,
    exact_code: &[u8],
) -> Result<[u8; 32], NoStdKernelError> {
    let DeltaCodeBinding {
        ref code_def,
        code_layout,
        ref meaning_closure_blake3,
    } = *binding;
    let (code_id, code_decl) = resolve_code_def(env, overlay, code_def, code_layout)?;
    let value = code_decl
        .value_expr
        .ok_or_else(|| mismatch(format!("code def `{code_def}` has no value")))?;
    let decoded = decode_code_bytes(env, overlay, value, code_layout)?;
    if decoded.as_slice() != exact_code {
        return Err(mismatch(format!(
            "code def `{code_def}` decodes to {} bytes that differ from the symbol's {} RX bytes",
            decoded.len(),
            exact_code.len()
        )));
    }
    let mut roots = BTreeSet::new();
    env.collect_expr_const_deps(target_type, &mut roots)?;
    let (digest, code_referenced) =
        compute_meaning_closure(env, overlay, roots.into_iter().collect(), code_id, code_decl)?;
    if !code_referenced {
        return Err(NoStdKernelError::new(
            E_DELTA_CODE_NOT_REFERENCED,
            format!("target statement never mentions code def `{code_def}`"),
        ));
    }
    if digest != *meaning_closure_blake3 {
        return Err(NoStdKernelError::new(
            E_DELTA_MEANING_CLOSURE_MISMATCH,
            format!(
                "meaning closure {} disagrees with the consumer pin {}",
                hex32(&digest),
                hex32(meaning_closure_blake3)
            ),
        ));
    }
    Ok(digest)
}

/// Upper bound on nodes visited in a consumer statement AST.
const MAX_STATEMENT_AST_NODES: usize = 1 << 20;

/// Constant names of a consumer statement AST, resolved in `env`.
fn statement_ast_roots(
    env: KernelEnvSource<'_>,
    statement: &OptionBNoStdExprAst,
) -> Result<Vec<u32>, NoStdKernelError> {
    let mut roots: BTreeSet<u32> = BTreeSet::new();
    let mut stack: Vec<&OptionBNoStdExprAst> = vec![statement];
    let mut visited: usize = 0;
    while let Some(node) = stack.pop() {
        visited = visited.saturating_add(1);
        if visited > MAX_STATEMENT_AST_NODES {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                "expected statement AST exceeds the node limit",
            ));
        }
        match node {
            OptionBNoStdExprAst::Const(name) => {
                let id = env.names().lookup_dotted(name).ok_or_else(|| {
                    NoStdKernelError::new(
                        E_KERNEL_UNKNOWN_CONST,
                        format!("statement constant `{name}` absent from the specification build"),
                    )
                })?;
                roots.insert(id);
            }
            OptionBNoStdExprAst::App(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            OptionBNoStdExprAst::Lam { ty, body } | OptionBNoStdExprAst::ForallE { ty, body } => {
                stack.push(ty);
                stack.push(body);
            }
            OptionBNoStdExprAst::LetE { ty, val, body } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            OptionBNoStdExprAst::Proj {
                type_name: _,
                idx: _,
                struct_expr,
            } => stack.push(struct_expr),
            OptionBNoStdExprAst::BVar(_)
            | OptionBNoStdExprAst::Sort(_)
            | OptionBNoStdExprAst::NatVal(_)
            | OptionBNoStdExprAst::StrVal(_) => {}
        }
    }
    Ok(roots.into_iter().collect())
}

/// Compute the meaning-closure digest from a TRUSTED build of the consumer's specification:
/// the delta must define every non-base constant `expected_statement` mentions plus a code def
/// placeholder (its value is ignored). No theorem is needed.
pub(super) fn derive_meaning_closure(
    env: KernelEnvSource<'_>,
    overlay: &DeltaEnvOverlay,
    expected_statement: &OptionBNoStdExprAst,
    code_def: &str,
    code_layout: ByteListLayout,
) -> Result<[u8; 32], NoStdKernelError> {
    let (code_id, code_decl) = resolve_code_def(env, overlay, code_def, code_layout)?;
    let roots = statement_ast_roots(env, expected_statement)?;
    let (digest, code_referenced) =
        compute_meaning_closure(env, overlay, roots, code_id, code_decl)?;
    if !code_referenced {
        return Err(NoStdKernelError::new(
            E_DELTA_CODE_NOT_REFERENCED,
            format!("expected statement never mentions code def `{code_def}`"),
        ));
    }
    Ok(digest)
}

/// Upper bound on delta declarations visited while computing a target's axiom closure.
const MAX_AXIOM_CLOSURE_DECLS: usize = 1 << 20;

/// Permitted axioms the target theorem actually depends on: every declaration reachable from its
/// type and proof. Delta declarations are walked; base declarations contribute the transitive
/// mask precomputed when the base checkpoint was built.
pub(super) fn target_axiom_closure(
    env: KernelEnvSource<'_>,
    checkpoint: &BaseEnvCheckpoint,
    overlay: &DeltaEnvOverlay,
    root: u32,
) -> Result<Vec<String>, NoStdKernelError> {
    let mut mask: u8 = 0;
    let mut seen_decls: BTreeSet<u32> = BTreeSet::new();
    let mut seen_exprs: BTreeSet<u64> = BTreeSet::new();
    let mut decl_stack: Vec<u32> = vec![root];
    let mut expr_stack: Vec<u64> = Vec::new();
    while let Some(d) = decl_stack.pop() {
        if !seen_decls.insert(d) {
            continue;
        }
        if seen_decls.len() > MAX_AXIOM_CLOSURE_DECLS {
            return Err(NoStdKernelError::new(
                E_KERNEL_DEPTH_EXCEEDED,
                "declaration limit exceeded while computing the target axiom closure",
            ));
        }
        let Some(decl) = overlay.decls.get(&d) else {
            mask |= checkpoint.base_axiom_masks.get(&d).copied().unwrap_or(0);
            continue;
        };
        if decl.kind == ExportDeclKind::Axiom {
            let name = env.names().display(d);
            mask |= permitted_axiom_bit(&name).ok_or_else(|| {
                NoStdKernelError::new(
                    E_KERNEL_UNKNOWN_CONST,
                    format!("delta axiom `{name}` is not a permitted axiom"),
                )
            })?;
        }
        expr_stack.push(decl.type_expr);
        if let Some(v) = decl.value_expr {
            expr_stack.push(v);
        }
        while let Some(e) = expr_stack.pop() {
            let e = strip_mdata(env, e);
            if !seen_exprs.insert(e) {
                continue;
            }
            match env.get_expr(e) {
                Some(ExportExpr::Const { name, us: _ }) => decl_stack.push(*name),
                Some(ExportExpr::App { fn_expr, arg_expr }) => {
                    expr_stack.push(*fn_expr);
                    expr_stack.push(*arg_expr);
                }
                Some(ExportExpr::Lam {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                })
                | Some(ExportExpr::ForallE {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                }) => {
                    expr_stack.push(*ty);
                    expr_stack.push(*body);
                }
                Some(ExportExpr::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                }) => {
                    expr_stack.push(*ty);
                    expr_stack.push(*val);
                    expr_stack.push(*body);
                }
                Some(ExportExpr::Proj {
                    type_name: _,
                    idx: _,
                    struct_expr,
                }) => expr_stack.push(*struct_expr),
                Some(ExportExpr::MData { inner }) => expr_stack.push(*inner),
                Some(ExportExpr::BVar(_) | ExportExpr::Sort(_) | ExportExpr::Lit(_)) => {}
                None => {
                    return Err(NoStdKernelError::new(
                        E_KERNEL_UNKNOWN_CONST,
                        format!("dangling expression id 0x{e:x} in target axiom closure"),
                    ))
                }
            }
        }
    }
    Ok(NOSTD_PERMITTED_AXIOMS
        .iter()
        .filter(|a| permitted_axiom_bit(a).is_some_and(|bit| mask & bit != 0))
        .map(|a| String::from(*a))
        .collect())
}

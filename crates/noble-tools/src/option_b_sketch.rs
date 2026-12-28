#![forbid(unsafe_code)]
//! Untrusted Option B StoreWorld Lean 4.35 Proof-Sketch Generator & Dev/CI LMS Manifest Signer.
//!
//! Strictly outside the trusted TCB (`trust_role: "untrusted_proof_sketch_generator"` /
//! `"untrusted_dev_ci_signer"`, `execution_admitted: false`). Generated Lean modules and
//! dev/CI manifests carry ZERO authority until independently elaborated in the `noble-witness-check`
//! Option B sandbox and replayed through all three pinned independent kernels
//! (`nanoda_bin` 8 MiB + `con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`).

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, BuiltinCalleeResolver, LoadWidth, MemRegionClass,
    ScalarBinOp, StoreWidth, StoreWorldEntryPre, StoreWorldSsaProgram, StoreWorldStmt,
    WritableTableExtent,
};
use noble_verify_core::pqc_lms::{
    canonical_spec_manifest_signing_message, LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
};
use serde_json::json;

use crate::lms_signer::{decode_hex, encode_hex, TestLmsSigner};

const SPEC_PROFILE_MANIFEST_SCHEMA: &str = "noble-pcc-spec-profile-manifest/v1";
const SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN: &str = "noble-spec-profile-manifest-digest/v1";
const OPTB_BINDING_DEF_SPEC_ID: &str = "noble_optb_spec_id";
const OPTB_BINDING_DEF_CONTRACT_ID: &str = "noble_optb_contract_id";
const OPTB_BINDING_DEF_ABI_ID: &str = "noble_optb_abi_id";
const OPTB_BINDING_DEF_CANDIDATE_SSA: &str = "noble_optb_candidate_ssa_blake3";
const OPTB_BINDING_DEF_ARTIFACT: &str = "noble_optb_artifact_blake3";

fn decode_hex_fixed<const N: usize>(raw: &str, label: &str) -> Result<[u8; N], String> {
    let bytes = decode_hex(raw.trim()).map_err(|e| format!("invalid hex for {label}: {e}"))?;
    bytes
        .try_into()
        .map_err(|_| format!("{label} must be exactly {} hex chars ({N} bytes)", N * 2))
}

fn validate_lean_ident(name: &str, label: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err(format!("{label} must be non-empty"));
    }
    if !crate::crypto_so::is_ascii_ident(name) {
        return Err(format!(
            "{label} `{name}` must be a single ASCII Lean identifier [A-Za-z_][A-Za-z0-9_]*"
        ));
    }
    Ok(())
}

fn push_csv<T>(out: &mut String, items: &[T], mut write_item: impl FnMut(&mut String, &T)) {
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        write_item(out, item);
    }
}

fn push_lean_list<T>(out: &mut String, items: &[T], write_item: impl FnMut(&mut String, &T)) {
    out.push('[');
    push_csv(out, items, write_item);
    out.push(']');
}

fn lookup_table<T: PartialEq>(
    table: &[(T, &'static str)],
    key: T,
    fallback: &'static str,
) -> &'static str {
    table
        .iter()
        .find_map(|(k, v)| (*k == key).then_some(*v))
        .unwrap_or(fallback)
}

fn lean_binop_suffix(op: ScalarBinOp) -> &'static str {
    lookup_table(
        &[
            (ScalarBinOp::Add, "add"),
            (ScalarBinOp::Sub, "sub"),
            (ScalarBinOp::Mul, "mul"),
            (ScalarBinOp::Band, "band"),
            (ScalarBinOp::Bor, "bor"),
            (ScalarBinOp::Bxor, "bxor"),
            (ScalarBinOp::Shl, "shl"),
            (ScalarBinOp::Shr, "shr"),
            (ScalarBinOp::Eq, "eq"),
            (ScalarBinOp::Ne, "ne"),
            (ScalarBinOp::Ult, "ult"),
            (ScalarBinOp::Ule, "ule"),
            (ScalarBinOp::Slt, "slt"),
            (ScalarBinOp::Sle, "sle"),
        ],
        op,
        "add",
    )
}

fn lean_region_suffix(rc: MemRegionClass) -> &'static str {
    if rc == MemRegionClass::Ram {
        "ram"
    } else {
        "mmioVolatile"
    }
}

fn lean_load_width_suffix(w: LoadWidth) -> &'static str {
    lookup_table(
        &[
            (LoadWidth::U8, "u8"),
            (LoadWidth::U16, "u16"),
            (LoadWidth::U32, "u32"),
            (LoadWidth::U64, "u64"),
        ],
        w,
        "u64",
    )
}

fn lean_store_width_suffix(w: StoreWidth) -> &'static str {
    lookup_table(
        &[
            (StoreWidth::U8, "u8"),
            (StoreWidth::U16, "u16"),
            (StoreWidth::U32, "u32"),
            (StoreWidth::U64, "u64"),
        ],
        w,
        "u64",
    )
}

fn write_mem_stmt(
    out: &mut String,
    ctor: &str,
    rc: MemRegionClass,
    width_type: &str,
    width_suffix: &str,
    a: usize,
    b: usize,
    c: usize,
) {
    let _ = write!(
        out,
        "(X86_64StoreWorldSem.StoreWorldStmt.{ctor} X86_64StoreWorldSem.MemRegionClass.{} {width_type}.{width_suffix} {a} {b} {c})",
        lean_region_suffix(rc),
    );
}

fn write_call_stmt(
    out: &mut String,
    ctor: &str,
    dst: usize,
    callee_idx: usize,
    callee_hash: &str,
    args: &[usize],
) {
    let _ = write!(
        out,
        "(X86_64StoreWorldSem.StoreWorldStmt.{ctor} {dst} {callee_idx} \"{callee_hash}\" "
    );
    push_lean_list(out, args, |buf, a| {
        let _ = write!(buf, "{a}");
    });
    out.push(')');
}

fn write_nested_stmt(
    out: &mut String,
    header: &str,
    children: &[&StoreWorldStmt],
) -> Result<(), String> {
    out.push('(');
    out.push_str(header);
    for child in children {
        out.push(' ');
        render_store_world_stmt_lean(child, out)?;
    }
    out.push(')');
    Ok(())
}

fn render_store_world_stmt_lean(stmt: &StoreWorldStmt, out: &mut String) -> Result<(), String> {
    match stmt {
        StoreWorldStmt::Nop => out.push_str("X86_64StoreWorldSem.StoreWorldStmt.nop"),
        StoreWorldStmt::SetConst { dst, imm } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.setConst {dst} (BitVec.ofNat 64 {imm}))"
            );
        }
        StoreWorldStmt::Copy { dst, src } => {
            let _ = write!(out, "(X86_64StoreWorldSem.StoreWorldStmt.copy {dst} {src})");
        }
        StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.binOp X86_64CallLinkSem.ScalarBinOp.{} {dst} {lhs} {rhs})",
                lean_binop_suffix(*op)
            );
        }
        StoreWorldStmt::Load {
            rc,
            width,
            dst,
            base,
            idx,
        } => write_mem_stmt(
            out,
            "load",
            *rc,
            "X86_64CallLinkSem.LoadWidth",
            lean_load_width_suffix(*width),
            *dst,
            *base,
            *idx,
        ),
        StoreWorldStmt::LoadBE {
            rc,
            width,
            dst,
            base,
            idx,
        } => write_mem_stmt(
            out,
            "loadBE",
            *rc,
            "X86_64CallLinkSem.LoadWidth",
            lean_load_width_suffix(*width),
            *dst,
            *base,
            *idx,
        ),
        StoreWorldStmt::Store {
            rc,
            width,
            base,
            idx,
            val,
        } => write_mem_stmt(
            out,
            "store",
            *rc,
            "X86_64StoreWorldSem.StoreWidth",
            lean_store_width_suffix(*width),
            *base,
            *idx,
            *val,
        ),
        StoreWorldStmt::StoreBE {
            rc,
            width,
            base,
            idx,
            val,
        } => write_mem_stmt(
            out,
            "storeBE",
            *rc,
            "X86_64StoreWorldSem.StoreWidth",
            lean_store_width_suffix(*width),
            *base,
            *idx,
            *val,
        ),
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            write_call_stmt(out, "call", *dst, *callee_idx, callee_hash.as_str(), args);
        }
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        } => {
            write_call_stmt(out, "callSW", *dst, *callee_idx, callee_hash.as_str(), args);
        }
        StoreWorldStmt::IfNz {
            cond,
            then_body,
            else_body,
        } => {
            write_nested_stmt(
                out,
                &format!("X86_64StoreWorldSem.StoreWorldStmt.ifNz {cond}"),
                &[then_body, else_body],
            )?;
        }
        StoreWorldStmt::ForLoop {
            count_slot,
            iter_slot,
            body,
        } => {
            write_nested_stmt(
                out,
                &format!("X86_64StoreWorldSem.StoreWorldStmt.forLoop {count_slot} {iter_slot}"),
                &[body],
            )?;
        }
        StoreWorldStmt::Pair(s1, s2) => {
            write_nested_stmt(out, "X86_64StoreWorldSem.StoreWorldStmt.pair", &[s1, s2])?;
        }
        StoreWorldStmt::BreakIf { cond_slot } => {
            return Err(format!(
                "StoreWorldStmt::BreakIf (cond_slot={cond_slot}) is not in base X86_64StoreWorldSem; rewrite loop with structured flag"
            ));
        }
    }
    Ok(())
}

fn render_entry_pre_lean(pre: &StoreWorldEntryPre) -> Result<String, String> {
    let StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = pre;
    let render_pairs = |xs: &[(usize, u64)]| -> String {
        let mut s = String::new();
        push_lean_list(&mut s, xs, |buf, &(a, b)| {
            let _ = write!(buf, "({a}, {b})");
        });
        s
    };
    let mut rs = String::new();
    push_lean_list(&mut rs, readable_slices, |buf, &(a, b, m)| {
        let _ = write!(buf, "({a}, ({b}, {m}))");
    });

    let mut wt_items = Vec::with_capacity(writable_tables.len());
    for t in writable_tables {
        let WritableTableExtent {
            ptr_arg,
            cap_arg,
            elem_stride: _,
            max_cap,
        } = *t;
        let shift = t
            .stride_shift()
            .map_err(|e| format!("invalid writable_table stride: {e}"))?;
        wt_items.push(format!(
            "(X86_64CallLinkSem.TableExtentSpec.mk {ptr_arg} {cap_arg} {shift} {max_cap} Option.none Option.none)"
        ));
    }
    let wt = format!("[{}]", wt_items.join(", "));

    let mut ab = String::new();
    push_lean_list(&mut ab, arg_bounds, |buf, &(a, lo, hi)| {
        let _ = write!(buf, "({a}, ({lo}, {hi}))");
    });

    Ok(format!(
        "X86_64StoreWorldSem.StoreWorldEntryPre.mk {} {} {} {} {} {}",
        render_pairs(readable_const),
        render_pairs(writable_const),
        rs,
        wt,
        ab,
        if *has_world_token { "true" } else { "false" }
    ))
}

fn render_chunks_lean(bytes: &[u8], chunk_size: usize) -> String {
    let mut out = String::from("[\n");
    for (ci, chunk) in bytes.chunks(chunk_size).enumerate() {
        if ci > 0 {
            out.push_str(",\n");
        }
        out.push_str("  ");
        push_lean_list(&mut out, chunk, |buf, b| {
            let _ = write!(buf, "0x{b:02x}");
        });
    }
    out.push_str("\n]");
    out
}

/// Render a self-contained pure Lean 4.35 StoreWorld proof module matching
/// `noble_pcc::release::build_consumer_store_world_obligation` with `DirectExactDef`.
pub fn render_store_world_option_b_lean(
    parsed: &StoreWorldSsaProgram,
    artifact_bytes: &[u8],
    module_name: &str,
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    max_stack_bytes: u64,
    chunk_size: usize,
) -> Result<String, String> {
    validate_lean_ident(module_name, "module_name")?;
    if chunk_size == 0 || chunk_size > 128 {
        return Err(format!("chunk_size must be in 1..=128, got {chunk_size}"));
    }
    let mut body_lean = String::new();
    render_store_world_stmt_lean(parsed.body(), &mut body_lean)?;
    let entry_pre_lean = render_entry_pre_lean(parsed.entry_pre())?;
    let chunks_lean = render_chunks_lean(artifact_bytes, chunk_size);
    let artifact_b3 = *blake3::hash(artifact_bytes).as_bytes();
    let has_world = if parsed.entry_pre().has_world_token {
        "true"
    } else {
        "false"
    };

    Ok(format!(
        "import X86_64StoreWorldSem\n\n\
         namespace {module_name}\n\n\
         set_option maxRecDepth 65536\n\
         set_option maxHeartbeats 16000000\n\n\
         def prog : X86_64StoreWorldSem.StoreWorldProg :=\n\
         \x20\x20X86_64StoreWorldSem.StoreWorldProg.mk {num_slots} {frame_bytes}\n\
         \x20\x20\x20\x20{body_lean}\n\
         \x20\x20\x20\x20{ret_slot} {has_world}\n\n\
         def entryPre : X86_64StoreWorldSem.StoreWorldEntryPre :=\n\
         \x20\x20{entry_pre_lean}\n\n\
         def chunks : List (List UInt8) :=\n\
         {chunks_lean}\n\n\
         theorem validate_linked :\n\
         \x20\x20X86_64StoreWorldSem.validateStoreWorldLinked prog [] chunks chunks = true := rfl\n\n\
         theorem check_safe :\n\
         \x20\x20X86_64StoreWorldSem.checkStoreWorldSafe prog [] entryPre = true := rfl\n\n\
         theorem static_stack_bound :\n\
         \x20\x20X86_64StoreWorldSem.swStaticStackBound prog [] = {max_stack_bytes} := rfl\n\n\
         theorem nonvacuous :\n\
         \x20\x20∃ (init : X86_64MemSem.MemAbiInitState) (writable : List NobleMemSem.MemRange),\n\
         \x20\x20\x20\x20init.rsp0.toNat % 16 = 8 ∧\n\
         \x20\x20\x20\x20X86_64CallLinkSem.StackMemDisjoint init.rsp0 {max_stack_bytes} init.readable writable ∧\n\
         \x20\x20\x20\x20X86_64StoreWorldSem.SWEntryPreSat entryPre init writable :=\n\
         \x20\x20X86_64StoreWorldSem.checkSWEntryPreSat_sound_full entryPre {max_stack_bytes} (by decide) rfl\n\n\
         theorem sw_pcc_sound :\n\
         \x20\x20X86_64StoreWorldSem.validateStoreWorldLinked prog [] chunks chunks = true ∧\n\
         \x20\x20(∀ (init : X86_64MemSem.MemAbiInitState) (writable : List NobleMemSem.MemRange) (stackLimit : Nat)\n\
         \x20\x20\x20\x20(stackMem0 : NobleMemSem.Mem)\n\
         \x20\x20\x20\x20(_halign : init.rsp0.toNat % 16 = 8)\n\
         \x20\x20\x20\x20(_hstack : {max_stack_bytes} ≤ stackLimit)\n\
         \x20\x20\x20\x20(_hdisj : X86_64CallLinkSem.StackMemDisjoint init.rsp0 stackLimit init.readable writable)\n\
         \x20\x20\x20\x20(_hpre : X86_64StoreWorldSem.SWEntryPreSat entryPre init writable),\n\
         \x20\x20\x20\x20let spec := X86_64StoreWorldSem.evalStoreWorldProg prog []\n\
         \x20\x20\x20\x20\x20\x20init.rdi init.rsi init.rdx init.rcx init.mem0\n\
         \x20\x20\x20\x20∀ (havoc : Nat → X86_64CallLinkSem.CallerSavedHavoc),\n\
         \x20\x20\x20\x20\x20\x20∃ (steps : Nat) (post : X86_64CallLinkSem.CallLinkState),\n\
         \x20\x20\x20\x20\x20\x20\x20\x20X86_64StoreWorldSem.ExecStoreWorldLinked chunks.flatten []\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20havoc steps (X86_64CallLinkSem.initCallLinkState init writable stackLimit stackMem0) post ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20steps ≤ X86_64StoreWorldSem.swStepBound prog [] init ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.halted = true ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rax = spec.1 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(∀ addr : BitVec 64, post.mem addr = spec.2 addr) ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20NobleMemSem.memFramePreserved init.mem0 post.mem writable ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rbx = init.rbx0 ∧ post.rbp = init.rbp0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.r12 = init.r12_0 ∧ post.r13 = init.r13_0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.r14 = init.r14_0 ∧ post.r15 = init.r15_0 ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.rsp = init.rsp0 + 8#64 ∧ post.retPc = init.retAddr ∧\n\
         \x20\x20\x20\x20\x20\x20\x20\x20post.maxStackUsed ≤ {max_stack_bytes}) := by\n\
         \x20\x20refine ⟨validate_linked, ?_⟩\n\
         \x20\x20intro init writable stackLimit stackMem0 halign hstack hdisj hpre\n\
         \x20\x20have hstack' : X86_64StoreWorldSem.swStaticStackBound prog [] ≤ stackLimit := by\n\
         \x20\x20\x20\x20rw [static_stack_bound]; exact hstack\n\
         \x20\x20have hsafe := X86_64StoreWorldSem.checkStoreWorldSafe_sound prog [] entryPre\n\
         \x20\x20\x20\x20check_safe init writable hpre\n\
         \x20\x20have hres := X86_64StoreWorldSem.validateStoreWorldLinked_sound prog [] chunks chunks\n\
         \x20\x20\x20\x20validate_linked (fun _ h => by cases h)\n\
         \x20\x20\x20\x20init writable stackLimit stackMem0 halign hstack' hdisj hsafe\n\
         \x20\x20dsimp only [List.map] at hres\n\
         \x20\x20rw [static_stack_bound] at hres\n\
         \x20\x20exact hres\n\n\
         end {module_name}\n\n\
         def {OPTB_BINDING_DEF_SPEC_ID} : String := \"{spec_hex}\"\n\
         def {OPTB_BINDING_DEF_CONTRACT_ID} : String := \"{contract_hex}\"\n\
         def {OPTB_BINDING_DEF_ABI_ID} : String := \"{abi_hex}\"\n\
         def {OPTB_BINDING_DEF_CANDIDATE_SSA} : String := \"{ssa_hex}\"\n\
         def {OPTB_BINDING_DEF_ARTIFACT} : String := \"{artifact_hex}\"\n",
        num_slots = parsed.num_slots(),
        frame_bytes = parsed.frame_bytes(),
        ret_slot = parsed.ret_slot(),
        spec_hex = encode_hex(spec_id),
        contract_hex = encode_hex(contract_id),
        abi_hex = encode_hex(abi_id),
        ssa_hex = parsed.ssa_blake3(),
        artifact_hex = encode_hex(&artifact_b3),
    ))
}

fn compute_strict_all_manifest_blake3(
    spec_id: &[u8; 32],
    contract_id: &[u8; 32],
    abi_id: &[u8; 32],
    semantics_closure_blake3: &[u8; 32],
    target_theorem_ast_blake3: &[u8; 32],
    max_stack_bytes: u64,
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(SPEC_PROFILE_MANIFEST_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(spec_id);
    h.update(&[0u8]);
    h.update(contract_id);
    h.update(&[0u8]);
    h.update(abi_id);
    h.update(&[0u8]);
    h.update(semantics_closure_blake3);
    h.update(&[0u8]);
    h.update(target_theorem_ast_blake3);
    h.update(&[0u8]);
    h.update(&0u64.to_le_bytes()); // allowed_sw_imports = []
    h.update(&[0u8]);
    h.update(&max_stack_bytes.to_le_bytes());
    h.update(&0u64.to_le_bytes()); // max_unverified_rx_bytes = 0
    h.update(&[0u8]);
    h.update(&[1u8, 1u8, 1u8, 1u8, 1u8]); // HardeningPolicy::strict_all()
    *h.finalize().as_bytes()
}

fn arg_val<'a>(args: &'a [String], flag: &str) -> Result<Option<&'a str>, String> {
    let mut found: Option<&'a str> = None;
    let mut i = 0usize;
    while i < args.len() {
        if args[i] == flag {
            let val = args
                .get(i + 1)
                .ok_or_else(|| format!("{flag} requires a value"))?;
            if found.is_some() {
                return Err(format!("duplicate flag {flag}"));
            }
            found = Some(val.as_str());
            i += 2;
        } else {
            i += 1;
        }
    }
    Ok(found)
}

fn req_val<'a>(args: &'a [String], flag: &str, cmd: &str) -> Result<&'a str, String> {
    arg_val(args, flag)?.ok_or_else(|| format!("{cmd} requires {flag} <VALUE>"))
}

fn parse_opt_arg<T: std::str::FromStr>(
    args: &[String],
    flag: &str,
    default: T,
    expected: &str,
) -> Result<T, String> {
    arg_val(args, flag)?
        .map(|raw| {
            raw.parse()
                .map_err(|_| format!("invalid {flag} (expected {expected})"))
        })
        .transpose()
        .map(|v| v.unwrap_or(default))
}

fn write_output_file(path: &std::path::Path, content: &str) -> Result<(), String> {
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty());
    parent
        .map(|p| {
            fs::create_dir_all(p).map_err(|e| format!("failed creating dir `{}`: {e}", p.display()))
        })
        .transpose()?;
    fs::write(path, content).map_err(|e| format!("failed writing `{}`: {e}", path.display()))
}

fn run_render_sw_lean(args: &[String]) -> Result<(), String> {
    let ssa_path = PathBuf::from(req_val(args, "--ssa", "render-sw-lean")?);
    let artifact_path = PathBuf::from(req_val(args, "--artifact-bin", "render-sw-lean")?);
    let module_name = req_val(args, "--module", "render-sw-lean")?;
    let spec_id =
        decode_hex_fixed::<32>(req_val(args, "--spec-id", "render-sw-lean")?, "--spec-id")?;
    let contract_id = decode_hex_fixed::<32>(
        req_val(args, "--contract-id", "render-sw-lean")?,
        "--contract-id",
    )?;
    let abi_id = decode_hex_fixed::<32>(req_val(args, "--abi-id", "render-sw-lean")?, "--abi-id")?;
    let max_stack_bytes: u64 = req_val(args, "--max-stack-bytes", "render-sw-lean")?
        .parse()
        .map_err(|_| "invalid --max-stack-bytes (expected u64)".to_string())?;
    let out_lean = PathBuf::from(req_val(args, "--out-lean", "render-sw-lean")?);
    let chunk_size: usize = parse_opt_arg(args, "--chunk-size", 32, "usize")?;

    let ssa_src = fs::read_to_string(&ssa_path)
        .map_err(|e| format!("failed reading --ssa `{}`: {e}", ssa_path.display()))?;
    let artifact_bytes = fs::read(&artifact_path).map_err(|e| {
        format!(
            "failed reading --artifact-bin `{}`: {e}",
            artifact_path.display()
        )
    })?;
    let parsed = parse_store_world_ssa_with_resolver(
        &ssa_src,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .map_err(|e| format!("failed parsing .nssa: {e:?}"))?;

    let rendered = render_store_world_option_b_lean(
        &parsed,
        &artifact_bytes,
        module_name,
        &spec_id,
        &contract_id,
        &abi_id,
        max_stack_bytes,
        chunk_size,
    )?;
    write_output_file(&out_lean, &rendered)?;

    let artifact_b3 = *blake3::hash(&artifact_bytes).as_bytes();
    let payload = json!({
        "status": "rendered",
        "trust_role": "untrusted_proof_sketch_generator",
        "execution_admitted": false,
        "module_name": module_name,
        "target_theorem": format!("{module_name}.sw_pcc_sound"),
        "artifact_def": format!("{module_name}.chunks"),
        "prog_def": format!("{module_name}.prog"),
        "entry_pre_def": format!("{module_name}.entryPre"),
        "nonvacuous_theorem": format!("{module_name}.nonvacuous"),
        "candidate_ssa_blake3": parsed.ssa_blake3(),
        "artifact_blake3": encode_hex(&artifact_b3),
        "artifact_len": artifact_bytes.len(),
        "max_stack_bytes": max_stack_bytes,
        "out_lean": out_lean.display().to_string(),
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&payload).unwrap_or_default()
    );
    Ok(())
}

fn run_sign_dev_manifest(args: &[String]) -> Result<(), String> {
    let spec_id = decode_hex_fixed::<32>(
        req_val(args, "--spec-id", "sign-dev-manifest")?,
        "--spec-id",
    )?;
    let contract_id = decode_hex_fixed::<32>(
        req_val(args, "--contract-id", "sign-dev-manifest")?,
        "--contract-id",
    )?;
    let abi_id =
        decode_hex_fixed::<32>(req_val(args, "--abi-id", "sign-dev-manifest")?, "--abi-id")?;
    let semantics_closure_blake3 = decode_hex_fixed::<32>(
        req_val(args, "--semantics-closure-blake3", "sign-dev-manifest")?,
        "--semantics-closure-blake3",
    )?;
    let target_theorem_ast_blake3 = decode_hex_fixed::<32>(
        req_val(args, "--target-theorem-ast-blake3", "sign-dev-manifest")?,
        "--target-theorem-ast-blake3",
    )?;
    let max_stack_bytes: u64 = req_val(args, "--max-stack-bytes", "sign-dev-manifest")?
        .parse()
        .map_err(|_| "invalid --max-stack-bytes (expected u64)".to_string())?;
    let out_manifest = PathBuf::from(req_val(args, "--out-manifest", "sign-dev-manifest")?);
    let leaf_q: u32 = parse_opt_arg(args, "--leaf-index", 0, "0..=31")?;
    if leaf_q >= 32 {
        return Err(format!(
            "--leaf-index must be < 32 for LMS_SHAKE_M32_H5, got {leaf_q}"
        ));
    }

    let signer = match (arg_val(args, "--tree-i-hex")?, arg_val(args, "--seed-hex")?) {
        (Some(ti), Some(sd)) => TestLmsSigner::from_seed(
            decode_hex_fixed::<16>(ti, "--tree-i-hex")?,
            decode_hex_fixed::<32>(sd, "--seed-hex")?,
        ),
        (None, None) => TestLmsSigner::dev_ci_default(),
        _ => return Err("provide both --tree-i-hex and --seed-hex, or neither".to_string()),
    };

    let mb3 = compute_strict_all_manifest_blake3(
        &spec_id,
        &contract_id,
        &abi_id,
        &semantics_closure_blake3,
        &target_theorem_ast_blake3,
        max_stack_bytes,
    );
    let signing_msg =
        canonical_spec_manifest_signing_message(&mb3, &spec_id, &contract_id, &abi_id);
    let nonce_byte = u8::try_from(leaf_q).map_err(|_| "leaf_q out of u8 range".to_string())?;
    let sig_hex = signer.sign_hex(leaf_q, &[nonce_byte; 32], &signing_msg);

    let manifest_val = json!({
        "schema": SPEC_PROFILE_MANIFEST_SCHEMA,
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "semantics_closure_blake3": encode_hex(&semantics_closure_blake3),
        "target_theorem_ast_blake3": encode_hex(&target_theorem_ast_blake3),
        "allowed_sw_imports": [],
        "max_stack_bytes": max_stack_bytes,
        "max_unverified_rx_bytes": 0,
        "hardening_policy": {
            "require_pku_no_wrpkru": true,
            "require_constant_time": true,
            "require_zero_indirect_gadgets": true,
            "require_spectre_v1_slh": true,
            "require_w_xor_x": true
        },
        "manifest_blake3": encode_hex(&mb3),
        "signature_kind": LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        "lms_signature_hex": sig_hex,
        "display_metadata": null
    });
    write_output_file(
        &out_manifest,
        &format!(
            "{}\n",
            serde_json::to_string_pretty(&manifest_val).unwrap_or_default()
        ),
    )?;

    let summary = json!({
        "status": "signed_dev_manifest",
        "trust_role": "untrusted_dev_ci_signer",
        "execution_admitted": false,
        "manifest_blake3": encode_hex(&mb3),
        "pubkey_hex": signer.public_key_hex(),
        "leaf_index_q": leaf_q,
        "out_manifest": out_manifest.display().to_string(),
    });
    println!(
        "{}",
        serde_json::to_string_pretty(&summary).unwrap_or_default()
    );
    Ok(())
}

pub fn run_cli(args: &[String]) -> Result<(), String> {
    let Some(sub) = args.first().map(String::as_str) else {
        return Err(
            "usage: noble-tools option-b-sketch <render-sw-lean|sign-dev-manifest> [args...]"
                .to_string(),
        );
    };
    match sub {
        "render-sw-lean" => run_render_sw_lean(&args[1..]),
        "sign-dev-manifest" => run_sign_dev_manifest(&args[1..]),
        other => Err(format!("unknown option-b-sketch subcommand `{other}` (expected `render-sw-lean` or `sign-dev-manifest`)")),
    }
}

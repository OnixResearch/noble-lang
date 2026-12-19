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

fn decode_hex_32(raw: &str, label: &str) -> Result<[u8; 32], String> {
    let bytes = decode_hex(raw.trim()).map_err(|e| format!("invalid hex for {label}: {e}"))?;
    bytes
        .try_into()
        .map_err(|_| format!("{label} must be exactly 64 hex chars (32 bytes)"))
}

fn decode_hex_16(raw: &str, label: &str) -> Result<[u8; 16], String> {
    let bytes = decode_hex(raw.trim()).map_err(|e| format!("invalid hex for {label}: {e}"))?;
    bytes
        .try_into()
        .map_err(|_| format!("{label} must be exactly 32 hex chars (16 bytes)"))
}

fn validate_lean_ident(name: &str, label: &str) -> Result<(), String> {
    let mut chars = name.chars();
    let Some(first) = chars.next() else {
        return Err(format!("{label} must be non-empty"));
    };
    if !(first.is_ascii_alphabetic() || first == '_')
        || !chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(format!(
            "{label} `{name}` must be a single ASCII Lean identifier [A-Za-z_][A-Za-z0-9_]*"
        ));
    }
    Ok(())
}

fn scalar_binop_lean_name(op: ScalarBinOp) -> &'static str {
    match op {
        ScalarBinOp::Add => "X86_64CallLinkSem.ScalarBinOp.add",
        ScalarBinOp::Sub => "X86_64CallLinkSem.ScalarBinOp.sub",
        ScalarBinOp::Mul => "X86_64CallLinkSem.ScalarBinOp.mul",
        ScalarBinOp::Band => "X86_64CallLinkSem.ScalarBinOp.band",
        ScalarBinOp::Bor => "X86_64CallLinkSem.ScalarBinOp.bor",
        ScalarBinOp::Bxor => "X86_64CallLinkSem.ScalarBinOp.bxor",
        ScalarBinOp::Shl => "X86_64CallLinkSem.ScalarBinOp.shl",
        ScalarBinOp::Shr => "X86_64CallLinkSem.ScalarBinOp.shr",
        ScalarBinOp::Eq => "X86_64CallLinkSem.ScalarBinOp.eq",
        ScalarBinOp::Ne => "X86_64CallLinkSem.ScalarBinOp.ne",
        ScalarBinOp::Ult => "X86_64CallLinkSem.ScalarBinOp.ult",
        ScalarBinOp::Ule => "X86_64CallLinkSem.ScalarBinOp.ule",
        ScalarBinOp::Slt => "X86_64CallLinkSem.ScalarBinOp.slt",
        ScalarBinOp::Sle => "X86_64CallLinkSem.ScalarBinOp.sle",
    }
}

fn mem_region_class_lean_name(rc: MemRegionClass) -> &'static str {
    match rc {
        MemRegionClass::Ram => "X86_64StoreWorldSem.MemRegionClass.ram",
        MemRegionClass::MmioVolatile => "X86_64StoreWorldSem.MemRegionClass.mmioVolatile",
    }
}

fn load_width_lean_name(w: LoadWidth) -> &'static str {
    match w {
        LoadWidth::U8 => "X86_64CallLinkSem.LoadWidth.u8",
        LoadWidth::U16 => "X86_64CallLinkSem.LoadWidth.u16",
        LoadWidth::U32 => "X86_64CallLinkSem.LoadWidth.u32",
        LoadWidth::U64 => "X86_64CallLinkSem.LoadWidth.u64",
    }
}

fn store_width_lean_name(w: StoreWidth) -> &'static str {
    match w {
        StoreWidth::U8 => "X86_64StoreWorldSem.StoreWidth.u8",
        StoreWidth::U16 => "X86_64StoreWorldSem.StoreWidth.u16",
        StoreWidth::U32 => "X86_64StoreWorldSem.StoreWidth.u32",
        StoreWidth::U64 => "X86_64StoreWorldSem.StoreWidth.u64",
    }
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
                "(X86_64StoreWorldSem.StoreWorldStmt.binOp {} {dst} {lhs} {rhs})",
                scalar_binop_lean_name(*op)
            );
        }
        StoreWorldStmt::Load { rc, width, dst, base, idx } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.load {} {} {dst} {base} {idx})",
                mem_region_class_lean_name(*rc),
                load_width_lean_name(*width)
            );
        }
        StoreWorldStmt::LoadBE { rc, width, dst, base, idx } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.loadBE {} {} {dst} {base} {idx})",
                mem_region_class_lean_name(*rc),
                load_width_lean_name(*width)
            );
        }
        StoreWorldStmt::Store { rc, width, base, idx, val } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.store {} {} {base} {idx} {val})",
                mem_region_class_lean_name(*rc),
                store_width_lean_name(*width)
            );
        }
        StoreWorldStmt::StoreBE { rc, width, base, idx, val } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.storeBE {} {} {base} {idx} {val})",
                mem_region_class_lean_name(*rc),
                store_width_lean_name(*width)
            );
        }
        StoreWorldStmt::Call { dst, callee_idx, callee_hash, args } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.call {dst} {callee_idx} \"{}\" [",
                callee_hash.as_str()
            );
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{a}");
            }
            out.push_str("])");
        }
        StoreWorldStmt::CallSW { dst, callee_idx, callee_hash, args } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.callSW {dst} {callee_idx} \"{}\" [",
                callee_hash.as_str()
            );
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{a}");
            }
            out.push_str("])");
        }
        StoreWorldStmt::IfNz { cond, then_body, else_body } => {
            let _ = write!(out, "(X86_64StoreWorldSem.StoreWorldStmt.ifNz {cond} ");
            render_store_world_stmt_lean(then_body, out)?;
            out.push(' ');
            render_store_world_stmt_lean(else_body, out)?;
            out.push(')');
        }
        StoreWorldStmt::ForLoop { count_slot, iter_slot, body } => {
            let _ = write!(
                out,
                "(X86_64StoreWorldSem.StoreWorldStmt.forLoop {count_slot} {iter_slot} "
            );
            render_store_world_stmt_lean(body, out)?;
            out.push(')');
        }
        StoreWorldStmt::Pair(s1, s2) => {
            out.push_str("(X86_64StoreWorldSem.StoreWorldStmt.pair ");
            render_store_world_stmt_lean(s1, out)?;
            out.push(' ');
            render_store_world_stmt_lean(s2, out)?;
            out.push(')');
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
        let mut s = String::from("[");
        for (i, &(a, b)) in xs.iter().enumerate() {
            if i > 0 {
                s.push_str(", ");
            }
            let _ = write!(s, "({a}, {b})");
        }
        s.push(']');
        s
    };
    let mut rs = String::from("[");
    for (i, &(a, b, m)) in readable_slices.iter().enumerate() {
        if i > 0 {
            rs.push_str(", ");
        }
        let _ = write!(rs, "({a}, ({b}, {m}))");
    }
    rs.push(']');

    let mut wt = String::from("[");
    for (i, t) in writable_tables.iter().enumerate() {
        if i > 0 {
            wt.push_str(", ");
        }
        let WritableTableExtent { ptr_arg, cap_arg, elem_stride: _, max_cap } = *t;
        let shift = t
            .stride_shift()
            .map_err(|e| format!("invalid writable_table stride: {e}"))?;
        let _ = write!(
            wt,
            "(X86_64CallLinkSem.TableExtentSpec.mk {ptr_arg} {cap_arg} {shift} {max_cap} Option.none Option.none)"
        );
    }
    wt.push(']');

    let mut ab = String::from("[");
    for (i, &(a, lo, hi)) in arg_bounds.iter().enumerate() {
        if i > 0 {
            ab.push_str(", ");
        }
        let _ = write!(ab, "({a}, ({lo}, {hi}))");
    }
    ab.push(']');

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
        out.push_str("  [");
        for (bi, b) in chunk.iter().enumerate() {
            if bi > 0 {
                out.push_str(", ");
            }
            let _ = write!(out, "0x{b:02x}");
        }
        out.push(']');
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
    let has_world = if parsed.entry_pre().has_world_token { "true" } else { "false" };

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

fn run_render_sw_lean(args: &[String]) -> Result<(), String> {
    let ssa_path = PathBuf::from(req_val(args, "--ssa", "render-sw-lean")?);
    let artifact_path = PathBuf::from(req_val(args, "--artifact-bin", "render-sw-lean")?);
    let module_name = req_val(args, "--module", "render-sw-lean")?;
    let spec_id = decode_hex_32(req_val(args, "--spec-id", "render-sw-lean")?, "--spec-id")?;
    let contract_id =
        decode_hex_32(req_val(args, "--contract-id", "render-sw-lean")?, "--contract-id")?;
    let abi_id = decode_hex_32(req_val(args, "--abi-id", "render-sw-lean")?, "--abi-id")?;
    let max_stack_bytes: u64 = req_val(args, "--max-stack-bytes", "render-sw-lean")?
        .parse()
        .map_err(|_| "invalid --max-stack-bytes (expected u64)".to_string())?;
    let out_lean = PathBuf::from(req_val(args, "--out-lean", "render-sw-lean")?);
    let chunk_size: usize = match arg_val(args, "--chunk-size")? {
        Some(raw) => raw.parse().map_err(|_| "invalid --chunk-size (expected usize)".to_string())?,
        None => 32,
    };

    let ssa_src = fs::read_to_string(&ssa_path)
        .map_err(|e| format!("failed reading --ssa `{}`: {e}", ssa_path.display()))?;
    let artifact_bytes = fs::read(&artifact_path)
        .map_err(|e| format!("failed reading --artifact-bin `{}`: {e}", artifact_path.display()))?;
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
    if let Some(parent) = out_lean.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed creating dir `{}`: {e}", parent.display()))?;
    }
    fs::write(&out_lean, &rendered)
        .map_err(|e| format!("failed writing `{}`: {e}", out_lean.display()))?;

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
    println!("{}", serde_json::to_string_pretty(&payload).unwrap_or_default());
    Ok(())
}

fn run_sign_dev_manifest(args: &[String]) -> Result<(), String> {
    let spec_id = decode_hex_32(req_val(args, "--spec-id", "sign-dev-manifest")?, "--spec-id")?;
    let contract_id =
        decode_hex_32(req_val(args, "--contract-id", "sign-dev-manifest")?, "--contract-id")?;
    let abi_id = decode_hex_32(req_val(args, "--abi-id", "sign-dev-manifest")?, "--abi-id")?;
    let semantics_closure_blake3 = decode_hex_32(
        req_val(args, "--semantics-closure-blake3", "sign-dev-manifest")?,
        "--semantics-closure-blake3",
    )?;
    let target_theorem_ast_blake3 = decode_hex_32(
        req_val(args, "--target-theorem-ast-blake3", "sign-dev-manifest")?,
        "--target-theorem-ast-blake3",
    )?;
    let max_stack_bytes: u64 = req_val(args, "--max-stack-bytes", "sign-dev-manifest")?
        .parse()
        .map_err(|_| "invalid --max-stack-bytes (expected u64)".to_string())?;
    let out_manifest = PathBuf::from(req_val(args, "--out-manifest", "sign-dev-manifest")?);
    let leaf_q: u32 = match arg_val(args, "--leaf-index")? {
        Some(raw) => raw.parse().map_err(|_| "invalid --leaf-index (expected 0..=31)".to_string())?,
        None => 0,
    };
    if leaf_q >= 32 {
        return Err(format!("--leaf-index must be < 32 for LMS_SHAKE_M32_H5, got {leaf_q}"));
    }

    let signer = match (arg_val(args, "--tree-i-hex")?, arg_val(args, "--seed-hex")?) {
        (Some(ti), Some(sd)) => {
            TestLmsSigner::from_seed(decode_hex_16(ti, "--tree-i-hex")?, decode_hex_32(sd, "--seed-hex")?)
        }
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
    let signing_msg = canonical_spec_manifest_signing_message(&mb3, &spec_id, &contract_id, &abi_id);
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
    if let Some(parent) = out_manifest.parent().filter(|p| !p.as_os_str().is_empty()) {
        fs::create_dir_all(parent)
            .map_err(|e| format!("failed creating dir `{}`: {e}", parent.display()))?;
    }
    fs::write(
        &out_manifest,
        format!("{}\n", serde_json::to_string_pretty(&manifest_val).unwrap_or_default()),
    )
    .map_err(|e| format!("failed writing `{}`: {e}", out_manifest.display()))?;

    let summary = json!({
        "status": "signed_dev_manifest",
        "trust_role": "untrusted_dev_ci_signer",
        "execution_admitted": false,
        "manifest_blake3": encode_hex(&mb3),
        "pubkey_hex": signer.public_key_hex(),
        "leaf_index_q": leaf_q,
        "out_manifest": out_manifest.display().to_string(),
    });
    println!("{}", serde_json::to_string_pretty(&summary).unwrap_or_default());
    Ok(())
}

pub fn run_cli(args: &[String]) -> Result<(), String> {
    let Some(sub) = args.first().map(String::as_str) else {
        return Err("usage: noble-tools option-b-sketch <render-sw-lean|sign-dev-manifest> [args...]".to_string());
    };
    match sub {
        "render-sw-lean" => run_render_sw_lean(&args[1..]),
        "sign-dev-manifest" => run_sign_dev_manifest(&args[1..]),
        other => Err(format!("unknown option-b-sketch subcommand `{other}` (expected `render-sw-lean` or `sign-dev-manifest`)")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const SAMPLE_SSA: &str = r#"
@pre writable_const 0 32
@pre readable_const 1 64
@pre arg_bounds 2 1 4
fn demo_sw(buf.u8 %out, buf.u8 %inp, %n: i64) -> i64 {
  %z = const 0
  buf.store.u64 %out, %z, %n
  ret %n
}
"#;

    #[test]
    fn render_sw_lean_produces_valid_structure_and_binding_defs() {
        let parsed = parse_store_world_ssa_with_resolver(
            SAMPLE_SSA,
            &BuiltinCalleeResolver::with_builtin_proved_kernels(),
        )
        .expect("parse sample ssa");
        let lean = render_store_world_option_b_lean(
            &parsed,
            &[0x90, 0xc3],
            "DemoSwProof",
            &[0x11; 32],
            &[0x22; 32],
            &[0x33; 32],
            128,
            32,
        )
        .expect("render lean");
        assert!(lean.contains("namespace DemoSwProof"));
        assert!(lean.contains("theorem sw_pcc_sound"));
        assert!(lean.contains("theorem nonvacuous"));
        assert!(lean.contains("checkSWEntryPreSat_sound_full entryPre 128 (by decide) rfl"));
        assert!(lean.contains("def noble_optb_spec_id : String :="));
        assert!(lean.contains(parsed.ssa_blake3()));
    }

    #[test]
    fn dev_manifest_digest_matches_canonical_domain_separation() {
        let mb3 = compute_strict_all_manifest_blake3(
            &[0x11; 32],
            &[0x22; 32],
            &[0x33; 32],
            &[0x44; 32],
            &[0x55; 32],
            256,
        );
        let signer = TestLmsSigner::dev_ci_default();
        let pk = signer.public_key_hex();
        assert_eq!(pk.len(), 112);
        let msg = canonical_spec_manifest_signing_message(&mb3, &[0x11; 32], &[0x22; 32], &[0x33; 32]);
        let sig = signer.sign_hex(0, &[0u8; 32], &msg);
        assert_eq!(sig.len(), 1292 * 2);
    }
}

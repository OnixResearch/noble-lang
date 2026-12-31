//! Deterministic Stage Helper for the Noble Consumer Release Bundle (`release-bundle`).
//!
//! Direct Rust port of `tools/noble-release/prepare-bundle-artifacts.mjs`.
//! Builds and self-verifies THREE authenticated-byte `.npkg` containers:
//!   1. `lib/libnoble_crypto.npkg` (14 symbols, 12,967 B .text, 0 B uncovered RX)
//!   2. `lib/libnoble_parse.npkg`  (3 symbols: UTF-8 AVX2 506 B + HTTP/1.1 + DNS, 0 B uncovered RX)
//!   3. `lib/libnoble_crypto_fat.npkg` (4-ISA multi-ISA fat `.npkg`: x86_64-avx512vl, x86_64-avx2,
//!      aarch64-neon, wasm32)
//!
//! Never fabricates receipts or theorem statements; shipping metadata declares `AUTHENTICATED_BYTES`
//! and `semantic_admission: false`. Also provides `--blake3-file <PATH>` for `BLAKE3SUMS`.

use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use noble_embed::npkg_v3::verify_npkg_v3_embed_admitted;
use noble_pcc_elf_core::tcb_parsers::binary_delta_table_core::DeltaLevel;
use noble_pcc_elf_core::tcb_parsers::bytearray_reflect_core::{
    is_bytearray_ref_type_name_bytes, ReflectiveCodeLayout, BYTEARRAY_REF_MAX_CIC_STEPS,
};
use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::{MAX_KL_SYMS, MAX_V3_OPS};
use noble_pcc_elf_core::tcb_parsers::v3_delta_ev_core::CoreDeltaExpr;
use noble_pcc_elf_core::tcb_parsers::witness_verify_core::{
    parse_v3_admission_policy_json, V3AstOp, V3PolicySymEntry,
};
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, BinaryDeltaExport, MAX_DELTA_WIRE_BYTES,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3,
    verify_binary_delta_export_with_code_binding,
    verify_binary_delta_export_with_reflective_code_binding, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, DeltaVerifyPolicy, KernelCheckLimits, KernelEvalMode,
    ReflectiveCodeBinding,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    npkg_v3_auth_is_unauthenticated, verify_npkg_v3_auth, verify_npkg_v3_structural_bytes,
    NpkgV3AdmissionPolicy, NpkgV3Auth,
};
use noble_verify_core::option_b_dag::{ByteListLayout, ExportDeclKind, OptionBNoStdExprAst};
use noble_verify_core::pqc_lms::{encode_hex, verify_lms_signature, LmsPublicKey, LmsSignature};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use serde::Serialize;
use serde_json::{json, Map, Value};

use crate::evolve_cli::{
    encode_evolve_chunked_code_binding_nld1, evolve_base_checkpoint,
    evolve_bytearray_ref_expected_stmt, evolve_bytearray_ref_meaning_pin,
    evolve_chunked_expected_stmt, evolve_chunked_meaning_pin, verify_code_bytes_bytearray_ref_o1,
    BYTEARRAY_REF_CODE_LAYOUT_TAG, EVOLVE_BYTEARRAY_REF_CODE_DEF, EVOLVE_BYTEARRAY_REF_TARGET_ROOT,
    EVOLVE_CHUNKED_CODE_DEF, EVOLVE_CHUNKED_TARGET_ROOT,
};
use crate::valence_bridge::NPKG_MAGIC_V3;

use crate::crypto_so::{
    blake3_domain_parts, blake3_hex, build_elf64_shared_object, build_lib_noble_crypto,
    current_git_commit, extract_lean_chunks, extract_lean_static_stack_bound, make_temp_dir,
    pack_lib_noble_crypto_npkg_with_nld1, resolve_nld1_proof_dir, strip_lean_comments,
    BuildCryptoOptions, ElfKernelInput, KERNEL_SPECS,
};
use crate::evidence_transport::{
    assert_authenticated_unreplayed_verdict, build_spec_pins_manifest, checked_command_stdout,
    deterministic_lms_nonce, load_transport_evidence, ExpectedVerdict, AUTHENTICATED_BYTES_TIER,
};
use crate::lms_signer::TestLmsSigner;

const FREESTANDING_BLAKE3_C: &str = r#"
typedef unsigned char uint8_t;
typedef unsigned int uint32_t;
typedef long long int64_t;

static inline uint32_t b3_rd32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8)
         | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline void b3_wr32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8);
    p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static inline uint32_t b3_rotr32(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}
static inline void b3_g(uint32_t s[16], int a, int b, int c, int d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx; s[d] = b3_rotr32(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];      s[b] = b3_rotr32(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my; s[d] = b3_rotr32(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];      s[b] = b3_rotr32(s[b] ^ s[c], 7u);
}
static inline void b3_permute(uint32_t m[16]) {
    uint32_t t0=m[2],t1=m[6],t2=m[3],t3=m[10],t4=m[7],t5=m[0],t6=m[4],t7=m[13];
    uint32_t t8=m[1],t9=m[11],t10=m[12],t11=m[5],t12=m[9],t13=m[14],t14=m[15],t15=m[8];
    m[0]=t0;m[1]=t1;m[2]=t2;m[3]=t3;m[4]=t4;m[5]=t5;m[6]=t6;m[7]=t7;
    m[8]=t8;m[9]=t9;m[10]=t10;m[11]=t11;m[12]=t12;m[13]=t13;m[14]=t14;m[15]=t15;
}
int64_t noble_blake3_compress(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len) {
    (void)len;
    if (op != 1 && op != 2) return -44;
    uint32_t cv[8], m[16], s[16];
    for (int i = 0; i < 8; i++) cv[i] = b3_rd32(ctx + i * 4);
    for (int i = 0; i < 16; i++) m[i] = b3_rd32(io + i * 4);
    for (int i = 0; i < 8; i++) s[i] = cv[i];
    s[8]=0x6A09E667u; s[9]=0xBB67AE85u; s[10]=0x3C6EF372u; s[11]=0xA54FF53Au;
    s[12]=b3_rd32(ctx+32); s[13]=b3_rd32(ctx+36); s[14]=b3_rd32(ctx+40); s[15]=b3_rd32(ctx+44);
    for (int r = 0; r < 7; r++) {
        b3_g(s,0,4,8,12,m[0],m[1]);   b3_g(s,1,5,9,13,m[2],m[3]);
        b3_g(s,2,6,10,14,m[4],m[5]);  b3_g(s,3,7,11,15,m[6],m[7]);
        b3_g(s,0,5,10,15,m[8],m[9]);  b3_g(s,1,6,11,12,m[10],m[11]);
        b3_g(s,2,7,8,13,m[12],m[13]); b3_g(s,3,4,9,14,m[14],m[15]);
        if (r < 6) b3_permute(m);
    }
    for (int i = 0; i < 8; i++) { s[i] ^= s[i+8]; s[i+8] ^= cv[i]; }
    int n = (op == 1) ? 16 : 8;
    for (int i = 0; i < n; i++) b3_wr32(io + 64 + i * 4, s[i]);
    return (op == 1) ? 64 : 32;
}
"#;

fn resolve_executable(name: &str, env_key: &str, extra: &[&str]) -> Result<PathBuf, String> {
    if let Some(p) = env::var(env_key)
        .ok()
        .map(PathBuf::from)
        .filter(|p| p.is_file())
    {
        return Ok(p);
    }
    if let Some(p) = Command::new("which")
        .arg(name)
        .output()
        .ok()
        .filter(|out| out.status.success())
        .map(|out| String::from_utf8_lossy(&out.stdout).trim().to_string())
        .filter(|s| !s.is_empty())
    {
        return Ok(PathBuf::from(p));
    }
    extra
        .iter()
        .map(PathBuf::from)
        .find(|p| p.is_file())
        .ok_or_else(|| format!("Required executable '{name}' not found"))
}

fn resolve_noble_lower_bin(repo_root: &Path, lower_bin: Option<&Path>) -> Result<PathBuf, String> {
    if let Some(p) = lower_bin {
        if p.is_file() {
            return Ok(p.to_path_buf());
        }
    }
    let home = env::var("HOME").ok().map(PathBuf::from);
    let ctd = env::var("CARGO_TARGET_DIR").ok().map(PathBuf::from);
    let mut cands = vec![
        env::var("NOBLE_LOWER_BIN").ok().map(PathBuf::from),
        ctd.as_ref().map(|d| d.join("release/noble-lower")),
        ctd.as_ref().map(|d| d.join("debug/noble-lower")),
        Some(repo_root.join("target/release/noble-lower")),
        Some(repo_root.join("target/debug/noble-lower")),
        home.as_ref()
            .map(|h| h.join(".cargo-target/release/noble-lower")),
        home.as_ref()
            .map(|h| h.join(".cargo-target/debug/noble-lower")),
    ];
    cands
        .drain(..)
        .flatten()
        .filter(|p| p.is_file())
        .min_by_key(|p| std::cmp::Reverse(fs::metadata(p).and_then(|m| m.modified()).ok()))
        .ok_or_else(|| {
            "noble-lower binary not found (pass --lower-bin <PATH> or build release noble-lower)"
                .to_string()
        })
}

/// Extract `def <def_name> : List (List Nat) := [...]` or `List (List UInt8)` from Lean source.
pub fn extract_lean_nat_or_uint8_chunks(
    lean_abs: &Path,
    def_name: &str,
) -> Result<Vec<u8>, String> {
    let raw = fs::read_to_string(lean_abs)
        .map_err(|e| format!("failed reading {}: {e}", lean_abs.display()))?;
    let src = strip_lean_comments(&raw)?;
    let nat_marker = format!("def {def_name} : List (List Nat) :=");
    let Some(idx) = src.find(&nat_marker) else {
        return extract_lean_chunks(lean_abs, def_name);
    };
    let tail = &src[idx + nat_marker.len()..];
    let open = tail
        .find('[')
        .ok_or_else(|| format!("Missing '[' after '{nat_marker}' in {}", lean_abs.display()))?;
    let mut depth = 0usize;
    let mut end = None;
    for (off, ch) in tail[open..].char_indices() {
        if ch == '[' {
            depth += 1;
        } else if ch == ']' {
            depth -= 1;
            if depth == 0 {
                end = Some(open + off + 1);
                break;
            }
        }
    }
    let end = end.ok_or_else(|| format!("Unclosed '[' after '{nat_marker}'"))?;
    let body = &tail[open..end];
    let mut out = Vec::new();
    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i].is_ascii_digit() {
            let start = i;
            let is_hex =
                i + 1 < bytes.len() && bytes[i] == b'0' && matches!(bytes[i + 1], b'x' | b'X');
            let digits_start = if is_hex { i + 2 } else { i };
            let digit_len = body[digits_start..]
                .bytes()
                .take_while(|b| {
                    if is_hex {
                        b.is_ascii_hexdigit()
                    } else {
                        b.is_ascii_digit()
                    }
                })
                .count();
            i = digits_start + digit_len;
            let tok = &body[start..i];
            let parsed = u32::from_str_radix(&body[digits_start..i], if is_hex { 16 } else { 10 })
                .ok()
                .filter(|&v| v <= 255)
                .ok_or_else(|| format!("Invalid byte literal '{tok}' in {def_name}"))?;
            out.push(parsed as u8);
        } else {
            i += 1;
        }
    }
    if out.is_empty() {
        return Err(format!("Empty byte list in {def_name}"));
    }
    Ok(out)
}

fn ensure_byte_len(
    actual: usize,
    expected: usize,
    make_err: impl FnOnce() -> String,
) -> Result<(), String> {
    (actual == expected).then_some(()).ok_or_else(make_err)
}

fn run_checked_command(cmd: &mut Command, context: &str) -> Result<Vec<u8>, String> {
    let out = cmd
        .output()
        .map_err(|e| format!("failed running {context}: {e}"))?;
    checked_command_stdout(out, |_, stdout, stderr| {
        format!("{context} failed:\n{stdout}\n{stderr}")
    })
}

fn run_checked_json_command(cmd: &mut Command, context: &str) -> Result<Value, String> {
    let stdout = run_checked_command(cmd, context)?;
    serde_json::from_slice(&stdout).map_err(|e| e.to_string())
}

fn compile_nssa_regalloc(
    repo_root: &Path,
    lower_exe: &Path,
    nssa_rel: &str,
    out_bin: &Path,
) -> Result<(Value, Vec<u8>), String> {
    let nssa_abs = repo_root.join(nssa_rel);
    let mut cmd = Command::new(lower_exe);
    cmd.args([
        "compile-store-world-regalloc",
        "--ssa",
        &nssa_abs.to_string_lossy(),
        "--out-bin",
        &out_bin.to_string_lossy(),
    ])
    .current_dir(repo_root);
    let meta = run_checked_json_command(
        &mut cmd,
        &format!("noble-lower compile-store-world-regalloc for {nssa_rel}"),
    )?;
    (meta["status"].as_str() == Some("ok"))
        .then_some(())
        .ok_or_else(|| format!("noble-lower returned non-ok for {nssa_rel}: {meta}"))?;
    let bytes = fs::read(out_bin).map_err(|e| e.to_string())?;
    let expected_len = meta["regalloc_text_len"].as_u64().unwrap_or(0) as usize;
    ensure_byte_len(bytes.len(), expected_len, || {
        format!(
            "compiled binary length mismatch for {nssa_rel}: {} != {expected_len}",
            bytes.len()
        )
    })?;
    Ok((meta, bytes))
}

fn select_library_nld1_dir(root_nld1_dir: &Path, lib_subdir: &str) -> PathBuf {
    let sub = root_nld1_dir.join(lib_subdir);
    if sub.is_dir() {
        sub
    } else {
        root_nld1_dir.to_path_buf()
    }
}

fn resolve_base_ndjson_path(
    explicit: Option<&Path>,
    nld1_dir: &Path,
    evidence_dir: Option<&Path>,
) -> Result<Option<PathBuf>, String> {
    if let Some(p) = explicit {
        return p.is_file().then(|| Some(p.to_path_buf())).ok_or_else(|| {
            format!(
                "E_RELEASE_BASE_NDJSON_MISSING: --base-ndjson `{}` does not exist or is not a regular file",
                p.display()
            )
        });
    }
    for cand in [
        Some(nld1_dir.join("base-checkpoint.ndjson")),
        evidence_dir.map(|ed| ed.join("base-checkpoint.ndjson")),
        env::var("NOBLE_BASE_NDJSON")
            .ok()
            .filter(|v| !v.trim().is_empty())
            .map(PathBuf::from),
    ]
    .into_iter()
    .flatten()
    {
        if cand.is_file() {
            return Ok(Some(cand));
        }
    }
    Ok(None)
}

fn sign_npkg_v3_envelope(
    signer: &TestLmsSigner,
    leaf_q: u32,
    unsigned_v3_bytes: &[u8],
) -> Result<Value, String> {
    let view = verify_npkg_v3_structural_bytes(unsigned_v3_bytes)
        .map_err(|e| format!("failed inspecting unsigned .npkg v3 before LMS signing: {e}"))?;
    let msg = view.canonical_embedded_lms_signing_message_v3();
    let nonce = deterministic_lms_nonce(leaf_q);
    let sig_hex = signer.sign_hex(leaf_q, &nonce, &msg);
    Ok(json!({
        "schema": "noble-lms-npkg-envelope/v3",
        "signature_kind": "lms_shake_m32_h5_cnsa2",
        "lms_pubkey_hex": signer.public_key_hex(),
        "lms_leaf_index_q": leaf_q,
        "lms_signature_hex": sig_hex,
        "signature_hex": sig_hex,
    }))
}

fn verify_v3_embedded_lms_structural(
    npkg_path: &Path,
    pubkey_path: &Path,
    expected_manifest: &Value,
    expected_blake3: &str,
) -> Result<(Value, Value), String> {
    let npkg_bytes = fs::read(npkg_path).map_err(|e| e.to_string())?;
    let actual_b3 = blake3_hex(&npkg_bytes);
    if actual_b3 != expected_blake3 {
        return Err(format!(
            "npkg v3 blake3 mismatch for {}: {actual_b3} != {expected_blake3}",
            npkg_path.display()
        ));
    }
    let view = verify_npkg_v3_structural_bytes(&npkg_bytes).map_err(|e| {
        format!(
            "invalid .npkg v3 structure for {}: {e}",
            npkg_path.display()
        )
    })?;
    let pubkey_val: Value =
        serde_json::from_slice(&fs::read(pubkey_path).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())?;
    let pubkey_hex = pubkey_val["lms_pubkey_hex"]
        .as_str()
        .ok_or("pubkey JSON missing lms_pubkey_hex")?;
    let pk = LmsPublicKey::from_hex(pubkey_hex).map_err(|e| format!("invalid LMS pubkey: {e}"))?;
    let approval_val: Value = serde_json::from_slice(view.approval_slice())
        .map_err(|e| format!("invalid .npkg v3 approval JSON: {e}"))?;
    let sig_hex = approval_val["signature_hex"]
        .as_str()
        .or_else(|| approval_val["lms_signature_hex"].as_str())
        .ok_or(".npkg v3 approval JSON missing signature_hex")?;
    let sig = LmsSignature::from_hex(sig_hex).map_err(|e| format!("invalid LMS signature: {e}"))?;
    let msg = view.canonical_embedded_lms_signing_message_v3();
    verify_lms_signature(&pk, &sig, &msg)
        .map_err(|e| format!("embedded LMS v3 signature verification failed: {e}"))?;
    let sym_count = view.symbols().len() as u64;
    if Some(sym_count) != expected_manifest["kernel_count"].as_u64() {
        return Err(format!(
            "exported_symbol_count mismatch in {}: {sym_count} != {:?}",
            npkg_path.display(),
            expected_manifest["kernel_count"]
        ));
    }
    let v = json!({
        "status": "v3_structural_and_lms_authenticated_unreplayed",
        "auth_mode": "lms_pubkey",
        "admitted": false,
        "live_replayed": false,
        "npkg_blake3": actual_b3,
        "exported_symbol_count": sym_count,
    });
    Ok((v.clone(), v))
}

const MAX_POLICY_AST_DEPTH: usize = 96;
const MAX_RELEASE_BASE_NDJSON_BYTES: usize = 64 * 1024 * 1024;

fn delta_level_to_u64(delta: &BinaryDeltaExport, level_idx: u32, depth: usize) -> Option<u64> {
    if depth > MAX_POLICY_AST_DEPTH {
        return None;
    }
    if level_idx == 0 {
        return Some(0);
    }
    let idx = usize::try_from(level_idx.checked_sub(1)?).ok()?;
    match delta.levels().get(idx)? {
        DeltaLevel::Succ(inner) => delta_level_to_u64(delta, *inner, depth + 1)?.checked_add(1),
        DeltaLevel::Max(_, _) | DeltaLevel::IMax(_, _) | DeltaLevel::Param(_) => None,
    }
}

fn delta_bin_expr_to_stmt_ast_and_json(
    delta: &BinaryDeltaExport,
    tag: &str,
    lhs: u32,
    rhs: u32,
    depth: usize,
) -> Result<(OptionBNoStdExprAst, Value), String> {
    let (l_ast, l_json) = delta_expr_to_stmt_ast_and_json(delta, lhs, depth + 1)?;
    let (r_ast, r_json) = delta_expr_to_stmt_ast_and_json(delta, rhs, depth + 1)?;
    let ast = match tag {
        "app" => OptionBNoStdExprAst::app(l_ast, r_ast),
        "lam" => OptionBNoStdExprAst::Lam {
            ty: Box::new(l_ast),
            body: Box::new(r_ast),
        },
        _ => OptionBNoStdExprAst::ForallE {
            ty: Box::new(l_ast),
            body: Box::new(r_ast),
        },
    };
    Ok((ast, json!({ tag: [l_json, r_json] })))
}

fn delta_lit_to_stmt_ast_and_json(
    delta: &BinaryDeltaExport,
    s_idx: u32,
    is_str: bool,
) -> Result<(OptionBNoStdExprAst, Value), String> {
    let s = delta
        .strings()
        .get(usize::try_from(s_idx).unwrap_or(usize::MAX))
        .ok_or_else(|| "delta literal string index out of bounds".to_string())?;
    if is_str {
        Ok((OptionBNoStdExprAst::StrVal(s.clone()), json!({ "str": s })))
    } else {
        Ok((OptionBNoStdExprAst::NatVal(s.clone()), json!({ "nat": s })))
    }
}

fn delta_expr_to_stmt_ast_and_json(
    delta: &BinaryDeltaExport,
    expr_idx: u32,
    depth: usize,
) -> Result<(OptionBNoStdExprAst, Value), String> {
    if depth > MAX_POLICY_AST_DEPTH {
        return Err("statement AST exceeds max policy depth".to_string());
    }
    let idx = usize::try_from(expr_idx).map_err(|_| "expr index overflow".to_string())?;
    let expr = delta
        .exprs()
        .get(idx)
        .ok_or_else(|| format!("delta expr index {expr_idx} out of bounds"))?;
    match expr {
        CoreDeltaExpr::BVar(v) => Ok((OptionBNoStdExprAst::BVar(*v), json!({ "bvar": *v }))),
        CoreDeltaExpr::Sort(lvl) => {
            let n = delta_level_to_u64(delta, *lvl, 0)
                .ok_or_else(|| "non-ground universe level in statement Sort".to_string())?;
            Ok((OptionBNoStdExprAst::Sort(n), json!({ "sort": n })))
        }
        CoreDeltaExpr::Const { name, us: _ } => {
            let nm = delta.display_name(*name);
            Ok((
                OptionBNoStdExprAst::Const(nm.clone()),
                json!({ "const": nm }),
            ))
        }
        CoreDeltaExpr::App { fn_expr, arg_expr } => {
            delta_bin_expr_to_stmt_ast_and_json(delta, "app", *fn_expr, *arg_expr, depth)
        }
        CoreDeltaExpr::Lam {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => delta_bin_expr_to_stmt_ast_and_json(delta, "lam", *ty, *body, depth),
        CoreDeltaExpr::ForallE {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => delta_bin_expr_to_stmt_ast_and_json(delta, "forall", *ty, *body, depth),
        CoreDeltaExpr::NatLit(s_idx) => delta_lit_to_stmt_ast_and_json(delta, *s_idx, false),
        CoreDeltaExpr::StrLit(s_idx) => delta_lit_to_stmt_ast_and_json(delta, *s_idx, true),
        CoreDeltaExpr::LetE {
            decl_name: _,
            ty: _,
            val: _,
            body: _,
            nondep: _,
        }
        | CoreDeltaExpr::Proj {
            type_name: _,
            idx: _,
            struct_expr: _,
        } => Err("unsupported LetE/Proj in admission policy statement AST".to_string()),
    }
}

fn collect_stmt_consts(ast: &OptionBNoStdExprAst, out: &mut BTreeSet<String>) {
    match ast {
        OptionBNoStdExprAst::Const(s) | OptionBNoStdExprAst::ConstLevels(s, _) => {
            out.insert(s.clone());
        }
        OptionBNoStdExprAst::App(a, b) => {
            collect_stmt_consts(a, out);
            collect_stmt_consts(b, out);
        }
        OptionBNoStdExprAst::Lam { ty, body } | OptionBNoStdExprAst::ForallE { ty, body } => {
            collect_stmt_consts(ty, out);
            collect_stmt_consts(body, out);
        }
        OptionBNoStdExprAst::LetE { ty, val, body } => {
            collect_stmt_consts(ty, out);
            collect_stmt_consts(val, out);
            collect_stmt_consts(body, out);
        }
        OptionBNoStdExprAst::Proj {
            type_name: _,
            idx: _,
            struct_expr,
        } => collect_stmt_consts(struct_expr, out),
        OptionBNoStdExprAst::BVar(_)
        | OptionBNoStdExprAst::Sort(_)
        | OptionBNoStdExprAst::NatVal(_)
        | OptionBNoStdExprAst::StrVal(_) => {}
    }
}

fn check_derived_policy_parse(policy_val: &Value, expected_syms: usize) -> Result<(), String> {
    let serialized = serde_json::to_string_pretty(policy_val)
        .map_err(|e| format!("failed serializing derived admission policy JSON: {e}"))?;
    let mut syms = vec![V3PolicySymEntry::empty(); MAX_KL_SYMS];
    let mut ops = vec![V3AstOp::App; MAX_V3_OPS];
    let parsed = parse_v3_admission_policy_json(serialized.as_bytes(), &mut syms, &mut ops)
        .map_err(|_| {
            "derived admission policy failed TCB parse_v3_admission_policy_json".to_string()
        })?;
    if parsed.sym_count != expected_syms {
        return Err(format!(
            "derived admission policy symbol count mismatch: {} != {expected_syms}",
            parsed.sym_count
        ));
    }
    Ok(())
}

fn detect_delta_reflective_code_layout(
    delta: &BinaryDeltaExport,
    type_expr: u32,
) -> Option<ReflectiveCodeLayout> {
    let expr = delta.exprs().get(usize::try_from(type_expr).ok()?)?;
    if let CoreDeltaExpr::Const { name, us } = expr {
        if us.is_empty() && is_bytearray_ref_type_name_bytes(delta.display_name(*name).as_bytes()) {
            return Some(ReflectiveCodeLayout::Blake3ByteArrayRef);
        }
    }
    detect_delta_code_layout(delta, type_expr).map(ReflectiveCodeLayout::from_legacy_layout)
}

fn detect_delta_code_layout(delta: &BinaryDeltaExport, type_expr: u32) -> Option<ByteListLayout> {
    let expr = delta.exprs().get(usize::try_from(type_expr).ok()?)?;
    let CoreDeltaExpr::App { fn_expr, arg_expr } = expr else {
        return None;
    };
    let head = delta.exprs().get(usize::try_from(*fn_expr).ok()?)?;
    let CoreDeltaExpr::Const { name, us: _ } = head else {
        return None;
    };
    if delta.display_name(*name) != "List" {
        return None;
    }
    match delta.exprs().get(usize::try_from(*arg_expr).ok()?)? {
        CoreDeltaExpr::Const {
            name: elem_nm,
            us: _,
        } if delta.display_name(*elem_nm) == "UInt8" => Some(ByteListLayout::FlatU8),
        CoreDeltaExpr::App {
            fn_expr: inner_fn,
            arg_expr: inner_arg,
        } => {
            let CoreDeltaExpr::Const { name: i_nm, us: _ } =
                delta.exprs().get(usize::try_from(*inner_fn).ok()?)?
            else {
                return None;
            };
            let CoreDeltaExpr::Const { name: u_nm, us: _ } =
                delta.exprs().get(usize::try_from(*inner_arg).ok()?)?
            else {
                return None;
            };
            if delta.display_name(*i_nm) == "List" && delta.display_name(*u_nm) == "UInt8" {
                Some(ByteListLayout::ChunkedListU8)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn find_code_def_in_delta(
    delta: &BinaryDeltaExport,
    stmt_consts: &BTreeSet<String>,
    preferred_def: Option<&str>,
) -> Option<(String, ByteListLayout)> {
    let mut candidates: Vec<(String, ByteListLayout)> = Vec::new();
    for decl in delta.decls() {
        if decl.kind != ExportDeclKind::Def {
            continue;
        }
        let name = delta.display_name(decl.name);
        if !stmt_consts.contains(&name) {
            continue;
        }
        if let Some(layout) = detect_delta_code_layout(delta, decl.type_expr) {
            if preferred_def == Some(name.as_str()) {
                return Some((name, layout));
            }
            candidates.push((name, layout));
        }
    }
    candidates.into_iter().next()
}

fn verify_derived_code_binding_live(
    pe: &noble_verify_core::npkg_v3_core::NpkgV3ProofEntry<'_>,
    base_checkpoint: &BaseEnvCheckpoint,
    stmt_ast: OptionBNoStdExprAst,
    code_def: &str,
    code_layout: ByteListLayout,
    limits: KernelCheckLimits,
) -> Option<[u8; 32]> {
    let meaning_pin = derive_delta_meaning_closure_blake3(
        base_checkpoint,
        pe.nld1_slice(),
        &stmt_ast,
        code_def,
        code_layout,
        limits,
    )
    .ok()?;
    let mut dpol = DeltaVerifyPolicy::for_target_root(pe.target_root());
    dpol.expected_statement = Some(stmt_ast);
    dpol.limits = limits;
    let binding = DeltaCodeBinding {
        code_def: code_def.to_string(),
        code_layout,
        meaning_closure_blake3: meaning_pin,
    };
    verify_binary_delta_export_with_code_binding(
        base_checkpoint,
        pe.nld1_slice(),
        &dpol,
        KernelEvalMode::Standard,
        &binding,
        pe.rx_bytes(),
    )
    .ok()?;
    Some(meaning_pin)
}

struct DerivedSymbolPolicy {
    key: (String, String),
    spec_id: [u8; 32],
    stmt_ast: OptionBNoStdExprAst,
    binding: DeltaCodeBinding,
    json_entry: Value,
}

fn derive_symbol_code_bound_policy_entry(
    pe: &noble_verify_core::npkg_v3_core::NpkgV3ProofEntry<'_>,
    base_checkpoint: &BaseEnvCheckpoint,
    preferred_code_defs: &BTreeMap<String, String>,
    limits: KernelCheckLimits,
) -> Result<Option<DerivedSymbolPolicy>, String> {
    let delta = decode_binary_delta_export_with_limit(pe.nld1_slice(), MAX_DELTA_WIRE_BYTES)
        .map_err(|e| format!("failed decoding NLD1 for `{}`: {e}", pe.symbol_name()))?;
    let Some(target_decl) = delta
        .decls()
        .iter()
        .find(|d| delta.display_name(d.name) == pe.target_root())
    else {
        return Ok(None);
    };
    let Ok((stmt_ast, stmt_json)) =
        delta_expr_to_stmt_ast_and_json(&delta, target_decl.type_expr, 0)
    else {
        return Ok(None);
    };
    let mut stmt_consts = BTreeSet::new();
    collect_stmt_consts(&stmt_ast, &mut stmt_consts);
    let preferred = preferred_code_defs
        .get(pe.symbol_name())
        .map(String::as_str);
    let Some((code_def, code_layout)) = find_code_def_in_delta(&delta, &stmt_consts, preferred)
    else {
        return Ok(None);
    };
    let Some(meaning_pin) = verify_derived_code_binding_live(
        pe,
        base_checkpoint,
        stmt_ast.clone(),
        &code_def,
        code_layout,
        limits,
    ) else {
        return Ok(None);
    };
    let layout_str = match code_layout {
        ByteListLayout::ChunkedListU8 => "chunked_list_u8",
        ByteListLayout::FlatU8 => "flat_u8",
    };
    let json_entry = json!({
        "isa": pe.isa_profile().as_str(),
        "symbol": pe.symbol_name(),
        "spec_id": encode_hex(pe.spec_id()),
        "target_root": pe.target_root(),
        "expected_statement": stmt_json,
        "code_def": code_def,
        "code_layout": layout_str,
        "meaning_closure_blake3": encode_hex(&meaning_pin),
    });
    Ok(Some(DerivedSymbolPolicy {
        key: (
            pe.isa_profile().as_str().to_string(),
            pe.symbol_name().to_string(),
        ),
        spec_id: *pe.spec_id(),
        stmt_ast,
        binding: DeltaCodeBinding {
            code_def,
            code_layout,
            meaning_closure_blake3: meaning_pin,
        },
        json_entry,
    }))
}

fn derive_code_bound_policy_parts(
    npkg_bytes: &[u8],
    base_checkpoint: &BaseEnvCheckpoint,
    preferred_code_defs: &BTreeMap<String, String>,
) -> Result<Option<(Value, Vec<DerivedSymbolPolicy>)>, String> {
    let view = verify_npkg_v3_structural_bytes(npkg_bytes)
        .map_err(|e| format!("invalid .npkg v3 while deriving admission policy: {e}"))?;
    if view.proof_entries().is_empty() {
        return Ok(None);
    }
    let limits = KernelCheckLimits::default_nostd();
    let mut parts = Vec::with_capacity(view.proof_entries().len());
    let mut entries = Vec::with_capacity(view.proof_entries().len());
    for pe in view.proof_entries() {
        let Some(derived) = derive_symbol_code_bound_policy_entry(
            pe,
            base_checkpoint,
            preferred_code_defs,
            limits,
        )?
        else {
            return Ok(None);
        };
        entries.push(derived.json_entry.clone());
        parts.push(derived);
    }
    let policy_val = json!({
        "schema": "noble-npkg-v3-admission-policy/v1",
        "symbols": entries,
    });
    check_derived_policy_parse(&policy_val, view.proof_entries().len())?;
    Ok(Some((policy_val, parts)))
}

/// Derive a complete, TCB-validated `noble-npkg-v3-admission-policy/v1` JSON document from a
/// `.npkg` v3 container + `BaseEnvCheckpoint` whenever 100% of embedded `NLD1` proofs carry
/// live-verified code bindings (`ByteListLayout::ChunkedListU8` or `FlatU8`) matching each
/// symbol's exact RX bytes. Returns `Ok(None)` honestly if any symbol lacks a code-bound proof.
pub fn derive_code_bound_admission_policy_json(
    npkg_bytes: &[u8],
    base_checkpoint: &BaseEnvCheckpoint,
    preferred_code_defs: &BTreeMap<String, String>,
) -> Result<Option<Value>, String> {
    Ok(
        derive_code_bound_policy_parts(npkg_bytes, base_checkpoint, preferred_code_defs)?
            .map(|(policy_val, _)| policy_val),
    )
}

/// Schema identifier for sealed code-bound release bundle receipts.
pub const CODE_BOUND_RELEASE_BUNDLE_SCHEMA: &str = "noble-code-bound-release-bundle/v1";

/// Honest evidence tier when code-binding statements were derived from the untrusted `.npkg`
/// itself rather than pinned independently by a consumer (`spec_verified: false`).
pub const CODE_BOUND_ONLY_TIER: &str = "CODE_BOUND_ONLY";

/// Evidence tier minted ONLY after verifying an `.npkg` v3 against an externally supplied
/// consumer-owned `NpkgV3AdmissionPolicy` (consumer statements + pinned meaning closure).
pub const SPEC_VERIFIED_TIER: &str = "SPEC_VERIFIED";

/// Canonical schema identifier for consumer-verifiable `.npkg` v3 admission policies.
pub const ADMISSION_POLICY_SCHEMA_V1: &str = "noble-npkg-v3-admission-policy/v1";

/// Canonical schema identifier for v2 pinned spec manifests carrying O(1) `ByteArrayRef` pins.
pub const PINNED_SPEC_MANIFEST_SCHEMA_V2: &str = "noble-pinned-spec-manifest/v2";

/// Canonical schema identifier for sealed O(1) `ByteArrayRef` reflective bundle verification.
pub const BYTEARRAY_REF_BUNDLE_SCHEMA_V1: &str = "noble-bytearray-ref-bundle/v1";

/// Error code: `.npkg` v3 lacks a live-verified code-bound NLD1 proof for one or more symbols.
pub const E_RELEASE_BUNDLE_NOT_CODE_BOUND: &str = "E_RELEASE_BUNDLE_NOT_CODE_BOUND";

/// Error code: consumer policy verification failed for an O(1) `ByteArrayRef` `.npkg` v3 bundle.
pub const E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID: &str = "E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID";

/// Error code: consumer policy attempted to mint `SPEC_VERIFIED` from a reflexivity `Eq xs xs`
/// or `NobleEvolveAutoCodeBound*` auto code-binding tautology.
pub const E_RELEASE_BUNDLE_TAUTOLOGY_STATEMENT: &str = "E_RELEASE_BUNDLE_TAUTOLOGY_STATEMENT";

/// Error code: supplied `policy_json` disagrees structurally with the verified `consumer_policy`
/// or `.npkg` v3 proof table.
pub const E_RELEASE_BUNDLE_POLICY_MISMATCH: &str = "E_RELEASE_BUNDLE_POLICY_MISMATCH";

/// Sealed, non-forgeable consumer bundle receipt minted by
/// [`build_and_verify_code_bound_npkg_bundle`] (`evidence_tier == "CODE_BOUND_ONLY"`,
/// `spec_verified == false`, `semantic_admission == false`, `admitted == false`) OR
/// [`verify_code_bound_npkg_bundle_with_consumer_policy`] (`evidence_tier == "SPEC_VERIFIED"`,
/// `spec_verified == true`, `semantic_admission == true`, `admitted == true`).
///
/// ```compile_fail,E0451
/// use noble_tools::release_bundle::VerifiedCodeBoundBundle;
/// use serde_json::json;
/// fn forge() -> VerifiedCodeBoundBundle {
///     VerifiedCodeBoundBundle {
///         schema: "noble-code-bound-release-bundle/v1",
///         evidence_tier: "SPEC_VERIFIED",
///         semantic_admission: true,
///         admitted: true,
///         spec_verified: true,
///         code_bound: true,
///         npkg_blake3: String::new(),
///         policy_blake3: String::new(),
///         spec_id: String::new(),
///         abi_id: String::new(),
///         replayed_symbol_count: 1,
///         policy_json: json!({}),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedCodeBoundBundle {
    schema: &'static str,
    evidence_tier: &'static str,
    semantic_admission: bool,
    admitted: bool,
    spec_verified: bool,
    code_bound: bool,
    npkg_blake3: String,
    policy_blake3: String,
    spec_id: String,
    abi_id: String,
    replayed_symbol_count: usize,
    policy_json: Value,
}

impl VerifiedCodeBoundBundle {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn evidence_tier(&self) -> &'static str {
        self.evidence_tier
    }
    pub const fn semantic_admission(&self) -> bool {
        self.semantic_admission
    }
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    pub const fn spec_verified(&self) -> bool {
        self.spec_verified
    }
    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }
    pub fn npkg_blake3(&self) -> &str {
        self.npkg_blake3.as_str()
    }
    pub fn policy_blake3(&self) -> &str {
        self.policy_blake3.as_str()
    }
    pub fn spec_id(&self) -> &str {
        self.spec_id.as_str()
    }
    pub fn abi_id(&self) -> &str {
        self.abi_id.as_str()
    }
    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }
    pub fn policy_json(&self) -> &Value {
        &self.policy_json
    }
}

/// Derive a self-contained code-binding policy from an `.npkg` v3 container and live-verify
/// code-binding replay through Gate 17 (`verify_npkg_v3_embed_admitted`).
///
/// Honest boundary (`Audit2-HIGH-2`): because the statements and meaning closures are extracted
/// from the untrusted `.npkg` itself rather than supplied independently by a consumer, this
/// function NEVER sets `spec_verified: true`, `admitted: true`, `semantic_admission: true`, or
/// `evidence_tier: "SPEC_VERIFIED"`. It always reports `code_bound: true, spec_verified: false,
/// semantic_admission: false, admitted: false, evidence_tier: "CODE_BOUND_ONLY"`. Use
/// [`verify_code_bound_npkg_bundle_with_consumer_policy`] with a consumer-owned
/// [`NpkgV3AdmissionPolicy`] for genuine `SPEC_VERIFIED` semantic admission.
pub fn build_and_verify_code_bound_npkg_bundle(
    npkg_bytes: &[u8],
    base_checkpoint: &BaseEnvCheckpoint,
    preferred_code_defs: &BTreeMap<String, String>,
) -> Result<VerifiedCodeBoundBundle, String> {
    let view = verify_npkg_v3_structural_bytes(npkg_bytes)
        .map_err(|e| format!("E_RELEASE_BUNDLE_INVALID_NPKG: {e}"))?;
    let Some((policy_val, parts)) =
        derive_code_bound_policy_parts(npkg_bytes, base_checkpoint, preferred_code_defs)?
    else {
        return Err(
            "E_RELEASE_BUNDLE_NOT_CODE_BOUND: one or more symbols lack a live-verified code-bound NLD1 proof"
                .to_string(),
        );
    };
    let mut expected_symbol_spec_ids = BTreeMap::new();
    let mut expected_statements = BTreeMap::new();
    let mut symbol_bindings = BTreeMap::new();
    for part in parts {
        let DerivedSymbolPolicy {
            key,
            spec_id,
            stmt_ast,
            binding,
            json_entry: _,
        } = part;
        expected_symbol_spec_ids.insert(key.clone(), spec_id);
        expected_statements.insert(key.clone(), stmt_ast);
        symbol_bindings.insert(key, binding);
    }
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint,
        expected_symbol_spec_ids: Some(&expected_symbol_spec_ids),
        expected_statements: &expected_statements,
        symbol_bindings: &symbol_bindings,
        limits: KernelCheckLimits::default_nostd(),
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*view.spec_id()),
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let (embed_binding, admitted) = verify_npkg_v3_embed_admitted(npkg_bytes, &auth, &policy)
        .map_err(|e| format!("{}: {}", e.code, e.message))?;
    let inner = admitted.view();
    if !inner.code_bound() {
        return Err(
            "E_RELEASE_BUNDLE_NOT_CODE_BOUND: Gate-17 replay did not yield code_bound=true"
                .to_string(),
        );
    }
    let policy_bytes = serde_json::to_vec(&policy_val)
        .map_err(|e| format!("failed serializing derived policy JSON: {e}"))?;
    Ok(VerifiedCodeBoundBundle {
        schema: CODE_BOUND_RELEASE_BUNDLE_SCHEMA,
        evidence_tier: CODE_BOUND_ONLY_TIER,
        semantic_admission: false,
        admitted: false,
        spec_verified: false,
        code_bound: true,
        npkg_blake3: blake3_hex(npkg_bytes),
        policy_blake3: blake3_hex(&policy_bytes),
        spec_id: encode_hex(embed_binding.spec_id()),
        abi_id: encode_hex(embed_binding.abi_id()),
        replayed_symbol_count: embed_binding.replayed_symbol_count(),
        policy_json: policy_val,
    })
}

fn is_auto_code_bound_const_name(name: &str) -> bool {
    name.starts_with("NobleEvolveAuto")
        || name.contains("CodeBoundChunked")
        || name.contains("CodeBoundFlat")
}

fn is_eq_const(expr: &OptionBNoStdExprAst) -> bool {
    matches!(
        expr,
        OptionBNoStdExprAst::Const(s) | OptionBNoStdExprAst::ConstLevels(s, _) if s == "Eq"
    )
}

fn is_eq_refl_const(expr: &OptionBNoStdExprAst) -> bool {
    matches!(
        expr,
        OptionBNoStdExprAst::Const(s) | OptionBNoStdExprAst::ConstLevels(s, _) if s == "Eq.refl"
    )
}

fn strip_leading_foralls(mut expr: &OptionBNoStdExprAst) -> &OptionBNoStdExprAst {
    let mut hops = 0usize;
    while hops < MAX_POLICY_AST_DEPTH {
        if let OptionBNoStdExprAst::ForallE { ty: _, body } = expr {
            expr = body.as_ref();
            hops += 1;
        } else {
            break;
        }
    }
    expr
}

fn statement_is_auto_code_bound_or_reflexivity(
    stmt: &OptionBNoStdExprAst,
    target_root: &str,
) -> bool {
    if is_auto_code_bound_const_name(target_root) {
        return true;
    }
    let mut consts = BTreeSet::new();
    collect_stmt_consts(stmt, &mut consts);
    if consts.iter().any(|c| is_auto_code_bound_const_name(c)) {
        return true;
    }
    let inner = strip_leading_foralls(stmt);
    if let OptionBNoStdExprAst::App(fn1, rhs) = inner {
        if is_eq_refl_const(fn1) {
            return true;
        }
        if let OptionBNoStdExprAst::App(fn2, lhs) = fn1.as_ref() {
            if let OptionBNoStdExprAst::App(eq_head, _ty) = fn2.as_ref() {
                if is_eq_const(eq_head) && lhs == rhs {
                    return true;
                }
            }
        }
    }
    false
}

fn parse_policy_stmt_json(val: &Value, depth: usize) -> Result<OptionBNoStdExprAst, String> {
    if depth > MAX_POLICY_AST_DEPTH {
        return Err(format!(
            "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: expected_statement AST exceeds max depth"
        ));
    }
    let obj = val.as_object().ok_or_else(|| {
        format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: expected_statement node must be an object")
    })?;
    if obj.len() != 1 {
        return Err(format!(
            "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: expected_statement node must have exactly 1 key"
        ));
    }
    let (tag, body) = obj.iter().next().ok_or_else(|| {
        format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: empty expected_statement node")
    })?;
    match tag.as_str() {
        "bvar" => {
            let v = body
                .as_u64()
                .ok_or_else(|| format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: bvar must be a u64"))?;
            Ok(OptionBNoStdExprAst::BVar(v))
        }
        "sort" => {
            let n = body
                .as_u64()
                .ok_or_else(|| format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: sort must be a u64"))?;
            Ok(OptionBNoStdExprAst::Sort(n))
        }
        "const" => {
            let s = body.as_str().ok_or_else(|| {
                format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: const must be a string")
            })?;
            Ok(OptionBNoStdExprAst::Const(s.to_string()))
        }
        "nat" => {
            let s = body.as_str().ok_or_else(|| {
                format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: nat must be a string")
            })?;
            Ok(OptionBNoStdExprAst::NatVal(s.to_string()))
        }
        "str" => {
            let s = body.as_str().ok_or_else(|| {
                format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: str must be a string")
            })?;
            Ok(OptionBNoStdExprAst::StrVal(s.to_string()))
        }
        "app" | "lam" | "forall" => {
            let arr = body.as_array().ok_or_else(|| {
                format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: `{tag}` value must be a 2-array")
            })?;
            if arr.len() != 2 {
                return Err(format!(
                    "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: `{tag}` array must have length 2"
                ));
            }
            let lhs = parse_policy_stmt_json(&arr[0], depth + 1)?;
            let rhs = parse_policy_stmt_json(&arr[1], depth + 1)?;
            match tag.as_str() {
                "app" => Ok(OptionBNoStdExprAst::app(lhs, rhs)),
                "lam" => Ok(OptionBNoStdExprAst::Lam {
                    ty: Box::new(lhs),
                    body: Box::new(rhs),
                }),
                _ => Ok(OptionBNoStdExprAst::ForallE {
                    ty: Box::new(lhs),
                    body: Box::new(rhs),
                }),
            }
        }
        other => Err(format!(
            "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: unsupported expected_statement tag `{other}`"
        )),
    }
}

fn verify_policy_json_matches_consumer_policy(
    policy_json: &Value,
    consumer_policy: &NpkgV3AdmissionPolicy<'_>,
    proof_entries: &[noble_verify_core::npkg_v3_core::NpkgV3ProofEntry<'_>],
) -> Result<(), String> {
    let root = policy_json.as_object().ok_or_else(|| {
        format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json must be a JSON object")
    })?;
    if root.get("schema").and_then(Value::as_str) != Some(ADMISSION_POLICY_SCHEMA_V1) {
        return Err(format!(
            "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json schema must be \
             `{ADMISSION_POLICY_SCHEMA_V1}`"
        ));
    }
    check_derived_policy_parse(policy_json, proof_entries.len())
        .map_err(|e| format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: {e}"))?;

    let syms_arr = root
        .get("symbols")
        .and_then(Value::as_array)
        .ok_or_else(|| {
            format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json missing `symbols` array")
        })?;
    let expected_count = proof_entries.len();
    if syms_arr.len() != expected_count
        || consumer_policy.expected_statements.len() != expected_count
        || consumer_policy.symbol_bindings.len() != expected_count
    {
        return Err(format!(
            "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: symbol count mismatch \
             (policy_json={}, proof_entries={expected_count}, statements={}, bindings={})",
            syms_arr.len(),
            consumer_policy.expected_statements.len(),
            consumer_policy.symbol_bindings.len()
        ));
    }
    if let Some(spec_map) = consumer_policy.expected_symbol_spec_ids {
        if spec_map.len() != expected_count {
            return Err(format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: expected_symbol_spec_ids count ({}) != \
                 proof_entries ({expected_count})",
                spec_map.len()
            ));
        }
    }

    let mut pe_by_key: BTreeMap<
        (String, String),
        &noble_verify_core::npkg_v3_core::NpkgV3ProofEntry<'_>,
    > = BTreeMap::new();
    for pe in proof_entries {
        let key = (
            pe.isa_profile().as_str().to_string(),
            pe.symbol_name().to_string(),
        );
        if pe_by_key.insert(key, pe).is_some() {
            return Err(format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: duplicate proof entry for `{}`",
                pe.symbol_name()
            ));
        }
    }

    let mut seen_keys: BTreeSet<(String, String)> = BTreeSet::new();
    for entry in syms_arr {
        let obj = entry.as_object().ok_or_else(|| {
            format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: symbol entry must be a JSON object")
        })?;
        let isa = obj
            .get("isa")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: symbol missing `isa`"))?;
        let symbol = obj.get("symbol").and_then(Value::as_str).ok_or_else(|| {
            format!("{E_RELEASE_BUNDLE_POLICY_MISMATCH}: symbol missing `symbol`")
        })?;
        let key = (isa.to_string(), symbol.to_string());
        if !seen_keys.insert(key.clone()) {
            return Err(format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: duplicate symbol `{isa}:{symbol}` in \
                 policy_json"
            ));
        }
        let pe = pe_by_key.get(&key).ok_or_else(|| {
            format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol `{isa}:{symbol}` absent \
                 from .npkg proof table"
            )
        })?;
        let exp_stmt = consumer_policy
            .expected_statements
            .get(&key)
            .ok_or_else(|| {
                format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol `{isa}:{symbol}` absent \
                 from consumer expected_statements"
            )
            })?;
        let binding = consumer_policy.symbol_bindings.get(&key).ok_or_else(|| {
            format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol `{isa}:{symbol}` absent \
                 from consumer symbol_bindings"
            )
        })?;

        let target_root_json = obj
            .get("target_root")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                format!(
                    "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol `{isa}:{symbol}` \
                     missing `target_root`"
                )
            })?;
        if target_root_json != pe.target_root() {
            return Err(format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: target_root mismatch for `{isa}:{symbol}` \
                 (`{target_root_json}` != `{}`)",
                pe.target_root()
            ));
        }

        let spec_hex_json = obj.get("spec_id").and_then(Value::as_str).ok_or_else(|| {
            format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol `{isa}:{symbol}` missing \
                 `spec_id`"
            )
        })?;
        let expected_spec_hex = encode_hex(pe.spec_id());
        if spec_hex_json != expected_spec_hex {
            return Err(format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: spec_id mismatch for `{isa}:{symbol}`"
            ));
        }
        if let Some(spec_map) = consumer_policy.expected_symbol_spec_ids {
            let consumer_spec = spec_map.get(&key).ok_or_else(|| {
                format!(
                    "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: missing consumer spec_id for \
                     `{isa}:{symbol}`"
                )
            })?;
            if spec_hex_json != encode_hex(consumer_spec) {
                return Err(format!(
                    "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json spec_id disagrees with \
                     consumer expected_symbol_spec_ids for `{isa}:{symbol}`"
                ));
            }
        }

        let code_def_json = obj.get("code_def").and_then(Value::as_str).ok_or_else(|| {
            format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol `{isa}:{symbol}` missing \
                 `code_def`"
            )
        })?;
        if code_def_json != binding.code_def {
            return Err(format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: code_def mismatch for `{isa}:{symbol}` \
                 (`{code_def_json}` != `{}`)",
                binding.code_def
            ));
        }

        let expected_layout = match binding.code_layout {
            ByteListLayout::ChunkedListU8 => "chunked_list_u8",
            ByteListLayout::FlatU8 => "flat_u8",
        };
        let layout_json = obj
            .get("code_layout")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                format!(
                    "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol `{isa}:{symbol}` \
                     missing `code_layout`"
                )
            })?;
        if layout_json != expected_layout {
            return Err(format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: code_layout mismatch for `{isa}:{symbol}` \
                 (`{layout_json}` != `{expected_layout}`)"
            ));
        }

        let meaning_json = obj
            .get("meaning_closure_blake3")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                format!(
                    "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol `{isa}:{symbol}` \
                     missing `meaning_closure_blake3`"
                )
            })?;
        if meaning_json != encode_hex(&binding.meaning_closure_blake3) {
            return Err(format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: meaning_closure_blake3 mismatch for \
                 `{isa}:{symbol}`"
            ));
        }

        let stmt_json = obj.get("expected_statement").ok_or_else(|| {
            format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol `{isa}:{symbol}` missing \
                 `expected_statement`"
            )
        })?;
        let parsed_stmt = parse_policy_stmt_json(stmt_json, 0)?;
        if &parsed_stmt != exp_stmt {
            return Err(format!(
                "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: expected_statement AST mismatch for \
                 `{isa}:{symbol}`"
            ));
        }
    }
    if seen_keys.len() != expected_count {
        return Err(format!(
            "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: policy_json symbol set incomplete"
        ));
    }
    Ok(())
}

/// Verify an `.npkg` v3 container against an externally supplied, consumer-owned
/// [`NpkgV3AdmissionPolicy`] (consumer-owned `expected_statements` + consumer-pinned
/// `meaning_closure_blake3` bindings) through Gate 17 (`verify_npkg_v3_embed_admitted`).
///
/// This is the SOLE function in `release_bundle` that may mint `spec_verified: true`,
/// `evidence_tier: "SPEC_VERIFIED"`, `semantic_admission: true`, and `admitted: true`.
/// Rejects `NobleEvolveAutoCodeBound*` / reflexivity `Eq xs xs` tautologies and any `policy_json`
/// structurally disagreeing with `consumer_policy` fail-closed.
pub fn verify_code_bound_npkg_bundle_with_consumer_policy(
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    consumer_policy: &NpkgV3AdmissionPolicy<'_>,
    policy_json: Value,
) -> Result<VerifiedCodeBoundBundle, String> {
    if consumer_policy.expected_statements.is_empty() || consumer_policy.symbol_bindings.is_empty()
    {
        return Err(
            "E_RELEASE_BUNDLE_CONSUMER_POLICY_REQUIRED: consumer-supplied expected_statements and \
             symbol_bindings must be non-empty"
                .to_string(),
        );
    }
    let (embed_binding, admitted) =
        verify_npkg_v3_embed_admitted(npkg_bytes, auth, consumer_policy)
            .map_err(|e| format!("{}: {}", e.code, e.message))?;
    let inner = admitted.view();
    if !inner.admitted() || !inner.spec_verified() || !inner.code_bound() {
        return Err(
            "E_RELEASE_BUNDLE_NOT_SPEC_VERIFIED: Gate-17 replay did not yield admitted=true, \
             spec_verified=true, code_bound=true"
                .to_string(),
        );
    }
    let proof_entries = inner.structure().proof_entries();
    verify_policy_json_matches_consumer_policy(&policy_json, consumer_policy, proof_entries)?;
    for pe in proof_entries {
        let key = (
            pe.isa_profile().as_str().to_string(),
            pe.symbol_name().to_string(),
        );
        let stmt = consumer_policy
            .expected_statements
            .get(&key)
            .ok_or_else(|| {
                format!(
                    "{E_RELEASE_BUNDLE_POLICY_MISMATCH}: missing consumer statement for `{}`",
                    pe.symbol_name()
                )
            })?;
        if statement_is_auto_code_bound_or_reflexivity(stmt, pe.target_root()) {
            return Err(format!(
                "{E_RELEASE_BUNDLE_TAUTOLOGY_STATEMENT}: symbol `{}` uses reflexivity/auto \
                 code-binding predicate (`{}`); refusing SPEC_VERIFIED tier (use CODE_BOUND_ONLY)",
                pe.symbol_name(),
                pe.target_root()
            ));
        }
    }
    let policy_bytes = serde_json::to_vec(&policy_json)
        .map_err(|e| format!("failed serializing consumer policy JSON: {e}"))?;
    Ok(VerifiedCodeBoundBundle {
        schema: CODE_BOUND_RELEASE_BUNDLE_SCHEMA,
        evidence_tier: SPEC_VERIFIED_TIER,
        semantic_admission: true,
        admitted: true,
        spec_verified: true,
        code_bound: true,
        npkg_blake3: blake3_hex(npkg_bytes),
        policy_blake3: blake3_hex(&policy_bytes),
        spec_id: encode_hex(embed_binding.spec_id()),
        abi_id: encode_hex(embed_binding.abi_id()),
        replayed_symbol_count: embed_binding.replayed_symbol_count(),
        policy_json,
    })
}

/// Input descriptor for a single kernel symbol packaged by
/// [`build_admitted_bytearray_ref_bundle_policy`].
#[derive(Clone, Copy, Debug)]
pub struct ByteArrayRefBundleSymbolInput<'a> {
    pub symbol: &'a str,
    pub isa_profile: NpkgCoreIsaProfile,
    pub code_bytes: &'a [u8],
    pub stack_bound_bytes: u32,
    pub spec_id: [u8; 32],
}

/// Consumer-verifiable bundle artifacts emitted by [`build_admitted_bytearray_ref_bundle_policy`].
///
/// Carries BOTH:
/// - `bytearray_ref_npkg_bytes`: pure O(1) `NobleByteArrayReflect.ByteArrayRef` `.npkg` v3
///   container (verifies in `< 500` CIC steps / `< 0.3 ms` even for 16 KiB..128 KiB+ binaries).
/// - `npkg_bytes`: Gate-17-admissible `.npkg` v3 container paired with a TCB-validated
///   `noble-npkg-v3-admission-policy/v1` + `noble-pinned-spec-manifest/v2` that passes
///   [`verify_code_bound_npkg_bundle_with_consumer_policy`] (`admitted: true, spec_verified: true`).
#[derive(Clone, Debug)]
pub struct AdmittedByteArrayRefBundleArtifacts {
    pub npkg_bytes: Vec<u8>,
    pub bytearray_ref_npkg_bytes: Vec<u8>,
    pub bytearray_ref_nld1_by_symbol: BTreeMap<(String, String), Vec<u8>>,
    pub bytearray_ref_cic_steps_by_symbol: BTreeMap<(String, String), u64>,
    pub bytearray_ref_verify_us_total: u64,
    pub policy_json: Value,
    pub pinned_spec_manifest_v2: Value,
    pub expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]>,
    pub expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    pub symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding>,
    pub reflective_statements: BTreeMap<(String, String), OptionBNoStdExprAst>,
    pub reflective_bindings: BTreeMap<(String, String), ReflectiveCodeBinding>,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
}

impl AdmittedByteArrayRefBundleArtifacts {
    /// Construct the consumer-owned [`NpkgV3AdmissionPolicy`] for Gate-17 replay through
    /// [`verify_code_bound_npkg_bundle_with_consumer_policy`].
    #[must_use]
    pub fn consumer_admission_policy<'a>(
        &'a self,
        base_checkpoint: &'a BaseEnvCheckpoint,
    ) -> NpkgV3AdmissionPolicy<'a> {
        NpkgV3AdmissionPolicy {
            base_checkpoint,
            expected_symbol_spec_ids: Some(&self.expected_symbol_spec_ids),
            expected_statements: &self.expected_statements,
            symbol_bindings: &self.symbol_bindings,
            limits: KernelCheckLimits {
                max_steps: 50_000_000,
                max_depth: 4096,
                max_expr_nodes: 4_000_000,
                max_decls: 100_000,
            },
        }
    }

    /// Construct the pinned keyless [`NpkgV3Auth`] matching `npkg_bytes`.
    #[must_use]
    pub fn pinned_auth(&self) -> NpkgV3Auth<'static> {
        NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: Some(self.spec_id),
            expected_exec_text_blake3: Some(self.exec_text_blake3),
            expected_artifact_blake3: Some(self.artifact_blake3),
        }
    }
}

/// Sealed, non-forgeable O(1) `ByteArrayRef` consumer bundle verification receipt minted ONLY by
/// [`verify_bytearray_ref_npkg_bundle_with_consumer_policy`].
///
/// External callers cannot forge fields (`E0451`):
/// ```compile_fail,E0451
/// use noble_tools::release_bundle::VerifiedByteArrayRefBundle;
///
/// fn forge() -> VerifiedByteArrayRefBundle {
///     VerifiedByteArrayRefBundle {
///         schema: "noble-bytearray-ref-bundle/v1",
///         code_layout: "blake3_bytearray_ref",
///         bytearray_ref_verified: true,
///         code_bound: true,
///         gate17_admitted: false,
///         max_cic_steps: 148,
///         total_verify_us: 120,
///         replayed_symbol_count: 1,
///         npkg_blake3: String::new(),
///         spec_id: String::new(),
///         abi_id: String::new(),
///     }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedByteArrayRefBundle {
    schema: &'static str,
    code_layout: &'static str,
    bytearray_ref_verified: bool,
    code_bound: bool,
    gate17_admitted: bool,
    max_cic_steps: u64,
    total_verify_us: u64,
    replayed_symbol_count: usize,
    npkg_blake3: String,
    spec_id: String,
    abi_id: String,
}

impl VerifiedByteArrayRefBundle {
    #[must_use]
    pub const fn schema(&self) -> &'static str {
        self.schema
    }

    #[must_use]
    pub const fn code_layout(&self) -> &'static str {
        self.code_layout
    }

    #[must_use]
    pub const fn bytearray_ref_verified(&self) -> bool {
        self.bytearray_ref_verified
    }

    #[must_use]
    pub const fn code_bound(&self) -> bool {
        self.code_bound
    }

    #[must_use]
    pub const fn gate17_admitted(&self) -> bool {
        self.gate17_admitted
    }

    #[must_use]
    pub const fn max_cic_steps(&self) -> u64 {
        self.max_cic_steps
    }

    #[must_use]
    pub const fn total_verify_us(&self) -> u64 {
        self.total_verify_us
    }

    #[must_use]
    pub const fn replayed_symbol_count(&self) -> usize {
        self.replayed_symbol_count
    }

    #[must_use]
    pub fn npkg_blake3(&self) -> &str {
        self.npkg_blake3.as_str()
    }

    #[must_use]
    pub fn spec_id(&self) -> &str {
        self.spec_id.as_str()
    }

    #[must_use]
    pub fn abi_id(&self) -> &str {
        self.abi_id.as_str()
    }
}

/// Build an O(1) `ByteArrayRef`-bound `.npkg` v3 container + Gate-17 `.npkg` v3 container +
/// TCB-validated `noble-npkg-v3-admission-policy/v1` + `noble-pinned-spec-manifest/v2` ready for
/// consumer verification via [`verify_code_bound_npkg_bundle_with_consumer_policy`]
/// (`admitted: true, spec_verified: true`) AND O(1) reflective replay via
/// [`verify_bytearray_ref_npkg_bundle_with_consumer_policy`].
pub fn build_admitted_bytearray_ref_bundle_policy(
    symbols: &[ByteArrayRefBundleSymbolInput<'_>],
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
) -> Result<AdmittedByteArrayRefBundleArtifacts, String> {
    if symbols.is_empty() {
        return Err(format!(
            "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: at least one symbol is required"
        ));
    }
    let all_fit_chunked = symbols.iter().all(|s| s.code_bytes.len() <= 8192);
    let chunked_meaning_pin = if all_fit_chunked {
        let _checkpoint = evolve_base_checkpoint()?;
        Some(evolve_chunked_meaning_pin()?)
    } else {
        None
    };
    let bref_meaning_pin = evolve_bytearray_ref_meaning_pin()?;

    let elf_inputs: Vec<ElfKernelInput> = symbols
        .iter()
        .map(|s| ElfKernelInput {
            symbol: s.symbol.to_string(),
            bytes: s.code_bytes.to_vec(),
            stack_bound_bytes: u64::from(s.stack_bound_bytes),
        })
        .collect();
    let built_elf = build_elf64_shared_object(&elf_inputs, 62)?;

    let mut bytearray_ref_nld1_by_symbol: BTreeMap<(String, String), Vec<u8>> = BTreeMap::new();
    let mut bytearray_ref_cic_steps_by_symbol: BTreeMap<(String, String), u64> = BTreeMap::new();
    let mut bytearray_ref_verify_us_total = 0u64;
    let mut chunked_nld1_list: Vec<Vec<u8>> = Vec::with_capacity(symbols.len());
    let mut bref_nld1_list: Vec<Vec<u8>> = Vec::with_capacity(symbols.len());
    let mut expected_symbol_spec_ids: BTreeMap<(String, String), [u8; 32]> = BTreeMap::new();
    let mut expected_statements: BTreeMap<(String, String), OptionBNoStdExprAst> = BTreeMap::new();
    let mut symbol_bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
    let mut reflective_statements: BTreeMap<(String, String), OptionBNoStdExprAst> =
        BTreeMap::new();
    let mut reflective_bindings: BTreeMap<(String, String), ReflectiveCodeBinding> =
        BTreeMap::new();
    let mut policy_entries: Vec<Value> = Vec::with_capacity(symbols.len());
    let mut manifest_v2_symbols: Vec<Value> = Vec::with_capacity(symbols.len());

    let chunked_stmt_ast = evolve_chunked_expected_stmt();
    let bref_stmt_ast = evolve_bytearray_ref_expected_stmt();
    let chunked_stmt_json = json!({
        "app": [
            { "const": "NobleEvolveAutoCodeBoundChunked" },
            { "const": EVOLVE_CHUNKED_CODE_DEF }
        ]
    });
    let bref_stmt_json = json!({
        "app": [
            { "const": crate::evolve_cli::EVOLVE_BYTEARRAY_REF_SPEC_DEF },
            { "const": EVOLVE_BYTEARRAY_REF_CODE_DEF }
        ]
    });

    for (sym, layout) in symbols.iter().zip(built_elf.symbol_layout.iter()) {
        let sym_key = (sym.isa_profile.as_str().to_string(), sym.symbol.to_string());
        let (bref_nld1, bref_report) = verify_code_bytes_bytearray_ref_o1(sym.code_bytes)?;
        bytearray_ref_verify_us_total =
            bytearray_ref_verify_us_total.saturating_add(bref_report.verify_us());
        bytearray_ref_cic_steps_by_symbol.insert(sym_key.clone(), bref_report.cic_steps());
        bytearray_ref_nld1_by_symbol.insert(sym_key.clone(), bref_nld1.clone());

        expected_symbol_spec_ids.insert(sym_key.clone(), sym.spec_id);
        reflective_statements.insert(sym_key.clone(), bref_stmt_ast.clone());
        reflective_bindings.insert(
            sym_key.clone(),
            ReflectiveCodeBinding {
                code_def: EVOLVE_BYTEARRAY_REF_CODE_DEF.to_string(),
                code_layout: ReflectiveCodeLayout::Blake3ByteArrayRef,
                meaning_closure_blake3: bref_meaning_pin,
            },
        );

        if let Some(c_pin) = chunked_meaning_pin {
            let chunked_nld1 = encode_evolve_chunked_code_binding_nld1(sym.code_bytes)?;
            expected_statements.insert(sym_key.clone(), chunked_stmt_ast.clone());
            symbol_bindings.insert(
                sym_key.clone(),
                DeltaCodeBinding {
                    code_def: EVOLVE_CHUNKED_CODE_DEF.to_string(),
                    code_layout: ByteListLayout::ChunkedListU8,
                    meaning_closure_blake3: c_pin,
                },
            );
            policy_entries.push(json!({
                "isa": sym.isa_profile.as_str(),
                "symbol": sym.symbol,
                "spec_id": encode_hex(&sym.spec_id),
                "target_root": EVOLVE_CHUNKED_TARGET_ROOT,
                "expected_statement": chunked_stmt_json,
                "code_def": EVOLVE_CHUNKED_CODE_DEF,
                "code_layout": "chunked_list_u8",
                "meaning_closure_blake3": encode_hex(&c_pin),
            }));
            chunked_nld1_list.push(chunked_nld1);
        } else {
            // > 8192 B symbol: emit consistent Blake3ByteArrayRef policy without fabricating a
            // mismatched ChunkedListU8 policy or target_root.
            policy_entries.push(json!({
                "isa": sym.isa_profile.as_str(),
                "symbol": sym.symbol,
                "spec_id": encode_hex(&sym.spec_id),
                "target_root": EVOLVE_BYTEARRAY_REF_TARGET_ROOT,
                "expected_statement": bref_stmt_json,
                "code_def": EVOLVE_BYTEARRAY_REF_CODE_DEF,
                "code_layout": BYTEARRAY_REF_CODE_LAYOUT_TAG,
                "meaning_closure_blake3": encode_hex(&bref_meaning_pin),
            }));
        }

        manifest_v2_symbols.push(json!({
            "isa": sym.isa_profile.as_str(),
            "symbol": sym.symbol,
            "spec_id": encode_hex(&sym.spec_id),
            "exec_offset": layout.text_offset,
            "size_bytes": sym.code_bytes.len(),
            "stack_bound_bytes": sym.stack_bound_bytes,
            "code_blake3": bref_report.code_blake3(),
            "code_layout": BYTEARRAY_REF_CODE_LAYOUT_TAG,
            "bytearray_ref_code_def": EVOLVE_BYTEARRAY_REF_CODE_DEF,
            "bytearray_ref_target_root": EVOLVE_BYTEARRAY_REF_TARGET_ROOT,
            "bytearray_ref_nld1_blake3": bref_report.nld1_blake3(),
            "bytearray_ref_meaning_closure_blake3": bref_report.meaning_closure_blake3(),
            "bytearray_ref_cic_steps": bref_report.cic_steps(),
        }));

        bref_nld1_list.push(bref_nld1);
    }

    let policy_json = json!({
        "schema": ADMISSION_POLICY_SCHEMA_V1,
        "symbols": policy_entries,
    });
    if all_fit_chunked {
        check_derived_policy_parse(&policy_json, symbols.len())?;
    }

    let mut bref_build_syms: Vec<NpkgV3BuildSymbol<'_>> = Vec::with_capacity(symbols.len());
    for ((sym, lay), bref_nld1) in symbols
        .iter()
        .zip(built_elf.symbol_layout.iter())
        .zip(bref_nld1_list.iter())
    {
        let exec_offset = u32::try_from(lay.text_offset)
            .map_err(|_| "E_RELEASE_BUNDLE_OFFSET: exec_offset exceeds u32".to_string())?;
        let size_bytes = u32::try_from(sym.code_bytes.len())
            .map_err(|_| "E_RELEASE_BUNDLE_SIZE: code_bytes exceeds u32".to_string())?;
        bref_build_syms.push(NpkgV3BuildSymbol {
            name: sym.symbol,
            exec_offset,
            size_bytes,
            stack_bound_bytes: sym.stack_bound_bytes,
            isa_profile: sym.isa_profile,
            spec_id: sym.spec_id,
            target_root: EVOLVE_BYTEARRAY_REF_TARGET_ROOT,
            nld1_bytes: bref_nld1.as_slice(),
        });
    }

    let meta_bytes = serde_json::to_vec(&json!({
        "schema": BYTEARRAY_REF_BUNDLE_SCHEMA_V1,
        "code_layout": BYTEARRAY_REF_CODE_LAYOUT_TAG,
        "symbol_count": symbols.len(),
        "chunked_gate17_eligible": all_fit_chunked,
    }))
    .map_err(|e| format!("failed serializing bundle metadata: {e}"))?;

    let bytearray_ref_npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: &meta_bytes,
        exec_text_bytes: &built_elf.text_bytes,
        payload_bytes: &built_elf.elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &bref_build_syms,
    })
    .map_err(|e| format!("E_RELEASE_BUNDLE_NPKG_BUILD: {e}"))?;

    let npkg_bytes = if all_fit_chunked {
        let mut gate17_build_syms: Vec<NpkgV3BuildSymbol<'_>> = Vec::with_capacity(symbols.len());
        for ((sym, lay), chunked_nld1) in symbols
            .iter()
            .zip(built_elf.symbol_layout.iter())
            .zip(chunked_nld1_list.iter())
        {
            let exec_offset = u32::try_from(lay.text_offset)
                .map_err(|_| "E_RELEASE_BUNDLE_OFFSET: exec_offset exceeds u32".to_string())?;
            let size_bytes = u32::try_from(sym.code_bytes.len())
                .map_err(|_| "E_RELEASE_BUNDLE_SIZE: code_bytes exceeds u32".to_string())?;
            gate17_build_syms.push(NpkgV3BuildSymbol {
                name: sym.symbol,
                exec_offset,
                size_bytes,
                stack_bound_bytes: sym.stack_bound_bytes,
                isa_profile: sym.isa_profile,
                spec_id: sym.spec_id,
                target_root: EVOLVE_CHUNKED_TARGET_ROOT,
                nld1_bytes: chunked_nld1.as_slice(),
            });
        }
        build_npkg_v3_bytes(&NpkgV3BuildInputs {
            layout: NpkgFatLayoutMode::SingleIsa,
            elf_kind: NpkgElfKind::Dyn,
            spec_id,
            contract_id,
            abi_id,
            metadata_bytes: &meta_bytes,
            exec_text_bytes: &built_elf.text_bytes,
            payload_bytes: &built_elf.elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &gate17_build_syms,
        })
        .map_err(|e| format!("E_RELEASE_BUNDLE_NPKG_BUILD: {e}"))?
    } else {
        bytearray_ref_npkg_bytes.clone()
    };

    let policy_bytes = serde_json::to_vec(&policy_json)
        .map_err(|e| format!("failed serializing policy JSON: {e}"))?;
    let pinned_spec_manifest_v2 = json!({
        "schema": PINNED_SPEC_MANIFEST_SCHEMA_V2,
        "spec_id": encode_hex(&spec_id),
        "contract_id": encode_hex(&contract_id),
        "abi_id": encode_hex(&abi_id),
        "code_layout": BYTEARRAY_REF_CODE_LAYOUT_TAG,
        "npkg_blake3": blake3_hex(&npkg_bytes),
        "bytearray_ref_npkg_blake3": blake3_hex(&bytearray_ref_npkg_bytes),
        "policy_schema": ADMISSION_POLICY_SCHEMA_V1,
        "policy_blake3": blake3_hex(&policy_bytes),
        "exec_text_blake3": blake3_hex(&built_elf.text_bytes),
        "artifact_blake3": blake3_hex(&built_elf.elf),
        "symbols": manifest_v2_symbols,
    });

    Ok(AdmittedByteArrayRefBundleArtifacts {
        npkg_bytes,
        bytearray_ref_npkg_bytes,
        bytearray_ref_nld1_by_symbol,
        bytearray_ref_cic_steps_by_symbol,
        bytearray_ref_verify_us_total,
        policy_json,
        pinned_spec_manifest_v2,
        expected_symbol_spec_ids,
        expected_statements,
        symbol_bindings,
        reflective_statements,
        reflective_bindings,
        spec_id,
        contract_id,
        abi_id,
        exec_text_blake3: *blake3::hash(&built_elf.text_bytes).as_bytes(),
        artifact_blake3: *blake3::hash(&built_elf.elf).as_bytes(),
    })
}

/// Verify an O(1) `ByteArrayRef`-bound `.npkg` v3 container against consumer-owned reflective
/// statements and bindings through `#![no_std]` `NoStdLeanKernel` (`< 500` CIC steps per symbol,
/// `< 0.3 ms` even for 16 KiB..128 KiB+ binaries).
///
/// Rejects unauthenticated containers, spec_id drift, missing statements/bindings, 1-bit code
/// tampers, and non-`ByteArrayRef` layouts fail-closed. Honestly reports `gate17_admitted: false`
/// (use [`verify_code_bound_npkg_bundle_with_consumer_policy`] for Gate-17 `admitted: true,
/// spec_verified: true`).
pub fn verify_bytearray_ref_npkg_bundle_with_consumer_policy(
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    base_checkpoint: &BaseEnvCheckpoint,
    expected_symbol_spec_ids: &BTreeMap<(String, String), [u8; 32]>,
    expected_statements: &BTreeMap<(String, String), OptionBNoStdExprAst>,
    reflective_bindings: &BTreeMap<(String, String), ReflectiveCodeBinding>,
) -> Result<VerifiedByteArrayRefBundle, String> {
    if npkg_v3_auth_is_unauthenticated(auth) {
        return Err(format!(
            "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: unauthenticated .npkg v3 rejected fail-closed"
        ));
    }
    if expected_statements.is_empty() || reflective_bindings.is_empty() {
        return Err(format!(
            "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: consumer statements and reflective bindings must be non-empty"
        ));
    }
    let view = verify_npkg_v3_structural_bytes(npkg_bytes)
        .map_err(|e| format!("{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: structural: {e}"))?;
    let _auth_verdict = verify_npkg_v3_auth(&view, auth)
        .map_err(|e| format!("{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: auth: {e}"))?;
    if view.proof_entries().is_empty() || view.proof_entries().len() != view.symbols().len() {
        return Err(format!(
            "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: proof entry count ({}) != symbol count ({})",
            view.proof_entries().len(),
            view.symbols().len()
        ));
    }
    if view.proof_entries().len() != expected_statements.len()
        || expected_symbol_spec_ids.len() != expected_statements.len()
        || reflective_bindings.len() != expected_statements.len()
    {
        return Err(format!(
            "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: consumer symbol-set mismatch \
             (npkg_proofs={}, expected_statements={}, expected_spec_ids={}, bindings={})",
            view.proof_entries().len(),
            expected_statements.len(),
            expected_symbol_spec_ids.len(),
            reflective_bindings.len()
        ));
    }

    let limits = KernelCheckLimits {
        max_steps: 50_000_000,
        max_depth: 4096,
        max_expr_nodes: 4_000_000,
        max_decls: 100_000,
    };
    let mut max_cic_steps = 0u64;
    let mut total_verify_us = 0u64;
    let mut seen_keys: BTreeSet<(String, String)> = BTreeSet::new();

    for pe in view.proof_entries() {
        let key = (
            pe.isa_profile().as_str().to_string(),
            pe.symbol_name().to_string(),
        );
        if !seen_keys.insert(key.clone()) {
            return Err(format!(
                "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: duplicate proof entry for `{}`",
                pe.symbol_name()
            ));
        }
        let expected_spec = expected_symbol_spec_ids.get(&key).ok_or_else(|| {
            format!(
                "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: missing consumer spec_id for `{}`",
                pe.symbol_name()
            )
        })?;
        if pe.spec_id() != expected_spec {
            return Err(format!(
                "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: spec_id mismatch for `{}`",
                pe.symbol_name()
            ));
        }
        let stmt = expected_statements.get(&key).ok_or_else(|| {
            format!(
                "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: missing consumer statement for `{}`",
                pe.symbol_name()
            )
        })?;
        let binding = reflective_bindings.get(&key).ok_or_else(|| {
            format!(
                "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: missing reflective binding for `{}`",
                pe.symbol_name()
            )
        })?;
        if binding.code_layout != ReflectiveCodeLayout::Blake3ByteArrayRef {
            return Err(format!(
                "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: non-ByteArrayRef layout for `{}`",
                pe.symbol_name()
            ));
        }
        let delta = decode_binary_delta_export_with_limit(pe.nld1_slice(), MAX_DELTA_WIRE_BYTES)
            .map_err(|e| format!("{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: decode NLD1: {e}"))?;
        let code_decl = delta
            .decls()
            .iter()
            .find(|d| {
                d.kind == ExportDeclKind::Def && delta.display_name(d.name) == binding.code_def
            })
            .ok_or_else(|| {
                format!(
                    "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: code_def `{}` absent in NLD1",
                    binding.code_def
                )
            })?;
        if detect_delta_reflective_code_layout(&delta, code_decl.type_expr)
            != Some(ReflectiveCodeLayout::Blake3ByteArrayRef)
        {
            return Err(format!(
                "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: code_def `{}` does not have ByteArrayRef type",
                binding.code_def
            ));
        }

        let mut dpol = DeltaVerifyPolicy::for_target_root(pe.target_root());
        dpol.expected_statement = Some(stmt.clone());
        dpol.limits = limits;
        let t0 = Instant::now();
        let report = verify_binary_delta_export_with_reflective_code_binding(
            base_checkpoint,
            pe.nld1_slice(),
            &dpol,
            KernelEvalMode::Standard,
            binding,
            pe.rx_bytes(),
        )
        .map_err(|e| {
            format!(
                "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: {}: {}",
                e.code, e.message
            )
        })?;
        let elapsed_us = u64::try_from(t0.elapsed().as_micros()).unwrap_or(u64::MAX);
        total_verify_us = total_verify_us.saturating_add(elapsed_us);
        if report.steps_used() >= BYTEARRAY_REF_MAX_CIC_STEPS {
            return Err(format!(
                "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: CIC steps {} exceeded O(1) cap {}",
                report.steps_used(),
                BYTEARRAY_REF_MAX_CIC_STEPS
            ));
        }
        max_cic_steps = max_cic_steps.max(report.steps_used());
    }

    if seen_keys.len() != expected_statements.len()
        || !expected_statements.keys().all(|k| seen_keys.contains(k))
    {
        return Err(format!(
            "{E_RELEASE_BUNDLE_BYTEARRAY_REF_INVALID}: one or more consumer-required symbols are \
             missing from .npkg proof table"
        ));
    }

    Ok(VerifiedByteArrayRefBundle {
        schema: BYTEARRAY_REF_BUNDLE_SCHEMA_V1,
        code_layout: BYTEARRAY_REF_CODE_LAYOUT_TAG,
        bytearray_ref_verified: true,
        code_bound: true,
        gate17_admitted: false,
        max_cic_steps,
        total_verify_us,
        replayed_symbol_count: view.proof_entries().len(),
        npkg_blake3: blake3_hex(npkg_bytes),
        spec_id: encode_hex(view.spec_id()),
        abi_id: encode_hex(view.abi_id()),
    })
}

fn manifest_preferred_code_defs(manifest: &Value) -> BTreeMap<String, String> {
    let mut out = BTreeMap::new();
    if let Some(syms) = manifest["symbols"].as_array() {
        for sym in syms {
            if let (Some(name), Some(def)) = (sym["name"].as_str(), sym["lean_def"].as_str()) {
                out.insert(name.to_string(), def.to_string());
            }
        }
    }
    out
}

fn maybe_stage_code_bound_policy(
    npkg_bytes: &[u8],
    manifest: &Value,
    base_checkpoint: Option<&BaseEnvCheckpoint>,
    out_path: &Path,
) -> Result<Option<PathBuf>, String> {
    let Some(cp) = base_checkpoint else {
        return Ok(None);
    };
    let preferred = manifest_preferred_code_defs(manifest);
    let Some(policy_val) = derive_code_bound_admission_policy_json(npkg_bytes, cp, &preferred)?
    else {
        return Ok(None);
    };
    let body = format!(
        "{}\n",
        serde_json::to_string_pretty(&policy_val)
            .map_err(|e| format!("serialize policy JSON: {e}"))?
    );
    fs::write(out_path, body).map_err(|e| format!("failed writing {}: {e}", out_path.display()))?;
    fs::set_permissions(out_path, fs::Permissions::from_mode(0o644))
        .map_err(|e| format!("failed chmod {}: {e}", out_path.display()))?;
    Ok(Some(out_path.to_path_buf()))
}

fn run_verify_npkg_cmd_with_policy(
    witness_exe: &Path,
    npkg_path: &Path,
    auth_flag: &str,
    auth_path: &Path,
    base_ndjson: Option<&Path>,
    admission_policy: Option<&Path>,
    mode_label: &str,
) -> Result<Value, String> {
    let mut args = vec![
        "verify-npkg".to_string(),
        "--npkg".to_string(),
        npkg_path.to_string_lossy().into_owned(),
        auth_flag.to_string(),
        auth_path.to_string_lossy().into_owned(),
    ];
    if let Some(base_p) = base_ndjson {
        args.extend([
            "--base-ndjson".to_string(),
            base_p.to_string_lossy().into_owned(),
        ]);
    }
    if let Some(pol_p) = admission_policy {
        args.extend([
            "--admission-policy".to_string(),
            pol_p.to_string_lossy().into_owned(),
        ]);
    }
    let mut cmd = Command::new(witness_exe);
    cmd.args(&args);
    run_checked_json_command(
        &mut cmd,
        &format!(
            "noble-witness-check verify-npkg ({mode_label}) for {}",
            npkg_path.display()
        ),
    )
}

fn verify_code_bound_keyless_policy_replay(
    witness_exe: &Path,
    npkg_path: &Path,
    spec_pins_path: &Path,
    base_ndjson: &Path,
    policy_path: &Path,
    expected_blake3: &str,
    expected_kernel_count: Option<u64>,
) -> Result<Value, String> {
    let verdict = run_verify_npkg_cmd_with_policy(
        witness_exe,
        npkg_path,
        "--pinned-spec-manifest",
        spec_pins_path,
        Some(base_ndjson),
        Some(policy_path),
        "keyless+admission-policy",
    )?;
    if verdict["admitted"].as_bool() != Some(true)
        || verdict["spec_verified"].as_bool() != Some(true)
        || verdict["code_bound"].as_bool() != Some(true)
        || verdict["live_replayed"].as_bool() != Some(true)
        || verdict["verified"].as_bool() != Some(true)
        || verdict["npkg_blake3"].as_str() != Some(expected_blake3)
        || verdict["verified_symbol_count"].as_u64() != expected_kernel_count
    {
        return Err(format!(
            "unexpected code-bound .npkg v3 admission verdict for {}: {verdict}",
            npkg_path.display()
        ));
    }
    Ok(verdict)
}

fn run_verify_npkg_cmd(
    witness_exe: &Path,
    npkg_path: &Path,
    auth_flag: &str,
    auth_path: &Path,
    base_ndjson: Option<&Path>,
    mode_label: &str,
) -> Result<Value, String> {
    run_verify_npkg_cmd_with_policy(
        witness_exe,
        npkg_path,
        auth_flag,
        auth_path,
        base_ndjson,
        None,
        mode_label,
    )
}

fn self_verify_npkg_dual_mode(
    witness_exe: &Path,
    npkg_path: &Path,
    pubkey_path: &Path,
    spec_pins_path: &Path,
    expected_manifest: &Value,
    expected_blake3: &str,
    witness: &str,
    base_ndjson: Option<&Path>,
) -> Result<(Value, Value), String> {
    let npkg_bytes = fs::read(npkg_path).map_err(|e| e.to_string())?;
    let is_v3 = npkg_bytes.len() >= NPKG_MAGIC_V3.len()
        && npkg_bytes[..NPKG_MAGIC_V3.len()] == NPKG_MAGIC_V3;
    if is_v3 && base_ndjson.is_none() {
        return verify_v3_embedded_lms_structural(
            npkg_path,
            pubkey_path,
            expected_manifest,
            expected_blake3,
        );
    }

    let verdict = run_verify_npkg_cmd(
        witness_exe,
        npkg_path,
        "--pubkey-json",
        pubkey_path,
        base_ndjson,
        "LMS",
    )?;
    let exp = ExpectedVerdict {
        abi_id: expected_manifest["abi_id"].as_str(),
        npkg_blake3: Some(expected_blake3),
        exported_symbol_count: expected_manifest["kernel_count"].as_u64(),
    };
    let expected_kernel_count = expected_manifest["kernel_count"].as_u64();
    if is_v3 {
        if verdict["live_replayed"].as_bool() != Some(true)
            || verdict["admitted"].as_bool() != Some(false)
            || verdict["npkg_blake3"].as_str() != Some(expected_blake3)
            || verdict["exported_symbol_count"].as_u64() != expected_kernel_count
        {
            return Err(format!(
                "unexpected .npkg v3 replay verdict for {}: {verdict}",
                npkg_path.display()
            ));
        }
    } else {
        assert_authenticated_unreplayed_verdict(&verdict, &exp)?;
        if verdict["wx_clean"].as_bool() != Some(true) {
            return Err("expected wx_clean=true".to_string());
        }
        if witness == "symbol_receipts" {
            if verdict["symbol_receipts"]["receipt_bound_symbol_count"].as_u64()
                != expected_kernel_count
            {
                return Err("symbol_receipts receipt_bound_symbol_count mismatch".to_string());
            }
        } else if !verdict["symbol_receipts"].is_null() {
            return Err("expected symbol_receipts=null when witness=none".to_string());
        }
    }

    let keyless_verdict = run_verify_npkg_cmd(
        witness_exe,
        npkg_path,
        "--pinned-spec-manifest",
        spec_pins_path,
        base_ndjson,
        "--pinned-spec-manifest",
    )?;
    if keyless_verdict["auth_mode"].as_str() != Some("pinned_spec_id_zero_key") {
        return Err("expected auth_mode=pinned_spec_id_zero_key".to_string());
    }
    if is_v3 {
        if keyless_verdict["live_replayed"].as_bool() != Some(true)
            || keyless_verdict["admitted"].as_bool() != Some(false)
            || keyless_verdict["npkg_blake3"].as_str() != Some(expected_blake3)
        {
            return Err(format!(
                "unexpected .npkg v3 keyless replay verdict for {}: {keyless_verdict}",
                npkg_path.display()
            ));
        }
    } else {
        assert_authenticated_unreplayed_verdict(&keyless_verdict, &exp)?;
        if witness == "symbol_receipts" {
            let cnt = keyless_verdict["pinned_spec_ids"]
                .as_object()
                .map(Map::len)
                .unwrap_or(0) as u64;
            if Some(cnt) != expected_kernel_count {
                return Err("keyless pinned_spec_ids count mismatch".to_string());
            }
        } else if !keyless_verdict["pinned_spec_ids"].is_null() {
            return Err("no-witness pins must not claim a spec map".to_string());
        }
    }
    Ok((verdict, keyless_verdict))
}

/// Validates a WebAssembly 1.0 binary header (`\0asm\x01\x00\x00\x00`) and verifies all sections
/// are well-formed and complete (plus checks export of `noble_blake3_compress`).
fn validate_wasm_binary_basic(wasm_bytes: &[u8]) -> Result<(), String> {
    if wasm_bytes.len() < 8 || &wasm_bytes[0..8] != b"\x00asm\x01\x00\x00\x00" {
        return Err("invalid WebAssembly 1.0 magic/version header".to_string());
    }
    let mut pos = 8usize;
    let mut found_export_name = false;
    while pos < wasm_bytes.len() {
        let sec_id = wasm_bytes[pos];
        pos += 1;
        let size = match crate::wasm_uleb_check::decode_uleb128_u32(wasm_bytes, &mut pos) {
            Ok(v) => v,
            Err(crate::wasm_uleb_check::Uleb32Err::Overflow5thByte) => {
                return Err("malformed ULEB128 section size in wasm32 slice".to_string());
            }
            Err(crate::wasm_uleb_check::Uleb32Err::TruncatedOrOverlong) => {
                return Err("truncated section in wasm32 slice".to_string());
            }
        };
        if pos + (size as usize) > wasm_bytes.len() {
            return Err("truncated section in wasm32 slice".to_string());
        }
        let payload = &wasm_bytes[pos..pos + (size as usize)];
        if sec_id == 7
            && payload
                .windows(b"noble_blake3_compress".len())
                .any(|w| w == b"noble_blake3_compress")
        {
            found_export_name = true;
        }
        pos += size as usize;
    }
    if !found_export_name {
        return Err("wasm32 slice missing noble_blake3_compress export".to_string());
    }
    Ok(())
}

pub struct ReleaseBundleArgs {
    pub stage_dir: PathBuf,
    pub witness_bin: PathBuf,
    pub pack_bin: PathBuf,
    pub lower_bin: Option<PathBuf>,
    pub evidence_dir: Option<PathBuf>,
    pub independent_pubkey_json: Option<PathBuf>,
    pub nld1_dir: Option<PathBuf>,
    pub base_ndjson: Option<PathBuf>,
}

/// Deterministic parse-manifest metadata descriptor audited by `noble-ci-gates check-full-parser-refinement`.
/// Kept explicit so any accidental overstatement (e.g. `T1_NATIVE_BYTES` without universal byte proof)
/// fails closed at CI time.
pub struct ParseSymbolClaim {
    pub symbol: &'static str,
    pub verification_tier: &'static str,
    pub evidence_scope: &'static str,
}

pub const PARSE_MANIFEST_VERIFICATION_TIER: &str = AUTHENTICATED_BYTES_TIER;
pub const PARSE_MANIFEST_EVIDENCE_SCOPE: &str = "authenticated_bytes_only";
pub const PARSE_MANIFEST_SEMANTIC_ADMISSION: bool = false;

pub const PARSE_SYMBOL_CLAIMS: [ParseSymbolClaim; 3] = [
    ParseSymbolClaim {
        symbol: "noble_utf8_validate_fast",
        verification_tier: AUTHENTICATED_BYTES_TIER,
        evidence_scope: "authenticated_bytes_no_consumer_certification",
    },
    ParseSymbolClaim {
        symbol: "noble_http1_req_parse",
        verification_tier: AUTHENTICATED_BYTES_TIER,
        evidence_scope: "spec_only_no_compiled_byte_refinement",
    },
    ParseSymbolClaim {
        symbol: "noble_dns_wire_parse",
        verification_tier: AUTHENTICATED_BYTES_TIER,
        evidence_scope: "spec_only_no_compiled_byte_refinement",
    },
];

pub fn prepare_bundle_artifacts(
    repo_root: &Path,
    args: &ReleaseBundleArgs,
) -> Result<Value, String> {
    if args.evidence_dir.is_some() != args.independent_pubkey_json.is_some() {
        return Err(
            "--evidence-dir and --independent-pubkey-json must be supplied together".to_string(),
        );
    }

    let root_nld1_dir =
        resolve_nld1_proof_dir(args.nld1_dir.as_deref(), args.evidence_dir.as_deref())?
            .ok_or_else(|| {
                concat!(
            "E_NPKG_PROOF_REQUIRED: release-bundle emits proof-carrying .npkg v3 containers ",
            "which require real per-symbol NLD1 proofs via --nld1-dir <DIR> (or NOBLE_NLD1_DIR / ",
            "<evidence-dir>/nld1); refusing to pack unproved .npkg or fabricate fake proofs"
        )
                .to_string()
            })?;
    let base_ndjson_path = resolve_base_ndjson_path(
        args.base_ndjson.as_deref(),
        &root_nld1_dir,
        args.evidence_dir.as_deref(),
    )?;
    let crypto_nld1_dir = select_library_nld1_dir(&root_nld1_dir, "libnoble_crypto");
    let parse_nld1_dir = select_library_nld1_dir(&root_nld1_dir, "libnoble_parse");
    let fat_nld1_dir = select_library_nld1_dir(&root_nld1_dir, "libnoble_crypto_fat");

    let scratch_dir = make_temp_dir("noble-release-stage")?;
    let result = (|| -> Result<Value, String> {
        let lib_dir = args.stage_dir.join("lib");
        let pins_dir = args.stage_dir.join("pins");
        let include_dir = args.stage_dir.join("include");
        fs::create_dir_all(&lib_dir).map_err(|e| e.to_string())?;
        fs::create_dir_all(&pins_dir).map_err(|e| e.to_string())?;
        fs::create_dir_all(&include_dir).map_err(|e| e.to_string())?;
        let base_checkpoint = if let Some(ref base_src) = base_ndjson_path {
            let proofs_dir = args.stage_dir.join("proofs");
            fs::create_dir_all(&proofs_dir).map_err(|e| e.to_string())?;
            let dst = proofs_dir.join("base-checkpoint.ndjson");
            fs::copy(base_src, &dst)
                .map_err(|e| format!("failed copying {}: {e}", base_src.display()))?;
            fs::set_permissions(&dst, fs::Permissions::from_mode(0o644))
                .map_err(|e| e.to_string())?;
            let base_bytes = fs::read(base_src)
                .map_err(|e| format!("failed reading {}: {e}", base_src.display()))?;
            let cp = checkpoint_base_env(
                &base_bytes,
                BaseCheckpointRoots::AllDeclsInDag,
                MAX_RELEASE_BASE_NDJSON_BYTES,
                &KernelCheckLimits::default_nostd(),
            )
            .map_err(|e| format!("failed checkpointing {}: {e}", base_src.display()))?;
            Some(cp)
        } else {
            None
        };

        for hdr in [
            "noble_npkg_core.h",
            "noble_npkg_port_baremetal.h",
            "noble_npkg.h",
        ] {
            let src = repo_root.join("tools/noble-pack/include").join(hdr);
            let dst = include_dir.join(hdr);
            fs::copy(&src, &dst).map_err(|e| format!("failed copying {}: {e}", src.display()))?;
            fs::set_permissions(&dst, fs::Permissions::from_mode(0o644))
                .map_err(|e| e.to_string())?;
        }

        let git_commit = current_git_commit(repo_root);
        let signer = TestLmsSigner::dev_ci_default();
        let pubkey_hex = signer.public_key_hex();
        let pubkey_obj = json!({
            "schema": "noble-lms-pubkey/v1",
            "algorithm": "NIST SP 800-208 LMS_SHAKE_M32_H5",
            "key_role": "dev_ci_test_only",
            "warning": concat!(
                "Deterministic dev/CI LMS test key for alpha release packaging (NOT a hardware ",
                "HSM root). For keyless zero-trust verification, pin pins/spec-pins.json or ",
                "pins/parse-spec-pins.json (--pinned-spec-manifest), or re-sign with your own ",
                "hardware root key."
            ),
            "lms_pubkey_hex": pubkey_hex,
        });
        let pubkey_path = pins_dir.join("dev-ci-lms-pubkey.json");
        fs::write(
            &pubkey_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&pubkey_obj).unwrap_or_default()
            ),
        )
        .map_err(|e| e.to_string())?;

        // 1. Build 14-symbol libnoble_crypto.npkg
        let mut built_crypto = build_lib_noble_crypto(
            repo_root,
            &scratch_dir,
            &BuildCryptoOptions {
                emit_npkg: false,
                ..BuildCryptoOptions::default()
            },
        )?;
        let manifest = &mut built_crypto.manifest;
        crate::crypto_so::check_crypto_manifest_invariants(
            manifest,
            false,
            "unexpected libnoble_crypto manifest invariants",
        )?;
        manifest["verification_tier"] = json!(AUTHENTICATED_BYTES_TIER);
        manifest["evidence_scope"] = json!("authenticated_bytes_no_consumer_certification");
        manifest["semantic_admission"] = json!(false);
        if let Some(syms) = manifest["symbols"].as_array_mut() {
            for sym in syms {
                sym["verification_tier"] = json!(AUTHENTICATED_BYTES_TIER);
                sym["evidence_scope"] = json!("authenticated_bytes_no_consumer_certification");
            }
        }
        fs::write(
            &built_crypto.manifest_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(manifest).unwrap_or_default()
            ),
        )
        .map_err(|e| e.to_string())?;

        let crypto_evidence = if let (Some(ed), Some(pk)) = (
            args.evidence_dir.as_deref(),
            args.independent_pubkey_json.as_deref(),
        ) {
            let ev = load_transport_evidence(ed, manifest, &args.witness_bin, pk)?;
            if ev.approval["spec_id"] != manifest["spec_id"]
                || ev.approval["contract_id"] != manifest["contract_id"]
                || ev.approval["abi_id"] != manifest["abi_id"]
                || ev.approval["so_blake3"] != manifest["so_blake3"]
            {
                return Err("evidence identity != manifest".to_string());
            }
            Some(ev)
        } else {
            None
        };

        let npkg_out_path = lib_dir.join("libnoble_crypto.npkg");
        let (packed_crypto, crypto_pubkey_path) = if crypto_evidence.is_some() {
            let ed = args.evidence_dir.as_deref().ok_or("missing evidence_dir")?;
            let pk = args
                .independent_pubkey_json
                .as_deref()
                .ok_or("missing independent_pubkey_json")?;
            let packed = pack_lib_noble_crypto_npkg_with_nld1(
                repo_root,
                &built_crypto.so_path,
                &built_crypto.manifest_path,
                &npkg_out_path,
                Some(&ed.join("symbol-receipts.json")),
                Some(&ed.join("approval.json")),
                Some(&args.pack_bin),
                Some(&crypto_nld1_dir),
            )?;
            (packed, pk.to_path_buf())
        } else {
            let unsigned_path = scratch_dir.join("libnoble_crypto_unsigned.npkg");
            let unsigned_packed = pack_lib_noble_crypto_npkg_with_nld1(
                repo_root,
                &built_crypto.so_path,
                &built_crypto.manifest_path,
                &unsigned_path,
                None,
                None,
                Some(&args.pack_bin),
                Some(&crypto_nld1_dir),
            )?;
            let crypto_env = sign_npkg_v3_envelope(&signer, 0, &unsigned_packed.npkg_bytes)?;
            let env_path = scratch_dir.join("crypto-lms-envelope-v3.json");
            fs::write(
                &env_path,
                format!(
                    "{}\n",
                    serde_json::to_string_pretty(&crypto_env).unwrap_or_default()
                ),
            )
            .map_err(|e| e.to_string())?;
            let packed = pack_lib_noble_crypto_npkg_with_nld1(
                repo_root,
                &built_crypto.so_path,
                &built_crypto.manifest_path,
                &npkg_out_path,
                None,
                Some(&env_path),
                Some(&args.pack_bin),
                Some(&crypto_nld1_dir),
            )?;
            (packed, pubkey_path.clone())
        };

        let spec_pins_path = pins_dir.join("spec-pins.json");
        let crypto_witness = if crypto_evidence.is_some() {
            "symbol_receipts"
        } else {
            "none"
        };
        let spec_pins = build_spec_pins_manifest(
            manifest,
            crypto_evidence.as_ref().map(|e| &e.bundle),
            crypto_witness,
        )?;
        fs::write(
            &spec_pins_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&spec_pins).unwrap_or_default()
            ),
        )
        .map_err(|e| e.to_string())?;

        let (crypto_verdict, _) = self_verify_npkg_dual_mode(
            &args.witness_bin,
            &npkg_out_path,
            &crypto_pubkey_path,
            &spec_pins_path,
            manifest,
            &packed_crypto.npkg_blake3,
            crypto_witness,
            base_ndjson_path.as_deref(),
        )?;
        let crypto_policy_out = pins_dir.join("crypto-admission-policy.json");
        let crypto_policy_staged = maybe_stage_code_bound_policy(
            &packed_crypto.npkg_bytes,
            manifest,
            base_checkpoint.as_ref(),
            &crypto_policy_out,
        )?;
        let crypto_code_bound = if let (Some(pol_p), Some(base_p)) =
            (crypto_policy_staged.as_deref(), base_ndjson_path.as_deref())
        {
            let _ = verify_code_bound_keyless_policy_replay(
                &args.witness_bin,
                &npkg_out_path,
                &spec_pins_path,
                base_p,
                pol_p,
                &packed_crypto.npkg_blake3,
                manifest["kernel_count"].as_u64(),
            )?;
            true
        } else {
            false
        };

        // 2. Build 3-symbol libnoble_parse.npkg (UTF-8 AVX2 506 B + HTTP/1.1 + DNS)
        let lower_exe = resolve_noble_lower_bin(repo_root, args.lower_bin.as_deref())?;
        let parse_lean_rel = "verification/gpu-lower/proofs/NobleParseFastByteProof.lean";
        let parse_lean_abs = repo_root.join(parse_lean_rel);

        let utf8_bytes =
            extract_lean_nat_or_uint8_chunks(&parse_lean_abs, "utf8ValidateFastChunks")?;
        ensure_byte_len(utf8_bytes.len(), 506, || {
            format!("expected 506 B UTF-8 AVX2 kernel, got {}", utf8_bytes.len())
        })?;
        let utf8_stack =
            extract_lean_static_stack_bound(&parse_lean_abs, "utf8ValidateFastStackBound", None)?;
        if utf8_stack != 8 {
            return Err(format!("expected 8 B UTF-8 stack bound, got {utf8_stack}"));
        }

        let (http1_meta, http1_bytes) = compile_nssa_regalloc(
            repo_root,
            &lower_exe,
            "kernels/parse/http1_req_parse.nssa",
            &scratch_dir.join("http1_req_parse.bin"),
        )?;
        let (dns_meta, dns_bytes) = compile_nssa_regalloc(
            repo_root,
            &lower_exe,
            "kernels/parse/dns_wire_parse.nssa",
            &scratch_dir.join("dns_wire_parse.bin"),
        )?;

        struct ParseKernelSpec {
            symbol: &'static str,
            nssa_path: &'static str,
            lean_def: &'static str,
            lean_prog: &'static str,
            isa_required: &'static str,
            stack_bound_bytes: u64,
            verification_tier: &'static str,
            evidence_scope: &'static str,
            bytes: Vec<u8>,
            artifact_blake3: String,
            nssa_blake3: String,
        }

        let parse_kernels = [
            ParseKernelSpec {
                symbol: PARSE_SYMBOL_CLAIMS[0].symbol,
                nssa_path: "kernels/parse/utf8_validate_simd.nssa",
                lean_def: "utf8ValidateFastChunks",
                lean_prog: "utf8ValidateFastStackBound",
                isa_required: "x86_64+avx2",
                stack_bound_bytes: utf8_stack,
                verification_tier: PARSE_SYMBOL_CLAIMS[0].verification_tier,
                evidence_scope: PARSE_SYMBOL_CLAIMS[0].evidence_scope,
                artifact_blake3: blake3_hex(&utf8_bytes),
                nssa_blake3: blake3_hex(
                    &fs::read(repo_root.join("kernels/parse/utf8_validate_simd.nssa"))
                        .map_err(|e| e.to_string())?,
                ),
                bytes: utf8_bytes,
            },
            ParseKernelSpec {
                symbol: PARSE_SYMBOL_CLAIMS[1].symbol,
                nssa_path: "kernels/parse/http1_req_parse.nssa",
                lean_def: "http1ReqParseSpec",
                lean_prog: "http1ReqParseSpec",
                isa_required: "x86_64",
                stack_bound_bytes: http1_meta["static_stack_bound_bytes"]
                    .as_u64()
                    .ok_or("http1 missing static_stack_bound_bytes")?,
                verification_tier: PARSE_SYMBOL_CLAIMS[1].verification_tier,
                evidence_scope: PARSE_SYMBOL_CLAIMS[1].evidence_scope,
                artifact_blake3: blake3_hex(&http1_bytes),
                nssa_blake3: blake3_hex(
                    &fs::read(repo_root.join("kernels/parse/http1_req_parse.nssa"))
                        .map_err(|e| e.to_string())?,
                ),
                bytes: http1_bytes,
            },
            ParseKernelSpec {
                symbol: PARSE_SYMBOL_CLAIMS[2].symbol,
                nssa_path: "kernels/parse/dns_wire_parse.nssa",
                lean_def: "dnsWireParseSpec",
                lean_prog: "dnsWireParseSpec",
                isa_required: "x86_64",
                stack_bound_bytes: dns_meta["static_stack_bound_bytes"]
                    .as_u64()
                    .ok_or("dns missing static_stack_bound_bytes")?,
                verification_tier: PARSE_SYMBOL_CLAIMS[2].verification_tier,
                evidence_scope: PARSE_SYMBOL_CLAIMS[2].evidence_scope,
                artifact_blake3: blake3_hex(&dns_bytes),
                nssa_blake3: blake3_hex(
                    &fs::read(repo_root.join("kernels/parse/dns_wire_parse.nssa"))
                        .map_err(|e| e.to_string())?,
                ),
                bytes: dns_bytes,
            },
        ];

        let parse_elf_inputs: Vec<ElfKernelInput> = parse_kernels
            .iter()
            .map(|k| ElfKernelInput {
                symbol: k.symbol.to_string(),
                bytes: k.bytes.clone(),
                stack_bound_bytes: k.stack_bound_bytes,
            })
            .collect();
        let parse_built = build_elf64_shared_object(&parse_elf_inputs, 62)?;
        let parse_so_blake3 = blake3_hex(&parse_built.elf);
        let parse_text_blake3 = blake3_hex(&parse_built.text_bytes);
        let parse_max_stack = parse_kernels
            .iter()
            .map(|k| k.stack_bound_bytes)
            .max()
            .unwrap_or(0);

        let mut parse_order: Vec<usize> = (0..parse_kernels.len()).collect();
        parse_order.sort_by(|&a, &b| parse_kernels[a].symbol.cmp(parse_kernels[b].symbol));
        let parse_pairs: Vec<(&str, &str)> = parse_order
            .iter()
            .map(|&idx| {
                (
                    parse_kernels[idx].symbol,
                    parse_kernels[idx].nssa_blake3.as_str(),
                )
            })
            .collect();
        let parse_spec_id =
            crate::crypto_so::compute_symbol_spec_id("libnoble_parse/v1", &parse_pairs);
        let parse_contract_id = blake3_domain_parts(
            "noble-contract/v1",
            &[
                &parse_spec_id,
                "x86_64-storeworld-4arg",
                "wx_clean:true",
                "zero_dt_needed:true",
                "zero_unverified_rx_bytes:true",
            ],
        );
        let parse_stack_part = format!("max_stack_bytes:{parse_max_stack}");
        let parse_abi_id = blake3_domain_parts(
            "noble-abi/v1",
            &[
                &parse_contract_id,
                "x86_64-unknown-linux-gnu",
                "sysv_amd64",
                "isa_required:x86_64+avx2",
                &parse_stack_part,
            ],
        );

        let parse_symbols_json: Vec<Value> = parse_kernels
            .iter()
            .zip(parse_built.symbol_layout.iter())
            .map(|(k, lay)| {
                json!({
                    "name": k.symbol,
                    "vaddr": lay.vaddr,
                    "size_bytes": lay.size_bytes,
                    "artifact_blake3": k.artifact_blake3,
                    "nssa_source": k.nssa_path,
                    "nssa_blake3": k.nssa_blake3,
                    "lean_proof": parse_lean_rel,
                    "lean_def": k.lean_def,
                    "lean_prog": k.lean_prog,
                    "lean_plan": null,
                    "isa_required": k.isa_required,
                    "stack_bound_bytes": k.stack_bound_bytes,
                    "verification_tier": k.verification_tier,
                    "evidence_scope": k.evidence_scope,
                })
            })
            .collect();

        let parse_manifest = json!({
            "schema": "noble-crypto-so-manifest/v1",
            "library_name": "libnoble_parse.so",
            "git_commit": git_commit,
            "verification_tier": PARSE_MANIFEST_VERIFICATION_TIER,
            "evidence_scope": PARSE_MANIFEST_EVIDENCE_SCOPE,
            "semantic_admission": PARSE_MANIFEST_SEMANTIC_ADMISSION,
            "isa_required": "x86_64+avx2",
            "kernel_count": parse_built.symbol_layout.len(),
            "spec_id": parse_spec_id,
            "contract_id": parse_contract_id,
            "abi_id": parse_abi_id,
            "so_blake3": parse_so_blake3,
            "so_size_bytes": parse_built.elf.len(),
            "text_vaddr": 0x1000,
            "text_len_bytes": parse_built.text_bytes.len(),
            "text_blake3": parse_text_blake3,
            "uncovered_rx_bytes": 0,
            "inter_symbol_padding_bytes": 0,
            "trailing_padding_bytes": 0,
            "max_stack_bound_bytes": parse_max_stack,
            "elf_security": {
                "elf_type": "ET_DYN",
                "wx_clean": true,
                "pt_load_count": 2,
                "exec_pt_load_count": 1,
                "dt_needed_count": 0,
                "pt_interp_present": false,
                "pt_tls_present": false,
                "pt_gnu_stack_nx": true,
                "pt_dynamic_mapped_equal": true,
                "section_headers_present": true,
                "ifunc_count": 0,
            },
            "symbols": parse_symbols_json,
        });

        let parse_so_path = scratch_dir.join("libnoble_parse.so");
        let parse_manifest_path = scratch_dir.join("noble-parse-manifest.json");
        fs::write(&parse_so_path, &parse_built.elf).map_err(|e| e.to_string())?;
        fs::write(
            &parse_manifest_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&parse_manifest).unwrap_or_default()
            ),
        )
        .map_err(|e| e.to_string())?;

        let parse_npkg_out = lib_dir.join("libnoble_parse.npkg");
        let parse_unsigned_path = scratch_dir.join("libnoble_parse_unsigned.npkg");
        let parse_unsigned = pack_lib_noble_crypto_npkg_with_nld1(
            repo_root,
            &parse_so_path,
            &parse_manifest_path,
            &parse_unsigned_path,
            None,
            None,
            Some(&args.pack_bin),
            Some(&parse_nld1_dir),
        )?;
        let parse_env = sign_npkg_v3_envelope(&signer, 2, &parse_unsigned.npkg_bytes)?;
        let parse_env_path = scratch_dir.join("parse-lms-envelope-v3.json");
        fs::write(
            &parse_env_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&parse_env).unwrap_or_default()
            ),
        )
        .map_err(|e| e.to_string())?;

        let packed_parse = pack_lib_noble_crypto_npkg_with_nld1(
            repo_root,
            &parse_so_path,
            &parse_manifest_path,
            &parse_npkg_out,
            None,
            Some(&parse_env_path),
            Some(&args.pack_bin),
            Some(&parse_nld1_dir),
        )?;

        let parse_spec_pins_path = pins_dir.join("parse-spec-pins.json");
        let parse_pins = build_spec_pins_manifest(&parse_manifest, None, "none")?;
        fs::write(
            &parse_spec_pins_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&parse_pins).unwrap_or_default()
            ),
        )
        .map_err(|e| e.to_string())?;

        let (parse_verdict, _) = self_verify_npkg_dual_mode(
            &args.witness_bin,
            &parse_npkg_out,
            &pubkey_path,
            &parse_spec_pins_path,
            &parse_manifest,
            &packed_parse.npkg_blake3,
            "none",
            base_ndjson_path.as_deref(),
        )?;
        let parse_policy_out = pins_dir.join("parse-admission-policy.json");
        let parse_policy_staged = maybe_stage_code_bound_policy(
            &packed_parse.npkg_bytes,
            &parse_manifest,
            base_checkpoint.as_ref(),
            &parse_policy_out,
        )?;
        let parse_code_bound = if let (Some(pol_p), Some(base_p)) =
            (parse_policy_staged.as_deref(), base_ndjson_path.as_deref())
        {
            let _ = verify_code_bound_keyless_policy_replay(
                &args.witness_bin,
                &parse_npkg_out,
                &parse_spec_pins_path,
                base_p,
                pol_p,
                &packed_parse.npkg_blake3,
                parse_manifest["kernel_count"].as_u64(),
            )?;
            true
        } else {
            false
        };

        // 3. Build 4-ISA Multi-ISA Fat libnoble_crypto_fat.npkg
        let avx2_compat: BTreeSet<&str> = BTreeSet::from([
            "noble_rfc8439_ct_verify",
            "noble_mlkem1024_ntt",
            "noble_mldsa87_ntt",
            "noble_mlkem1024_fo_select_verify",
            "noble_mldsa87_verify_gate",
            "noble_poly1305_mac",
            "noble_keccak_f1600",
            "noble_sha3_sponge_absorb_pad",
        ]);
        struct Avx2Kernel {
            symbol: &'static str,
            nssa_path: &'static str,
            lean_path: &'static str,
            def_name: &'static str,
            stack_bound_bytes: u64,
            bytes: Vec<u8>,
            artifact_blake3: String,
        }
        let mut avx2_kernels = Vec::new();
        for spec in KERNEL_SPECS {
            if !avx2_compat.contains(spec.symbol) {
                continue;
            }
            let lean_abs = repo_root.join(spec.lean_path);
            let bytes = extract_lean_chunks(&lean_abs, spec.def_name)?;
            let stack = extract_lean_static_stack_bound(&lean_abs, spec.prog_name, spec.plan_name)?;
            avx2_kernels.push(Avx2Kernel {
                symbol: spec.symbol,
                nssa_path: spec.nssa_path,
                lean_path: spec.lean_path,
                def_name: spec.def_name,
                stack_bound_bytes: stack,
                artifact_blake3: blake3_hex(&bytes),
                bytes,
            });
        }
        let b3_lean_rel = "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean";
        let b3_lean_abs = repo_root.join(b3_lean_rel);
        let b3_avx2_bytes = extract_lean_chunks(&b3_lean_abs, "blake3CompressV1Chunks")?;
        ensure_byte_len(b3_avx2_bytes.len(), 473, || {
            format!(
                "expected 473 B pure-AVX2 BLAKE3 v1, got {}",
                b3_avx2_bytes.len()
            )
        })?;
        let b3_avx2_stack =
            extract_lean_static_stack_bound(&b3_lean_abs, "blake3CompressV1Prog", None)?;
        avx2_kernels.push(Avx2Kernel {
            symbol: "noble_blake3_compress",
            nssa_path: "kernels/crypto/blake3_compress.nssa",
            lean_path: b3_lean_rel,
            def_name: "blake3CompressV1Chunks",
            stack_bound_bytes: b3_avx2_stack,
            artifact_blake3: blake3_hex(&b3_avx2_bytes),
            bytes: b3_avx2_bytes,
        });

        let avx2_inputs: Vec<ElfKernelInput> = avx2_kernels
            .iter()
            .map(|k| ElfKernelInput {
                symbol: k.symbol.to_string(),
                bytes: k.bytes.clone(),
                stack_bound_bytes: k.stack_bound_bytes,
            })
            .collect();
        let avx2_built = build_elf64_shared_object(&avx2_inputs, 62)?;
        let avx2_so_path = scratch_dir.join("libnoble_crypto_avx2.so");
        fs::write(&avx2_so_path, &avx2_built.elf).map_err(|e| e.to_string())?;
        let avx2_max_stack = avx2_kernels
            .iter()
            .map(|k| k.stack_bound_bytes)
            .max()
            .unwrap_or(0);
        let avx2_stack_part = format!("max_stack_bytes:{avx2_max_stack}");
        let avx2_abi_id = blake3_domain_parts(
            "noble-abi/v1",
            &[
                manifest["contract_id"].as_str().unwrap_or(""),
                "x86_64-unknown-linux-gnu",
                "sysv_amd64",
                "isa_required:x86_64-avx2",
                &avx2_stack_part,
            ],
        );

        let arm64_lean_rel = "verification/gpu-lower/proofs/Aarch64Blake3ByteProof.lean";
        let arm64_lean_abs = repo_root.join(arm64_lean_rel);
        let arm64_text_bytes = extract_lean_chunks(&arm64_lean_abs, "aarch64Blake3Chunks")?;
        let arm64_text_blake3 = blake3_hex(&arm64_text_bytes);
        const EXPECTED_AARCH64_LEN: usize = 448;
        const EXPECTED_AARCH64_HASH: &str =
            "9f06a7b64cfe4824c1dd3a922216294a4a10c0ced9548c6daf69e78460a5ae9a";
        ensure_byte_len(arm64_text_bytes.len(), EXPECTED_AARCH64_LEN, || {
            format!(
                "Aarch64Blake3ByteProof.lean length mismatch: {} != {EXPECTED_AARCH64_LEN}",
                arm64_text_bytes.len()
            )
        })?;
        if arm64_text_blake3 != EXPECTED_AARCH64_HASH {
            return Err(format!(
                "Aarch64Blake3ByteProof.lean BLAKE3 mismatch: {arm64_text_blake3} != {EXPECTED_AARCH64_HASH}"
            ));
        }
        let arm64_built = build_elf64_shared_object(
            &[ElfKernelInput {
                symbol: "noble_blake3_compress".to_string(),
                bytes: arm64_text_bytes.clone(),
                stack_bound_bytes: 0,
            }],
            183,
        )?;
        let arm64_so_path = scratch_dir.join("libnoble_crypto_arm64.so");
        fs::write(&arm64_so_path, &arm64_built.elf).map_err(|e| e.to_string())?;
        let arm64_abi_id = blake3_domain_parts(
            "noble-abi/v1",
            &[
                manifest["contract_id"].as_str().unwrap_or(""),
                "aarch64-unknown-linux-gnu",
                "aapcs64",
                "isa_required:aarch64-neon",
                "max_stack_bytes:0",
            ],
        );

        let clang_exe = resolve_executable("clang", "NOBLE_CLANG_BIN", &["clang", "clang"])?;
        let lld_exe = resolve_executable("ld.lld", "NOBLE_LLD_BIN", &["ld.lld", "ld.lld"])?;

        let freestanding_src_path = scratch_dir.join("noble_blake3_freestanding.c");
        fs::write(&freestanding_src_path, FREESTANDING_BLAKE3_C).map_err(|e| e.to_string())?;
        let wasm_obj_path = scratch_dir.join("b3_wasm32.o");
        let wasm_out_path = scratch_dir.join("libnoble_crypto_wasm32.wasm");

        let mut wasm_cc_cmd = Command::new(&clang_exe);
        wasm_cc_cmd.env("NIX_HARDENING_ENABLE", "").args([
            "--target=wasm32-unknown-unknown",
            "-ffreestanding",
            "-O2",
            "-c",
            &freestanding_src_path.to_string_lossy(),
            "-o",
            &wasm_obj_path.to_string_lossy(),
        ]);
        let _ = run_checked_command(&mut wasm_cc_cmd, "clang wasm32")?;

        let mut wasm_ld_cmd = Command::new(&lld_exe);
        wasm_ld_cmd.env("NIX_HARDENING_ENABLE", "").args([
            "-flavor",
            "wasm",
            "--no-entry",
            "--export=noble_blake3_compress",
            "--export-memory",
            &wasm_obj_path.to_string_lossy(),
            "-o",
            &wasm_out_path.to_string_lossy(),
        ]);
        let _ = run_checked_command(&mut wasm_ld_cmd, "ld.lld -flavor wasm")?;

        let wasm_bytes = fs::read(&wasm_out_path).map_err(|e| e.to_string())?;
        validate_wasm_binary_basic(&wasm_bytes)?;
        let wasm_abi_id = blake3_domain_parts(
            "noble-abi/v1",
            &[
                manifest["contract_id"].as_str().unwrap_or(""),
                "wasm32-unknown-unknown",
                "wasm32_mvp",
                "isa_required:wasm32",
                "max_stack_bytes:0",
            ],
        );

        let text_vaddr = manifest["text_vaddr"].as_u64().unwrap_or(0x1000);
        let fat_cfg = json!({
            "package_name": "libnoble_crypto_fat.npkg",
            "git_commit": git_commit,
            "spec_id": manifest["spec_id"],
            "contract_id": manifest["contract_id"],
            "slices": [
                {
                    "isa_profile": "x86_64-avx512vl",
                    "abi_id": manifest["abi_id"],
                    "artifact_path": built_crypto.so_path.file_name().and_then(|s| s.to_str()).unwrap_or("libnoble_crypto.so"),
                    "stack_bound_bytes": manifest["max_stack_bound_bytes"],
                    "verification_tier": AUTHENTICATED_BYTES_TIER,
                    "symbols": manifest["symbols"].as_array().unwrap_or(&Vec::new()).iter().map(|s| json!({
                        "name": s["name"],
                        "exec_offset": s["vaddr"].as_u64().unwrap_or(text_vaddr) - text_vaddr,
                        "size_bytes": s["size_bytes"],
                        "stack_bound_bytes": s["stack_bound_bytes"],
                        "isa_required": "x86_64-avx512vl",
                        "artifact_blake3": s["artifact_blake3"],
                        "nssa_source": s["nssa_source"],
                        "lean_proof": s["lean_proof"],
                        "lean_def": s["lean_def"],
                    })).collect::<Vec<_>>(),
                },
                {
                    "isa_profile": "x86_64-avx2",
                    "abi_id": avx2_abi_id,
                    "artifact_path": "libnoble_crypto_avx2.so",
                    "stack_bound_bytes": avx2_max_stack,
                    "verification_tier": AUTHENTICATED_BYTES_TIER,
                    "symbols": avx2_kernels.iter().zip(avx2_built.symbol_layout.iter()).map(|(k, lay)| json!({
                        "name": k.symbol,
                        "exec_offset": lay.text_offset,
                        "size_bytes": k.bytes.len(),
                        "stack_bound_bytes": k.stack_bound_bytes,
                        "isa_required": "x86_64-avx2",
                        "artifact_blake3": k.artifact_blake3,
                        "nssa_source": k.nssa_path,
                        "lean_proof": k.lean_path,
                        "lean_def": k.def_name,
                    })).collect::<Vec<_>>(),
                },
                {
                    "isa_profile": "aarch64-neon",
                    "abi_id": arm64_abi_id,
                    "artifact_path": "libnoble_crypto_arm64.so",
                    "stack_bound_bytes": 0,
                    "verification_tier": AUTHENTICATED_BYTES_TIER,
                    "symbols": [{
                        "name": "noble_blake3_compress",
                        "exec_offset": 0,
                        "size_bytes": arm64_text_bytes.len(),
                        "stack_bound_bytes": 0,
                        "isa_required": "aarch64-neon",
                        "artifact_blake3": arm64_text_blake3,
                        "nssa_source": "kernels/crypto/blake3_compress.nssa",
                        "lean_proof": arm64_lean_rel,
                        "lean_def": "aarch64Blake3Chunks",
                    }],
                },
                {
                    "isa_profile": "wasm32",
                    "abi_id": wasm_abi_id,
                    "artifact_path": "libnoble_crypto_wasm32.wasm",
                    "stack_bound_bytes": 0,
                    "verification_tier": AUTHENTICATED_BYTES_TIER,
                    "symbols": [{
                        "name": "noble_blake3_compress",
                        "exec_offset": 0,
                        "size_bytes": wasm_bytes.len(),
                        "stack_bound_bytes": 0,
                        "isa_required": "wasm32",
                        "artifact_blake3": blake3_hex(&wasm_bytes),
                        "nssa_source": "kernels/crypto/blake3_compress.nssa",
                    }],
                }
            ]
        });
        let fat_cfg_path = scratch_dir.join("fat-pack-config.json");
        fs::write(
            &fat_cfg_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&fat_cfg).unwrap_or_default()
            ),
        )
        .map_err(|e| e.to_string())?;

        let fat_npkg_out = lib_dir.join("libnoble_crypto_fat.npkg");
        let fat_nld1_s = fat_nld1_dir.to_string_lossy().into_owned();
        let run_fat_pack = |extra: &[&str]| -> Result<Value, String> {
            let mut cmd_args = vec![
                "fat-pack".to_string(),
                "--config".to_string(),
                fat_cfg_path.to_string_lossy().into_owned(),
                "--nld1-dir".to_string(),
                fat_nld1_s.clone(),
            ];
            for e in extra {
                cmd_args.push((*e).to_string());
            }
            cmd_args.push("--output".to_string());
            cmd_args.push(fat_npkg_out.to_string_lossy().into_owned());
            let mut fat_cmd = Command::new(&args.pack_bin);
            fat_cmd.args(&cmd_args);
            run_checked_json_command(&mut fat_cmd, "noble-pack fat-pack")
        };

        let _ = run_fat_pack(&[])?;
        let first_fat_bytes = fs::read(&fat_npkg_out).map_err(|e| e.to_string())?;
        let first_fat_view = verify_npkg_v3_structural_bytes(&first_fat_bytes)
            .map_err(|e| format!("unsigned fat .npkg v3 invalid: {e}"))?;
        let first_fat_msg = first_fat_view.canonical_embedded_lms_signing_message_v3();
        let fat_env = sign_npkg_v3_envelope(&signer, 4, &first_fat_bytes)?;
        let fat_env_path = scratch_dir.join("fat-lms-envelope-v3.json");
        fs::write(
            &fat_env_path,
            format!(
                "{}\n",
                serde_json::to_string_pretty(&fat_env).unwrap_or_default()
            ),
        )
        .map_err(|e| e.to_string())?;

        let fat_env_s = fat_env_path.to_string_lossy().into_owned();
        let fat_pack_info = run_fat_pack(&["--approval", &fat_env_s])?;
        let fat_npkg_bytes = fs::read(&fat_npkg_out).map_err(|e| e.to_string())?;
        let fat_npkg_blake3 = blake3_hex(&fat_npkg_bytes);
        if fat_pack_info["npkg_blake3"].as_str() != Some(fat_npkg_blake3.as_str()) {
            return Err("fat npkg_blake3 mismatch".to_string());
        }
        let signed_fat_view = verify_npkg_v3_structural_bytes(&fat_npkg_bytes)
            .map_err(|e| format!("signed fat .npkg v3 invalid: {e}"))?;
        if signed_fat_view.canonical_embedded_lms_signing_message_v3() != first_fat_msg {
            return Err(
                "fat .npkg v3 signing message changed when LMS approval was attached".to_string(),
            );
        }
        let fat_flags = u32::from_le_bytes([
            fat_npkg_bytes[12],
            fat_npkg_bytes[13],
            fat_npkg_bytes[14],
            fat_npkg_bytes[15],
        ]);
        if (fat_flags & (1 << 2)) == 0 {
            return Err("fat .npkg is missing its LMS approval section".to_string());
        }

        for profile in ["x86_64-avx512vl", "x86_64-avx2", "aarch64-neon", "wasm32"] {
            let mut insp_cmd = Command::new(&args.pack_bin);
            insp_cmd.args([
                "inspect-isa",
                &fat_npkg_out.to_string_lossy(),
                "--host-isa",
                profile,
            ]);
            let parsed = run_checked_json_command(
                &mut insp_cmd,
                &format!("inspect-isa --host-isa {profile}"),
            )?;
            if parsed["is_fat_multi_isa"].as_bool() != Some(true)
                || parsed["selected_isa_profile"].as_str() != Some(profile)
                || parsed["spec_id"] != manifest["spec_id"]
                || parsed["slices"].as_array().map(Vec::len) != Some(4)
                || parsed["evidence_depth"].as_str() != Some("CONTAINER_INTEGRITY_ONLY")
            {
                return Err(format!(
                    "unexpected inspect-isa output for {profile}: {parsed}"
                ));
            }
            if profile == "aarch64-neon"
                && (parsed["selected_slice"]["size_bytes"].as_u64()
                    != Some(EXPECTED_AARCH64_LEN as u64)
                    || parsed["selected_slice"]["exec_blake3"].as_str()
                        != Some(EXPECTED_AARCH64_HASH))
            {
                return Err("aarch64-neon slice pin mismatch in fat .npkg".to_string());
            }
        }

        let mut host_insp_cmd = Command::new(&args.pack_bin);
        host_insp_cmd.args([
            "inspect-isa",
            &fat_npkg_out.to_string_lossy(),
            "--detect-host",
        ]);
        let host_insp_json =
            run_checked_json_command(&mut host_insp_cmd, "inspect-isa --detect-host")?;

        // Audit2-HIGH-2: self-derived policies from untrusted `.npkg` proofs prove code-binding
        // ONLY (`CODE_BOUND_ONLY`), NEVER independent consumer-pinned semantic verification!
        let both_code_bound = crypto_code_bound && parse_code_bound;
        Ok(json!({
            "evidence_tier": if both_code_bound {
                CODE_BOUND_ONLY_TIER
            } else if crypto_evidence.is_some() {
                "STATEMENT_CHECKED"
            } else {
                AUTHENTICATED_BYTES_TIER
            },
            "semantic_admission": false,
            "admitted": false,
            "spec_verified": false,
            "code_bound": both_code_bound,
            "crypto_npkg": {
                "file": "lib/libnoble_crypto.npkg",
                "size_bytes": packed_crypto.npkg_bytes.len(),
                "blake3": packed_crypto.npkg_blake3,
                "text_len_bytes": manifest["text_len_bytes"],
                "uncovered_rx_bytes": manifest["uncovered_rx_bytes"],
                "max_stack_bound_bytes": manifest["max_stack_bound_bytes"],
                "exported_symbol_count": crypto_verdict["exported_symbol_count"],
                "witness": crypto_witness,
                "verification_tier": manifest["verification_tier"],
                "abi_id": manifest["abi_id"],
                "contract_id": manifest["contract_id"],
                "spec_pins": "pins/spec-pins.json",
                "admission_policy": crypto_policy_staged.as_ref().map(|_| "pins/crypto-admission-policy.json"),
                "evidence_tier": if crypto_code_bound { CODE_BOUND_ONLY_TIER } else { AUTHENTICATED_BYTES_TIER },
                "semantic_admission": false,
                "code_bound": crypto_code_bound,
                "admitted": false,
                "spec_verified": false,
            },
            "parse_npkg": {
                "file": "lib/libnoble_parse.npkg",
                "size_bytes": packed_parse.npkg_bytes.len(),
                "blake3": packed_parse.npkg_blake3,
                "text_len_bytes": parse_manifest["text_len_bytes"],
                "uncovered_rx_bytes": parse_manifest["uncovered_rx_bytes"],
                "max_stack_bound_bytes": parse_manifest["max_stack_bound_bytes"],
                "exported_symbol_count": parse_verdict["exported_symbol_count"],
                "verification_tier": parse_manifest["verification_tier"],
                "evidence_scope": parse_manifest["evidence_scope"],
                "symbols": parse_manifest["symbols"].as_array().unwrap_or(&Vec::new()).iter().map(|s| json!({
                    "name": s["name"],
                    "size_bytes": s["size_bytes"],
                    "stack_bound_bytes": s["stack_bound_bytes"],
                    "isa_required": s["isa_required"],
                    "verification_tier": s["verification_tier"],
                    "evidence_scope": s["evidence_scope"],
                })).collect::<Vec<_>>(),
                "abi_id": parse_manifest["abi_id"],
                "contract_id": parse_manifest["contract_id"],
                "spec_pins": "pins/parse-spec-pins.json",
                "admission_policy": parse_policy_staged.as_ref().map(|_| "pins/parse-admission-policy.json"),
                "evidence_tier": if parse_code_bound { CODE_BOUND_ONLY_TIER } else { AUTHENTICATED_BYTES_TIER },
                "semantic_admission": false,
                "code_bound": parse_code_bound,
                "admitted": false,
                "spec_verified": false,
            },
            "crypto_fat_npkg": {
                "file": "lib/libnoble_crypto_fat.npkg",
                "size_bytes": fat_npkg_bytes.len(),
                "blake3": fat_npkg_blake3,
                "spec_id": fat_pack_info["spec_id"],
                "contract_id": fat_pack_info["contract_id"],
                "slice_count": fat_pack_info["slice_count"],
                "isa_profiles": fat_pack_info["isa_profiles"],
                "symbol_count": fat_pack_info["symbol_count"],
                "host_detected_isa": host_insp_json["selected_isa_profile"],
                "verification_tier_by_slice": {
                    "x86_64-avx512vl": AUTHENTICATED_BYTES_TIER,
                    "x86_64-avx2": AUTHENTICATED_BYTES_TIER,
                    "aarch64-neon": AUTHENTICATED_BYTES_TIER,
                    "wasm32": AUTHENTICATED_BYTES_TIER,
                },
                "lms_approval_schema": fat_env["schema"],
                "lms_leaf_index_q": fat_env["lms_leaf_index_q"],
            },
            "dev_ci_pubkey": "pins/dev-ci-lms-pubkey.json",
        }))
    })();

    let _ = fs::remove_dir_all(&scratch_dir);
    result
}

fn take_path_arg(args: &[String], i: &mut usize, flag: &str) -> Result<PathBuf, String> {
    *i += 1;
    args.get(*i)
        .map(PathBuf::from)
        .ok_or_else(|| format!("{flag} needs value"))
}

pub fn run_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let mut stage_dir: Option<PathBuf> = None;
    let mut witness_bin: Option<PathBuf> = None;
    let mut pack_bin: Option<PathBuf> = None;
    let mut lower_bin: Option<PathBuf> = None;
    let mut blake3_file: Option<PathBuf> = None;
    let mut evidence_dir: Option<PathBuf> = None;
    let mut independent_pubkey_json: Option<PathBuf> = None;
    let mut nld1_dir: Option<PathBuf> = None;
    let mut base_ndjson: Option<PathBuf> = None;

    let mut i = 0usize;
    while i < args.len() {
        let flag = args[i].as_str();
        match flag {
            "--stage-dir" => stage_dir = Some(take_path_arg(args, &mut i, flag)?),
            "--witness-bin" => witness_bin = Some(take_path_arg(args, &mut i, flag)?),
            "--pack-bin" => pack_bin = Some(take_path_arg(args, &mut i, flag)?),
            "--lower-bin" => lower_bin = Some(take_path_arg(args, &mut i, flag)?),
            "--blake3-file" => blake3_file = Some(take_path_arg(args, &mut i, flag)?),
            "--evidence-dir" => evidence_dir = Some(take_path_arg(args, &mut i, flag)?),
            "--independent-pubkey-json" => {
                independent_pubkey_json = Some(take_path_arg(args, &mut i, flag)?);
            }
            "--nld1-dir" => nld1_dir = Some(take_path_arg(args, &mut i, flag)?),
            "--base-ndjson" => base_ndjson = Some(take_path_arg(args, &mut i, flag)?),
            other => return Err(format!("Unknown argument: {other}")),
        }
        i += 1;
    }

    if let Some(file) = blake3_file {
        let bytes =
            fs::read(&file).map_err(|e| format!("failed reading {}: {e}", file.display()))?;
        println!("{}", blake3_hex(&bytes));
        return Ok(());
    }

    let (Some(sd), Some(wb), Some(pb)) = (stage_dir, witness_bin, pack_bin) else {
        return Err(concat!(
            "Usage: noble-tools release-bundle --stage-dir <DIR> --witness-bin <PATH> ",
            "--pack-bin <PATH> --nld1-dir <DIR> [--base-ndjson <PATH>] [--lower-bin <PATH>] ",
            "[--evidence-dir <DIR> --independent-pubkey-json <PATH>] | --blake3-file <PATH>"
        )
        .to_string());
    };

    let meta = prepare_bundle_artifacts(
        repo_root,
        &ReleaseBundleArgs {
            stage_dir: sd,
            witness_bin: wb,
            pack_bin: pb,
            lower_bin,
            evidence_dir,
            independent_pubkey_json,
            nld1_dir,
            base_ndjson,
        },
    )?;
    println!(
        "{}",
        serde_json::to_string_pretty(&meta).map_err(|e| e.to_string())?
    );
    Ok(())
}

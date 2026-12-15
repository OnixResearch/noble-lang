#![forbid(unsafe_code)]
//! Wave 15 Benchmark Finding #4 — Consumer-Owned Verification, Fail-Closed Tamper Controls,
//! Live AMD Zen 5 `PROT_NONE` + `0xA5A5A5A5DEADBEEF` Poisoned-Stack + 6-Reg ABI Canary Fuzzing,
//! and Pinned CPU 2 Before/After Benchmark for the 4 Register-Allocated Cryptographic Kernels
//! proved in `verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean`:
//!   1. `kernels/crypto/poly1305_mac.nssa` (`rfc8439_poly1305_exec`: 3,198 B, 256 B stack)
//!   2. `kernels/crypto/rfc8439_ct_verify.nssa` (`rfc8439_ct_verify_exec`: 167 B, 16 B stack)
//!   3. `kernels/crypto/mlkem1024_ct_select.nssa` (`mlkem1024_ct_select_exec`: 399 B, 80 B stack)
//!   4. `kernels/crypto/ml_dsa87_verify_gate.nssa` (`ml_dsa87_verify_gate_exec`: 603 B, 80 B stack)

use std::collections::BTreeSet;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_ssa_ast::BuiltinCalleeResolver;
use noble_ssa_ast::{parse_store_world_ssa_with_resolver, StoreWorldSsaProgram};

struct KernelSpec {
    name: &'static str,
    nssa_rel_path: &'static str,
    fn_name: &'static str,
    expected_ssa_blake3: &'static str,
    baseline_proof_rel_path: &'static str,
    baseline_chunks_ident: &'static str,
    baseline_bytes_len: usize,
    baseline_stack_bytes: usize,
    regalloc_plan_ident: &'static str,
    regalloc_chunks_ident: &'static str,
    regalloc_bytes_len: usize,
    regalloc_raw_blake3: &'static str,
    regalloc_stack_bytes: usize,
    regalloc_frame_bytes: usize,
    expected_regs_allocated: usize,
    expected_spilled_slots: usize,
    expected_const_folded: usize,
    expected_num_slots: usize,
    expected_ret_slot: usize,
    expected_writable_const: &'static [(usize, u64)],
}

const KERNEL_SPECS: [KernelSpec; 4] = [
    KernelSpec {
        name: "poly1305_mac",
        nssa_rel_path: "kernels/crypto/poly1305_mac.nssa",
        fn_name: "rfc8439_poly1305_exec",
        expected_ssa_blake3: "72a0710d0d85e0b3f594b4a6b335406c85aa2066a9b0d7b4c4ec09212e502a27",
        baseline_proof_rel_path: "verification/gpu-lower/proofs/NoblePoly1305FullByteProof.lean",
        baseline_chunks_ident: "poly1305Chunks",
        baseline_bytes_len: 6257,
        baseline_stack_bytes: 1624,
        regalloc_plan_ident: "poly1305RegAllocPlan",
        regalloc_chunks_ident: "poly1305RegAllocChunks",
        regalloc_bytes_len: 3198,
        regalloc_raw_blake3: "f7d637e7688214731a4f2d931cfbdbe3828b5db290abf29140e023460a1f8971",
        regalloc_stack_bytes: 256,
        regalloc_frame_bytes: 208,
        expected_regs_allocated: 119,
        expected_spilled_slots: 59,
        expected_const_folded: 23,
        expected_num_slots: 201,
        expected_ret_slot: 29,
        expected_writable_const: &[(0, 128), (1, 1024)],
    },
    KernelSpec {
        name: "rfc8439_ct_verify",
        nssa_rel_path: "kernels/crypto/rfc8439_ct_verify.nssa",
        fn_name: "rfc8439_ct_verify_exec",
        expected_ssa_blake3: "9d146e19f9f7855c56e6cff52c548c3f31cc6181abd42fd683378e56d4845a37",
        baseline_proof_rel_path: "verification/gpu-lower/proofs/NobleChaCha20Poly1305E2E.lean",
        baseline_chunks_ident: "aeadCtVerifyChunks",
        baseline_bytes_len: 436,
        baseline_stack_bytes: 136,
        regalloc_plan_ident: "aeadCtVerifyRegAllocPlan",
        regalloc_chunks_ident: "aeadCtVerifyRegAllocChunks",
        regalloc_bytes_len: 167,
        regalloc_raw_blake3: "34b9fec2536b7f4d53d5eb1c261acc7c128e7d485ac45eda314f34124ef3a423",
        regalloc_stack_bytes: 16,
        regalloc_frame_bytes: 0,
        expected_regs_allocated: 12,
        expected_spilled_slots: 0,
        expected_const_folded: 4,
        expected_num_slots: 16,
        expected_ret_slot: 15,
        expected_writable_const: &[(0, 64), (1, 64)],
    },
    KernelSpec {
        name: "mlkem1024_ct_select",
        nssa_rel_path: "kernels/crypto/mlkem1024_ct_select.nssa",
        fn_name: "mlkem1024_ct_select_exec",
        expected_ssa_blake3: "cfd0d8c39eafb97b3a013ea7b4c37bbc98da0a8002cf9bb128cb38983dfbf262",
        baseline_proof_rel_path: "verification/gpu-lower/proofs/NobleMlKem1024E2E.lean",
        baseline_chunks_ident: "mlkemCtSelectChunks",
        baseline_bytes_len: 922,
        baseline_stack_bytes: 280,
        regalloc_plan_ident: "mlkemCtSelectRegAllocPlan",
        regalloc_chunks_ident: "mlkemCtSelectRegAllocChunks",
        regalloc_bytes_len: 399,
        regalloc_raw_blake3: "d74a24766ec1e25a736198516f3892180c4687458e5831c1f0d489dc955c9183",
        regalloc_stack_bytes: 80,
        regalloc_frame_bytes: 32,
        expected_regs_allocated: 23,
        expected_spilled_slots: 3,
        expected_const_folded: 8,
        expected_num_slots: 34,
        expected_ret_slot: 12,
        expected_writable_const: &[(0, 128), (1, 64)],
    },
    KernelSpec {
        name: "ml_dsa87_verify_gate",
        nssa_rel_path: "kernels/crypto/ml_dsa87_verify_gate.nssa",
        fn_name: "ml_dsa87_verify_gate_exec",
        expected_ssa_blake3: "2da0694e96e6ef6ec25715bc4c52134d3040a44b9aa20ab3ac15a2a9c221ac02",
        baseline_proof_rel_path: "verification/gpu-lower/proofs/NobleMlDsa87E2E.lean",
        baseline_chunks_ident: "mlDsa87VerifyGateChunks",
        baseline_bytes_len: 1536,
        baseline_stack_bytes: 520,
        regalloc_plan_ident: "mlDsa87VerifyGateRegAllocPlan",
        regalloc_chunks_ident: "mlDsa87VerifyGateRegAllocChunks",
        regalloc_bytes_len: 603,
        regalloc_raw_blake3: "0b8dc8c2f5e595bc109c33db784631df8a9d0f872e272045c5faa1f3a9a36fdd",
        regalloc_stack_bytes: 80,
        regalloc_frame_bytes: 32,
        expected_regs_allocated: 40,
        expected_spilled_slots: 3,
        expected_const_folded: 20,
        expected_num_slots: 63,
        expected_ret_slot: 62,
        expected_writable_const: &[(0, 128), (1, 64)],
    },
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root two levels above crates/noble-pcc")
        .to_path_buf()
}

struct PrivateTempDir {
    path: PathBuf,
}

impl PrivateTempDir {
    fn create(prefix: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock after UNIX_EPOCH")
            .as_nanos();
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-pcc-{prefix}-{pid}-{nanos}"));
        fs::create_dir_all(&path).expect("create private temp dir");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))
            .expect("chmod 0o700 private temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for PrivateTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum ParsedSlotLoc {
    Reg(String),
    Spill(usize),
    Const(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ParsedRALinkedPlan {
    num_slots: usize,
    arg_count: usize,
    slot_locs: Vec<ParsedSlotLoc>,
    saved_regs: Vec<String>,
    frame_bytes: usize,
}

fn is_callee_saved_gpr(reg: &str) -> bool {
    matches!(reg, "rbx" | "r12" | "r13" | "r14" | "r15")
}

fn is_allocatable_gpr(reg: &str) -> bool {
    matches!(
        reg,
        "r8" | "r9" | "r10" | "r11" | "rbx" | "r12" | "r13" | "r14" | "r15"
    )
}

fn validate_parsed_ra_plan_well_formed(plan: &ParsedRALinkedPlan, prog: &StoreWorldSsaProgram) -> Result<usize, String> {
    if plan.num_slots != prog.num_slots() {
        return Err(format!("numSlots mismatch: {} vs {}", plan.num_slots, prog.num_slots()));
    }
    if plan.slot_locs.len() != plan.num_slots {
        return Err(format!("slotLocs.len() {} != numSlots {}", plan.slot_locs.len(), plan.num_slots));
    }
    if plan.arg_count != prog.arity() || plan.arg_count > 4 {
        return Err(format!("argCount mismatch: {} vs {}", plan.arg_count, prog.arity()));
    }
    if plan.frame_bytes > 32_768 || !plan.frame_bytes.is_multiple_of(8) {
        return Err(format!("invalid frameBytes {}", plan.frame_bytes));
    }
    let mut saved_set = BTreeSet::new();
    for reg in &plan.saved_regs {
        if !is_callee_saved_gpr(reg) {
            return Err(format!("non-callee-saved reg `{reg}` in savedRegs"));
        }
        if !saved_set.insert(reg.as_str()) {
            return Err(format!("duplicate reg `{reg}` in savedRegs"));
        }
    }
    for (idx, loc) in plan.slot_locs.iter().enumerate() {
        match loc {
            ParsedSlotLoc::Reg(reg) => {
                if !is_allocatable_gpr(reg) {
                    return Err(format!("slot {idx} uses non-allocatable reg `{reg}`"));
                }
                if is_callee_saved_gpr(reg) && !saved_set.contains(reg.as_str()) {
                    return Err(format!("slot {idx} uses callee-saved reg `{reg}` absent from savedRegs"));
                }
            }
            ParsedSlotLoc::Spill(disp) => {
                if *disp < 8 || *disp > plan.frame_bytes || *disp % 8 != 0 || *disp > 32_768 {
                    return Err(format!("slot {idx} has invalid spill disp {disp} for frameBytes {}", plan.frame_bytes));
                }
            }
            ParsedSlotLoc::Const(_) => {}
        }
    }
    let saved_bytes = plan.saved_regs.len().checked_mul(8).ok_or("saved_bytes overflow")?;
    let frame_plus_rbp = if plan.frame_bytes > 0 {
        plan.frame_bytes.checked_add(8).ok_or("frame_plus_rbp overflow")?
    } else {
        0
    };
    saved_bytes.checked_add(frame_plus_rbp).ok_or_else(|| "caller_stack overflow".to_string())
}

fn extract_lean_byte_chunks(src: &str, ident: &str) -> Vec<u8> {
    let marker = format!("def {ident} : List (List UInt8) :=");
    let start = src
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in Lean proof"));
    let rest = &src[start + marker.len()..];
    let open_bracket = rest
        .find('[')
        .unwrap_or_else(|| panic!("missing opening `[` for `{ident}`"));
    let body = &rest[open_bracket..];

    let mut depth: usize = 0;
    let mut end_idx = None;
    for (idx, ch) in body.char_indices() {
        if ch == '[' {
            depth = depth.saturating_add(1);
        } else if ch == ']' {
            depth = depth.saturating_sub(1);
            if depth == 0 {
                end_idx = Some(idx);
                break;
            }
        }
    }
    let slice = &body[..=end_idx.unwrap_or_else(|| panic!("unterminated chunk list for `{ident}`"))];

    let mut out = Vec::with_capacity(4096);
    let mut cursor = slice;
    while let Some(pos) = cursor.find("0x") {
        let hex_start = pos + 2;
        let hex_end = hex_start + 2;
        assert!(hex_end <= cursor.len(), "truncated hex byte literal in `{ident}`");
        let byte = u8::from_str_radix(&cursor[hex_start..hex_end], 16)
            .unwrap_or_else(|e| panic!("invalid hex byte in `{ident}`: {e}"));
        out.push(byte);
        cursor = &cursor[hex_end..];
    }
    out
}

fn extract_lean_ra_plan(src: &str, ident: &str) -> ParsedRALinkedPlan {
    let marker = format!("def {ident} : RALinkedPlan where");
    let start = src
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in Lean proof"));
    let rest = &src[start + marker.len()..];
    let end = rest
        .find("\ndef ")
        .or_else(|| rest.find("\ntheorem "))
        .unwrap_or(rest.len());
    let block = &rest[..end];

    let parse_nat_field = |field: &str| -> usize {
        let prefix = format!("{field} :=");
        let line = block
            .lines()
            .find(|l| l.trim_start().starts_with(&prefix))
            .unwrap_or_else(|| panic!("missing `{prefix}` in `{ident}`"));
        let val = line
            .trim_start()
            .strip_prefix(&prefix)
            .expect("prefix matched")
            .trim();
        val.parse::<usize>()
            .unwrap_or_else(|e| panic!("invalid nat `{val}` for `{field}` in `{ident}`: {e}"))
    };

    let num_slots = parse_nat_field("numSlots");
    let arg_count = parse_nat_field("argCount");
    let frame_bytes = parse_nat_field("frameBytes");

    let locs_marker = "slotLocs := [";
    let locs_start = block
        .find(locs_marker)
        .unwrap_or_else(|| panic!("missing `{locs_marker}` in `{ident}`"))
        + locs_marker.len();
    let locs_end = block[locs_start..]
        .find(']')
        .unwrap_or_else(|| panic!("unterminated `slotLocs` in `{ident}`"));
    let locs_body = &block[locs_start..locs_start + locs_end];

    let mut slot_locs = Vec::with_capacity(num_slots);
    for raw_item in locs_body.split(',') {
        let item = raw_item.trim();
        if item.is_empty() {
            continue;
        }
        if let Some(reg_part) = item.strip_prefix(".reg .") {
            slot_locs.push(ParsedSlotLoc::Reg(reg_part.trim().to_string()));
        } else if let Some(disp_part) = item.strip_prefix(".spill ") {
            let disp = disp_part
                .trim()
                .parse::<usize>()
                .unwrap_or_else(|e| panic!("invalid spill disp `{disp_part}` in `{ident}`: {e}"));
            slot_locs.push(ParsedSlotLoc::Spill(disp));
        } else if let Some(const_part) = item.strip_prefix(".const (0x") {
            let hex = const_part
                .strip_suffix("#64)")
                .unwrap_or_else(|| panic!("malformed const `{item}` in `{ident}`"));
            let val = u64::from_str_radix(hex, 16)
                .unwrap_or_else(|e| panic!("invalid const hex `{hex}` in `{ident}`: {e}"));
            slot_locs.push(ParsedSlotLoc::Const(val));
        } else {
            panic!("unexpected RALinkedSlotLoc token `{item}` in `{ident}`");
        }
    }

    let saved_marker = "savedRegs := [";
    let saved_start = block
        .find(saved_marker)
        .unwrap_or_else(|| panic!("missing `{saved_marker}` in `{ident}`"))
        + saved_marker.len();
    let saved_end = block[saved_start..]
        .find(']')
        .unwrap_or_else(|| panic!("unterminated `savedRegs` in `{ident}`"));
    let saved_body = &block[saved_start..saved_start + saved_end];
    let mut saved_regs = Vec::with_capacity(5);
    for raw_reg in saved_body.split(',') {
        let item = raw_reg.trim();
        if item.is_empty() {
            continue;
        }
        let reg = item
            .strip_prefix('.')
            .unwrap_or_else(|| panic!("expected `.gpr` in `savedRegs` of `{ident}`, got `{item}`"));
        saved_regs.push(reg.to_string());
    }

    ParsedRALinkedPlan {
        num_slots,
        arg_count,
        slot_locs,
        saved_regs,
        frame_bytes,
    }
}

fn strip_lean_comments(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut block_depth = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = block_depth.saturating_add(1);
            i += 2;
        } else if block_depth > 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
            block_depth = block_depth.saturating_sub(1);
            i += 2;
        } else if block_depth == 0 && i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if block_depth == 0 {
            out.push(char::from(bytes[i]));
            i += 1;
        } else {
            i += 1;
        }
    }
    out
}

fn find_working_c_compiler(probe_dir: &Path) -> PathBuf {
    let probe_c = probe_dir.join("cc_probe.c");
    let probe_out = probe_dir.join("cc_probe");
    fs::write(&probe_c, "#include <inttypes.h>\nint main(void){return 0;}\n")
        .expect("write C compiler probe");
    let candidates = [
        std::env::var_os("CC").map(PathBuf::from),
        Some(PathBuf::from("clang")),
        Some(PathBuf::from("cc")),
        Some(PathBuf::from("gcc")),
    ];
    for cand in candidates.into_iter().flatten() {
        if let Ok(out) = Command::new(&cand)
            .args([
                "-std=c99",
                "-O2",
                &probe_c.display().to_string(),
                "-o",
                &probe_out.display().to_string(),
            ])
            .output()
        {
            if out.status.success() {
                let _ = fs::remove_file(&probe_c);
                let _ = fs::remove_file(&probe_out);
                return cand;
            }
        }
    }
    panic!("no working C99 compiler with libc headers found in CC, clang, cc, or gcc");
}

fn find_noble_lower_binary(root: &Path) -> Option<PathBuf> {
    let mut candidates = Vec::with_capacity(4);
    if let Some(target_dir) = std::env::var_os("CARGO_TARGET_DIR") {
        candidates.push(PathBuf::from(target_dir).join("release/noble-lower"));
    }
    candidates.push(root.join("target/release/noble-lower"));
    candidates.push(PathBuf::from("noble-lower"));
    for cand in candidates {
        if cand.is_file() {
            return Some(cand);
        }
        if cand == Path::new("noble-lower") {
            if let Ok(out) = Command::new(&cand).arg("--help").output() {
                if out.status.code().is_some() {
                    return Some(cand);
                }
            }
        }
    }
    None
}

#[test]
fn test_all_four_crypto_regalloc_ast_plan_and_chunk_bindings() {
    let root = repo_root();
    let proof_path = root.join("verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean");
    let proof_src = fs::read_to_string(&proof_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", proof_path.display()));

    // 1. Static Lean hygiene: strictly read-only base imports, zero sorry/admit/native_decide/bv_decide
    let code_only = strip_lean_comments(&proof_src);
    for forbidden in ["sorry", "admit", "native_decide", "bv_decide"] {
        assert!(
            !code_only.contains(forbidden),
            "forbidden token `{forbidden}` found in NobleCryptoRegAllocByteProof.lean"
        );
    }
    let imports: Vec<&str> = code_only
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("import "))
        .collect();
    assert_eq!(
        imports,
        vec!["import X86_64StoreWorldSem", "import X86_64RegAllocLinkedSem"],
        "NobleCryptoRegAllocByteProof.lean must import strictly X86_64StoreWorldSem and X86_64RegAllocLinkedSem"
    );

    let registry = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let noble_lower = find_noble_lower_binary(&root);
    let tmp = PrivateTempDir::create("crypto-ra-repro");

    for spec in &KERNEL_SPECS {
        // 2. Parse canonical `.nssa` and verify exact identity & entry precondition
        let nssa_src = fs::read_to_string(root.join(spec.nssa_rel_path))
            .unwrap_or_else(|e| panic!("failed reading {}: {e}", spec.nssa_rel_path));
        let parsed = parse_store_world_ssa_with_resolver(&nssa_src, &registry)
            .unwrap_or_else(|e| panic!("failed parsing {}: {}", spec.nssa_rel_path, e.message));
        assert_eq!(parsed.fn_name(), spec.fn_name, "fn_name mismatch for {}", spec.name);
        assert_eq!(parsed.ssa_blake3(), spec.expected_ssa_blake3, "ssa_blake3 mismatch for {}", spec.name);
        assert_eq!(parsed.num_slots(), spec.expected_num_slots, "num_slots mismatch for {}", spec.name);
        assert_eq!(parsed.ret_slot(), spec.expected_ret_slot, "ret_slot mismatch for {}", spec.name);
        assert_eq!(parsed.arity(), 4, "arity must be 4 (System V ABI) for {}", spec.name);
        assert!(parsed.entry_pre().has_world_token, "world token required for {}", spec.name);
        assert_eq!(
            parsed.entry_pre().writable_const.as_slice(),
            spec.expected_writable_const,
            "writable_const entry_pre mismatch for {}",
            spec.name
        );

        // 3. Extract & validate RALinkedPlan from Lean proof
        let plan = extract_lean_ra_plan(&proof_src, spec.regalloc_plan_ident);
        let derived_stack = validate_parsed_ra_plan_well_formed(&plan, &parsed)
            .unwrap_or_else(|e| panic!("plan validation failed for {}: {e}", spec.name));
        assert_eq!(plan.frame_bytes, spec.regalloc_frame_bytes, "frameBytes mismatch for {}", spec.name);
        assert_eq!(derived_stack, spec.regalloc_stack_bytes, "stack bound mismatch for {}", spec.name);
        assert!(
            derived_stack < spec.baseline_stack_bytes,
            "regalloc stack ({derived_stack}) must be strictly smaller than baseline ({}) for {}",
            spec.baseline_stack_bytes,
            spec.name
        );

        let mut regs_count = 0usize;
        let mut spills_count = 0usize;
        let mut consts_count = 0usize;
        for loc in &plan.slot_locs {
            match loc {
                ParsedSlotLoc::Reg(_) => regs_count += 1,
                ParsedSlotLoc::Spill(_) => spills_count += 1,
                ParsedSlotLoc::Const(_) => consts_count += 1,
            }
        }
        assert_eq!(regs_count, spec.expected_regs_allocated, "regs_allocated mismatch for {}", spec.name);
        assert_eq!(spills_count, spec.expected_spilled_slots, "spilled_slots mismatch for {}", spec.name);
        assert_eq!(consts_count, spec.expected_const_folded, "const_folded mismatch for {}", spec.name);

        // 4. Extract verbatim regalloc machine bytes & verify exact length, BLAKE3, and reduction
        let ra_bytes = extract_lean_byte_chunks(&proof_src, spec.regalloc_chunks_ident);
        assert_eq!(ra_bytes.len(), spec.regalloc_bytes_len, "regalloc byte len mismatch for {}", spec.name);
        assert!(
            ra_bytes.len() < spec.baseline_bytes_len,
            "regalloc bytes ({}) must be strictly smaller than baseline ({}) for {}",
            ra_bytes.len(),
            spec.baseline_bytes_len,
            spec.name
        );
        let ra_b3 = blake3::hash(&ra_bytes).to_hex().to_string();
        assert_eq!(ra_b3, spec.regalloc_raw_blake3, "regalloc raw BLAKE3 mismatch for {}", spec.name);

        // 5. Verify exact match with baseline proof chunks length
        let base_src = fs::read_to_string(root.join(spec.baseline_proof_rel_path))
            .unwrap_or_else(|e| panic!("failed reading {}: {e}", spec.baseline_proof_rel_path));
        let base_bytes = extract_lean_byte_chunks(&base_src, spec.baseline_chunks_ident);
        assert_eq!(base_bytes.len(), spec.baseline_bytes_len, "baseline len mismatch for {}", spec.name);

        // 6. If `noble-lower` binary is available, verify 100% deterministic byte reproducibility
        if let Some(ref nl_bin) = noble_lower {
            let out_bin = tmp.path().join(format!("{}.bin", spec.name));
            let status = Command::new(nl_bin)
                .args([
                    "compile-store-world-regalloc",
                    "--ssa",
                    &root.join(spec.nssa_rel_path).display().to_string(),
                    "--canonical-linked-pcc",
                    "--out-bin",
                    &out_bin.display().to_string(),
                ])
                .output()
                .expect("run noble-lower compile-store-world-regalloc");
            assert!(
                status.status.success(),
                "noble-lower failed for {}: {}",
                spec.name,
                String::from_utf8_lossy(&status.stderr)
            );
            let compiled_bytes = fs::read(&out_bin).expect("read compiled regalloc bin");
            assert_eq!(
                compiled_bytes, ra_bytes,
                "Lean-embedded regalloc bytes diverged from live `noble-lower` output for {}",
                spec.name
            );
        }
    }
}

#[test]
fn test_all_four_crypto_regalloc_fail_closed_tamper_controls() {
    let root = repo_root();
    let proof_path = root.join("verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean");
    let proof_src = fs::read_to_string(&proof_path)
        .unwrap_or_else(|e| panic!("failed to read {}: {e}", proof_path.display()));
    let registry = BuiltinCalleeResolver::with_builtin_proved_kernels();

    // 1. Verify all Lean-proved theorem declarations and fail-closed negative controls exist
    let required_decls = [
        "theorem poly1305_ra_validate",
        "theorem poly1305_ra_pcc_sound",
        "theorem poly1305_ra_pcc_sound_nonvacuous",
        "theorem poly1305_ra_neg_tamper_prologue",
        "theorem poly1305_ra_neg_tamper_body",
        "theorem poly1305_ra_neg_tamper_ret",
        "theorem poly1305_ra_neg_tamper_plan_frame",
        "theorem aeadCtVerify_ra_validate",
        "theorem aeadCtVerify_ra_pcc_sound",
        "theorem aeadCtVerify_ra_pcc_sound_nonvacuous",
        "theorem aeadCtVerify_ra_neg_tamper_prologue",
        "theorem aeadCtVerify_ra_neg_tamper_body",
        "theorem aeadCtVerify_ra_neg_tamper_ret",
        "theorem aeadCtVerify_ra_neg_tamper_plan_saved",
        "theorem mlkemCtSelect_ra_validate",
        "theorem mlkemCtSelect_ra_pcc_sound",
        "theorem mlkemCtSelect_ra_pcc_sound_nonvacuous",
        "theorem mlkemCtSelect_ra_neg_tamper_prologue",
        "theorem mlkemCtSelect_ra_neg_tamper_body",
        "theorem mlkemCtSelect_ra_neg_tamper_ret",
        "theorem mlDsa87VerifyGate_ra_validate",
        "theorem mlDsa87VerifyGate_ra_pcc_sound",
        "theorem mlDsa87VerifyGate_ra_pcc_sound_nonvacuous",
        "theorem mlDsa87VerifyGate_ra_neg_tamper_prologue",
        "theorem mlDsa87VerifyGate_ra_neg_tamper_body",
        "theorem mlDsa87VerifyGate_ra_neg_tamper_ret",
        "theorem all_four_crypto_regalloc_validated_and_shrunk",
    ];
    for decl in required_decls {
        assert!(
            proof_src.contains(decl),
            "missing required Lean declaration `{decl}` in NobleCryptoRegAllocByteProof.lean"
        );
    }

    // 2. Fail-closed tamper controls on every extracted regalloc binary & plan
    for spec in &KERNEL_SPECS {
        let nssa_src = fs::read_to_string(root.join(spec.nssa_rel_path)).expect("read nssa");
        let parsed = parse_store_world_ssa_with_resolver(&nssa_src, &registry).expect("parse nssa");
        let plan = extract_lean_ra_plan(&proof_src, spec.regalloc_plan_ident);
        let bytes = extract_lean_byte_chunks(&proof_src, spec.regalloc_chunks_ident);

        // Control A: 1-bit flip in prologue, mid-body, and final `ret` byte must change BLAKE3 digest
        for tamper_idx in [0usize, bytes.len() / 2, bytes.len() - 1] {
            let mut tampered = bytes.clone();
            tampered[tamper_idx] ^= 0x01;
            let tampered_b3 = blake3::hash(&tampered).to_hex().to_string();
            assert_ne!(
                tampered_b3, spec.regalloc_raw_blake3,
                "1-bit tamper at byte {tamper_idx} of {} failed to alter BLAKE3",
                spec.name
            );
        }

        // Control B: Dropping a required callee-saved register from `savedRegs` must be rejected fail-closed
        let mut plan_missing_saved = ParsedRALinkedPlan {
            num_slots: plan.num_slots,
            arg_count: plan.arg_count,
            slot_locs: plan.slot_locs.clone(),
            saved_regs: Vec::new(),
            frame_bytes: plan.frame_bytes,
        };
        assert!(
            validate_parsed_ra_plan_well_formed(&plan_missing_saved, &parsed).is_err(),
            "empty savedRegs was not rejected fail-closed for {}",
            spec.name
        );

        // Control C: Non-8-byte-aligned `frameBytes` must be rejected fail-closed
        plan_missing_saved.saved_regs = plan.saved_regs.clone();
        plan_missing_saved.frame_bytes = plan.frame_bytes + 4;
        assert!(
            validate_parsed_ra_plan_well_formed(&plan_missing_saved, &parsed).is_err(),
            "misaligned frameBytes was not rejected fail-closed for {}",
            spec.name
        );

        // Control D: For kernels with spills, shrinking `frameBytes` to 0 must be rejected fail-closed
        if spec.expected_spilled_slots > 0 {
            let plan_shrunk_frame = ParsedRALinkedPlan {
                num_slots: plan.num_slots,
                arg_count: plan.arg_count,
                slot_locs: plan.slot_locs.clone(),
                saved_regs: plan.saved_regs.clone(),
                frame_bytes: 0,
            };
            assert!(
                validate_parsed_ra_plan_well_formed(&plan_shrunk_frame, &parsed).is_err(),
                "zeroed frameBytes with active spills was not rejected fail-closed for {}",
                spec.name
            );
        }
    }
}

const ZEN5_FUZZ_AND_BENCH_C: &str = r#"
#define _GNU_SOURCE
#include <inttypes.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <time.h>
#include <unistd.h>

typedef int64_t (*kernel_fn_t)(uint8_t *, uint8_t *, int64_t, int64_t);

extern int64_t call_kernel_checked(
    kernel_fn_t fn, uint8_t *a0, uint8_t *a1, int64_t a2, int64_t a3, uint64_t *clobber_mask);

__asm__(
    ".text\n"
    ".globl call_kernel_checked\n"
    ".type call_kernel_checked, @function\n"
    "call_kernel_checked:\n"
    "  pushq %rbx\n"
    "  pushq %rbp\n"
    "  pushq %r12\n"
    "  pushq %r13\n"
    "  pushq %r14\n"
    "  pushq %r15\n"
    "  pushq %r9\n"
    "  movq %rdi, %r10\n"
    "  movq %rsi, %r12\n"
    "  movq %rdx, %r13\n"
    "  movq %rcx, %r14\n"
    "  movq %r8,  %r15\n"
    "  subq $8192, %rsp\n"
    "  movq %rsp, %rdi\n"
    "  movabsq $0xA5A5A5A5DEADBEEF, %rax\n"
    "  movl $1024, %ecx\n"
    "  cld\n"
    "  rep stosq\n"
    "  addq $8192, %rsp\n"
    "  movq %r12, %rdi\n"
    "  movq %r13, %rsi\n"
    "  movq %r14, %rdx\n"
    "  movq %r15, %rcx\n"
    "  movabsq $0x1111222233334444, %rbx\n"
    "  movabsq $0x5555666677778888, %rbp\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r12\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r13\n"
    "  movabsq $0x456789ABCDEF0123, %r14\n"
    "  movabsq $0xFEDCBA9876543210, %r15\n"
    "  callq *%r10\n"
    "  xorl %r11d, %r11d\n"
    "  movabsq $0x1111222233334444, %r10\n"
    "  cmpq %r10, %rbx\n"
    "  je 1f\n"
    "  orl $1, %r11d\n"
    "1:\n"
    "  movabsq $0x5555666677778888, %r10\n"
    "  cmpq %r10, %rbp\n"
    "  je 2f\n"
    "  orl $2, %r11d\n"
    "2:\n"
    "  movabsq $0x9999AAAABBBBCCCC, %r10\n"
    "  cmpq %r10, %r12\n"
    "  je 3f\n"
    "  orl $4, %r11d\n"
    "3:\n"
    "  movabsq $0xDDDDEEEEFFFF0123, %r10\n"
    "  cmpq %r10, %r13\n"
    "  je 4f\n"
    "  orl $8, %r11d\n"
    "4:\n"
    "  movabsq $0x456789ABCDEF0123, %r10\n"
    "  cmpq %r10, %r14\n"
    "  je 5f\n"
    "  orl $16, %r11d\n"
    "5:\n"
    "  movabsq $0xFEDCBA9876543210, %r10\n"
    "  cmpq %r10, %r15\n"
    "  je 6f\n"
    "  orl $32, %r11d\n"
    "6:\n"
    "  popq %r9\n"
    "  movq %r11, (%r9)\n"
    "  popq %r15\n"
    "  popq %r14\n"
    "  popq %r13\n"
    "  popq %r12\n"
    "  popq %rbp\n"
    "  popq %rbx\n"
    "  retq\n"
    ".size call_kernel_checked, .-call_kernel_checked\n"
    ".section .note.GNU-stack,\"\",@progbits\n"
    ".previous\n"
);

static inline uint32_t load_u32_le(const uint8_t *p) { uint32_t v; memcpy(&v, p, 4); return v; }
static inline uint64_t load_u64_le(const uint8_t *p) { uint64_t v; memcpy(&v, p, 8); return v; }
static inline void store_u64_le(uint8_t *p, uint64_t v) { memcpy(p, &v, 8); }

static void poly1305_compute(const uint8_t key[32], const uint8_t *msg, size_t len, uint8_t tag[16]) {
    uint8_t rk[16];
    memcpy(rk, key, 16);
    rk[3] &= 15u; rk[7] &= 15u; rk[11] &= 15u; rk[15] &= 15u;
    rk[4] &= 252u; rk[8] &= 252u; rk[12] &= 252u;

    uint64_t r0 = (load_u32_le(rk + 0)) & 0x3ffffffULL;
    uint64_t r1 = (load_u32_le(rk + 3) >> 2) & 0x3ffff03ULL;
    uint64_t r2 = (load_u32_le(rk + 6) >> 4) & 0x3ffc0ffULL;
    uint64_t r3 = (load_u32_le(rk + 9) >> 6) & 0x3f03fffULL;
    uint64_t r4 = (load_u32_le(rk + 12) >> 8) & 0x00fffffULL;

    uint64_t s1 = r1 * 5ULL, s2 = r2 * 5ULL, s3 = r3 * 5ULL, s4 = r4 * 5ULL;
    uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0, h4 = 0;

    size_t pos = 0;
    while (pos < len) {
        uint8_t blk[17];
        memset(blk, 0, sizeof(blk));
        size_t take = (len - pos < 16u) ? (len - pos) : 16u;
        memcpy(blk, msg + pos, take);
        blk[take] = 1u;
        pos += take;

        h0 += (load_u32_le(blk + 0)) & 0x3ffffffULL;
        h1 += (load_u32_le(blk + 3) >> 2) & 0x3ffffffULL;
        h2 += (load_u32_le(blk + 6) >> 4) & 0x3ffffffULL;
        h3 += (load_u32_le(blk + 9) >> 6) & 0x3ffffffULL;
        h4 += (load_u32_le(blk + 12) >> 8) | ((uint64_t)blk[16] << 24);

        uint64_t d0 = h0*r0 + h1*s4 + h2*s3 + h3*s2 + h4*s1;
        uint64_t d1 = h0*r1 + h1*r0 + h2*s4 + h3*s3 + h4*s2;
        uint64_t d2 = h0*r2 + h1*r1 + h2*r0 + h3*s4 + h4*s3;
        uint64_t d3 = h0*r3 + h1*r2 + h2*r1 + h3*r0 + h4*s4;
        uint64_t d4 = h0*r4 + h1*r3 + h2*r2 + h3*r1 + h4*r0;

        uint64_t c;
        c = d0 >> 26; h0 = d0 & 0x3ffffffULL;
        d1 += c; c = d1 >> 26; h1 = d1 & 0x3ffffffULL;
        d2 += c; c = d2 >> 26; h2 = d2 & 0x3ffffffULL;
        d3 += c; c = d3 >> 26; h3 = d3 & 0x3ffffffULL;
        d4 += c; c = d4 >> 26; h4 = d4 & 0x3ffffffULL;
        h0 += c * 5ULL; c = h0 >> 26; h0 &= 0x3ffffffULL;
        h1 += c;
    }

    uint64_t c;
    c = h1 >> 26; h1 &= 0x3ffffffULL;
    h2 += c; c = h2 >> 26; h2 &= 0x3ffffffULL;
    h3 += c; c = h3 >> 26; h3 &= 0x3ffffffULL;
    h4 += c; c = h4 >> 26; h4 &= 0x3ffffffULL;
    h0 += c * 5ULL; c = h0 >> 26; h0 &= 0x3ffffffULL;
    h1 += c;

    uint64_t g0 = h0 + 5ULL; c = g0 >> 26; g0 &= 0x3ffffffULL;
    uint64_t g1 = h1 + c;    c = g1 >> 26; g1 &= 0x3ffffffULL;
    uint64_t g2 = h2 + c;    c = g2 >> 26; g2 &= 0x3ffffffULL;
    uint64_t g3 = h3 + c;    c = g3 >> 26; g3 &= 0x3ffffffULL;
    uint64_t g4 = h4 + c - (1ULL << 26);

    uint64_t mask = (g4 >> 63) - 1ULL;
    g0 &= mask; g1 &= mask; g2 &= mask; g3 &= mask; g4 &= mask;
    mask = ~mask;
    h0 = (h0 & mask) | g0;
    h1 = (h1 & mask) | g1;
    h2 = (h2 & mask) | g2;
    h3 = (h3 & mask) | g3;
    h4 = (h4 & mask) | g4;

    uint64_t f0 = (h0) | (h1 << 26) | (h2 << 52);
    uint64_t f1 = (h2 >> 12) | (h3 << 14) | (h4 << 40);
    uint64_t s0 = load_u64_le(key + 16);
    uint64_t s1k = load_u64_le(key + 24);
    uint64_t t0 = f0 + s0;
    uint64_t carry = (t0 < f0) ? 1ULL : 0ULL;
    uint64_t t1 = f1 + s1k + carry;
    store_u64_le(tag + 0, t0);
    store_u64_le(tag + 8, t1);
}

static int64_t ref_poly1305_mac(uint8_t *restrict ctx, uint8_t *restrict io, int64_t op, int64_t len) {
    if (op != 1 && op != 2) return -44;
    if (len < 0 || len > 1024) return -1;
    uint8_t tag[16];
    poly1305_compute(ctx, io, (size_t)len, tag);
    if (op == 1) { memcpy(ctx + 32, tag, 16); return 16; }
    uint64_t diff = (load_u64_le(tag) ^ load_u64_le(ctx + 32)) |
                    (load_u64_le(tag + 8) ^ load_u64_le(ctx + 40));
    return diff == 0 ? 0 : -33;
}

static int64_t ref_rfc8439_ct_verify(uint8_t *restrict tags, uint8_t *restrict out, int64_t op, int64_t arg) {
    (void)op; (void)arg;
    uint64_t diff = (load_u64_le(tags + 0) ^ load_u64_le(tags + 16)) |
                    (load_u64_le(tags + 8) ^ load_u64_le(tags + 24));
    if (diff != 0) { store_u64_le(out + 0, 0); store_u64_le(out + 8, 0); return -33; }
    return 0;
}

static int64_t ref_mlkem1024_ct_select(uint8_t *keys, uint8_t *out, int64_t ct_eq, int64_t arg) {
    (void)arg;
    uint64_t ok = (ct_eq == 0) ? 1ULL : 0ULL;
    uint64_t mask = 0ULL - ok;
    for (size_t i = 0; i < 4; i++) {
        uint64_t k = load_u64_le(keys + i * 8);
        uint64_t b = load_u64_le(keys + 32 + i * 8);
        store_u64_le(out + i * 8, b ^ ((k ^ b) & mask));
    }
    return (int64_t)ok;
}

static int64_t ref_mldsa87_verify_gate(uint8_t *restrict ctilde, uint8_t *restrict out, int64_t z_norm, int64_t hint_cnt) {
    uint64_t norm_ok = ((uint64_t)z_norm < 524168ULL) ? 1ULL : 0ULL;
    uint64_t hint_ok = ((uint64_t)hint_cnt <= 75ULL) ? 1ULL : 0ULL;
    uint64_t diff = 0;
    for (int i = 0; i < 8; i++) diff |= load_u64_le(ctilde + i * 8) ^ load_u64_le(ctilde + 64 + i * 8);
    uint64_t ok = norm_ok & hint_ok & (diff == 0 ? 1ULL : 0ULL);
    store_u64_le(out, ok);
    return ok ? 0 : -55;
}

static uint64_t g_rng = 0x9E3779B97F4A7C15ULL;
static uint64_t rng_u64(void) {
    uint64_t x = g_rng;
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27;
    g_rng = x;
    return x * 0x2545F4914F6CDD1DULL;
}
static void rng_fill(uint8_t *dst, size_t n) {
    size_t i = 0;
    while (i + 8 <= n) { uint64_t v = rng_u64(); memcpy(dst + i, &v, 8); i += 8; }
    size_t rem = n - i;
    if (rem > 0 && rem < 8) { uint64_t v = rng_u64(); memcpy(dst + i, &v, rem); }
}

typedef struct { uint8_t *raw; size_t raw_size; size_t page_size; size_t payload_size; } GuardedRegion;
static GuardedRegion guarded_alloc(size_t max_bytes) {
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t pages = (max_bytes + ps - 1) / ps;
    if (pages == 0) pages = 1;
    size_t psz = pages * ps;
    size_t rsz = psz + 2 * ps;
    uint8_t *raw = mmap(NULL, rsz, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (raw == MAP_FAILED) { perror("mmap PROT_NONE"); exit(2); }
    if (mprotect(raw + ps, psz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect RW"); exit(2); }
    GuardedRegion g = { raw, rsz, ps, psz };
    return g;
}
static uint8_t *guarded_place(GuardedRegion *g, size_t len, int upper_edge) {
    memset(g->raw + g->page_size, 0x5A, g->payload_size);
    return upper_edge ? (g->raw + g->page_size + g->payload_size - len) : (g->raw + g->page_size);
}
static int guarded_check_canaries(const GuardedRegion *g, const uint8_t *ptr, size_t len) {
    const uint8_t *start = g->raw + g->page_size;
    const uint8_t *end = start + g->payload_size;
    for (const uint8_t *p = start; p < ptr; p++) if (*p != 0x5A) return 0;
    for (const uint8_t *p = ptr + len; p < end; p++) if (*p != 0x5A) return 0;
    return 1;
}

static kernel_fn_t load_raw_bin_wx(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); exit(2); }
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = (((size_t)sz + ps - 1) / ps) * ps;
    uint8_t *mem = mmap(NULL, map_sz + ps, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mem == MAP_FAILED) { perror("mmap rx"); exit(2); }
    if (mprotect(mem, map_sz, PROT_READ | PROT_WRITE) != 0) { perror("mprotect rw"); exit(2); }
    memset(mem, 0xCC, map_sz);
    if (fread(mem, 1, (size_t)sz, f) != (size_t)sz) { perror("fread"); exit(2); }
    fclose(f);
    if (mprotect(mem, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect rx"); exit(2); }
    return (kernel_fn_t)(void *)mem;
}

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC_RAW, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}
static int cmp_dbl(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}
static double median(double *arr, size_t n) {
    qsort(arr, n, sizeof(double), cmp_dbl);
    return (n & 1) ? arr[n/2] : 0.5 * (arr[n/2 - 1] + arr[n/2]);
}

int main(int argc, char **argv) {
    if (argc < 2) return 2;
    const char *dir = argv[1];
    cpu_set_t cpuset; CPU_ZERO(&cpuset); CPU_SET(2, &cpuset);
    (void)sched_setaffinity(0, sizeof(cpuset), &cpuset);

    const char *names[4] = { "poly1305_mac", "rfc8439_ct_verify", "mlkem1024_ct_select", "ml_dsa87_verify_gate" };
    kernel_fn_t fn_ra[4], fn_base[4];
    kernel_fn_t fn_ref[4] = { ref_poly1305_mac, ref_rfc8439_ct_verify, ref_mlkem1024_ct_select, ref_mldsa87_verify_gate };
    char path[512];
    for (int i = 0; i < 4; i++) {
        snprintf(path, sizeof(path), "%s/ra_%s.bin", dir, names[i]);
        fn_ra[i] = load_raw_bin_wx(path);
        snprintf(path, sizeof(path), "%s/base_%s.bin", dir, names[i]);
        fn_base[i] = load_raw_bin_wx(path);
    }

    GuardedRegion reg_a = guarded_alloc(4096);
    GuardedRegion reg_b = guarded_alloc(4096);
    uint64_t total_calls = 0, mismatches = 0, clobbers = 0, canary_errs = 0, neg_passed = 0;

    /* RFC 8439 §2.5.2 KAT + 1-bit tamper */
    {
        static const uint8_t kat_key[32] = {
            0x85,0xd6,0xbe,0x78,0x57,0x55,0x6d,0x33,0x7f,0x44,0x52,0xfe,0x42,0xd5,0x06,0xa8,
            0x01,0x03,0x80,0x8a,0xfb,0x0d,0xb2,0xfd,0x4a,0xbf,0xf6,0xaf,0x41,0x49,0xf5,0x1b
        };
        static const char *kat_msg = "Cryptographic Forum Research Group";
        static const uint8_t kat_tag[16] = {
            0xa8,0x06,0x1d,0xc1,0x30,0x51,0x36,0xc6,0xc2,0x2b,0x8b,0xaf,0x0c,0x01,0x27,0xa9
        };
        uint8_t *ctx = guarded_place(&reg_a, 128, 1);
        uint8_t *io  = guarded_place(&reg_b, 1024, 0);
        memset(ctx, 0, 128); memset(io, 0, 1024);
        memcpy(ctx, kat_key, 32); memcpy(io, kat_msg, 34);
        uint64_t clob = 0;
        int64_t rc = call_kernel_checked(fn_ra[0], ctx, io, 1, 34, &clob);
        total_calls++; if (clob) clobbers++;
        if (rc != 16 || memcmp(ctx + 32, kat_tag, 16) != 0) mismatches++;
        rc = call_kernel_checked(fn_ra[0], ctx, io, 2, 34, &clob);
        total_calls++; if (clob) clobbers++;
        if (rc != 0) mismatches++;
        ctx[32] ^= 1;
        rc = call_kernel_checked(fn_ra[0], ctx, io, 2, 34, &clob);
        total_calls++; if (clob) clobbers++;
        if (rc != -33) mismatches++; else neg_passed++;
    }

    /* 1,500 calls per kernel = 6,003 total live Zen 5 PROT_NONE calls */
    for (int r = 0; r < 1500; r++) {
        int edge = r & 1;
        uint8_t *ctx = guarded_place(&reg_a, 128, edge);
        uint8_t *io  = guarded_place(&reg_b, 1024, 1 - edge);
        uint8_t ctx_b[128], io_b[1024], ctx_r[128], io_r[1024];
        rng_fill(ctx, 128); rng_fill(io, 1024);
        memcpy(ctx_b, ctx, 128); memcpy(io_b, io, 1024);
        memcpy(ctx_r, ctx, 128); memcpy(io_r, io, 1024);
        int64_t op, len;
        if (r < 65) { op = 1; len = r; }
        else if (r == 65) { op = 1; len = 1024; }
        else if (r == 66) { op = 1; len = 1025; }
        else if (r == 67) { op = 99; len = 32; }
        else if (r % 3 == 0) { op = 1; len = (int64_t)(rng_u64() % 1025); }
        else {
            len = (int64_t)(rng_u64() % 1025);
            ref_poly1305_mac(ctx_r, io_r, 1, len);
            memcpy(ctx + 32, ctx_r + 32, 16);
            memcpy(ctx_b + 32, ctx_r + 32, 16);
            if (r & 1) {
                int bit = r % 128;
                ctx[32 + bit/8] ^= (uint8_t)(1u << (bit & 7));
                ctx_b[32 + bit/8] ^= (uint8_t)(1u << (bit & 7));
                ctx_r[32 + bit/8] ^= (uint8_t)(1u << (bit & 7));
            }
            op = 2;
        }
        uint64_t clob = 0;
        int64_t rc_ra = call_kernel_checked(fn_ra[0], ctx, io, op, len, &clob);
        int64_t rc_b  = fn_base[0](ctx_b, io_b, op, len);
        int64_t rc_r  = ref_poly1305_mac(ctx_r, io_r, op, len);
        total_calls++; if (clob) clobbers++;
        if (!guarded_check_canaries(&reg_a, ctx, 128) || !guarded_check_canaries(&reg_b, io, 1024)) canary_errs++;
        if (rc_ra != rc_b || rc_ra != rc_r || memcmp(ctx, ctx_b, 128) != 0 ||
            memcmp(ctx + 32, ctx_r + 32, 16) != 0 || memcmp(io, io_b, 1024) != 0) mismatches++;
        else if (rc_ra < 0) neg_passed++;
    }

    for (int r = 0; r < 1500; r++) {
        int edge = r & 1;
        uint8_t *tags = guarded_place(&reg_a, 64, edge);
        uint8_t *out  = guarded_place(&reg_b, 64, 1 - edge);
        uint8_t tags_b[64], out_b[64], tags_r[64], out_r[64];
        rng_fill(tags, 64); rng_fill(out, 64);
        memcpy(tags + 16, tags, 16);
        if (r & 1) { int bit = r % 128; tags[16 + bit/8] ^= (uint8_t)(1u << (bit & 7)); }
        memcpy(tags_b, tags, 64); memcpy(out_b, out, 64);
        memcpy(tags_r, tags, 64); memcpy(out_r, out, 64);
        uint64_t clob = 0;
        int64_t rc_ra = call_kernel_checked(fn_ra[1], tags, out, 0, 0, &clob);
        int64_t rc_b  = fn_base[1](tags_b, out_b, 0, 0);
        int64_t rc_r  = ref_rfc8439_ct_verify(tags_r, out_r, 0, 0);
        total_calls++; if (clob) clobbers++;
        if (!guarded_check_canaries(&reg_a, tags, 64) || !guarded_check_canaries(&reg_b, out, 64)) canary_errs++;
        if (rc_ra != rc_b || rc_ra != rc_r || memcmp(out, out_b, 64) != 0 || memcmp(out, out_r, 64) != 0) mismatches++;
        else if (rc_ra == -33) neg_passed++;
    }

    for (int r = 0; r < 1500; r++) {
        int edge = r & 1;
        uint8_t *keys = guarded_place(&reg_a, 128, edge);
        uint8_t *out  = guarded_place(&reg_b, 64, 1 - edge);
        uint8_t keys_b[128], out_b[64], keys_r[128], out_r[64];
        rng_fill(keys, 128); rng_fill(out, 64);
        memcpy(keys_b, keys, 128); memcpy(out_b, out, 64);
        memcpy(keys_r, keys, 128); memcpy(out_r, out, 64);
        int64_t ct_eq = (r % 3 == 0) ? 0 : (r % 3 == 1 ? (int64_t)(1ULL << (r % 64)) : (int64_t)(rng_u64() | 1ULL));
        uint64_t clob = 0;
        int64_t rc_ra = call_kernel_checked(fn_ra[2], keys, out, ct_eq, 0, &clob);
        int64_t rc_b  = fn_base[2](keys_b, out_b, ct_eq, 0);
        int64_t rc_r  = ref_mlkem1024_ct_select(keys_r, out_r, ct_eq, 0);
        total_calls++; if (clob) clobbers++;
        if (!guarded_check_canaries(&reg_a, keys, 128) || !guarded_check_canaries(&reg_b, out, 64)) canary_errs++;
        if (rc_ra != rc_b || rc_ra != rc_r || memcmp(out, out_b, 64) != 0 || memcmp(out, out_r, 64) != 0) mismatches++;
        else if (ct_eq != 0) neg_passed++;
    }

    for (int r = 0; r < 1500; r++) {
        int edge = r & 1;
        uint8_t *ct = guarded_place(&reg_a, 128, edge);
        uint8_t *out = guarded_place(&reg_b, 64, 1 - edge);
        uint8_t ct_b[128], out_b[64], ct_r[128], out_r[64];
        rng_fill(ct, 64); memcpy(ct + 64, ct, 64); rng_fill(out, 64);
        uint64_t zn, hc;
        if (r < 512) { zn = rng_u64() % 524168ULL; hc = rng_u64() % 76ULL; ct[64 + r/8] ^= (uint8_t)(1u << (r & 7)); }
        else if (r == 512) { zn = 524167; hc = 75; }
        else if (r == 513) { zn = 524168; hc = 75; }
        else if (r == 514) { zn = 524167; hc = 76; }
        else if (r % 3 == 0) { zn = rng_u64() % 524168ULL; hc = rng_u64() % 76ULL; }
        else if (r % 3 == 1) { zn = 524168ULL + (rng_u64() % 1000000ULL); hc = rng_u64() % 76ULL; }
        else { zn = rng_u64() % 524168ULL; hc = 76ULL + (rng_u64() % 1000ULL); }
        memcpy(ct_b, ct, 128); memcpy(out_b, out, 64);
        memcpy(ct_r, ct, 128); memcpy(out_r, out, 64);
        uint64_t clob = 0;
        int64_t rc_ra = call_kernel_checked(fn_ra[3], ct, out, (int64_t)zn, (int64_t)hc, &clob);
        int64_t rc_b  = fn_base[3](ct_b, out_b, (int64_t)zn, (int64_t)hc);
        int64_t rc_r  = ref_mldsa87_verify_gate(ct_r, out_r, (int64_t)zn, (int64_t)hc);
        total_calls++; if (clob) clobbers++;
        if (!guarded_check_canaries(&reg_a, ct, 128) || !guarded_check_canaries(&reg_b, out, 64)) canary_errs++;
        if (rc_ra != rc_b || rc_ra != rc_r || memcmp(out, out_b, 64) != 0 || memcmp(out, out_r, 64) != 0) mismatches++;
        else if (rc_ra == -55) neg_passed++;
    }

    printf("FUZZ total_calls=%" PRIu64 " mismatches=%" PRIu64 " clobbers=%" PRIu64 " canary_errs=%" PRIu64 " neg_passed=%" PRIu64 "\n",
           total_calls, mismatches, clobbers, canary_errs, neg_passed);
    if (mismatches || clobbers || canary_errs) return 1;

    /* Pinned CPU 2 interleaved warm-cache before/after Zen 5 timing */
    const int SAMPLES = 25;
    const int iters[4] = { 1000, 100000, 100000, 100000 };
    uint8_t buf_a[128] __attribute__((aligned(64)));
    uint8_t buf_b[1024] __attribute__((aligned(64)));
    rng_fill(buf_a, 128); rng_fill(buf_b, 1024);
    memcpy(buf_a + 16, buf_a, 16);
    memcpy(buf_a + 64, buf_a, 64);
    int64_t a2[4] = { 1, 0, 0, 12345 }, a3[4] = { 1024, 0, 0, 42 };
    volatile int64_t sink = 0;
    for (int k = 0; k < 4; k++) {
        double sb[SAMPLES], sr[SAMPLES], sref[SAMPLES];
        for (int w = 0; w < 200; w++) {
            sink ^= fn_base[k](buf_a, buf_b, a2[k], a3[k]);
            sink ^= fn_ra[k](buf_a, buf_b, a2[k], a3[k]);
            sink ^= fn_ref[k](buf_a, buf_b, a2[k], a3[k]);
        }
        for (int s = 0; s < SAMPLES; s++) {
            uint64_t t0, t1; int n = iters[k];
            t0 = now_ns(); for (int i = 0; i < n; i++) sink ^= fn_base[k](buf_a, buf_b, a2[k], a3[k]); t1 = now_ns();
            sb[s] = (double)(t1 - t0) / (double)n;
            t0 = now_ns(); for (int i = 0; i < n; i++) sink ^= fn_ra[k](buf_a, buf_b, a2[k], a3[k]); t1 = now_ns();
            sr[s] = (double)(t1 - t0) / (double)n;
            t0 = now_ns(); for (int i = 0; i < n; i++) sink ^= fn_ref[k](buf_a, buf_b, a2[k], a3[k]); t1 = now_ns();
            sref[s] = (double)(t1 - t0) / (double)n;
        }
        double mb = median(sb, SAMPLES), mr = median(sr, SAMPLES), mo2 = median(sref, SAMPLES);
        printf("BENCH kernel=%s base_ns=%.2f ra_ns=%.2f speedup=%.2fx o2_ns=%.2f ra_vs_o2=%.2fx\n",
               names[k], mb, mr, mb / mr, mo2, mr / mo2);
    }
    if (sink == INT64_MIN) { fputc('\n', stderr); }
    return 0;
}
"#;

#[test]
fn test_live_zen5_prot_none_fuzz_and_before_after_parity() {
    let root = repo_root();
    let proof_src = fs::read_to_string(
        root.join("verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean"),
    )
    .expect("read NobleCryptoRegAllocByteProof.lean");

    let tmp = PrivateTempDir::create("zen5-crypto-ra");
    for spec in &KERNEL_SPECS {
        let ra_bytes = extract_lean_byte_chunks(&proof_src, spec.regalloc_chunks_ident);
        assert_eq!(ra_bytes.len(), spec.regalloc_bytes_len);
        fs::write(tmp.path().join(format!("ra_{}.bin", spec.name)), &ra_bytes)
            .expect("write ra bin");

        let base_src = fs::read_to_string(root.join(spec.baseline_proof_rel_path))
            .expect("read baseline proof");
        let base_bytes = extract_lean_byte_chunks(&base_src, spec.baseline_chunks_ident);
        assert_eq!(base_bytes.len(), spec.baseline_bytes_len);
        fs::write(tmp.path().join(format!("base_{}.bin", spec.name)), &base_bytes)
            .expect("write baseline bin");
    }

    let c_path = tmp.path().join("zen5_fuzz_bench.c");
    let exe_path = tmp.path().join("zen5_fuzz_bench");
    fs::write(&c_path, ZEN5_FUZZ_AND_BENCH_C).expect("write C fuzz harness");

    let cc = find_working_c_compiler(tmp.path());
    let compile = Command::new(&cc)
        .args([
            "-std=c99",
            "-O2",
            "-Wall",
            "-Wextra",
            "-Werror",
            &c_path.display().to_string(),
            "-o",
            &exe_path.display().to_string(),
        ])
        .output()
        .expect("invoke clang");
    assert!(
        compile.status.success(),
        "clang compile failed:\n{}",
        String::from_utf8_lossy(&compile.stderr)
    );

    let run = Command::new(&exe_path)
        .arg(tmp.path())
        .output()
        .expect("execute live Zen 5 PROT_NONE fuzz harness");
    let stdout = String::from_utf8_lossy(&run.stdout);
    let stderr = String::from_utf8_lossy(&run.stderr);
    assert!(
        run.status.success(),
        "live Zen 5 fuzz harness failed (exit={:?}):\nSTDOUT:\n{stdout}\nSTDERR:\n{stderr}",
        run.status.code()
    );
    eprintln!("{stdout}");

    let fuzz_line = stdout
        .lines()
        .find(|l| l.starts_with("FUZZ "))
        .expect("missing FUZZ summary line");
    assert!(
        fuzz_line.contains("total_calls=6003")
            && fuzz_line.contains("mismatches=0")
            && fuzz_line.contains("clobbers=0")
            && fuzz_line.contains("canary_errs=0"),
        "unexpected FUZZ summary: {fuzz_line}"
    );
    let bench_lines: Vec<&str> = stdout.lines().filter(|l| l.starts_with("BENCH ")).collect();
    assert_eq!(bench_lines.len(), 4, "expected 4 BENCH lines, got {bench_lines:?}");
}

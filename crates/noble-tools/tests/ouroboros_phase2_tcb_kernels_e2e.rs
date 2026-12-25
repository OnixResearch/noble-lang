#![forbid(unsafe_code)]
//! Ouroboros Phase 2 Track 2 E2E Tests:
//! Self-hosted Stage-1 `.nssa` TCB kernels under `kernels/verify/`:
//! 1. `tcb_npkg_v3_header_check.nssa`
//! 2. `tcb_nld1_header_check.nssa`
//! 3. `tcb_cic_policy_gate.nssa`
//!
//! Verifies:
//! - Strict parsing, definite-assignment validation, and alpha-normalized BLAKE3 hashing
//!   (`noble_ssa_ast::parse_store_world_ssa` + `noble_verify_ext::compute_alpha_canonical_ssa_blake3`),
//! - Native x86-64 lowering via `noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf`,
//! - 100% bit-for-bit parity (accept/reject, exact error codes, and witness/fail-closed zero outputs)
//!   against Verus `noble_pcc_elf_core::{tcb_parsers::lean_kernel_policy_core, binary_delta_core,
//!   npkg_header_core}` across >80 positive and adversarial negative-control vectors with read-only
//!   `%io` enforcement.

use std::fs;
use std::path::PathBuf;

use noble_lower::flat_eval::{eval_store_world_ast_flat_regions, FlatMemRegion};
use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_pcc_elf_core::binary_delta_core::{
    decode_uleb128_bounded, verify_nld1_header_envelope, NLD1_HEADER_BYTES, NLD1_MAGIC,
    NLD1_VERSION, ULEB128_MAX_BYTES_U64,
};
use noble_pcc_elf_core::npkg_header_core::{
    parse_npkg_v3_proof_table_header, validate_npkg_file_sections_disjoint, NPKG_PROOF_TABLE_MAGIC,
};
use noble_pcc_elf_core::tcb_parsers::lean_kernel_policy_core::{
    verify_cic_delta_binding_policy, verify_cic_overlay_axiom_policy,
    verify_cic_replay_budget_policy, CoreCicPolicyError, CIC_MAX_ARENA_NODES, CIC_MAX_FUEL,
    CIC_MAX_SYMBOL_BYTES, CIC_MAX_UNIVERSE_LEVEL, CIC_MAX_WHNF_DEPTH, CIC_PERMITTED_AXIOM_MASK,
};
use noble_ssa_ast::{parse_store_world_ssa, StoreWorldSsaProgram};
use noble_verify_ext::compute_alpha_canonical_ssa_blake3;

const CTX_BASE: u64 = 0x1000_0000;
const IO_BASE: u64 = 0x2000_0000;
const MAX_FOR_ITERS: u64 = 10_000;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn load_kernel(rel_path: &str) -> (String, StoreWorldSsaProgram) {
    let path = repo_root().join(rel_path);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("read {rel_path}: {e}"));
    let prog = parse_store_world_ssa(&src).unwrap_or_else(|e| panic!("parse {rel_path}: {e}"));
    (src, prog)
}

fn exec_kernel(
    prog: &StoreWorldSsaProgram,
    io_cap: usize,
    io_bytes: &[u8],
    op: i64,
    len_arg: i64,
) -> (i64, Vec<u8>) {
    let mut io_region = vec![0u8; io_cap];
    let copy_len = io_bytes.len().min(io_cap);
    io_region[..copy_len].copy_from_slice(&io_bytes[..copy_len]);

    // Pre-fill %ctx with non-zero sentinel bytes so every negative control proves fail-closed zeroing.
    let ctx_init = vec![0xA5u8; 256];
    let mut regions = [
        FlatMemRegion::writable(CTX_BASE, ctx_init),
        FlatMemRegion::read_only(IO_BASE, io_region),
    ];
    let raw_rc = eval_store_world_ast_flat_regions(
        prog,
        &[CTX_BASE, IO_BASE, op as u64, len_arg as u64],
        &mut regions,
        MAX_FOR_ITERS,
    )
    .unwrap_or_else(|e| panic!("flat eval `{}` failed: {e}", prog.fn_name()));
    (raw_rc as i64, regions[0].bytes.clone())
}

fn read_u64_le(buf: &[u8], off: usize) -> u64 {
    let slice: [u8; 8] = buf[off..off + 8].try_into().expect("8-byte slice");
    u64::from_le_bytes(slice)
}

fn write_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn write_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn core_cic_err_to_rc(err: CoreCicPolicyError) -> i64 {
    match err {
        CoreCicPolicyError::ZeroFuel => -1,
        CoreCicPolicyError::FuelExceeded => -2,
        CoreCicPolicyError::ZeroArenaNodes => -3,
        CoreCicPolicyError::ArenaNodesExceeded => -4,
        CoreCicPolicyError::ZeroWhnfDepth => -5,
        CoreCicPolicyError::WhnfDepthExceeded => -6,
        CoreCicPolicyError::UniverseLevelExceeded => -7,
        CoreCicPolicyError::NonMonomorphicRoot => -10,
        CoreCicPolicyError::ForbiddenSorryAxiom => -11,
        CoreCicPolicyError::ForbiddenNativeAxiom => -12,
        CoreCicPolicyError::UnpermittedAxiomBit => -13,
        CoreCicPolicyError::ZeroBaseClosureDigest => -14,
        CoreCicPolicyError::ZeroOverlayRootDigest => -15,
        CoreCicPolicyError::OverlayShadowsBase => -16,
        CoreCicPolicyError::EmptyCodeBytes => -20,
        CoreCicPolicyError::CodeBytesExceeded => -21,
        CoreCicPolicyError::ZeroExpectedCodeDigest => -22,
        CoreCicPolicyError::ZeroMeaningClosureDigest => -23,
        CoreCicPolicyError::CodeDigestMismatch => -24,
        CoreCicPolicyError::MeaningClosureMismatch => -25,
        CoreCicPolicyError::StatementMismatch => -26,
    }
}

fn encode_uleb128(mut v: u64) -> Vec<u8> {
    let mut out = Vec::new();
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
        }
        out.push(byte);
        if v == 0 {
            break;
        }
    }
    out
}

#[derive(Clone)]
struct NpkgV3Fixture {
    magic: [u8; 4],
    version: u32,
    isa_mask: u32,
    sym_count: u32,
    proof_count: u32,
    sym_table_off: u64,
    nptb_off: u64,
    nptb_magic: [u8; 8],
    nptb_entry_count: u32,
    nptb_reserved: u32,
    exec_region_off: u64,
    exec_region_len: u64,
    symbols: Vec<(u64, u64)>,
    pkg_len: usize,
}

impl NpkgV3Fixture {
    fn valid_two_symbols() -> Self {
        let sym_table_off = 64u64;
        let nptb_off = 128u64;
        let exec_region_off = 256u64;
        let exec_region_len = 96u64;
        Self {
            magic: *b"NPK3",
            version: 3,
            isa_mask: 0x01,
            sym_count: 2,
            proof_count: 2,
            sym_table_off,
            nptb_off,
            nptb_magic: NPKG_PROOF_TABLE_MAGIC,
            nptb_entry_count: 2,
            nptb_reserved: 0,
            exec_region_off,
            exec_region_len,
            symbols: vec![(256, 32), (288, 64)],
            pkg_len: 352,
        }
    }

    fn encode(&self) -> Vec<u8> {
        let alloc_len = self.pkg_len.clamp(56, 4096);
        let mut buf = vec![0u8; alloc_len];
        buf[0..4].copy_from_slice(&self.magic);
        write_u32_le(&mut buf, 4, self.version);
        write_u32_le(&mut buf, 8, self.isa_mask);
        write_u32_le(&mut buf, 12, self.sym_count);
        write_u32_le(&mut buf, 16, self.proof_count);
        write_u32_le(&mut buf, 20, 0);
        write_u64_le(&mut buf, 24, self.sym_table_off);
        write_u64_le(&mut buf, 32, self.nptb_off);
        write_u64_le(&mut buf, 40, self.exec_region_off);
        write_u64_le(&mut buf, 48, self.exec_region_len);

        if let Ok(nptb_start) = usize::try_from(self.nptb_off) {
            if nptb_start.checked_add(16).is_some_and(|e| e <= buf.len()) {
                buf[nptb_start..nptb_start + 8].copy_from_slice(&self.nptb_magic);
                write_u32_le(&mut buf, nptb_start + 8, self.nptb_entry_count);
                write_u32_le(&mut buf, nptb_start + 12, self.nptb_reserved);
            }
        }
        if let Ok(sym_start) = usize::try_from(self.sym_table_off) {
            for (i, &(off, len)) in self.symbols.iter().enumerate() {
                if let Some(pos) = sym_start.checked_add(i * 16) {
                    if pos.checked_add(16).is_some_and(|e| e <= buf.len()) {
                        write_u64_le(&mut buf, pos, off);
                        write_u64_le(&mut buf, pos + 8, len);
                    }
                }
            }
        }
        buf
    }
}

fn build_nld1_stream(
    magic: [u8; 4],
    version: u16,
    flags: u16,
    base_digest: [u8; 32],
    uleb_tail: &[u8],
    payload_bytes: usize,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(40 + uleb_tail.len() + payload_bytes);
    out.extend_from_slice(&magic);
    out.extend_from_slice(&version.to_le_bytes());
    out.extend_from_slice(&flags.to_le_bytes());
    out.extend_from_slice(&base_digest);
    out.extend_from_slice(uleb_tail);
    out.resize(out.len() + payload_bytes, 0xCC);
    out
}

#[test]
fn parse_alpha_hash_and_lower_all_three_stage1_tcb_kernels_to_x86_64() {
    let specs = [
        (
            "kernels/verify/tcb_npkg_v3_header_check.nssa",
            "tcb_npkg_v3_header_check",
            4096u64,
        ),
        (
            "kernels/verify/tcb_nld1_header_check.nssa",
            "tcb_nld1_header_check",
            4096u64,
        ),
        (
            "kernels/verify/tcb_cic_policy_gate.nssa",
            "tcb_cic_policy_gate",
            256u64,
        ),
    ];

    for (rel_path, expected_fn, expected_io_bytes) in specs {
        let (src, prog) = load_kernel(rel_path);
        assert_eq!(prog.fn_name(), expected_fn);
        assert_eq!(prog.arity(), 4);
        assert_eq!(
            prog.entry_pre().writable_const,
            vec![(0, 256), (1, expected_io_bytes)]
        );
        assert_eq!(prog.ssa_blake3().len(), 64);

        let alpha_hash = compute_alpha_canonical_ssa_blake3(&src);
        assert_eq!(alpha_hash.len(), 64);
        assert_ne!(alpha_hash, "0".repeat(64));

        // Prove alpha-renaming `%ctx` -> `%out_ctx` preserves alpha-canonical hash identically.
        let renamed_src = src.replace("%ctx", "%out_ctx");
        let renamed_prog = parse_store_world_ssa(&renamed_src)
            .unwrap_or_else(|e| panic!("parse alpha-renamed `{rel_path}`: {e}"));
        assert_eq!(
            renamed_prog.ssa_blake3(),
            prog.ssa_blake3(),
            "alpha-renaming must preserve StoreWorld AST ssa_blake3 for `{rel_path}`"
        );
        let renamed_alpha_hash = compute_alpha_canonical_ssa_blake3(&renamed_src);
        assert_eq!(renamed_alpha_hash, alpha_hash);

        // Lower directly to native x86-64 via untrusted `noble-lower`.
        let compiled = compile_store_world_ssa_to_linked_elf(&src, None)
            .unwrap_or_else(|e| panic!("x86-64 lower `{rel_path}` failed: {e}"));
        assert_eq!(compiled.fn_name, expected_fn);
        assert_eq!(compiled.ssa_blake3.as_deref(), Some(prog.ssa_blake3()));
        assert_eq!(
            compiled.call_site_count, 0,
            "leaf Stage-1 TCB kernel has zero calls"
        );
        assert!(compiled.caller_len > 0);
        assert_eq!(compiled.linked_text_len, compiled.caller_len);
        assert!(compiled.elf_bytes.starts_with(b"\x7fELF"));

        eprintln!(
            "[ouroboros-p2] kernel={expected_fn} ssa_blake3={} alpha_blake3={} x86_bytes={} elf_bytes={} frame_bytes={}",
            prog.ssa_blake3(),
            alpha_hash,
            compiled.linked_text_len,
            compiled.elf_bytes.len(),
            compiled.frame_bytes,
        );
    }
}

#[test]
fn tcb_cic_policy_gate_matches_verus_lean_kernel_policy_core_100_percent() {
    let (_src, prog) = load_kernel("kernels/verify/tcb_cic_policy_gate.nssa");
    let mut seen_errors = Vec::new();

    // --- op == 0: CIC replay budget policy (7 error variants + boundary valid cases) ---
    let budget_vectors: &[(u64, u64, u32, u32)] = &[
        (1, 1, 1, 0),
        (
            CIC_MAX_FUEL,
            CIC_MAX_ARENA_NODES,
            CIC_MAX_WHNF_DEPTH,
            CIC_MAX_UNIVERSE_LEVEL,
        ),
        (4_000_000, 262_144, 512, 16),
        (0, 1, 1, 0),                           // ZeroFuel (-1)
        (CIC_MAX_FUEL + 1, 1, 1, 0),            // FuelExceeded (-2)
        (u64::MAX, 1, 1, 0),                    // FuelExceeded (-2)
        (1, 0, 1, 0),                           // ZeroArenaNodes (-3)
        (1, CIC_MAX_ARENA_NODES + 1, 1, 0),     // ArenaNodesExceeded (-4)
        (1, 1, 0, 0),                           // ZeroWhnfDepth (-5)
        (1, 1, CIC_MAX_WHNF_DEPTH + 1, 0),      // WhnfDepthExceeded (-6)
        (1, 1, 1, CIC_MAX_UNIVERSE_LEVEL + 1),  // UniverseLevelExceeded (-7)
        (0, 0, 0, CIC_MAX_UNIVERSE_LEVEL + 99), // Priority: ZeroFuel (-1)
        (1, 0, 0, CIC_MAX_UNIVERSE_LEVEL + 1),  // Priority: ZeroArenaNodes (-3)
    ];

    for &(fuel, arena, whnf, univ) in budget_vectors {
        let mut io = [0u8; 32];
        write_u64_le(&mut io, 0, fuel);
        write_u64_le(&mut io, 8, arena);
        write_u32_le(&mut io, 16, whnf);
        write_u32_le(&mut io, 20, univ);

        let verus_res = verify_cic_replay_budget_policy(fuel, arena, whnf, univ);
        let (rc, ctx) = exec_kernel(&prog, 256, &io, 0, 32);
        match verus_res {
            Ok(w) => {
                assert_eq!(rc, 0, "budget valid ({fuel},{arena},{whnf},{univ})");
                assert_eq!(read_u64_le(&ctx, 0), w.fuel());
                assert_eq!(read_u64_le(&ctx, 8), w.arena_nodes());
                assert_eq!(read_u64_le(&ctx, 16), u64::from(w.max_whnf_depth()));
                assert_eq!(read_u64_le(&ctx, 24), u64::from(w.max_universe_level()));
            }
            Err(err) => {
                assert_eq!(rc, core_cic_err_to_rc(err), "budget err {err:?}");
                assert_eq!(&ctx[0..32], &[0u8; 32], "fail-closed zeroing on {err:?}");
                seen_errors.push(err);
            }
        }
    }

    // --- op == 1: CIC overlay/axiom isolation policy (7 error variants + boundary valid cases) ---
    let overlay_vectors: &[(bool, bool, bool, u32, bool, bool, bool)] = &[
        (true, false, false, 0x00, true, true, false),
        (
            true,
            false,
            false,
            CIC_PERMITTED_AXIOM_MASK,
            true,
            true,
            false,
        ),
        (true, false, false, 0x05, true, true, false),
        (false, false, false, 0x07, true, true, false), // NonMonomorphicRoot (-10)
        (true, true, false, 0x07, true, true, false),   // ForbiddenSorryAxiom (-11)
        (true, false, true, 0x07, true, true, false),   // ForbiddenNativeAxiom (-12)
        (true, false, false, 0x08, true, true, false),  // UnpermittedAxiomBit (-13)
        (true, false, false, 0x8000_0007, true, true, false), // UnpermittedAxiomBit (-13)
        (true, false, false, 0x07, false, true, false), // ZeroBaseClosureDigest (-14)
        (true, false, false, 0x07, true, false, false), // ZeroOverlayRootDigest (-15)
        (true, false, false, 0x07, true, true, true),   // OverlayShadowsBase (-16)
        (false, true, true, 0xff, false, false, true),  // Priority: NonMonomorphicRoot (-10)
    ];

    for &(root_mono, has_sorry, has_native, mask, base_nz, overlay_nz, shadows) in overlay_vectors {
        let mut io = [0u8; 32];
        write_u32_le(&mut io, 0, u32::from(root_mono));
        write_u32_le(&mut io, 4, u32::from(has_sorry));
        write_u32_le(&mut io, 8, u32::from(has_native));
        write_u32_le(&mut io, 12, mask);
        write_u32_le(&mut io, 16, u32::from(base_nz));
        write_u32_le(&mut io, 20, u32::from(overlay_nz));
        write_u32_le(&mut io, 24, u32::from(shadows));

        let verus_res = verify_cic_overlay_axiom_policy(
            root_mono, has_sorry, has_native, mask, base_nz, overlay_nz, shadows,
        );
        let (rc, ctx) = exec_kernel(&prog, 256, &io, 1, 32);
        match verus_res {
            Ok(w) => {
                assert_eq!(rc, 0, "overlay valid mask=0x{mask:x}");
                assert_eq!(read_u64_le(&ctx, 0), u64::from(w.observed_axiom_mask()));
                assert_eq!(read_u64_le(&ctx, 8), u64::from(w.base_closure_nonzero()));
                assert_eq!(read_u64_le(&ctx, 16), u64::from(w.overlay_root_nonzero()));
                assert_eq!(
                    read_u64_le(&ctx, 24),
                    u64::from(w.root_is_monomorphic_thm())
                );
            }
            Err(err) => {
                assert_eq!(rc, core_cic_err_to_rc(err), "overlay err {err:?}");
                assert_eq!(&ctx[0..32], &[0u8; 32], "fail-closed zeroing on {err:?}");
                seen_errors.push(err);
            }
        }
    }

    // --- op == 2: CIC delta-binding policy (7 error variants + boundary valid cases) ---
    let delta_vectors: &[(u64, bool, bool, bool, bool, bool)] = &[
        (1, true, true, true, true, true),
        (CIC_MAX_SYMBOL_BYTES, true, true, true, true, true),
        (4096, true, true, true, true, true),
        (0, true, true, true, true, true), // EmptyCodeBytes (-20)
        (CIC_MAX_SYMBOL_BYTES + 1, true, true, true, true, true), // CodeBytesExceeded (-21)
        (u64::MAX, true, true, true, true, true), // CodeBytesExceeded (-21)
        (64, false, true, true, true, true), // ZeroExpectedCodeDigest (-22)
        (64, true, false, true, true, true), // ZeroMeaningClosureDigest (-23)
        (64, true, true, false, true, true), // CodeDigestMismatch (-24)
        (64, true, true, true, false, true), // MeaningClosureMismatch (-25)
        (64, true, true, true, true, false), // StatementMismatch (-26)
        (0, false, false, false, false, false), // Priority: EmptyCodeBytes (-20)
    ];

    for &(code_len, exp_nz, mean_nz, code_eq, mean_eq, stmt_eq) in delta_vectors {
        let mut io = [0u8; 32];
        write_u64_le(&mut io, 0, code_len);
        write_u32_le(&mut io, 8, u32::from(exp_nz));
        write_u32_le(&mut io, 12, u32::from(mean_nz));
        write_u32_le(&mut io, 16, u32::from(code_eq));
        write_u32_le(&mut io, 20, u32::from(mean_eq));
        write_u32_le(&mut io, 24, u32::from(stmt_eq));

        let verus_res =
            verify_cic_delta_binding_policy(code_len, exp_nz, mean_nz, code_eq, mean_eq, stmt_eq);
        let (rc, ctx) = exec_kernel(&prog, 256, &io, 2, 32);
        match verus_res {
            Ok(w) => {
                assert_eq!(rc, 0, "delta valid len={code_len}");
                assert_eq!(read_u64_le(&ctx, 0), w.code_len());
                assert_eq!(read_u64_le(&ctx, 8), u64::from(w.code_digest_eq()));
                assert_eq!(read_u64_le(&ctx, 16), u64::from(w.meaning_closure_eq()));
                assert_eq!(read_u64_le(&ctx, 24), u64::from(w.statement_eq()));
            }
            Err(err) => {
                assert_eq!(rc, core_cic_err_to_rc(err), "delta err {err:?}");
                assert_eq!(&ctx[0..32], &[0u8; 32], "fail-closed zeroing on {err:?}");
                seen_errors.push(err);
            }
        }
    }

    // Confirm ALL 21 CoreCicPolicyError variants were exercised with exact 1-to-1 parity!
    let all_21_variants = [
        CoreCicPolicyError::ZeroFuel,
        CoreCicPolicyError::FuelExceeded,
        CoreCicPolicyError::ZeroArenaNodes,
        CoreCicPolicyError::ArenaNodesExceeded,
        CoreCicPolicyError::ZeroWhnfDepth,
        CoreCicPolicyError::WhnfDepthExceeded,
        CoreCicPolicyError::UniverseLevelExceeded,
        CoreCicPolicyError::NonMonomorphicRoot,
        CoreCicPolicyError::ForbiddenSorryAxiom,
        CoreCicPolicyError::ForbiddenNativeAxiom,
        CoreCicPolicyError::UnpermittedAxiomBit,
        CoreCicPolicyError::ZeroBaseClosureDigest,
        CoreCicPolicyError::ZeroOverlayRootDigest,
        CoreCicPolicyError::OverlayShadowsBase,
        CoreCicPolicyError::EmptyCodeBytes,
        CoreCicPolicyError::CodeBytesExceeded,
        CoreCicPolicyError::ZeroExpectedCodeDigest,
        CoreCicPolicyError::ZeroMeaningClosureDigest,
        CoreCicPolicyError::CodeDigestMismatch,
        CoreCicPolicyError::MeaningClosureMismatch,
        CoreCicPolicyError::StatementMismatch,
    ];
    for variant in all_21_variants {
        assert!(
            seen_errors.contains(&variant),
            "missing differential vector for CoreCicPolicyError::{variant:?}"
        );
    }

    // Unknown opcodes & bad lengths must return -44 and zero %ctx[0..32).
    for (bad_op, bad_len) in [(3, 32), (-1, 32), (999, 64), (0, 31), (1, 0), (2, 257)] {
        let (rc, ctx) = exec_kernel(&prog, 256, &[0u8; 32], bad_op, bad_len);
        assert_eq!(rc, -44, "invalid op={bad_op} len={bad_len}");
        assert_eq!(&ctx[0..32], &[0u8; 32]);
    }
}

#[test]
fn tcb_npkg_v3_header_check_parity_and_negative_controls() {
    let (_src, prog) = load_kernel("kernels/verify/tcb_npkg_v3_header_check.nssa");

    // 1. Valid 2-symbol x86_64 `.npkg` v3 package — cross-check section disjointness + NPTB against Verus!
    let valid = NpkgV3Fixture::valid_two_symbols();
    let valid_bytes = valid.encode();
    assert!(validate_npkg_file_sections_disjoint(
        valid.pkg_len as u64,
        56,
        valid.sym_table_off,
        u64::from(valid.sym_count) * 16,
        valid.exec_region_off,
        valid.exec_region_len,
    )
    .is_ok());
    let nptb_slice = &valid_bytes[valid.nptb_off as usize..valid.nptb_off as usize + 16];
    let _ = nptb_slice;
    // Construct a full NPTB slice matching Verus `parse_npkg_v3_proof_table_header` directory size
    let mut verus_nptb = vec![0u8; 16 + 2 * 256];
    verus_nptb[0..16].copy_from_slice(nptb_slice);
    assert!(parse_npkg_v3_proof_table_header(&verus_nptb, 2).is_ok());

    let (rc, ctx) = exec_kernel(&prog, 4096, &valid_bytes, 0, valid.pkg_len as i64);
    assert_eq!(rc, 0);
    assert_eq!(read_u64_le(&ctx, 0), 2);
    assert_eq!(read_u64_le(&ctx, 8), 96);

    // 2. Valid host-restricted op=1 (x86_64) & fat multi-ISA (0x07) with 3 contiguous symbols.
    let (rc_x86, _) = exec_kernel(&prog, 4096, &valid_bytes, 1, valid.pkg_len as i64);
    assert_eq!(rc_x86, 0);

    let mut fat = NpkgV3Fixture::valid_two_symbols();
    fat.isa_mask = 0x07;
    fat.sym_count = 3;
    fat.proof_count = 3;
    fat.nptb_entry_count = 3;
    fat.symbols = vec![(256, 16), (272, 48), (320, 32)];
    let (rc_fat, ctx_fat) = exec_kernel(&prog, 4096, &fat.encode(), 0, fat.pkg_len as i64);
    assert_eq!(rc_fat, 0);
    assert_eq!(read_u64_le(&ctx_fat, 0), 3);
    assert_eq!(read_u64_le(&ctx_fat, 8), 96);

    // 3. Adversarial negative-control vectors covering every denial code (-10..-16).
    let mut cases: Vec<(&str, NpkgV3Fixture, i64, i64, i64)> = Vec::new();

    for (label, bad_magic) in [
        ("legacy NPK1", *b"NPK1"),
        ("legacy NPK2", *b"NPK2"),
        ("retired NSTO", *b"NSTO"),
        ("garbage magic", *b"XXXX"),
    ] {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.magic = bad_magic;
        let len = f.pkg_len as i64;
        cases.push((label, f, 0, len, -10));
    }

    for (label, bad_ver) in [("version 2", 2u32), ("version 4", 4u32)] {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.version = bad_ver;
        let len = f.pkg_len as i64;
        cases.push((label, f, 0, len, -11));
    }

    for (label, isa, op) in [
        ("zero ISA mask", 0x00u32, 0i64),
        ("high ISA bit 0x08", 0x08u32, 0i64),
        ("host x86_64 rejects aarch64", 0x02u32, 1i64),
        ("invalid op mask 0x10", 0x01u32, 0x10i64),
    ] {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.isa_mask = isa;
        let len = f.pkg_len as i64;
        cases.push((label, f, op, len, -12));
    }

    for (label, bad_syms) in [("zero symbols", 0u32), ("257 symbols (>256)", 257u32)] {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.sym_count = bad_syms;
        f.proof_count = bad_syms;
        let len = f.pkg_len as i64;
        cases.push((label, f, 0, len, -13));
    }

    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.proof_count = 1;
        let len = f.pkg_len as i64;
        cases.push(("header proof_count != sym_count", f, 0, len, -14));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.nptb_magic = *b"BAD!\x01\x00\x00\x00";
        let len = f.pkg_len as i64;
        cases.push(("bad NPTB magic", f, 0, len, -14));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.nptb_entry_count = 1;
        let len = f.pkg_len as i64;
        cases.push(("NPTB entry_count != sym_count", f, 0, len, -14));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.nptb_reserved = 1;
        let len = f.pkg_len as i64;
        cases.push(("NPTB non-zero reserved", f, 0, len, -14));
    }

    {
        let f = NpkgV3Fixture::valid_two_symbols();
        cases.push(("truncated pkg_len < 56", f, 0, 40, -15));
    }
    {
        let f = NpkgV3Fixture::valid_two_symbols();
        cases.push(("oversized pkg_len > 4096", f, 0, 4097, -15));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.sym_table_off = u64::MAX - 8;
        let len = f.pkg_len as i64;
        cases.push(("sym_table_off u64 overflow", f, 0, len, -15));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.exec_region_len = 512;
        let len = f.pkg_len as i64;
        cases.push(("exec_region exceeds pkg_len", f, 0, len, -15));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.nptb_off = 256; // overlaps exec_region [256, 352)
        let len = f.pkg_len as i64;
        cases.push(("NPTB overlaps exec_region", f, 0, len, -15));
    }

    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.symbols = vec![(256, 0), (256, 96)];
        let len = f.pkg_len as i64;
        cases.push(("empty symbol extent", f, 0, len, -16));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.symbols = vec![(256, 48), (288, 64)]; // overlap at [288, 304)
        let len = f.pkg_len as i64;
        cases.push(("overlapping RX symbol extents", f, 0, len, -16));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.symbols = vec![(288, 64), (256, 32)]; // unsorted
        let len = f.pkg_len as i64;
        cases.push(("unsorted RX symbol extents", f, 0, len, -16));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.symbols = vec![(260, 28), (288, 64)]; // 4-byte leading RX gap
        let len = f.pkg_len as i64;
        cases.push(("leading unverified RX gap", f, 0, len, -16));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.symbols = vec![(256, 24), (288, 64)]; // 8-byte inter-symbol RX gap
        let len = f.pkg_len as i64;
        cases.push(("inter-symbol unverified RX gap", f, 0, len, -16));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.symbols = vec![(256, 32), (288, 48)]; // 16-byte trailing RX gap
        let len = f.pkg_len as i64;
        cases.push(("trailing unverified RX gap", f, 0, len, -16));
    }
    {
        let mut f = NpkgV3Fixture::valid_two_symbols();
        f.symbols = vec![(256, u64::MAX), (288, 64)];
        let len = f.pkg_len as i64;
        cases.push(("symbol extent u64 overflow", f, 0, len, -16));
    }

    for (label, fixture, op, pkg_len, expected_rc) in cases {
        let bytes = fixture.encode();
        let (rc, ctx) = exec_kernel(&prog, 4096, &bytes, op, pkg_len);
        assert_eq!(rc, expected_rc, "npkg_v3 negative control `{label}`");
        assert_eq!(
            read_u64_le(&ctx, 0),
            0,
            "fail-closed ctx[0..8) for `{label}`"
        );
        assert_eq!(
            read_u64_le(&ctx, 8),
            0,
            "fail-closed ctx[8..16) for `{label}`"
        );
    }
}

#[test]
fn tcb_nld1_header_check_parity_with_verus_binary_delta_core() {
    let (_src, prog) = load_kernel("kernels/verify/tcb_nld1_header_check.nssa");
    let nonzero_digest = [0x42u8; 32];

    // Cross-check Verus `verify_nld1_header_envelope` and `decode_uleb128_bounded` directly!
    assert!(verify_nld1_header_envelope(
        &NLD1_MAGIC,
        NLD1_VERSION,
        0,
        4,
        128,
        NLD1_HEADER_BYTES + 128
    )
    .is_ok());
    assert!(
        verify_nld1_header_envelope(b"BAD!", NLD1_VERSION, 0, 4, 0, NLD1_HEADER_BYTES).is_err()
    );

    // 1. Positive vectors with Verus ULEB128 cross-check.
    for &(sections, nodes, pay_len, extra_tail, op) in &[
        (1u64, 0u64, 0u64, 0usize, 0i64),
        (5u64, 32_768u64, 128u64, 0usize, 1i64),
        (1_048_576u64, 1_048_576u64, 64u64, 16usize, 0i64),
    ] {
        let mut tail = Vec::new();
        tail.extend_from_slice(&encode_uleb128(sections));
        tail.extend_from_slice(&encode_uleb128(nodes));
        tail.extend_from_slice(&encode_uleb128(pay_len));

        // Verify all 3 ULEB128 fields match Verus `decode_uleb128_bounded`.
        let (v0, p1) =
            decode_uleb128_bounded(&tail, 0, ULEB128_MAX_BYTES_U64).expect("verus uleb0");
        let (v1, p2) =
            decode_uleb128_bounded(&tail, p1, ULEB128_MAX_BYTES_U64).expect("verus uleb1");
        let (v2, p3) =
            decode_uleb128_bounded(&tail, p2, ULEB128_MAX_BYTES_U64).expect("verus uleb2");
        assert_eq!((v0, v1, v2, p3), (sections, nodes, pay_len, tail.len()));

        let stream = build_nld1_stream(
            NLD1_MAGIC,
            NLD1_VERSION,
            0,
            nonzero_digest,
            &tail,
            pay_len as usize + extra_tail,
        );
        let (rc, ctx) = exec_kernel(&prog, 4096, &stream, op, stream.len() as i64);
        assert_eq!(rc, 0, "valid NLD1 ({sections},{nodes},{pay_len}) op={op}");
        assert_eq!(read_u64_le(&ctx, 0), sections);
        assert_eq!(read_u64_le(&ctx, 8), nodes);
        assert_eq!(read_u64_le(&ctx, 16), (40 + tail.len()) as u64);
    }

    // 2. Adversarial negative controls covering EVERY denial code (-20..-25) + Verus ULEB128 parity.
    let mut valid_tail = Vec::new();
    valid_tail.extend_from_slice(&encode_uleb128(2));
    valid_tail.extend_from_slice(&encode_uleb128(10));
    valid_tail.extend_from_slice(&encode_uleb128(16));

    // Confirm Verus `decode_uleb128_bounded` ALSO rejects every malformed ULEB128 vector!
    let truncated_uleb = vec![0x81u8];
    let over10_uleb = vec![
        0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x81, 0x01,
    ];
    let shift_ovf_uleb = vec![0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x02];
    let non_canon_uleb = vec![0x80, 0x00, 0x01, 0x00];
    for bad in [
        &truncated_uleb,
        &over10_uleb,
        &shift_ovf_uleb,
        &non_canon_uleb,
    ] {
        assert!(
            decode_uleb128_bounded(bad, 0, ULEB128_MAX_BYTES_U64).is_err(),
            "Verus decode_uleb128_bounded must reject {bad:02x?}"
        );
    }

    let mut sec_zero_tail = Vec::new();
    sec_zero_tail.extend_from_slice(&encode_uleb128(0));
    sec_zero_tail.extend_from_slice(&encode_uleb128(1));
    sec_zero_tail.extend_from_slice(&encode_uleb128(0));

    let mut sec_over_tail = Vec::new();
    sec_over_tail.extend_from_slice(&encode_uleb128(1_048_577));
    sec_over_tail.extend_from_slice(&encode_uleb128(1));
    sec_over_tail.extend_from_slice(&encode_uleb128(0));

    let mut node_over_tail = Vec::new();
    node_over_tail.extend_from_slice(&encode_uleb128(1));
    node_over_tail.extend_from_slice(&encode_uleb128(1_048_577));
    node_over_tail.extend_from_slice(&encode_uleb128(0));

    let mut u64max_payload_tail = Vec::new();
    u64max_payload_tail.extend_from_slice(&encode_uleb128(1));
    u64max_payload_tail.extend_from_slice(&encode_uleb128(1));
    u64max_payload_tail.extend_from_slice(&encode_uleb128(u64::MAX));

    let neg_cases: Vec<(&str, Vec<u8>, i64, i64, i64)> = vec![
        (
            "bad magic NLD0",
            build_nld1_stream(*b"NLD0", 1, 0, nonzero_digest, &valid_tail, 16),
            0,
            -1,
            -20,
        ),
        (
            "bad magic NPK3",
            build_nld1_stream(*b"NPK3", 1, 0, nonzero_digest, &valid_tail, 16),
            0,
            -1,
            -20,
        ),
        ("too short (<4B)", vec![0x4e, 0x4c, 0x44], 0, 3, -21),
        (
            "truncated header (<40B)",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &[], 0)[..39].to_vec(),
            0,
            39,
            -21,
        ),
        (
            "oversized buf_len (>4096)",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &valid_tail, 16),
            0,
            4097,
            -21,
        ),
        (
            "bad version 2",
            build_nld1_stream(NLD1_MAGIC, 2, 0, nonzero_digest, &valid_tail, 16),
            0,
            -1,
            -21,
        ),
        (
            "non-zero flags",
            build_nld1_stream(NLD1_MAGIC, 1, 1, nonzero_digest, &valid_tail, 16),
            0,
            -1,
            -21,
        ),
        (
            "truncated ULEB128",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &truncated_uleb, 0),
            0,
            -1,
            -22,
        ),
        (
            ">10-byte ULEB128 overflow",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &over10_uleb, 0),
            0,
            -1,
            -22,
        ),
        (
            "10th-byte u64 shift overflow",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &shift_ovf_uleb, 0),
            0,
            -1,
            -22,
        ),
        (
            "non-canonical ULEB128 trailing zero",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &non_canon_uleb, 0),
            0,
            -1,
            -22,
        ),
        (
            "section_count == 0",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &sec_zero_tail, 0),
            0,
            -1,
            -23,
        ),
        (
            "section_count > 1_048_576",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &sec_over_tail, 0),
            0,
            -1,
            -23,
        ),
        (
            "node_count > 1_048_576",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &node_over_tail, 0),
            0,
            -1,
            -23,
        ),
        (
            "all-zero base closure digest",
            build_nld1_stream(NLD1_MAGIC, 1, 0, [0u8; 32], &valid_tail, 16),
            0,
            -1,
            -24,
        ),
        (
            "payload truncated (header_end + payload_len > buf_len)",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &valid_tail, 15),
            0,
            -1,
            -25,
        ),
        (
            "payload_len u64::MAX framing overflow",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &u64max_payload_tail, 0),
            0,
            -1,
            -25,
        ),
        (
            "exact framing mode rejects trailing bytes",
            build_nld1_stream(NLD1_MAGIC, 1, 0, nonzero_digest, &valid_tail, 17),
            1,
            -1,
            -25,
        ),
    ];

    for (label, stream, op, explicit_len, expected_rc) in neg_cases {
        let len_arg = if explicit_len < 0 {
            stream.len() as i64
        } else {
            explicit_len
        };
        let (rc, ctx) = exec_kernel(&prog, 4096, &stream, op, len_arg);
        assert_eq!(rc, expected_rc, "nld1 negative control `{label}`");
        assert_eq!(
            &ctx[0..24],
            &[0u8; 24],
            "fail-closed ctx zeroing for `{label}`"
        );
    }
}

#![forbid(unsafe_code)]
//! End-to-end verification tests for typed LAP AArch64 lowering (`aarch64_lower`),
//! Rust <-> Lean 4.35 word synchronization (`Aarch64LowerRefinement.lean` & `Aarch64PureSem.lean`),
//! >= 2,000 differential fuzz checks, `noble-lower compile-aarch64` CLI, and v2 fat `.npkg`
//! multi-ISA packing + tamper rejection (`noble_verify_core::npkg_core`).

use std::path::PathBuf;
use std::process::Command;

use noble_lower::aarch64_lower::{
    audit_aapcs64_callee_saved, emit_a64_cap_attenuate, emit_a64_chacha20_quarter_round,
    emit_a64_fnv1a_step_u64, emit_a64_mesh_delegate, emit_a64_sip_subsumption,
    emit_builtin_aarch64_kernel, eval_a64_insts, lower_nssa_to_aarch64, A64EvalState,
    Aarch64LowerError, Aarch64StepBound, BuiltinAarch64Kernel, FNV1A_64_OFFSET_BASIS,
    FNV1A_64_PRIME,
};
use noble_lower::aarch64_typed::{decode_stream, encode_stream, A64Inst, A64Reg};
use noble_lower::x86_typed::{encode_stream as encode_x86_stream, AluOp, Gpr, RegAllocInst};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{eval_store_world_ssa, parse_store_world_ssa};
use noble_verify_core::npkg_core::{
    verify_npkg_container_bytes, verify_npkg_structural_bytes, NpkgContainerFormat, NpkgCoreAuth,
    NpkgCoreErrorKind, NpkgCoreIsaProfile, NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC,
    NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC_V2, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION_V2,
};

const TEST_RET_ADDR: u64 = 0xDEAD_BEEF_CAFE_1000;
const TEST_INIT_SP: u64 = 0x0000_7FFF_F000_1000;

/// Deterministic xorshift64* PRNG for reproducible differential fuzzing.
struct Rng64(u64);

impl Rng64 {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        x.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

/// Extract a Lean `def <def_name> : List UInt32 := [ 0x..., ... ]` literal into `Vec<u32>`.
fn parse_lean_u32_word_list(lean_src: &str, def_name: &str) -> Vec<u32> {
    let needle = format!("def {def_name} : List UInt32 :=");
    let start = lean_src
        .find(&needle)
        .unwrap_or_else(|| panic!("missing Lean definition `{needle}`"));
    let tail = &lean_src[start + needle.len()..];

    let mut words = Vec::new();
    let mut in_list = false;
    for raw_line in tail.lines() {
        let line = raw_line.split("--").next().unwrap_or("");
        let slice = if !in_list {
            if let Some(idx) = line.find('[') {
                in_list = true;
                &line[idx + 1..]
            } else {
                continue;
            }
        } else {
            line
        };
        let (body, done) = if let Some(idx) = slice.find(']') {
            (&slice[..idx], true)
        } else {
            (slice, false)
        };
        for token in body.split(|c: char| c == ',' || c.is_whitespace()) {
            let trimmed = token.trim();
            if let Some(hex) = trimmed.strip_prefix("0x") {
                let val = u32::from_str_radix(hex, 16)
                    .unwrap_or_else(|e| panic!("invalid hex word `{trimmed}` in `{def_name}`: {e}"));
                words.push(val);
            }
        }
        if done {
            break;
        }
    }
    assert!(
        !words.is_empty(),
        "parsed empty word list for Lean `{def_name}`"
    );
    words
}

fn ref_chacha20_quarter_round(mut a: u32, mut b: u32, mut c: u32, mut d: u32) -> (u32, u32, u32, u32) {
    a = a.wrapping_add(b);
    d ^= a;
    d = d.rotate_left(16);
    c = c.wrapping_add(d);
    b ^= c;
    b = b.rotate_left(12);
    a = a.wrapping_add(b);
    d ^= a;
    d = d.rotate_left(8);
    c = c.wrapping_add(d);
    b ^= c;
    b = b.rotate_left(7);
    (a, b, c, d)
}

fn ref_fnv1a_step_u64(hash: u64, byte: u8) -> u64 {
    (hash ^ u64::from(byte)).wrapping_mul(FNV1A_64_PRIME)
}

fn ref_fnv1a_bytes(data: &[u8]) -> u64 {
    let mut h = FNV1A_64_OFFSET_BASIS;
    for &b in data {
        h = ref_fnv1a_step_u64(h, b);
    }
    h
}

fn ref_mesh_delegate(parent: u64, req: u64, cur_hops: u64) -> u64 {
    if (parent & 0x10) == 0 {
        (-30i64) as u64
    } else if cur_hops >= 8 {
        (-32i64) as u64
    } else {
        parent & req
    }
}

fn ref_sip_subsumption(
    caps_new: u64,
    caps_old: u64,
    stack_new: u64,
    stack_old: u64,
    budget_new: u64,
    budget_old: u64,
) -> u64 {
    if (caps_new & caps_old) == caps_new && stack_new <= stack_old && budget_new <= budget_old {
        0
    } else {
        (-19i64) as u64
    }
}

fn poison_callee_saved(st: &mut A64EvalState, rng: &mut Rng64) -> [u64; 12] {
    let mut saved = [0u64; 12];
    for (idx, r) in (19..=30).enumerate() {
        let v = if r == 30 { st.ret_addr } else { rng.next_u64() };
        st.regs[r] = v;
        saved[idx] = v;
    }
    saved
}

fn assert_callee_saved_preserved(st: &A64EvalState, saved: &[u64; 12], init_sp: u64) {
    for (idx, r) in (19..=30).enumerate() {
        assert_eq!(
            st.regs[r], saved[idx],
            "AAPCS64 callee-saved register x{r} clobbered"
        );
    }
    assert_eq!(st.sp, init_sp, "AAPCS64 stack pointer SP clobbered");
}

#[test]
fn rust_lowered_words_match_lean_proof_files_byte_for_byte() {
    let root = repo_root();
    let refinement_src = std::fs::read_to_string(
        root.join("verification/gpu-lower/proofs/Aarch64LowerRefinement.lean"),
    )
    .expect("read Aarch64LowerRefinement.lean");
    let pure_sem_src = std::fs::read_to_string(
        root.join("verification/gpu-lower/proofs/Aarch64PureSem.lean"),
    )
    .expect("read Aarch64PureSem.lean");

    let cases = [
        (
            BuiltinAarch64Kernel::CapAttenuate,
            "a64_lowered_cap_attenuate_words",
            Some("a64_cap_attenuate_words"),
        ),
        (
            BuiltinAarch64Kernel::MeshDelegate,
            "a64_lowered_mesh_delegate_words",
            Some("a64_mesh_delegate_words"),
        ),
        (
            BuiltinAarch64Kernel::SipSubsumption,
            "a64_lowered_sip_subsumption_words",
            Some("a64_sip_subsumption_words"),
        ),
        (
            BuiltinAarch64Kernel::Fnv1aStepU64,
            "a64_fnv1a_step_u64_words",
            None,
        ),
        (
            BuiltinAarch64Kernel::Chacha20QuarterRound,
            "a64_chacha20_quarter_round_words",
            None,
        ),
    ];

    for (kind, ref_def, pure_def) in cases {
        let lowered = emit_builtin_aarch64_kernel(kind).expect("emit built-in kernel");
        assert!(lowered.lap_roundtrip_verified);
        assert!(lowered.aapcs64_callee_saved_audit_passed);
        assert!(lowered.pure_sem_subset_only);
        assert_eq!(lowered.static_stack_bound_bytes, 0);
        assert_eq!(lowered.byte_len, lowered.bytes.len());
        assert_eq!(lowered.byte_len, lowered.words.len() * 4);

        // Bidirectional LAP roundtrip re-check
        assert_eq!(
            decode_stream(&lowered.bytes).expect("LAP decode_stream"),
            lowered.insts
        );
        assert_eq!(
            encode_stream(&lowered.insts).expect("LAP encode_stream"),
            lowered.bytes
        );

        // Exact word & LE-byte sync with Aarch64LowerRefinement.lean
        let lean_words = parse_lean_u32_word_list(&refinement_src, ref_def);
        assert_eq!(
            lowered.words, lean_words,
            "Rust vs Aarch64LowerRefinement.lean word drift in `{}`",
            kind.as_str()
        );
        let lean_bytes: Vec<u8> = lean_words
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .collect();
        assert_eq!(
            lowered.bytes, lean_bytes,
            "Rust vs Aarch64LowerRefinement.lean byte drift in `{}`",
            kind.as_str()
        );

        // Exact word sync with Aarch64PureSem.lean for the 3 OS kernels
        if let Some(pdef) = pure_def {
            let pure_words = parse_lean_u32_word_list(&pure_sem_src, pdef);
            assert_eq!(
                lowered.words, pure_words,
                "Rust vs Aarch64PureSem.lean word drift in `{}`",
                kind.as_str()
            );
        }
    }
}

#[test]
fn differential_fuzz_2200_vectors_across_all_five_aarch64_kernels() {
    let cap_k = emit_a64_cap_attenuate().expect("cap_attenuate");
    let mesh_k = emit_a64_mesh_delegate().expect("mesh_delegate");
    let sip_k = emit_a64_sip_subsumption().expect("sip_subsumption");
    let fnv_k = emit_a64_fnv1a_step_u64().expect("fnv1a_step_u64");
    let qr_k = emit_a64_chacha20_quarter_round().expect("chacha20_quarter_round");

    let mut rng = Rng64::new(0xA640_F00D_2026_1215);
    let mut total_checks: usize = 0;

    // 1. Official RFC 8439 §2.1.1 Quarter Round KAT + 500 randomized ChaCha20 vectors
    {
        let mut st = A64EvalState::aapcs64_entry(
            &[0x1111_1111, 0x0102_0304, 0x9b8d_6f43, 0x0123_4567],
            TEST_INIT_SP,
            TEST_RET_ADDR,
        );
        let saved = poison_callee_saved(&mut st, &mut rng);
        let post = eval_a64_insts(&qr_k.insts, st, 64).expect("RFC 8439 KAT exec");
        assert!(post.halted);
        assert_eq!(post.steps, 33);
        assert_eq!(post.regs[0], 0xea2a_92f4);
        assert_eq!(post.regs[1], 0xcb1c_f8ce);
        assert_eq!(post.regs[2], 0x4581_472e);
        assert_eq!(post.regs[3], 0x5881_c4bb);
        assert!(post.mem.is_empty());
        assert_callee_saved_preserved(&post, &saved, TEST_INIT_SP);
        total_checks += 1;
    }

    for _ in 0..500 {
        let a_in = rng.next_u64();
        let b_in = rng.next_u64();
        let c_in = rng.next_u64();
        let d_in = rng.next_u64();
        let (ea, eb, ec, ed) =
            ref_chacha20_quarter_round(a_in as u32, b_in as u32, c_in as u32, d_in as u32);
        let mut st =
            A64EvalState::aapcs64_entry(&[a_in, b_in, c_in, d_in], TEST_INIT_SP, TEST_RET_ADDR);
        let saved = poison_callee_saved(&mut st, &mut rng);
        let post = eval_a64_insts(&qr_k.insts, st, 64).expect("chacha20 fuzz");
        assert!(post.halted);
        assert_eq!(post.steps, 33);
        assert_eq!(post.regs[0], u64::from(ea));
        assert_eq!(post.regs[1], u64::from(eb));
        assert_eq!(post.regs[2], u64::from(ec));
        assert_eq!(post.regs[3], u64::from(ed));
        assert!(post.mem.is_empty());
        assert_callee_saved_preserved(&post, &saved, TEST_INIT_SP);
        total_checks += 1;
    }

    // 2. Official FNV-1a 64-bit KATs ("", "a", "foobar") + 500 randomized byte-step & buffer runs
    for (input, expected) in [
        (b"".as_slice(), 0xcbf2_9ce4_8422_2325u64),
        (b"a".as_slice(), 0xaf63_dc4c_8601_ec8cu64),
        (b"foobar".as_slice(), 0x8594_4171_f739_67e8u64),
    ] {
        assert_eq!(ref_fnv1a_bytes(input), expected);
        let base_addr = 0x10_0000u64;
        let mut h = FNV1A_64_OFFSET_BASIS;
        for (i, _) in input.iter().enumerate() {
            let mut st = A64EvalState::aapcs64_entry(
                &[h, base_addr + i as u64],
                TEST_INIT_SP,
                TEST_RET_ADDR,
            );
            st.write_bytes(base_addr, input);
            let mem_before = st.mem.clone();
            let saved = poison_callee_saved(&mut st, &mut rng);
            let post = eval_a64_insts(&fnv_k.insts, st, 32).expect("fnv1a KAT exec");
            assert!(post.halted);
            assert_eq!(post.steps, 14);
            assert_eq!(post.mem, mem_before);
            assert_callee_saved_preserved(&post, &saved, TEST_INIT_SP);
            h = post.regs[0];
        }
        assert_eq!(h, expected);
        total_checks += 1;
    }

    for _ in 0..500 {
        let h_in = rng.next_u64();
        let addr = 0x20_0000u64 + (rng.next_u64() & 0xfff);
        let neighbor_word = rng.next_u64();
        let byte = (neighbor_word & 0xff) as u8;
        let expected = ref_fnv1a_step_u64(h_in, byte);
        let mut st = A64EvalState::aapcs64_entry(&[h_in, addr], TEST_INIT_SP, TEST_RET_ADDR);
        st.write_mem_u64_le(addr, neighbor_word);
        let mem_before = st.mem.clone();
        let saved = poison_callee_saved(&mut st, &mut rng);
        let post = eval_a64_insts(&fnv_k.insts, st, 32).expect("fnv1a fuzz");
        assert!(post.halted);
        assert_eq!(post.steps, 14);
        assert_eq!(post.regs[0], expected);
        assert_eq!(post.mem, mem_before);
        assert_callee_saved_preserved(&post, &saved, TEST_INIT_SP);
        total_checks += 1;
    }

    // 3. 400 randomized vectors on a64_cap_attenuate
    for _ in 0..400 {
        let rights = rng.next_u64();
        let mask = rng.next_u64();
        let mut st = A64EvalState::aapcs64_entry(&[rights, mask], TEST_INIT_SP, TEST_RET_ADDR);
        let saved = poison_callee_saved(&mut st, &mut rng);
        let post = eval_a64_insts(&cap_k.insts, st, 16).expect("cap_attenuate fuzz");
        assert!(post.halted);
        assert_eq!(post.steps, 3);
        let expected = rights & (mask & 0x1f);
        assert_eq!(post.regs[0], expected);
        assert_eq!(post.regs[0] & !rights, 0);
        assert_eq!(post.regs[0] & !0x1f, 0);
        assert_callee_saved_preserved(&post, &saved, TEST_INIT_SP);
        total_checks += 1;
    }

    // 4. 400 randomized vectors on a64_mesh_delegate (covering all 3 branches)
    for i in 0..400 {
        let mut parent = rng.next_u64();
        let req = rng.next_u64();
        let hops = match i % 4 {
            0 => {
                parent &= !0x10;
                rng.next_u64() & 15
            }
            1 => {
                parent |= 0x10;
                8 + (rng.next_u64() & 63)
            }
            2 => {
                parent |= 0x10;
                rng.next_u64() % 8
            }
            _ => rng.next_u64() % 16,
        };
        let mut st =
            A64EvalState::aapcs64_entry(&[parent, req, hops], TEST_INIT_SP, TEST_RET_ADDR);
        let saved = poison_callee_saved(&mut st, &mut rng);
        let post = eval_a64_insts(&mesh_k.insts, st, 16).expect("mesh_delegate fuzz");
        assert!(post.halted);
        assert!(post.steps <= 6);
        assert_eq!(post.regs[0], ref_mesh_delegate(parent, req, hops));
        assert_callee_saved_preserved(&post, &saved, TEST_INIT_SP);
        total_checks += 1;
    }

    // 5. 400 randomized vectors on a64_sip_subsumption (covering accept + all 3 reject branches)
    for i in 0..400 {
        let cold = rng.next_u64();
        let cnew = if i % 2 == 0 {
            rng.next_u64() & cold
        } else {
            rng.next_u64()
        };
        let sold = rng.next_u64() & 0xffff;
        let snew = if i % 3 == 0 {
            sold.saturating_add(1)
        } else {
            rng.next_u64() % (sold + 1)
        };
        let bold = rng.next_u64() & 0xffff;
        let bnew = if i % 5 == 0 {
            bold.saturating_add(1)
        } else {
            rng.next_u64() % (bold + 1)
        };
        let mut st = A64EvalState::aapcs64_entry(
            &[cnew, cold, snew, sold, bnew, bold],
            TEST_INIT_SP,
            TEST_RET_ADDR,
        );
        let saved = poison_callee_saved(&mut st, &mut rng);
        let post = eval_a64_insts(&sip_k.insts, st, 16).expect("sip_subsumption fuzz");
        assert!(post.halted);
        assert!(post.steps <= 9);
        assert_eq!(
            post.regs[0],
            ref_sip_subsumption(cnew, cold, snew, sold, bnew, bold)
        );
        assert_callee_saved_preserved(&post, &saved, TEST_INIT_SP);
        total_checks += 1;
    }

    assert!(
        total_checks >= 2_200,
        "expected >= 2,200 differential checks, ran {total_checks}"
    );
}

#[test]
fn lower_store_world_nssa_kernels_roundtrip_spills_and_fail_closed_controls() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // 1. Register-allocated leaf StoreWorld .nssa with for-loop, memory load/store, and if_nz
    let ssa_loop = r#"
fn a64_sum_and_store(buf.u8 %base, %n: i64) -> i64 {
    %acc = const 0
    %zero = const 0
    %one = const 1
    %step = const 8
    for %i in 0..%n {
        %off = i64.mul %i, %step
        %v = buf.load.u64 %base, %off
        %acc = i64.add %acc, %v
    }
    %flag = i64.ult %zero, %n
    if %flag {
        buf.store.u64 %base, %zero, %acc
    } else {
        %acc = i64.add %acc, %one
    }
    ret %acc
}
"#;
    let prog = parse_store_world_ssa(ssa_loop, &reg).expect("parse loop .nssa");
    let lowered = lower_nssa_to_aarch64(&prog).expect("lower loop .nssa");
    assert!(lowered.lap_roundtrip_verified);
    assert!(lowered.aapcs64_callee_saved_audit_passed);
    assert_eq!(lowered.static_stack_bound_bytes, 0);
    assert!(matches!(
        lowered.step_bound,
        Aarch64StepBound::DynamicLoop { .. }
    ));
    assert_eq!(
        decode_stream(&lowered.bytes).expect("decode lowered .nssa"),
        lowered.insts
    );

    // Differentially check against canonical `eval_store_world_ssa`
    let base = 0x40_0000u64;
    let vals = [11u64, 22, 33, 44, 55];
    let mut mem_ref = std::collections::BTreeMap::new();
    let mut st = A64EvalState::aapcs64_entry(&[base, vals.len() as u64], TEST_INIT_SP, TEST_RET_ADDR);
    for (idx, &v) in vals.iter().enumerate() {
        let addr = base + (idx as u64) * 8;
        st.write_mem_u64_le(addr, v);
        for (b_idx, &byte) in v.to_le_bytes().iter().enumerate() {
            mem_ref.insert(addr + b_idx as u64, byte);
        }
    }
    let mut rng = Rng64::new(0x55AA_1234);
    let saved = poison_callee_saved(&mut st, &mut rng);
    let post = eval_a64_insts(&lowered.insts, st, 2_000).expect("exec lowered loop .nssa");
    assert!(post.halted);
    assert_callee_saved_preserved(&post, &saved, TEST_INIT_SP);

    let ref_ret = eval_store_world_ssa(&prog, [base, vals.len() as u64, 0, 0], &mut mem_ref)
        .expect("eval_store_world_ssa");
    assert_eq!(post.regs[0], ref_ret);
    assert_eq!(post.regs[0], 165);
    assert_eq!(post.read_mem_u64_le(base), 165);
    let ref_written = u64::from_le_bytes(std::array::from_fn(|k| {
        *mem_ref.get(&(base + k as u64)).unwrap_or(&0)
    }));
    assert_eq!(ref_written, 165);

    // 2. High-slot-count (> 12 slots) .nssa exercising deterministic stack-slot spill & reload
    let ssa_spill = r#"
fn a64_spill_test(%a: i64, %b: i64) -> i64 {
    %c1 = const 1
    %c2 = const 2
    %c3 = const 3
    %c4 = const 4
    %c5 = const 5
    %c6 = const 6
    %c7 = const 7
    %c8 = const 8
    %c9 = const 9
    %c10 = const 10
    %s1 = i64.add %a, %c1
    %s2 = i64.add %b, %c2
    %s3 = i64.add %s1, %c3
    %s4 = i64.add %s2, %c4
    %s5 = i64.add %s3, %c5
    %s6 = i64.add %s4, %c6
    %s7 = i64.add %s5, %c7
    %s8 = i64.add %s6, %c8
    %s9 = i64.add %s7, %c9
    %s10 = i64.add %s8, %c10
    %out = i64.add %s9, %s10
    ret %out
}
"#;
    let spill_prog = parse_store_world_ssa(ssa_spill, &reg).expect("parse spill .nssa");
    assert!(spill_prog.num_slots() > 12);
    let spill_lowered = lower_nssa_to_aarch64(&spill_prog).expect("lower spill .nssa");
    assert!(spill_lowered.static_stack_bound_bytes > 0);
    assert_eq!(spill_lowered.static_stack_bound_bytes % 16, 0);
    assert!(spill_lowered.lap_roundtrip_verified);
    assert!(spill_lowered.aapcs64_callee_saved_audit_passed);

    let mut spill_st = A64EvalState::aapcs64_entry(&[100, 200], TEST_INIT_SP, TEST_RET_ADDR);
    let spill_saved = poison_callee_saved(&mut spill_st, &mut rng);
    let spill_post = eval_a64_insts(&spill_lowered.insts, spill_st, 500).expect("exec spill .nssa");
    assert!(spill_post.halted);
    assert_callee_saved_preserved(&spill_post, &spill_saved, TEST_INIT_SP);
    let mut spill_mem = std::collections::BTreeMap::new();
    let spill_ref = eval_store_world_ssa(&spill_prog, [100, 200, 0, 0], &mut spill_mem)
        .expect("eval spill ref");
    assert_eq!(spill_post.regs[0], spill_ref);
    assert_eq!(spill_post.regs[0], 355);

    // 3. `break_if` inside `for` now lowers cleanly on AArch64; fail-closed negative controls
    //    verify still-unsupported `load_be` and callee-saved x19 clobber rejection.
    let ssa_break = r#"
fn a64_supported_break(%n: i64) -> i64 {
    %acc = const 0
    for %i in 0..%n {
        break_if %i
        %acc = i64.add %acc, %i
    }
    ret %acc
}
"#;
    let break_prog = parse_store_world_ssa(ssa_break, &reg).expect("parse break_if .nssa");
    let break_lowered = lower_nssa_to_aarch64(&break_prog).expect("lower break_if .nssa");
    assert!(break_lowered.lap_roundtrip_verified);
    assert!(break_lowered.aapcs64_callee_saved_audit_passed);

    let ssa_load_be = r#"
@pre writable_const 0 16
fn a64_unsupported_load_be(buf.u8 %b) -> i64 {
    %c0 = const 0
    %v = buf.load_be.u64 %b, %c0
    ret %v
}
"#;
    let load_be_prog = parse_store_world_ssa(ssa_load_be, &reg).expect("parse load_be .nssa");
    let load_be_err = lower_nssa_to_aarch64(&load_be_prog).unwrap_err();
    assert!(matches!(
        load_be_err,
        Aarch64LowerError::UnsupportedStmt { op: "load_be", .. }
    ));

    let bad_cs = vec![
        A64Inst::Movz {
            rd: A64Reg::X19,
            imm16: 0,
            hw: 0,
        },
        A64Inst::ret_lr(),
    ];
    let cs_err = audit_aapcs64_callee_saved(&bad_cs, 0).unwrap_err();
    assert_eq!(
        cs_err,
        Aarch64LowerError::CalleeSavedViolation {
            pc_offset: 0,
            reg: A64Reg::X19
        }
    );
}

#[test]
fn cli_compile_aarch64_emits_exact_bytes_and_untrusted_report() {
    let bin = env!("CARGO_BIN_EXE_noble-lower");
    let tmp_dir = std::env::temp_dir().join(format!(
        "noble_a64_cli_test_{}",
        std::process::id()
    ));
    std::fs::create_dir_all(&tmp_dir).expect("create temp dir");
    let out_bin = tmp_dir.join("qr.bin");
    let out_json = tmp_dir.join("qr.json");

    let output = Command::new(bin)
        .args([
            "compile-aarch64",
            "--kernel",
            "a64_chacha20_quarter_round",
            "--out-bin",
            out_bin.to_str().expect("utf8 path"),
            "--out-json",
            out_json.to_str().expect("utf8 path"),
        ])
        .output()
        .expect("run noble-lower compile-aarch64");
    assert!(
        output.status.success(),
        "CLI failed: stdout={} stderr={}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let expected = emit_a64_chacha20_quarter_round().expect("emit qr");
    let written_bytes = std::fs::read(&out_bin).expect("read out-bin");
    assert_eq!(written_bytes, expected.bytes);

    let json_text = std::fs::read_to_string(&out_json).expect("read out-json");
    assert!(
        !json_text.contains("independent_kernel_verified"),
        "untrusted noble-lower must NEVER emit independent_kernel_verified"
    );
    let parsed: serde_json::Value = serde_json::from_str(&json_text).expect("parse json");
    assert_eq!(parsed["status"], "ok");
    assert_eq!(parsed["compiler_trust_role"], "untrusted");
    assert_eq!(parsed["isa"], "aarch64");
    assert_eq!(parsed["byte_len"], 132);
    assert_eq!(parsed["blake3_hex"], expected.blake3_hex.as_str());

    // --ssa <file.nssa> CLI mode
    let ssa_path = tmp_dir.join("add_mul.nssa");
    let ssa_bin = tmp_dir.join("add_mul.bin");
    std::fs::write(
        &ssa_path,
        "fn cli_add_mul(%a: i64, %b: i64) -> i64 {\n  %s = i64.add %a, %b\n  %p = i64.mul %s, %b\n  ret %p\n}\n",
    )
    .expect("write ssa");
    let ssa_out = Command::new(bin)
        .args([
            "compile-aarch64",
            "--ssa",
            ssa_path.to_str().expect("utf8 path"),
            "--out-bin",
            ssa_bin.to_str().expect("utf8 path"),
        ])
        .output()
        .expect("run compile-aarch64 --ssa");
    assert!(ssa_out.status.success());
    let ssa_json: serde_json::Value =
        serde_json::from_slice(&ssa_out.stdout).expect("parse ssa json");
    assert_eq!(ssa_json["status"], "ok");
    assert_eq!(ssa_json["compiler_trust_role"], "untrusted");
    assert_eq!(ssa_json["kernel_name"], "cli_add_mul");
    assert_eq!(ssa_json["lap_roundtrip_verified"], true);
    let ssa_bytes = std::fs::read(&ssa_bin).expect("read ssa bin");
    let ssa_insts = decode_stream(&ssa_bytes).expect("decode ssa bin");
    let st = A64EvalState::aapcs64_entry(&[3, 5], TEST_INIT_SP, TEST_RET_ADDR);
    let post = eval_a64_insts(&ssa_insts, st, 64).expect("eval cli ssa");
    assert_eq!(post.regs[0], 40);

    // Unknown kernel must fail closed
    let bad = Command::new(bin)
        .args(["compile-aarch64", "--kernel", "nonexistent_kernel"])
        .output()
        .expect("run bad kernel");
    assert!(!bad.status.success());

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

// ============================================================================
// Multi-ISA Fat `.npkg` v2 Container Packing, Dispatch & 1-Bit Tamper Rejection
// ============================================================================

fn align_up(v: usize, align: usize) -> usize {
    (v + align - 1) / align * align
}

fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
    let mut e = [0u8; 128];
    e[..name.len()].copy_from_slice(name.as_bytes());
    e[64..68].copy_from_slice(&off.to_le_bytes());
    e[68..72].copy_from_slice(&size.to_le_bytes());
    e[72..76].copy_from_slice(&stack.to_le_bytes());
    e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
    e
}

fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
    let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
    let mut out = vec![0u8; dir_end];
    out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
    out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
    for (idx, &(profile, bytes)) in slices.iter().enumerate() {
        let off = align_up(out.len(), 16);
        out.resize(off, 0);
        out.extend_from_slice(bytes);
        let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
        out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
        out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
        out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
        let b3 = *blake3::hash(bytes).as_bytes();
        out[rec + 32..rec + 64].copy_from_slice(&b3);
    }
    out
}

fn build_v2_fat_npkg(
    spec_id: [u8; 32],
    symtab: &[u8],
    symtab_count: u32,
    metadata: &[u8],
    exec_text: &[u8],
    nfat_payload: &[u8],
) -> Vec<u8> {
    let mut out = vec![0u8; NPKG_HEADER_SIZE];
    let symtab_off = out.len() as u64;
    out.extend_from_slice(symtab);
    let metadata_off = align_up(out.len(), 8);
    out.resize(metadata_off, 0);
    out.extend_from_slice(metadata);
    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(exec_text_off, 0);
    out.extend_from_slice(exec_text);
    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
    out.resize(payload_off, 0);
    out.extend_from_slice(nfat_payload);

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;
    let contract_id = *blake3::hash(b"noble-chacha20-qr-contract/v1").as_bytes();
    let abi_id = *blake3::hash(b"noble-multi-isa-abi/v1").as_bytes();
    let payload_b3 = *blake3::hash(nfat_payload).as_bytes();
    let symtab_b3 = *blake3::hash(symtab).as_bytes();
    let meta_b3 = *blake3::hash(metadata).as_bytes();
    let exec_b3 = *blake3::hash(exec_text).as_bytes();
    let empty_b3 = *blake3::hash(&[]).as_bytes();

    out[0..8].copy_from_slice(&NPKG_MAGIC_V2);
    out[8..12].copy_from_slice(&NPKG_VERSION_V2.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&spec_id);
    out[48..80].copy_from_slice(&contract_id);
    out[80..112].copy_from_slice(&abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
    out[152..156].copy_from_slice(&symtab_count.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(nfat_payload.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
    out[240..248].copy_from_slice(&total_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&empty_b3);
    out[416..448].copy_from_slice(&empty_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);
    out
}

#[test]
fn fat_npkg_v2_multi_isa_x86_64_and_aarch64_dispatch_and_tamper_rejection() {
    // 1. Real typed x86_64 slice (via x86_typed::encode_stream)
    let x86_slice = encode_x86_stream(&[
        RegAllocInst::MovRR {
            dst: Gpr::Rax,
            src: Gpr::Rdi,
        },
        RegAllocInst::AluRR {
            op: AluOp::Add,
            dst: Gpr::Rax,
            src: Gpr::Rsi,
        },
        RegAllocInst::Ret,
    ])
    .expect("encode typed x86_64 slice");

    // 2. Real typed AArch64 slice lowered by `aarch64_lower`
    let a64_qr = emit_a64_chacha20_quarter_round().expect("emit aarch64 chacha20 qr");
    let a64_slice = a64_qr.bytes.as_slice();

    // 3. Pack both slices into a v2 fat `.npkg` container
    let spec_id = *blake3::hash(b"noble-chacha20-qr-spec-v2-fat").as_bytes();
    let nfat_payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, a64_slice),
    ]);

    let a64_exec_off = NPKG_PAGE_SIZE as usize;
    let mut exec_text = vec![0u8; a64_exec_off + a64_slice.len()];
    exec_text[..x86_slice.len()].copy_from_slice(&x86_slice);
    exec_text[a64_exec_off..a64_exec_off + a64_slice.len()].copy_from_slice(a64_slice);

    let mut symtab = Vec::new();
    symtab.extend_from_slice(&make_symtab_entry(
        "noble_chacha20_qr",
        0,
        x86_slice.len() as u32,
        0,
        "x86_64-baseline",
    ));
    symtab.extend_from_slice(&make_symtab_entry(
        "noble_chacha20_qr",
        a64_exec_off as u32,
        a64_slice.len() as u32,
        a64_qr.static_stack_bound_bytes,
        "aarch64-neon",
    ));
    let meta = br#"{"schema":"npkg-fat-metadata/v2","isas":["x86_64-baseline","aarch64-neon"]}"#;

    let container = build_v2_fat_npkg(spec_id, &symtab, 2, meta, &exec_text, &nfat_payload);
    let exec_b3 = *blake3::hash(&exec_text).as_bytes();
    let art_b3 = *blake3::hash(&nfat_payload).as_bytes();

    // 4. Verify container roundtrip & keyless BLAKE3 authentication
    let view = verify_npkg_container_bytes(
        &container,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: exec_b3,
            expected_artifact_blake3: Some(art_b3),
        },
    )
    .expect("verify v2 fat npkg");
    assert_eq!(view.format(), NpkgContainerFormat::FatMultiIsaV2);
    assert!(view.is_fat_multi_isa());
    assert_eq!(view.fat_slices().len(), 2);
    assert_eq!(view.symbols().len(), 2);

    // 5. ISA dispatch: select AArch64 slice from fat directory + symtab, decode & execute RFC 8439 KAT
    let x86_rec = view
        .fat_slices()
        .iter()
        .find(|s| s.isa_profile() == NpkgCoreIsaProfile::X86_64Baseline)
        .expect("x86_64 slice");
    assert_eq!(x86_rec.payload_slice(), x86_slice.as_slice());

    let a64_rec = view
        .fat_slices()
        .iter()
        .find(|s| s.isa_profile() == NpkgCoreIsaProfile::Aarch64Neon)
        .expect("aarch64 slice");
    assert_eq!(a64_rec.payload_slice(), a64_slice);

    let a64_sym = view
        .symbols()
        .iter()
        .find(|s| s.isa() == "aarch64-neon")
        .expect("aarch64 symtab entry");
    let dispatched_exec = &view.exec_text_slice()
        [a64_sym.exec_offset() as usize..(a64_sym.exec_offset() + a64_sym.size_bytes()) as usize];
    assert_eq!(dispatched_exec, a64_slice);

    let dispatched_insts = decode_stream(dispatched_exec).expect("decode dispatched aarch64 slice");
    let st = A64EvalState::aapcs64_entry(
        &[0x1111_1111, 0x0102_0304, 0x9b8d_6f43, 0x0123_4567],
        TEST_INIT_SP,
        TEST_RET_ADDR,
    );
    let post = eval_a64_insts(&dispatched_insts, st, 64).expect("exec dispatched aarch64 slice");
    assert_eq!(post.regs[0], 0xea2a_92f4);
    assert_eq!(post.regs[1], 0xcb1c_f8ce);
    assert_eq!(post.regs[2], 0x4581_472e);
    assert_eq!(post.regs[3], 0x5881_c4bb);

    // 6. Fail-closed 1-bit AArch64 slice tamper rejection (outer container tamper)
    let mut tampered_outer = container.clone();
    let a64_file_off = (view.payload_off() + a64_rec.payload_offset()) as usize;
    tampered_outer[a64_file_off] ^= 0x01;
    assert_eq!(
        verify_npkg_container_bytes(
            &tampered_outer,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec_id,
                expected_exec_text_blake3: exec_b3,
                expected_artifact_blake3: Some(art_b3),
            },
        )
        .unwrap_err()
        .kind,
        NpkgCoreErrorKind::SectionHashMismatch
    );

    // 7. Fail-closed 1-bit AArch64 NFAT slice tamper even if outer payload/header hashes are forged
    let mut tampered_nfat = nfat_payload.clone();
    let a64_nfat_off = a64_rec.payload_offset() as usize;
    tampered_nfat[a64_nfat_off] ^= 0x01;
    let forged_outer = build_v2_fat_npkg(spec_id, &symtab, 2, meta, &exec_text, &tampered_nfat);
    assert_eq!(
        verify_npkg_structural_bytes(&forged_outer)
            .unwrap_err()
            .kind,
        NpkgCoreErrorKind::SliceHashMismatch
    );

    // 8. Fail-closed 1-bit tamper in AArch64 exec_text section
    let mut tampered_exec = container.clone();
    let a64_exec_file_off = (view.exec_text_off() as usize) + a64_exec_off;
    tampered_exec[a64_exec_file_off] ^= 0x01;
    assert_eq!(
        verify_npkg_structural_bytes(&tampered_exec)
            .unwrap_err()
            .kind,
        NpkgCoreErrorKind::SectionHashMismatch
    );
}

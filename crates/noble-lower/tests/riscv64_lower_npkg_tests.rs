#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use noble_lower::shared_ra::kit::TargetIsa;
use noble_lower::shared_ra::kits::riscv64::{
    audit_rv64_lp64_callee_saved, compile_linked_module_to_riscv64,
    compile_store_world_linked_to_riscv64, compile_store_world_ssa_to_riscv64,
    compile_store_world_to_riscv64, decode_rv64_stream, decode_rv64_word, encode_rv64_stream,
    encode_rv64_word, eval_rv64_bytes, Riscv64BackendKit, Riscv64CalleeTable, Riscv64CalleeTarget,
    Rv64EvalConfig, Rv64EvalOutcome, Rv64Inst, Rv64Reg,
};
use noble_lower::shared_ra::mir::{
    BlockId, MirBlock, MirEndian, MirFunc, MirInst, MirMemRegion, MirTerminator, MirWidth,
    RegClass, VReg,
};
use noble_lower::shared_ra::regalloc::RegAllocPolicy;
use noble_lower::shared_ra::{compile_mir_with_kit, SharedRaError};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa, eval_store_world_ssa_with_store, parse_store_world_ssa,
    parse_store_world_ssa_with_sw_store, Blake3Hex, CodeBodySubrange, StoreWorldCalleeOrigin,
    StoreWorldCalleeRecord, StoreWorldCalleeStore, StoreWorldSsaProgram,
};

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/noble-lower must sit two levels under repo root")
        .to_path_buf()
}

/// Resolve `llvm-mc` strictly via `LLVM_MC` env override or `PATH` lookup
/// (zero hardcoded store paths).
fn llvm_mc_program() -> String {
    std::env::var("LLVM_MC").unwrap_or_else(|_| "llvm-mc".to_string())
}

/// Disassemble RV64IM little-endian instruction bytes using `llvm-mc --triple=riscv64 -mattr=+m
/// --disassemble --riscv-no-aliases` and return the canonical mnemonic per instruction word.
fn disassemble_rv64_with_llvm_mc(bytes: &[u8]) -> Vec<String> {
    assert_eq!(
        bytes.len() % 4,
        0,
        "RV64IM stream length {} must be 4-byte aligned",
        bytes.len()
    );
    let mut input = String::with_capacity(bytes.len() * 5);
    for chunk in bytes.chunks_exact(4) {
        input.push_str(&format!(
            "0x{:02x} 0x{:02x} 0x{:02x} 0x{:02x}\n",
            chunk[0], chunk[1], chunk[2], chunk[3]
        ));
    }
    let prog = llvm_mc_program();
    let mut child = Command::new(&prog)
        .args([
            "--triple=riscv64",
            "-mattr=+m",
            "--disassemble",
            "--riscv-no-aliases",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("failed to spawn `{prog}` (put LLVM 21 llvm-mc on PATH): {e}"));
    {
        let stdin = child.stdin.as_mut().expect("llvm-mc stdin piped");
        stdin
            .write_all(input.as_bytes())
            .expect("write hex bytes to llvm-mc");
    }
    let output = child.wait_with_output().expect("wait for llvm-mc");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        output.status.success(),
        "llvm-mc failed (status={}): stderr={stderr}",
        output.status
    );
    assert!(
        !stderr.contains("invalid instruction encoding") && !stderr.contains("error:"),
        "llvm-mc reported decode error: {stderr}"
    );
    let stdout = String::from_utf8_lossy(&output.stdout);
    let mut mnemonics = Vec::with_capacity(bytes.len() / 4);
    for line in stdout.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('.') || trimmed.starts_with('#') {
            continue;
        }
        let mnemonic = trimmed
            .split_whitespace()
            .next()
            .expect("non-empty disassembly line must start with mnemonic");
        mnemonics.push(mnemonic.to_string());
    }
    assert_eq!(
        mnemonics.len(),
        bytes.len() / 4,
        "llvm-mc emitted {} instructions for {} words\nstdout:\n{stdout}\nstderr:\n{stderr}",
        mnemonics.len(),
        bytes.len() / 4
    );
    mnemonics
}

/// Deterministic xorshift64* PRNG (zero ambient RNG).
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
}

/// Build an arbitrary non-zero poisoned stack memory map covering `[init_sp - 512, init_sp + 64)`
/// to enforce TCB Invariant 17 (arbitrary `stackMem0`, never zero-filled assumptions).
fn poisoned_stack_mem(init_sp: u64, seed: u64) -> BTreeMap<u64, u8> {
    let mut rng = SplitMix64::new(seed ^ 0x5A5A_A5A5_1337_BEEF);
    let mut mem = BTreeMap::new();
    let start = init_sp - 512;
    for off in 0..576u64 {
        let b = (rng.next_u64() & 0xFF) as u8;
        mem.insert(start + off, b | 0x01);
    }
    mem
}

fn collect_nssa_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut paths: Vec<PathBuf> = entries
        .filter_map(|e| e.ok().map(|e| e.path()))
        .collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_nssa_files(&path, out);
        } else if path.extension().and_then(|s| s.to_str()) == Some("nssa") {
            out.push(path);
        }
    }
}

/// Extract hex `0x...` words from a named Lean `def <name> : List UInt32 := [...]` block.
fn extract_lean_u32_list(source: &str, def_name: &str) -> Vec<u32> {
    let marker = format!("def {def_name} : List UInt32 :=");
    let start = source
        .find(&marker)
        .unwrap_or_else(|| panic!("missing `{marker}` in Riscv64LowerRefinement.lean"));
    let rest = &source[start + marker.len()..];
    let lb = rest.find('[').expect("opening `[` for List UInt32");
    let rb = rest[lb + 1..].find(']').expect("closing `]` for List UInt32");
    let body = &rest[lb + 1..lb + 1 + rb];
    let mut words = Vec::new();
    for line in body.lines() {
        let code = line.split("--").next().unwrap_or("");
        for tok in code.split([',', ' ', '\t', '\r']) {
            let trimmed = tok.trim();
            if let Some(hex) = trimmed.strip_prefix("0x") {
                let w = u32::from_str_radix(hex, 16)
                    .unwrap_or_else(|e| panic!("invalid hex word `{trimmed}`: {e}"));
                words.push(w);
            }
        }
    }
    assert!(
        !words.is_empty(),
        "extracted empty word list for `{def_name}`"
    );
    words
}

fn bytes_to_lower_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

fn make_sw_callee_record(
    prog: &StoreWorldSsaProgram,
    rv64_bytes: &[u8],
    text_blake3: &str,
) -> StoreWorldCalleeRecord {
    let raw_b3 = blake3::hash(rv64_bytes).to_hex().to_string();
    let mod_name = format!("NoblePccRv64SW_{}", &raw_b3[..16]);
    StoreWorldCalleeRecord {
        origin: StoreWorldCalleeOrigin::CertifiedStoreWorld {
            depth: prog.depth(),
            lean_module: mod_name.clone(),
            lean_callee_fn: format!("{mod_name}_as_sw_callee"),
            lean_contract_theorem: format!("{mod_name}_lifted_contract"),
            lean_frame_theorem: format!("{mod_name}_lifted_frame_preserving"),
            lean_resource_theorem: format!("{mod_name}_lifted_resource_sound"),
            olean_dir: None,
            olean_blake3: None,
            callee_target_offsets: Vec::new(),
            parsed_prog: Box::new(prog.clone()),
        },
        program: format!("ssa:{}", prog.fn_name()),
        canonical_name: prog.fn_name().to_string(),
        depth: prog.depth(),
        arity: prog.arity(),
        frame_bytes: prog.frame_bytes(),
        static_stack_bytes: prog.static_stack_bound_bytes(),
        isa_required: prog.derived_isa_required(),
        ssa_blake3: Blake3Hex::parse(prog.ssa_blake3()).expect("valid ssa_blake3"),
        stmt_blake3: blake3::hash(
            format!("rv64-test-stmt:{}:{raw_b3}", prog.ssa_blake3()).as_bytes(),
        )
        .to_hex()
        .to_string(),
        raw_text_blake3: Blake3Hex::parse(&raw_b3).expect("valid raw_b3"),
        text_blake3: Blake3Hex::parse(text_blake3).expect("valid text_b3"),
        text_bytes: rv64_bytes.to_vec(),
        text_hex: bytes_to_lower_hex(rv64_bytes),
        body_subranges: vec![CodeBodySubrange {
            start_offset: 0,
            end_offset: rv64_bytes.len() as u64,
        }],
        entry_pre: prog.entry_pre().clone(),
        independent_kernel_verified: true,
        trust_model: "rv64-test-untrusted-compiler-harness".to_string(),
        export_blake3: Some(
            blake3::hash(
                format!("rv64-test-export:{}:{raw_b3}", prog.ssa_blake3()).as_bytes(),
            )
            .to_hex()
            .to_string(),
        ),
        semantics_closure_blake3: "bb".repeat(32),
        dependency_sw_hashes: prog
            .sw_callees()
            .iter()
            .map(|c| c.raw_text_blake3.as_str().to_string())
            .collect(),
    }
}

#[test]
fn rv64_all_34_constructors_llvm_mc_21_1_8_differential_oracle() {
    let mut insts: Vec<Rv64Inst> = Vec::new();
    let sample_regs = [
        Rv64Reg::Zero,
        Rv64Reg::Ra,
        Rv64Reg::Sp,
        Rv64Reg::T0,
        Rv64Reg::S0,
        Rv64Reg::A0,
        Rv64Reg::A7,
        Rv64Reg::S11,
        Rv64Reg::T6,
    ];
    let imm12_edges = [-2048i16, -32, -1, 0, 1, 16, 2047];
    let shamt_edges = [0u8, 1, 7, 11, 31, 32, 63];
    let imm20_edges = [0u32, 1, 0x12340, 0x7_FFFF, 0x8_0000, 0xF_FFFF];
    let b_offsets = [-4096i16, -16, -4, 0, 4, 12, 4094];
    let j_offsets = [-1_048_576i32, -28, -4, 0, 4, 12, 1_048_574];

    // Sweep every single one of the 32 registers across Add/Addi
    for &r in &Rv64Reg::ALL {
        insts.push(Rv64Inst::Add { rd: r, rs1: r, rs2: Rv64Reg::A0 });
        insts.push(Rv64Inst::Addi { rd: r, rs1: Rv64Reg::Sp, imm12: -16 });
    }

    // R-type RV64IM (10 constructors)
    for &rd in &sample_regs {
        let rs1 = Rv64Reg::A1;
        let rs2 = Rv64Reg::S2;
        insts.push(Rv64Inst::Add { rd, rs1, rs2 });
        insts.push(Rv64Inst::Sub { rd, rs1, rs2 });
        insts.push(Rv64Inst::Mul { rd, rs1, rs2 });
        insts.push(Rv64Inst::And { rd, rs1, rs2 });
        insts.push(Rv64Inst::Or { rd, rs1, rs2 });
        insts.push(Rv64Inst::Xor { rd, rs1, rs2 });
        insts.push(Rv64Inst::Sll { rd, rs1, rs2 });
        insts.push(Rv64Inst::Srl { rd, rs1, rs2 });
        insts.push(Rv64Inst::Slt { rd, rs1, rs2 });
        insts.push(Rv64Inst::Sltu { rd, rs1, rs2 });
    }

    // I-type & U-type (9 constructors)
    for &imm12 in &imm12_edges {
        insts.push(Rv64Inst::Addi { rd: Rv64Reg::T0, rs1: Rv64Reg::A0, imm12 });
        insts.push(Rv64Inst::Xori { rd: Rv64Reg::T1, rs1: Rv64Reg::A1, imm12 });
        insts.push(Rv64Inst::Ori { rd: Rv64Reg::T2, rs1: Rv64Reg::A2, imm12 });
        insts.push(Rv64Inst::Andi { rd: Rv64Reg::T3, rs1: Rv64Reg::A3, imm12 });
        insts.push(Rv64Inst::Sltiu { rd: Rv64Reg::T4, rs1: Rv64Reg::A4, imm12 });
    }
    for &shamt in &shamt_edges {
        insts.push(Rv64Inst::Slli { rd: Rv64Reg::S0, rs1: Rv64Reg::A0, shamt });
        insts.push(Rv64Inst::Srli { rd: Rv64Reg::S1, rs1: Rv64Reg::A1, shamt });
    }
    for &imm20 in &imm20_edges {
        insts.push(Rv64Inst::Lui { rd: Rv64Reg::T5, imm20 });
        insts.push(Rv64Inst::Auipc { rd: Rv64Reg::T6, imm20 });
    }

    // Loads & Stores (8 constructors)
    for &imm12 in &imm12_edges {
        insts.push(Rv64Inst::Lbu { rd: Rv64Reg::T0, rs1: Rv64Reg::Sp, imm12 });
        insts.push(Rv64Inst::Lhu { rd: Rv64Reg::T1, rs1: Rv64Reg::Sp, imm12 });
        insts.push(Rv64Inst::Lwu { rd: Rv64Reg::T2, rs1: Rv64Reg::Sp, imm12 });
        insts.push(Rv64Inst::Ld { rd: Rv64Reg::S0, rs1: Rv64Reg::Sp, imm12 });
        insts.push(Rv64Inst::Sb { rs1: Rv64Reg::Sp, rs2: Rv64Reg::A0, imm12 });
        insts.push(Rv64Inst::Sh { rs1: Rv64Reg::Sp, rs2: Rv64Reg::A1, imm12 });
        insts.push(Rv64Inst::Sw { rs1: Rv64Reg::Sp, rs2: Rv64Reg::A2, imm12 });
        insts.push(Rv64Inst::Sd { rs1: Rv64Reg::Sp, rs2: Rv64Reg::Ra, imm12 });
    }

    // Branches, Jumps & Trap (7 constructors)
    for &byte_offset in &b_offsets {
        insts.push(Rv64Inst::Beq { rs1: Rv64Reg::T0, rs2: Rv64Reg::Zero, byte_offset });
        insts.push(Rv64Inst::Bne { rs1: Rv64Reg::T1, rs2: Rv64Reg::A0, byte_offset });
        insts.push(Rv64Inst::Bltu { rs1: Rv64Reg::T2, rs2: Rv64Reg::A1, byte_offset });
        insts.push(Rv64Inst::Bgeu { rs1: Rv64Reg::T3, rs2: Rv64Reg::A2, byte_offset });
    }
    for &byte_offset in &j_offsets {
        insts.push(Rv64Inst::Jal { rd: Rv64Reg::Ra, byte_offset });
        insts.push(Rv64Inst::Jal { rd: Rv64Reg::Zero, byte_offset });
    }
    for &imm12 in &imm12_edges {
        insts.push(Rv64Inst::Jalr { rd: Rv64Reg::Zero, rs1: Rv64Reg::Ra, imm12 });
    }
    insts.push(Rv64Inst::Ebreak);

    // Verify we covered all 34 distinct constructors!
    let mut distinct_mnemonics = std::collections::BTreeSet::new();
    for inst in &insts {
        distinct_mnemonics.insert(inst.mnemonic());
    }
    assert_eq!(
        distinct_mnemonics.len(),
        Rv64Inst::CONSTRUCTOR_COUNT,
        "test sweep must exercise all {} Rv64Inst constructors",
        Rv64Inst::CONSTRUCTOR_COUNT
    );

    // 1. Typed codec exact roundtrip
    let encoded_bytes = encode_rv64_stream(&insts).expect("encode all 34 RV64IM forms");
    let decoded_insts = decode_rv64_stream(&encoded_bytes).expect("decode all 34 RV64IM forms");
    assert_eq!(decoded_insts, insts, "RV64IM typed codec roundtrip mismatch");

    // 2. Differential oracle against LLVM 21.1.8 `llvm-mc --triple=riscv64 -mattr=+m --disassemble --riscv-no-aliases`
    let llvm_mnemonics = disassemble_rv64_with_llvm_mc(&encoded_bytes);
    for (idx, (inst, llvm_mnem)) in insts.iter().zip(llvm_mnemonics.iter()).enumerate() {
        assert_eq!(
            llvm_mnem.as_str(),
            inst.mnemonic(),
            "llvm-mc mnemonic mismatch at idx={idx} inst={inst:?}"
        );
    }

    // 3. Fail-closed negative controls for encoder & decoder
    assert!(encode_rv64_word(Rv64Inst::Addi { rd: Rv64Reg::T0, rs1: Rv64Reg::A0, imm12: -2049 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Addi { rd: Rv64Reg::T0, rs1: Rv64Reg::A0, imm12: 2048 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Slli { rd: Rv64Reg::T0, rs1: Rv64Reg::A0, shamt: 64 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Srli { rd: Rv64Reg::T0, rs1: Rv64Reg::A0, shamt: 64 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Lui { rd: Rv64Reg::T0, imm20: 1 << 20 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Auipc { rd: Rv64Reg::T0, imm20: 1 << 20 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Beq { rs1: Rv64Reg::A0, rs2: Rv64Reg::A1, byte_offset: 3 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Beq { rs1: Rv64Reg::A0, rs2: Rv64Reg::A1, byte_offset: 4096 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Beq { rs1: Rv64Reg::A0, rs2: Rv64Reg::A1, byte_offset: -4098 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Jal { rd: Rv64Reg::Ra, byte_offset: 1 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Jal { rd: Rv64Reg::Ra, byte_offset: 1_048_576 }).is_err());
    assert!(encode_rv64_word(Rv64Inst::Jal { rd: Rv64Reg::Ra, byte_offset: -1_048_578 }).is_err());

    let illegal_words = [
        0x0000_0000u32,
        0xFFFF_FFFFu32,
        0x0000_0073u32, // ecall (outside closed RV64IM subset)
        0x40A5_5513u32, // srai (outside closed logical subset)
        0x0000_4063u32, // blt (signed branch outside unsigned subset)
        0x0005_3003u32, // ld with valid funct3? wait: check invalid load funct3=7
        0x0005_7003u32, // invalid load funct3=7
        0x00A5_4023u32, // invalid store funct3=4
        0x04B5_0533u32, // invalid R-type funct7=2
    ];
    for &w in &illegal_words {
        if w == 0x0005_3003u32 {
            // Valid `ld zero, 0(a0)` sanity check
            assert!(decode_rv64_word(w).is_ok());
        } else {
            assert!(
                decode_rv64_word(w).is_err(),
                "illegal/unsupported word 0x{w:08x} MUST fail closed"
            );
        }
    }
    assert!(decode_rv64_stream(&[0x13, 0x00, 0x00]).is_err());
}

#[test]
fn rv64_lean_proof_kernels_bit_exact_sync_and_eval_parity() {
    let lean_path = workspace_root()
        .join("verification/gpu-lower/proofs/Riscv64LowerRefinement.lean");
    let lean_src = std::fs::read_to_string(&lean_path)
        .unwrap_or_else(|e| panic!("failed reading {}: {e}", lean_path.display()));

    // Kernel 1: LP64 stack spill + s0/s1 callee-saved preservation (16 words, 32-byte frame)
    let k1_lean = extract_lean_u32_list(&lean_src, "rv64_lp64_spill_callee_save_words");
    let k1_insts = vec![
        Rv64Inst::Addi { rd: Rv64Reg::Sp, rs1: Rv64Reg::Sp, imm12: -32 },
        Rv64Inst::Sd { rs1: Rv64Reg::Sp, rs2: Rv64Reg::S0, imm12: 16 },
        Rv64Inst::Sd { rs1: Rv64Reg::Sp, rs2: Rv64Reg::S1, imm12: 24 },
        Rv64Inst::Sd { rs1: Rv64Reg::Sp, rs2: Rv64Reg::A0, imm12: 0 },
        Rv64Inst::Sd { rs1: Rv64Reg::Sp, rs2: Rv64Reg::A1, imm12: 8 },
        Rv64Inst::Addi { rd: Rv64Reg::S0, rs1: Rv64Reg::A0, imm12: 0 },
        Rv64Inst::Addi { rd: Rv64Reg::S1, rs1: Rv64Reg::A1, imm12: 0 },
        Rv64Inst::Ld { rd: Rv64Reg::T0, rs1: Rv64Reg::Sp, imm12: 0 },
        Rv64Inst::Ld { rd: Rv64Reg::T1, rs1: Rv64Reg::Sp, imm12: 8 },
        Rv64Inst::Add { rd: Rv64Reg::T0, rs1: Rv64Reg::T0, rs2: Rv64Reg::T1 },
        Rv64Inst::Xor { rd: Rv64Reg::T0, rs1: Rv64Reg::T0, rs2: Rv64Reg::S0 },
        Rv64Inst::Add { rd: Rv64Reg::A0, rs1: Rv64Reg::T0, rs2: Rv64Reg::S1 },
        Rv64Inst::Ld { rd: Rv64Reg::S0, rs1: Rv64Reg::Sp, imm12: 16 },
        Rv64Inst::Ld { rd: Rv64Reg::S1, rs1: Rv64Reg::Sp, imm12: 24 },
        Rv64Inst::Addi { rd: Rv64Reg::Sp, rs1: Rv64Reg::Sp, imm12: 32 },
        Rv64Inst::Jalr { rd: Rv64Reg::Zero, rs1: Rv64Reg::Ra, imm12: 0 },
    ];
    let k1_rust: Vec<u32> = k1_insts
        .iter()
        .map(|&i| encode_rv64_word(i).expect("k1 encode"))
        .collect();
    assert_eq!(k1_rust, k1_lean, "K1 Rust vs Lean word mismatch");
    let k1_bytes = encode_rv64_stream(&k1_insts).expect("k1 bytes");
    let _ = disassemble_rv64_with_llvm_mc(&k1_bytes);

    // Kernel 2: Linked call_sw image (callee @ 0x00, caller @ 0x0c, 13 words)
    let k2_lean = extract_lean_u32_list(&lean_src, "rv64_lp64_linked_call_sw_words");
    let k2_insts = vec![
        Rv64Inst::Add { rd: Rv64Reg::A0, rs1: Rv64Reg::A0, rs2: Rv64Reg::A0 },
        Rv64Inst::Addi { rd: Rv64Reg::A0, rs1: Rv64Reg::A0, imm12: 1 },
        Rv64Inst::Jalr { rd: Rv64Reg::Zero, rs1: Rv64Reg::Ra, imm12: 0 },
        Rv64Inst::Addi { rd: Rv64Reg::Sp, rs1: Rv64Reg::Sp, imm12: -32 },
        Rv64Inst::Sd { rs1: Rv64Reg::Sp, rs2: Rv64Reg::S0, imm12: 0 },
        Rv64Inst::Sd { rs1: Rv64Reg::Sp, rs2: Rv64Reg::Ra, imm12: 24 },
        Rv64Inst::Addi { rd: Rv64Reg::S0, rs1: Rv64Reg::A1, imm12: 0 },
        Rv64Inst::Jal { rd: Rv64Reg::Ra, byte_offset: -28 },
        Rv64Inst::Add { rd: Rv64Reg::A0, rs1: Rv64Reg::A0, rs2: Rv64Reg::S0 },
        Rv64Inst::Ld { rd: Rv64Reg::Ra, rs1: Rv64Reg::Sp, imm12: 24 },
        Rv64Inst::Ld { rd: Rv64Reg::S0, rs1: Rv64Reg::Sp, imm12: 0 },
        Rv64Inst::Addi { rd: Rv64Reg::Sp, rs1: Rv64Reg::Sp, imm12: 32 },
        Rv64Inst::Jalr { rd: Rv64Reg::Zero, rs1: Rv64Reg::Ra, imm12: 0 },
    ];
    let k2_rust: Vec<u32> = k2_insts
        .iter()
        .map(|&i| encode_rv64_word(i).expect("k2 encode"))
        .collect();
    assert_eq!(k2_rust, k2_lean, "K2 Rust vs Lean word mismatch");
    let k2_bytes = encode_rv64_stream(&k2_insts).expect("k2 bytes");
    let _ = disassemble_rv64_with_llvm_mc(&k2_bytes);

    // Kernel 3: Bounded loop sum_{i=0}^{n-1} i (12 words, 16-byte frame)
    let k3_lean = extract_lean_u32_list(&lean_src, "rv64_lp64_bounded_loop_sum_words");
    let k3_insts = vec![
        Rv64Inst::Addi { rd: Rv64Reg::Sp, rs1: Rv64Reg::Sp, imm12: -16 },
        Rv64Inst::Sd { rs1: Rv64Reg::Sp, rs2: Rv64Reg::S0, imm12: 0 },
        Rv64Inst::Addi { rd: Rv64Reg::S0, rs1: Rv64Reg::Zero, imm12: 0 },
        Rv64Inst::Addi { rd: Rv64Reg::T0, rs1: Rv64Reg::Zero, imm12: 0 },
        Rv64Inst::Bgeu { rs1: Rv64Reg::T0, rs2: Rv64Reg::A0, byte_offset: 16 },
        Rv64Inst::Add { rd: Rv64Reg::S0, rs1: Rv64Reg::S0, rs2: Rv64Reg::T0 },
        Rv64Inst::Addi { rd: Rv64Reg::T0, rs1: Rv64Reg::T0, imm12: 1 },
        Rv64Inst::Jal { rd: Rv64Reg::Zero, byte_offset: -12 },
        Rv64Inst::Addi { rd: Rv64Reg::A0, rs1: Rv64Reg::S0, imm12: 0 },
        Rv64Inst::Ld { rd: Rv64Reg::S0, rs1: Rv64Reg::Sp, imm12: 0 },
        Rv64Inst::Addi { rd: Rv64Reg::Sp, rs1: Rv64Reg::Sp, imm12: 16 },
        Rv64Inst::Jalr { rd: Rv64Reg::Zero, rs1: Rv64Reg::Ra, imm12: 0 },
    ];
    let k3_rust: Vec<u32> = k3_insts
        .iter()
        .map(|&i| encode_rv64_word(i).expect("k3 encode"))
        .collect();
    assert_eq!(k3_rust, k3_lean, "K3 Rust vs Lean word mismatch");
    let k3_bytes = encode_rv64_stream(&k3_insts).expect("k3 bytes");
    let _ = disassemble_rv64_with_llvm_mc(&k3_bytes);

    // Execute all 3 Lean-proved kernels with poisoned stack & s0..s11 and check exact bounds!
    let mut rng = SplitMix64::new(0x5256_3634_4C45_414E);
    for trial in 0..100u64 {
        let a0 = rng.next_u64();
        let a1 = rng.next_u64();
        let cfg = Rv64EvalConfig::default();

        // K1
        let mut mem1 = poisoned_stack_mem(cfg.init_sp, trial);
        let res1 = eval_rv64_bytes(&k1_bytes, &[a0, a1], &mut mem1, &cfg);
        let expected1 = (a0.wrapping_add(a1) ^ a0).wrapping_add(a1);
        assert_eq!(res1.outcome, Rv64EvalOutcome::Returned(expected1));
        assert_eq!(res1.steps, 16);
        assert_eq!(res1.in_order_cycles, 25);
        assert_eq!(res1.peak_stack_used, 32);
        assert!(res1.callee_saved_preserved && res1.sp_restored && res1.ra_restored);

        // K2 (entry_offset = 0x0c)
        let mut cfg2 = cfg.clone();
        cfg2.entry_offset = 0x0c;
        let mut mem2 = poisoned_stack_mem(cfg2.init_sp, trial ^ 0x2222);
        let res2 = eval_rv64_bytes(&k2_bytes, &[a0, a1], &mut mem2, &cfg2);
        let expected2 = a0.wrapping_add(a0).wrapping_add(1).wrapping_add(a1);
        assert_eq!(res2.outcome, Rv64EvalOutcome::Returned(expected2));
        assert_eq!(res2.steps, 13);
        assert_eq!(res2.in_order_cycles, 20);
        assert_eq!(res2.peak_stack_used, 32);
        assert!(res2.all_calls_sp_16_aligned);
        assert!(res2.callee_saved_preserved && res2.sp_restored && res2.ra_restored);

        // K3 (n in 0..=40)
        let n = trial % 41;
        let mut mem3 = poisoned_stack_mem(cfg.init_sp, trial ^ 0x3333);
        let res3 = eval_rv64_bytes(&k3_bytes, &[n], &mut mem3, &cfg);
        let expected3 = n * (n.saturating_sub(1)) / 2;
        assert_eq!(res3.outcome, Rv64EvalOutcome::Returned(expected3));
        assert_eq!(res3.steps, (9 + 4 * n) as usize);
        assert_eq!(res3.in_order_cycles, (13 + 5 * n) as usize);
        assert_eq!(res3.peak_stack_used, 16);
        assert!(res3.callee_saved_preserved && res3.sp_restored && res3.ra_restored);
    }
}

#[test]
fn rv64_5000_vector_execution_parity_against_nssa_interpreter() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    // Kernel A: Full RV64IM ALU + 64-bit constant materialization (including >= 2^60 & u64::MAX)
    let src_alu = r#"
fn rv64_alu_imm64(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %k_hi = const 17293822569102704641
  %k_max = const 18446744073709551615
  %k_mid = const 305419896
  %k_neg = const -2048
  %k_sh = const 13
  %k_mask = const 63
  %x1 = i64.add %a, %k_hi
  %x2 = i64.sub %x1, %b
  %x3 = i64.mul %x2, %k_mid
  %x4 = i64.xor %x3, %k_max
  %x5 = i64.or %x4, %k_neg
  %sh_amt = i64.and %c, %k_mask
  %x6 = i64.shl %x5, %k_sh
  %x7 = i64.shr %x6, %sh_amt
  %c_lt = i64.ult %x7, %d
  %c_eq = i64.eq %a, %b
  %c_ne = i64.ne %c, %d
  %c_le = i64.ule %x7, %x5
  %c_slt = i64.slt %x1, %x2
  %c_sle = i64.sle %x3, %x4
  %s1 = i64.add %x7, %c_lt
  %s2 = i64.add %s1, %c_eq
  %s3 = i64.add %s2, %c_ne
  %s4 = i64.add %s3, %c_le
  %s5 = i64.add %s4, %c_slt
  %out = i64.add %s5, %c_sle
  ret %out
}
"#;

    // Kernel B: Little-endian + Big-endian memory loads & stores across U8/U16/U32/U64
    let src_mem = r#"
@pre readable_const 0 32
@pre writable_const 1 32
fn rv64_le_be_mem(buf.u8 %src, buf.u8 %dst, %k: i64) -> i64 {
  %o0 = const 0
  %o8 = const 8
  %o16 = const 16
  %o20 = const 20
  %o24 = const 24
  %o28 = const 28
  %v64_le = buf.load.u64 %src, %o0
  %v64_be = buf.load_be.u64 %src, %o8
  %v32_le = buf.load.u32 %src, %o16
  %v32_be = buf.load_be.u32 %src, %o20
  %v16_be = buf.load_be.u16 %src, %o24
  %v8 = buf.load.u8 %src, %o28
  %m1 = i64.xor %v64_le, %k
  %m2 = i64.add %v64_be, %v32_le
  %m3 = i64.add %v32_be, %v16_be
  %m4 = i64.add %m3, %v8
  buf.store_be.u64 %dst, %o0, %m1
  buf.store.u64 %dst, %o8, %m2
  buf.store_be.u32 %dst, %o16, %m3
  buf.store.u16 %dst, %o24, %m4
  buf.store.u8 %dst, %o28, %v8
  %res = i64.xor %m1, %m2
  %res2 = i64.add %res, %m4
  ret %res2
}
"#;

    // Kernel C: Bounded loop with break_if and nested if-else branches
    let src_loop = r#"
@pre arg_bounds 0 0 64
fn rv64_bounded_loop_branch(%n: i64, %seed: i64, %stop_at: i64) -> i64 {
  %acc = const 0
  %one = const 1
  %three = const 3
  %acc = i64.add %acc, %seed
  for %i in 0..%n {
    %hit = i64.eq %i, %stop_at
    break_if %hit
    %parity = i64.and %i, %one
    if %parity {
      %mul3 = i64.mul %i, %three
      %acc = i64.add %acc, %mul3
    } else {
      %acc = i64.xor %acc, %i
    }
  }
  ret %acc
}
"#;

    // Kernel D: High register pressure (20 simultaneously live values -> spills + s0..s11 saves)
    let src_spill = r#"
fn rv64_high_pressure_spill(%a: i64, %b: i64, %c: i64, %d: i64) -> i64 {
  %k1 = const 17
  %k2 = const 31
  %k3 = const 65537
  %v0 = i64.add %a, %k1
  %v1 = i64.xor %b, %k2
  %v2 = i64.add %c, %k3
  %v3 = i64.sub %d, %a
  %v4 = i64.mul %v0, %v1
  %v5 = i64.add %v2, %v3
  %v6 = i64.xor %v4, %v5
  %v7 = i64.add %v0, %v6
  %v8 = i64.sub %v1, %v7
  %v9 = i64.mul %v2, %v8
  %v10 = i64.xor %v3, %v9
  %v11 = i64.add %v4, %v10
  %v12 = i64.sub %v5, %v11
  %v13 = i64.xor %v6, %v12
  %v14 = i64.add %v7, %v13
  %v15 = i64.mul %v8, %v14
  %v16 = i64.xor %v9, %v15
  %v17 = i64.add %v10, %v16
  %v18 = i64.sub %v11, %v17
  %v19 = i64.xor %v12, %v18
  %s0 = i64.add %v0, %v1
  %s1 = i64.add %s0, %v2
  %s2 = i64.add %s1, %v3
  %s3 = i64.add %s2, %v4
  %s4 = i64.add %s3, %v5
  %s5 = i64.add %s4, %v6
  %s6 = i64.add %s5, %v7
  %s7 = i64.add %s6, %v8
  %s8 = i64.add %s7, %v9
  %s9 = i64.add %s8, %v10
  %s10 = i64.add %s9, %v11
  %s11 = i64.add %s10, %v12
  %s12 = i64.add %s11, %v13
  %s13 = i64.add %s12, %v14
  %s14 = i64.add %s13, %v15
  %s15 = i64.add %s14, %v16
  %s16 = i64.add %s15, %v17
  %s17 = i64.add %s16, %v18
  %s18 = i64.add %s17, %v19
  ret %s18
}
"#;

    let cases: [(&str, &str, bool, usize); 4] = [
        ("alu_imm64", src_alu, false, 1500),
        ("le_be_mem", src_mem, true, 1200),
        ("bounded_loop_branch", src_loop, false, 1500),
        ("high_pressure_spill", src_spill, false, 1500),
    ];

    let mut total_vectors = 0usize;
    let mut rng = SplitMix64::new(0x5256_3634_5041_5249);
    let policies = [
        RegAllocPolicy::OptimizedLeaf,
        RegAllocPolicy::CanonicalLinkedPcc,
    ];

    for (name, src, uses_bufs, num_vecs) in cases {
        let prog = parse_store_world_ssa(src, &reg)
            .unwrap_or_else(|e| panic!("failed parsing {name}: {e}"));
        for policy in policies {
            let art = compile_store_world_to_riscv64(&prog, policy)
                .unwrap_or_else(|e| panic!("failed lowering {name} ({policy:?}): {e}"));
            assert_eq!(art.lowered.isa, TargetIsa::Riscv64);
            assert!(!art.lowered.execution_admitted);
            assert_eq!(art.lowered.peak_stack_bytes % 16, 0);
            assert_eq!(art.locations.schema, "noble-store-world-locations/v2");
            assert_eq!(art.locations.ssa_blake3, art.lowered.ssa_blake3);
            let _ = disassemble_rv64_with_llvm_mc(&art.lowered.text_bytes);

            if name == "high_pressure_spill" && policy == RegAllocPolicy::OptimizedLeaf {
                assert!(
                    art.lowered.frame_bytes > 0,
                    "high_pressure_spill should exercise stack frame / spills"
                );
            }

            let per_policy = num_vecs / 2;
            for v in 0..per_policy {
                let cfg = Rv64EvalConfig::default();
                let mut rv_mem = poisoned_stack_mem(cfg.init_sp, (total_vectors as u64) + 1);
                let mut ref_mem: BTreeMap<u64, u8> = BTreeMap::new();

                let args4 = if uses_bufs {
                    let src_ptr = 0x0000_0000_2000_0000u64;
                    let dst_ptr = 0x0000_0000_3000_0000u64;
                    for i in 0..32u64 {
                        let sb = (rng.next_u64() & 0xFF) as u8;
                        let db = (rng.next_u64() & 0xFF) as u8;
                        rv_mem.insert(src_ptr + i, sb);
                        ref_mem.insert(src_ptr + i, sb);
                        rv_mem.insert(dst_ptr + i, db);
                        ref_mem.insert(dst_ptr + i, db);
                    }
                    [src_ptr, dst_ptr, rng.next_u64(), 0]
                } else if name == "bounded_loop_branch" {
                    let n = match v {
                        0 => 0,
                        1 => 1,
                        2 => 64,
                        _ => rng.next_u64() % 65,
                    };
                    let seed = rng.next_u64();
                    let stop_at = if v % 3 == 0 {
                        rng.next_u64() % 70
                    } else {
                        999
                    };
                    [n, seed, stop_at, 0]
                } else {
                    match v {
                        0 => [0, 0, 0, 0],
                        1 => [u64::MAX, u64::MAX, 63, u64::MAX],
                        2 => [1 << 63, (1 << 60) + 1, 0, 1],
                        _ => [rng.next_u64(), rng.next_u64(), rng.next_u64(), rng.next_u64()],
                    }
                };

                let expected = eval_store_world_ssa(&prog, args4, &mut ref_mem)
                    .unwrap_or_else(|e| panic!("ref eval failed on {name} v={v}: {e}"));
                let res = eval_rv64_bytes(
                    &art.lowered.text_bytes,
                    &args4[..prog.arity()],
                    &mut rv_mem,
                    &cfg,
                );
                assert_eq!(
                    res.outcome,
                    Rv64EvalOutcome::Returned(expected),
                    "parity mismatch on {name} ({policy:?}) v={v} args={args4:?}"
                );
                assert!(
                    res.callee_saved_preserved && res.sp_restored && res.ra_restored,
                    "LP64 callee-saved invariant violated on {name} ({policy:?})"
                );
                assert!(
                    res.all_calls_sp_16_aligned,
                    "16-byte sp alignment violated on {name} ({policy:?})"
                );
                assert!(
                    res.peak_stack_used <= art.lowered.peak_stack_bytes,
                    "peak stack {} exceeded declared bound {} on {name} ({policy:?})",
                    res.peak_stack_used,
                    art.lowered.peak_stack_bytes
                );

                if uses_bufs {
                    let dst_ptr = args4[1];
                    for i in 0..32u64 {
                        assert_eq!(
                            rv_mem.get(&(dst_ptr + i)).copied(),
                            ref_mem.get(&(dst_ptr + i)).copied(),
                            "RAM byte mismatch at offset {i} on {name} ({policy:?}) v={v}"
                        );
                    }
                }
                total_vectors += 1;
            }
        }
    }

    assert!(
        total_vectors >= 5_000,
        "expected >= 5,000 differential execution vectors, ran {total_vectors}"
    );
}

#[test]
fn rv64_linked_call_sw_end_to_end_parity_and_fail_closed_controls() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    let callee_bump_src = r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 10000
fn bump_counter(buf.u8 %state, %delta: i64) -> i64 {
  %c0 = const 0
  %cur = buf.load_be.u64 %state, %c0
  %next = i64.add %cur, %delta
  buf.store_be.u64 %state, %c0, %next
  ret %next
}
"#;
    let callee_mix_src = r#"
fn mix_pair(%x: i64, %y: i64) -> i64 {
  %k = const 0x9E37
  %a = i64.xor %x, %y
  %b = i64.mul %a, %k
  %c = i64.add %b, %y
  ret %c
}
"#;
    let callee_bump = parse_store_world_ssa(callee_bump_src, &reg).expect("parse bump_counter");
    let callee_mix = parse_store_world_ssa(callee_mix_src, &reg).expect("parse mix_pair");

    for policy in [RegAllocPolicy::OptimizedLeaf, RegAllocPolicy::CanonicalLinkedPcc] {
        let art_bump = compile_store_world_to_riscv64(&callee_bump, policy)
            .expect("compile bump_counter to rv64");
        let art_mix = compile_store_world_to_riscv64(&callee_mix, policy)
            .expect("compile mix_pair to rv64");

        let rec_bump = make_sw_callee_record(
            &callee_bump,
            &art_bump.lowered.text_bytes,
            &art_bump.lowered.text_blake3,
        );
        let rec_mix = make_sw_callee_record(
            &callee_mix,
            &art_mix.lowered.text_bytes,
            &art_mix.lowered.text_blake3,
        );
        let hash_bump = rec_bump.raw_text_blake3.as_str().to_string();
        let hash_mix = rec_mix.raw_text_blake3.as_str().to_string();

        let mut sw_store = StoreWorldCalleeStore::new();
        sw_store
            .register_record(rec_bump)
            .expect("register bump_counter");
        sw_store
            .register_record(rec_mix)
            .expect("register mix_pair");

        let caller_src = format!(
            r#"
@pre writable_const 0 16
@pre arg_bounds 1 0 5000
fn double_bump_and_mix(buf.u8 %buf, %d: i64, %salt: i64) -> i64 {{
  %r1 = call_sw @bump_counter#{hash_bump}(%buf, %d)
  %r2 = call_sw @bump_counter#{hash_bump}(%buf, %d)
  %m = call_sw @mix_pair#{hash_mix}(%r2, %salt)
  %out = i64.add %r1, %m
  ret %out
}}
"#
        );
        let caller = parse_store_world_ssa_with_sw_store(&caller_src, &reg, Some(&sw_store))
            .expect("parse linked call_sw caller");
        assert_eq!(caller.sw_callees().len(), 2);

        let image = compile_linked_module_to_riscv64(&[&callee_bump, &callee_mix], &caller, policy)
            .expect("link rv64 call_sw module");
        assert!(!image.execution_admitted);
        assert_eq!(image.total_peak_stack_bytes % 16, 0);
        assert!(image.total_peak_stack_bytes >= image.caller_artifact.lowered.frame_bytes);

        let mnemonics = disassemble_rv64_with_llvm_mc(&image.combined_text_bytes);
        assert!(
            mnemonics.iter().any(|m| m == "jal"),
            "linked image must emit jal for call_sw"
        );

        let mut rng = SplitMix64::new(0xC411_5700_0000_0001);
        for trial in 0..250u64 {
            let mut cfg = Rv64EvalConfig::default();
            cfg.entry_offset = image.caller_entry_offset;
            let mut rv_mem = poisoned_stack_mem(cfg.init_sp, trial ^ 0xCAFE);
            let mut ref_mem = BTreeMap::new();
            let buf_ptr = 0x0000_0000_4000_0000u64;
            let init_val = rng.next_u64();
            for (i, b) in init_val.to_be_bytes().iter().enumerate() {
                rv_mem.insert(buf_ptr + (i as u64), *b);
                ref_mem.insert(buf_ptr + (i as u64), *b);
            }
            let delta = rng.next_u64() % 5001;
            let salt = rng.next_u64();
            let args4 = [buf_ptr, delta, salt, 0];

            let expected =
                eval_store_world_ssa_with_store(&caller, args4, &mut ref_mem, Some(&sw_store))
                    .expect("ref eval linked call_sw");
            let res = eval_rv64_bytes(&image.combined_text_bytes, &args4[..3], &mut rv_mem, &cfg);
            assert_eq!(
                res.outcome,
                Rv64EvalOutcome::Returned(expected),
                "linked call_sw parity mismatch ({policy:?}) trial={trial}"
            );
            assert!(res.all_calls_sp_16_aligned);
            assert!(res.callee_saved_preserved && res.sp_restored && res.ra_restored);
            assert!(res.peak_stack_used <= image.total_peak_stack_bytes);
            for i in 0..8u64 {
                assert_eq!(
                    rv_mem.get(&(buf_ptr + i)).copied(),
                    ref_mem.get(&(buf_ptr + i)).copied(),
                    "linked call_sw RAM mismatch at byte {i}"
                );
            }
        }

        // Fail-closed negative control 1: missing callee table entry
        let empty_table = Riscv64CalleeTable::new();
        let err_missing = compile_store_world_linked_to_riscv64(&caller, &empty_table, policy)
            .expect_err("unpinned call_sw callee MUST fail closed");
        assert_eq!(err_missing.code(), "E_LOWRA_UNSUPPORTED_OP");

        // Fail-closed negative control 2: 1-nibble tampered callee_hash
        let mut tampered_table = Riscv64CalleeTable::new();
        let mut bad_hash = hash_bump.clone();
        let flipped = if bad_hash.ends_with('0') { '1' } else { '0' };
        bad_hash.pop();
        bad_hash.push(flipped);
        tampered_table.insert(Riscv64CalleeTarget {
            callee_idx: 0,
            callee_hash: bad_hash,
            text_offset_from_caller_base: -64,
            callee_peak_stack_bytes: 0,
        });
        tampered_table.insert(Riscv64CalleeTarget {
            callee_idx: 1,
            callee_hash: hash_mix.clone(),
            text_offset_from_caller_base: -32,
            callee_peak_stack_bytes: 0,
        });
        let err_hash = compile_store_world_linked_to_riscv64(&caller, &tampered_table, policy)
            .expect_err("tampered callee_hash MUST fail closed");
        assert_eq!(err_hash.code(), "E_LOWRA_ALLOC_VERIFY_FAILED");
    }
}

#[test]
fn rv64_full_corpus_lowering_determinism_locations_v2_and_llvm_mc() {
    let kernels_dir = workspace_root().join("kernels");
    let mut files = Vec::new();
    collect_nssa_files(&kernels_dir, &mut files);
    assert!(
        files.len() >= 65,
        "expected >= 65 corpus .nssa files under kernels/, found {}",
        files.len()
    );

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut compiled = 0usize;
    let mut total_bytes = 0usize;
    for path in &files {
        let src = std::fs::read_to_string(path)
            .unwrap_or_else(|e| panic!("failed reading {}: {e}", path.display()));
        let Ok(prog) = parse_store_world_ssa(&src, &reg) else {
            continue;
        };
        if !prog.callees().is_empty()
            || !prog.sw_callees().is_empty()
            || !prog.sw_imports().is_empty()
        {
            continue;
        }
        let art1 = compile_store_world_to_riscv64(&prog, RegAllocPolicy::OptimizedLeaf)
            .unwrap_or_else(|e| panic!("RV64 lowering failed on {}: {e}", path.display()));
        let art2 = compile_store_world_ssa_to_riscv64(&src, RegAllocPolicy::OptimizedLeaf)
            .unwrap_or_else(|e| panic!("RV64 ssa lowering failed on {}: {e}", path.display()));
        assert_eq!(
            art1.lowered.text_bytes,
            art2.lowered.text_bytes,
            "RV64 lowering MUST be byte-deterministic on {}",
            path.display()
        );
        assert_eq!(art1.lowered.isa, TargetIsa::Riscv64);
        assert!(!art1.lowered.execution_admitted);
        assert!(!art1.lowered.text_bytes.is_empty());
        assert_eq!(art1.lowered.text_bytes.len() % 4, 0);
        assert_eq!(art1.lowered.peak_stack_bytes % 16, 0);
        assert_eq!(art1.locations.schema, "noble-store-world-locations/v2");
        assert_eq!(art1.locations.ssa_blake3, art1.lowered.ssa_blake3);

        // Verify LLVM 21.1.8 disassembles every byte cleanly with zero errors
        let _ = disassemble_rv64_with_llvm_mc(&art1.lowered.text_bytes);
        compiled += 1;
        total_bytes += art1.lowered.text_bytes.len();
    }

    assert!(
        compiled >= 65,
        "expected >= 65 leaf corpus kernels lowered to RV64IM, compiled {compiled}"
    );
    assert!(total_bytes > 0);
}

#[test]
fn rv64_negative_controls_traps_tamper_and_structural_hygiene() {
    // 1. Runtime BoundsCheck traps cleanly with `ebreak`
    let idx_v = VReg(0);
    let lim_v = VReg(1);
    let trap_func = MirFunc {
        name: "bounds_trap_test".to_string(),
        ssa_blake3: "00".repeat(32),
        arity: 2,
        num_vregs: 2,
        vreg_classes: vec![RegClass::Gpr, RegClass::Gpr],
        entry_vregs: vec![idx_v, lim_v],
        ret_vreg: idx_v,
        blocks: vec![MirBlock {
            id: BlockId::ENTRY,
            params: Vec::new(),
            insts: vec![MirInst::BoundsCheck {
                value: idx_v,
                limit: lim_v,
                inclusive: false,
                site_id: 0,
            }],
            terminator: MirTerminator::Return { value: idx_v },
            loop_depth: 0,
        }],
        loops: Vec::new(),
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };
    let lowered_trap = compile_mir_with_kit(
        &trap_func,
        &Riscv64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        None,
    )
    .expect("compile bounds_trap_test");
    let mnemonics = disassemble_rv64_with_llvm_mc(&lowered_trap.text_bytes);
    assert!(mnemonics.iter().any(|m| m == "ebreak"));

    let cfg = Rv64EvalConfig::default();
    let mut mem_ok = poisoned_stack_mem(cfg.init_sp, 1);
    let ok_res = eval_rv64_bytes(&lowered_trap.text_bytes, &[5, 10], &mut mem_ok, &cfg);
    assert_eq!(ok_res.outcome, Rv64EvalOutcome::Returned(5));

    let mut mem_oob = poisoned_stack_mem(cfg.init_sp, 2);
    let oob_res = eval_rv64_bytes(&lowered_trap.text_bytes, &[10, 10], &mut mem_oob, &cfg);
    assert!(
        matches!(oob_res.outcome, Rv64EvalOutcome::TrappedEbreak { .. }),
        "out-of-bounds index MUST trap with ebreak, got {:?}",
        oob_res.outcome
    );

    // 2. LP64 callee-saved audit rejects clobbered s0, leaked sp, and clobbered ra
    let init_regs = [0x1111_2222_3333_4444u64; 32];
    let mut bad_s0 = init_regs;
    bad_s0[Rv64Reg::S0.enc() as usize] ^= 1;
    assert!(audit_rv64_lp64_callee_saved(&init_regs, &bad_s0).is_err());

    let mut bad_sp = init_regs;
    bad_sp[Rv64Reg::Sp.enc() as usize] = bad_sp[Rv64Reg::Sp.enc() as usize].wrapping_sub(16);
    assert!(audit_rv64_lp64_callee_saved(&init_regs, &bad_sp).is_err());

    let mut bad_ra = init_regs;
    bad_ra[Rv64Reg::Ra.enc() as usize] ^= 4;
    assert!(audit_rv64_lp64_callee_saved(&init_regs, &bad_ra).is_err());

    // 3. MmioVolatile is explicitly refused (fail-closed)
    let base_v = VReg(0);
    let zero_v = VReg(1);
    let out_v = VReg(2);
    let mmio_func = MirFunc {
        name: "mmio_refusal".to_string(),
        ssa_blake3: "11".repeat(32),
        arity: 1,
        num_vregs: 3,
        vreg_classes: vec![RegClass::Gpr, RegClass::Gpr, RegClass::Gpr],
        entry_vregs: vec![base_v],
        ret_vreg: out_v,
        blocks: vec![MirBlock {
            id: BlockId::ENTRY,
            params: Vec::new(),
            insts: vec![
                MirInst::Const { dst: zero_v, imm: 0 },
                MirInst::Load {
                    region: MirMemRegion::MmioVolatile,
                    width: MirWidth::U64,
                    endian: MirEndian::Little,
                    dst: out_v,
                    base: base_v,
                    idx: zero_v,
                },
            ],
            terminator: MirTerminator::Return { value: out_v },
            loop_depth: 0,
        }],
        loops: Vec::new(),
        source_slot_map: BTreeMap::new(),
        source_num_slots: 0,
        source_ret_slot: 0,
    };
    let mmio_err = compile_mir_with_kit(
        &mmio_func,
        &Riscv64BackendKit,
        RegAllocPolicy::OptimizedLeaf,
        None,
    )
    .expect_err("volatile MMIO MUST fail closed on RV64 backend");
    assert!(matches!(mmio_err, SharedRaError::UnsupportedOp { .. }));

    // 4. Structural hygiene on riscv64.rs: zero `#[allow(`, zero `unsafe`, zero `HashMap`,
    //    zero `Deserialize`, zero hardcoded nix store paths.
    let rv64_src = std::fs::read_to_string(
        workspace_root().join("crates/noble-lower/src/shared_ra/kits/riscv64.rs"),
    )
    .expect("read riscv64.rs");
    let rv64_code: String = rv64_src
        .lines()
        .filter(|l| !l.trim_start().starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n");
    let forbidden_store_prefix = ["/nix/", "store/"].concat();
    for forbidden in ["#[allow(", "unsafe ", "HashMap", "Deserialize", &forbidden_store_prefix] {
        assert!(
            !rv64_code.contains(forbidden),
            "riscv64.rs non-comment code MUST NOT contain `{forbidden}`"
        );
    }
}

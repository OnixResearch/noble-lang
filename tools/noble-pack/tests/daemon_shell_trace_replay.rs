#![forbid(unsafe_code)]
//! Deterministic Crash-Injection Effect-Trace Replay & Hexagonal Port-Isolation
//! Suite for `noble-pack` (`r[DSHELL-REPLAY-01]`).
//!
//! Wires `noble_pcc_core::daemon_shell_trace_core`
//! (`StageSections -> ComputeDigests -> SealHeader -> Sign` + `Crash`) directly
//! alongside `noble_pack`'s pure `#![no_std]` packing/verification core and
//! hexagonal ports (`InMemoryByteSource`, `InMemoryContainerSink`), injecting
//! crashes at EVERY boundary `0..=4`, verifying deterministic atomic emission,
//! zero partial/unsealed package exposure, and fail-closed rejection of
//! `SealBeforeDigests` and `SignBeforeSeal`.

use std::fs;
use std::path::Path;

use noble_pack::format::{
    hex_encode, pack_npkg, parse_and_verify_npkg_integrity, NpkgMetadata, NpkgMetadataSymbol,
    PackInputs,
};
use noble_pack::isa::ELF_MACHINE_X86_64;
use noble_pack::ports::{
    ByteSourcePort, ContainerSinkPort, InMemoryByteSource, InMemoryContainerSink,
};
use noble_pcc_core::daemon_shell_trace_core::{
    init_pack_emit_trace, step_pack_emit_trace, verify_pack_emit_trace, DaemonTraceError,
    PackEmitOp, PackEmitStage,
};

fn build_synthetic_elf64(code: &[u8]) -> Vec<u8> {
    let text_off: usize = 4096;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&ELF_MACHINE_X86_64.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[32..40].copy_from_slice(&64u64.to_le_bytes());
    elf[52..54].copy_from_slice(&64u16.to_le_bytes());
    elf[54..56].copy_from_slice(&56u16.to_le_bytes());
    elf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = 120usize;
    let code_len = u64::try_from(code.len()).expect("code len");
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&4096u64.to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&code_len.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&code_len.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    elf[text_off..text_off + code.len()].copy_from_slice(code);
    elf
}

fn sample_metadata(code: &[u8]) -> NpkgMetadata {
    NpkgMetadata {
        schema: "npkg-metadata/v1".to_string(),
        package_name: "trace_replay_kernel.so".to_string(),
        git_commit: Some("01234567".to_string()),
        verification_tier: "T1_NATIVE_BYTES".to_string(),
        evidence_scope: Some("authenticated_bytes".to_string()),
        semantic_admission: Some(false),
        isa_required: "x86_64+avx2".to_string(),
        spec_id: "aa".repeat(32),
        contract_id: "bb".repeat(32),
        abi_id: "cc".repeat(32),
        text_vaddr: Some(4096),
        max_stack_bound_bytes: Some(32),
        symbols: vec![NpkgMetadataSymbol {
            name: "replay_entry".to_string(),
            vaddr: Some(4096),
            exec_offset: None,
            size_bytes: u32::try_from(code.len()).expect("len"),
            stack_bound_bytes: 32,
            isa_required: "x86_64+avx2".to_string(),
            artifact_blake3: Some(hex_encode(blake3::hash(code).as_bytes())),
            nssa_source: None,
            lean_proof: None,
            lean_def: None,
            verification_tier: None,
            evidence_scope: None,
            semantic_admission: Some(false),
        }],
        isa_slices: Vec::new(),
        recipe_provenance: None,
    }
}

struct CrashInjectingPackEmitter {
    source: InMemoryByteSource,
    sink: InMemoryContainerSink,
    trace: Vec<PackEmitOp>,
}

impl CrashInjectingPackEmitter {
    fn new(elf: Vec<u8>) -> Self {
        let source = InMemoryByteSource::new().with_artifact("kernel.so", elf);
        Self {
            source,
            sink: InMemoryContainerSink::new(),
            trace: Vec::new(),
        }
    }

    fn emit_with_crash_at(&mut self, code: &[u8], crash_step: Option<usize>) -> bool {
        if crash_step == Some(0) {
            self.trace.push(PackEmitOp::Crash);
            return false;
        }

        // Step 1: StageSections
        let elf_bytes = self
            .source
            .read_artifact("kernel.so")
            .expect("read staged elf");
        self.trace.push(PackEmitOp::StageSections);
        if crash_step == Some(1) {
            self.trace.push(PackEmitOp::Crash);
            return false;
        }

        // Step 2: ComputeDigests
        let _elf_b3 = blake3::hash(&elf_bytes);
        self.trace.push(PackEmitOp::ComputeDigests);
        if crash_step == Some(2) {
            self.trace.push(PackEmitOp::Crash);
            return false;
        }

        // Step 3: SealHeader (build complete deterministic `.npkg` in memory BEFORE sink emit)
        let (pkg_bytes, _verified) = pack_npkg(PackInputs {
            elf_bytes: &elf_bytes,
            metadata: sample_metadata(code),
            witness_bytes: None,
            approval_bytes: None,
        })
        .expect("pack_npkg");
        self.trace.push(PackEmitOp::SealHeader);
        if crash_step == Some(3) {
            self.trace.push(PackEmitOp::Crash);
            return false;
        }

        // Step 4: Sign & deterministic atomic emit into ContainerSinkPort
        self.sink.write_container(&pkg_bytes).expect("atomic sink");
        self.trace.push(PackEmitOp::Sign);
        if crash_step == Some(4) {
            self.trace.push(PackEmitOp::Crash);
            return false;
        }
        true
    }
}

#[test]
fn pack_crash_injection_replay_every_syscall_boundary_0_to_4_deterministic() {
    let code = [0xC3u8; 16];
    let elf = build_synthetic_elf64(&code);
    let mut reference_bytes: Option<Vec<u8>> = None;

    for crash_step in 0..=4usize {
        let mut emitter = CrashInjectingPackEmitter::new(elf.clone());
        let completed = emitter.emit_with_crash_at(&code, Some(crash_step));
        assert!(!completed);

        // Crash before step 4 MUST leave sink empty (zero partial/unsealed package exposure!).
        if crash_step < 4 {
            assert!(
                emitter.sink.bytes().is_none(),
                "unsealed package exposed at crash step {crash_step}"
            );
        } else {
            let emitted = emitter.sink.bytes().expect("emitted at step 4");
            let reparsed = parse_and_verify_npkg_integrity(emitted)
                .expect("emitted package must verify cleanly");
            assert_eq!(reparsed.symbols().len(), 1);
        }

        // Clean post-crash emission must succeed deterministically with bit-exact bytes.
        assert!(emitter.emit_with_crash_at(&code, None));
        let emitted = emitter.sink.bytes().expect("post-crash emitted bytes");
        let reparsed =
            parse_and_verify_npkg_integrity(emitted).expect("post-crash emitted package valid");
        assert_eq!(reparsed.symbols()[0].name, "replay_entry");
        match &reference_bytes {
            None => reference_bytes = Some(emitted.to_vec()),
            Some(ref_b) => assert_eq!(
                emitted,
                ref_b.as_slice(),
                "noble-pack emission must be bit-for-bit deterministic across crash replays"
            ),
        }

        let final_st = verify_pack_emit_trace(&emitter.trace)
            .expect("Verus pack emit trace verifier must accept crash-safe trace");
        assert_eq!(final_st.stage, PackEmitStage::Emitted);
        assert!(!final_st.unsealed_or_corrupt_emit);
    }
}

#[test]
fn pack_negative_controls_reject_seal_before_digests_and_sign_before_seal() {
    let s0 = init_pack_emit_trace();
    assert_eq!(
        step_pack_emit_trace(s0, PackEmitOp::SealHeader),
        Err(DaemonTraceError::SealBeforeDigests)
    );
    assert_eq!(
        step_pack_emit_trace(s0, PackEmitOp::Sign),
        Err(DaemonTraceError::SignBeforeSeal)
    );
    let s1 = step_pack_emit_trace(s0, PackEmitOp::StageSections).expect("stage");
    assert_eq!(
        step_pack_emit_trace(s1, PackEmitOp::SealHeader),
        Err(DaemonTraceError::SealBeforeDigests)
    );
    assert_eq!(
        step_pack_emit_trace(s1, PackEmitOp::Sign),
        Err(DaemonTraceError::SignBeforeSeal)
    );
    let s2 = step_pack_emit_trace(s1, PackEmitOp::ComputeDigests).expect("digests");
    assert_eq!(
        step_pack_emit_trace(s2, PackEmitOp::Sign),
        Err(DaemonTraceError::SignBeforeSeal)
    );
}

#[test]
fn pack_hexagonal_port_isolation_audit_zero_ambient_io_in_pure_core() {
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let forbidden_tokens = [
        "std::fs",
        "std::net",
        "std::process",
        "std::env",
        "SystemTime::now",
    ];
    for rel in ["src/elf.rs", "src/format.rs", "src/isa.rs", "src/ports.rs"] {
        let src = fs::read_to_string(manifest_dir.join(rel)).expect("read pure core file");
        for (line_no, raw) in src.lines().enumerate() {
            let code = raw.split("//").next().unwrap_or("");
            for tok in forbidden_tokens {
                assert!(
                    !code.contains(tok),
                    "ambient I/O token `{tok}` leaked into pure core `{rel}:{}`",
                    line_no + 1
                );
            }
        }
    }
}

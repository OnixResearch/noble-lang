#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]

extern crate alloc;

pub mod elf;
pub mod fleet_bundles;
pub mod format;
pub mod isa;
pub mod ports;
pub mod unpkg;
pub mod v3;
#[cfg(feature = "std")]
pub mod sql;
#[cfg(feature = "std")]
pub mod verify;

#[cfg(test)]
mod nostd_tests {
    use alloc::format;
    use alloc::string::{String, ToString};
    use alloc::vec;
    use alloc::vec::Vec;

    use crate::elf::{extract_elf64_exec, ElfError, ElfKind};
    use crate::format::{
        hex_encode, pack_fat_npkg, pack_npkg, parse_and_verify_npkg_integrity, FatPackInputs,
        FatSliceInput, NpkgError, NpkgMetadata, NpkgMetadataSymbol, PackInputs,
        NPKG_HEADER_HASH_COVERED, NPKG_PAGE_SIZE,
    };
    use crate::isa::{
        HostIsaCaps, IsaProfile, TargetArch, ELF_MACHINE_AARCH64, ELF_MACHINE_X86_64,
        WASM_BINARY_MAGIC,
    };
    use crate::ports::{
        ByteSourcePort, ContainerSinkPort, ExternalReceiptVerifierPort, InMemoryByteSource,
        InMemoryContainerSink,
    };

    /// Builds a minimal W^X-clean synthetic ELF64 `ET_DYN` with a single `PF_R | PF_X`
    /// `PT_LOAD` segment at file offset / vaddr `0x1000`.
    fn build_synthetic_elf64(e_machine: u16, code: &[u8]) -> Vec<u8> {
        let text_off: usize = 4096;
        let mut elf = vec![0u8; text_off + code.len()];
        elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
        elf[4] = 2; // ELFCLASS64
        elf[5] = 1; // ELFDATA2LSB
        elf[6] = 1; // EV_CURRENT
        elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
        elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
        elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
        elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum = 2

        // PHDR 0: PT_LOAD PF_R
        let p0 = 64usize;
        elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
        elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
        elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
        elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
        elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

        // PHDR 1: PT_LOAD PF_R | PF_X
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

    fn build_synthetic_wasm(body: &[u8]) -> Vec<u8> {
        let mut out = Vec::with_capacity(WASM_BINARY_MAGIC.len() + body.len());
        out.extend_from_slice(&WASM_BINARY_MAGIC);
        out.extend_from_slice(body);
        out
    }

    fn sample_v1_metadata() -> NpkgMetadata {
        NpkgMetadata {
            schema: "npkg-metadata/v1".to_string(),
            package_name: "nostd_kernel.so".to_string(),
            git_commit: Some("cafebabe".to_string()),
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
                name: "kernel_entry".to_string(),
                vaddr: Some(4096),
                exec_offset: None,
                size_bytes: 16,
                stack_bound_bytes: 32,
                isa_required: "x86_64+avx2".to_string(),
                artifact_blake3: Some(hex_encode(blake3::hash(&[0xC3u8; 16]).as_bytes())),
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

    struct HashBindingReceiptVerifier {
        expected_payload_hex: String,
    }

    impl ExternalReceiptVerifierPort for HashBindingReceiptVerifier {
        fn verify_receipt_bytes(&self, receipt_json: &[u8], payload: &[u8]) -> Result<(), String> {
            let receipt_str =
                core::str::from_utf8(receipt_json).map_err(|_| "E_RECEIPT_UTF8".to_string())?;
            let actual_hex = hex_encode(blake3::hash(payload).as_bytes());
            if actual_hex != self.expected_payload_hex {
                return Err("E_RECEIPT_PAYLOAD_MISMATCH".to_string());
            }
            if !receipt_str.contains(&actual_hex) {
                return Err("E_RECEIPT_DIGEST_MISSING".to_string());
            }
            Ok(())
        }
    }

    #[test]
    fn nostd_v1_pack_verify_ports_and_one_bit_tamper_rejection() {
        let code = [0xC3u8; 16]; // ret sled
        let elf = build_synthetic_elf64(ELF_MACHINE_X86_64, &code);
        let payload_hex = hex_encode(blake3::hash(&elf).as_bytes());
        let witness = format!(r#"{{"artifact_blake3":"{payload_hex}"}}"#).into_bytes();
        let approval = br#"{"status":"approved"}"#.to_vec();

        // Exercise zero-OS Hexagonal Ports (`InMemoryByteSource` + `InMemoryContainerSink`).
        let source = InMemoryByteSource::new()
            .with_artifact("kernel.so", elf)
            .with_artifact("witness.json", witness)
            .with_artifact("approval.json", approval);
        assert_eq!(source.len(), 3);
        assert!(!source.is_empty());
        assert!(source.contains("kernel.so"));
        assert!(source.read_artifact("missing.so").is_err());

        let elf_bytes = source.read_artifact("kernel.so").expect("read elf");
        let witness_bytes = source.read_artifact("witness.json").expect("read witness");
        let approval_bytes = source
            .read_artifact("approval.json")
            .expect("read approval");

        let (pkg_bytes, verified) = pack_npkg(PackInputs {
            elf_bytes: &elf_bytes,
            metadata: sample_v1_metadata(),
            witness_bytes: Some(&witness_bytes),
            approval_bytes: Some(&approval_bytes),
        })
        .expect("v1 pack_npkg must succeed in no_std");

        let mut sink = InMemoryContainerSink::new();
        assert!(sink.bytes().is_none());
        sink.write_container(&pkg_bytes).expect("sink write");
        let stored = sink.bytes().expect("stored bytes");
        assert_eq!(stored, pkg_bytes.as_slice());

        let reparsed = parse_and_verify_npkg_integrity(stored).expect("reparse must succeed");
        assert_eq!(reparsed, verified);
        assert_eq!(sink.into_bytes().expect("into_bytes"), pkg_bytes);
        assert_eq!(reparsed.elf_kind(), ElfKind::Dyn);
        assert!(!reparsed.is_fat_multi_isa());
        assert_eq!(reparsed.header().exec_text_off % NPKG_PAGE_SIZE, 0);
        assert_eq!(reparsed.header().payload_off % NPKG_PAGE_SIZE, 0);
        assert_eq!(reparsed.symbols().len(), 1);
        assert_eq!(reparsed.symbols()[0].name, "kernel_entry");

        let verifier = HashBindingReceiptVerifier {
            expected_payload_hex: payload_hex,
        };
        verifier
            .verify_receipt_bytes(reparsed.witness(), reparsed.payload())
            .expect("receipt verifier port accepts matching payload");

        // 1-bit tamper rejection across every region: header, symtab, metadata,
        // zero-padding gap, exec_text, payload, witness, and approval.
        let h = reparsed.header();
        let probe_offsets = [
            ("header", 12usize),
            ("symtab", usize::try_from(h.symtab_off).expect("u")),
            ("metadata", usize::try_from(h.metadata_off).expect("u")),
            (
                "padding",
                usize::try_from(h.metadata_off + h.metadata_len).expect("u"),
            ),
            ("exec_text", usize::try_from(h.exec_text_off).expect("u")),
            ("payload", usize::try_from(h.payload_off).expect("u")),
            ("witness", usize::try_from(h.witness_off).expect("u")),
            ("approval", usize::try_from(h.approval_off).expect("u")),
        ];
        for (region, off) in probe_offsets {
            let mut tampered = pkg_bytes.clone();
            tampered[off] ^= 0x01;
            let err = parse_and_verify_npkg_integrity(&tampered)
                .expect_err("1-bit tamper must be rejected fail-closed");
            if region == "padding" {
                assert!(
                    matches!(err, NpkgError::NonZeroPaddingByte { .. }),
                    "expected NonZeroPaddingByte for {region}, got {err}"
                );
            }
        }
    }

    #[test]
    fn nostd_fat_v2_pack_isa_dispatch_and_tamper_rejection() {
        let x86_avx512 = build_synthetic_elf64(ELF_MACHINE_X86_64, &[0x90u8; 16]);
        let x86_avx2 = build_synthetic_elf64(ELF_MACHINE_X86_64, &[0xC3u8; 16]);
        let x86_base = build_synthetic_elf64(ELF_MACHINE_X86_64, &[0xCCu8; 16]);
        let arm_neon = build_synthetic_elf64(
            ELF_MACHINE_AARCH64,
            [0xD6, 0x5F, 0x03, 0xC0].repeat(4).as_slice(),
        );
        let wasm_mod = build_synthetic_wasm(&[0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]);

        let spec_id = "12".repeat(32);
        let contract_id = "34".repeat(32);
        let make_sym = |isa: &str, size: u32, stack: u32| NpkgMetadataSymbol {
            name: "dispatch_fn".to_string(),
            vaddr: None,
            exec_offset: Some(0),
            size_bytes: size,
            stack_bound_bytes: stack,
            isa_required: isa.to_string(),
            artifact_blake3: None,
            nssa_source: None,
            lean_proof: None,
            lean_def: None,
            verification_tier: None,
            evidence_scope: None,
            semantic_admission: None,
        };

        let (fat_bytes, verified) = pack_fat_npkg(FatPackInputs {
            package_name: "fat_multi_isa_nostd".to_string(),
            git_commit: Some("01234567".to_string()),
            evidence_scope: None,
            semantic_admission: None,
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            slices: vec![
                FatSliceInput {
                    isa_profile: IsaProfile::X86_64Baseline,
                    spec_id: spec_id.clone(),
                    contract_id: contract_id.clone(),
                    abi_id: "a1".repeat(32),
                    artifact_bytes: &x86_base,
                    stack_bound_bytes: 64,
                    verification_tier: None,
                    symbols: vec![make_sym("x86_64-baseline", 16, 32)],
                },
                FatSliceInput {
                    isa_profile: IsaProfile::X86_64Avx2,
                    spec_id: spec_id.clone(),
                    contract_id: contract_id.clone(),
                    abi_id: "a2".repeat(32),
                    artifact_bytes: &x86_avx2,
                    stack_bound_bytes: 64,
                    verification_tier: None,
                    symbols: vec![make_sym("x86_64-avx2", 16, 48)],
                },
                FatSliceInput {
                    isa_profile: IsaProfile::X86_64Avx512Vl,
                    spec_id: spec_id.clone(),
                    contract_id: contract_id.clone(),
                    abi_id: "a3".repeat(32),
                    artifact_bytes: &x86_avx512,
                    stack_bound_bytes: 128,
                    verification_tier: None,
                    symbols: vec![make_sym("x86_64-avx512vl", 16, 64)],
                },
                FatSliceInput {
                    isa_profile: IsaProfile::Aarch64Neon,
                    spec_id: spec_id.clone(),
                    contract_id: contract_id.clone(),
                    abi_id: "a4".repeat(32),
                    artifact_bytes: &arm_neon,
                    stack_bound_bytes: 64,
                    verification_tier: None,
                    symbols: vec![make_sym("aarch64-neon", 16, 32)],
                },
                FatSliceInput {
                    isa_profile: IsaProfile::Wasm32,
                    spec_id: spec_id.clone(),
                    contract_id: contract_id.clone(),
                    abi_id: "a5".repeat(32),
                    artifact_bytes: &wasm_mod,
                    stack_bound_bytes: 32,
                    verification_tier: None,
                    symbols: vec![make_sym("wasm32", 16, 16)],
                },
            ],
            recipe_provenance: None,
            witness_bytes: None,
            approval_bytes: None,
        })
        .expect("fat v2 pack must succeed in no_std");

        assert!(verified.is_fat_multi_isa());
        assert_eq!(verified.isa_slices().len(), 5);

        // Deterministic highest-priority ISA dispatch per host capability profile.
        assert_eq!(
            verified
                .select_best_isa_slice(HostIsaCaps::x86_64_avx512vl())
                .expect("avx512vl")
                .isa_profile(),
            IsaProfile::X86_64Avx512Vl
        );
        assert_eq!(
            verified
                .select_best_isa_slice(HostIsaCaps::x86_64_avx2())
                .expect("avx2")
                .isa_profile(),
            IsaProfile::X86_64Avx2
        );
        assert_eq!(
            verified
                .select_best_isa_slice(HostIsaCaps::x86_64_baseline())
                .expect("baseline")
                .isa_profile(),
            IsaProfile::X86_64Baseline
        );
        assert_eq!(
            verified
                .select_best_isa_slice(HostIsaCaps::aarch64_neon())
                .expect("aarch64")
                .isa_profile(),
            IsaProfile::Aarch64Neon
        );
        assert_eq!(
            verified
                .select_best_isa_slice(HostIsaCaps::wasm32())
                .expect("wasm32")
                .isa_profile(),
            IsaProfile::Wasm32
        );

        // Fail-closed when host lacks required ISA capability.
        let err = verified
            .select_best_isa_slice(HostIsaCaps::aarch64_no_neon())
            .expect_err("aarch64 without neon must fail closed");
        assert!(matches!(
            err,
            NpkgError::NoCompatibleIsa {
                host_arch: TargetArch::Aarch64,
                ..
            }
        ));

        // 1-bit tamper in NFAT directory payload must fail closed.
        let pay_off = usize::try_from(verified.header().payload_off).expect("pay_off");
        let mut tampered_fat = fat_bytes.clone();
        tampered_fat[pay_off + 20] ^= 0x01;
        assert!(parse_and_verify_npkg_integrity(&tampered_fat).is_err());
    }

    #[test]
    fn nostd_strict_duplicate_json_key_rejected_even_with_valid_hashes() {
        let elf = build_synthetic_elf64(ELF_MACHINE_X86_64, &[0xC3u8; 16]);
        let (mut pkg_bytes, verified) = pack_npkg(PackInputs {
            elf_bytes: &elf,
            metadata: sample_v1_metadata(),
            witness_bytes: None,
            approval_bytes: None,
        })
        .expect("pack valid v1");

        let meta_off = usize::try_from(verified.header().metadata_off).expect("meta_off");
        let meta_len = usize::try_from(verified.header().metadata_len).expect("meta_len");
        let orig_meta =
            core::str::from_utf8(&pkg_bytes[meta_off..meta_off + meta_len]).expect("utf8 metadata");

        // Craft a valid-syntax JSON with a duplicate `package_name` key of the exact
        // same or shorter length (we simply splice a duplicate key in front of `}`).
        let dup_meta = format!(
            "{},\"package_name\":\"evil_override\"}}",
            orig_meta.strip_suffix('}').expect("ends with }")
        );
        let dup_bytes = dup_meta.as_bytes();
        // Ensure it still fits before exec_text_off (which is at 4096).
        let exec_off = usize::try_from(verified.header().exec_text_off).expect("exec_off");
        assert!(meta_off + dup_bytes.len() <= exec_off);

        // Overwrite metadata region and zero-pad remainder up to exec_off.
        pkg_bytes[meta_off..meta_off + dup_bytes.len()].copy_from_slice(dup_bytes);
        for b in &mut pkg_bytes[meta_off + dup_bytes.len()..exec_off] {
            *b = 0;
        }
        // Update metadata_len (offset 168..176), metadata_blake3 (offset 288..320),
        // and recompute header_blake3 (offset 480..512) so the container reaches
        // `parse_strict_metadata_json`.
        let dup_len_u64 = u64::try_from(dup_bytes.len()).expect("len");
        pkg_bytes[168..176].copy_from_slice(&dup_len_u64.to_le_bytes());
        let new_meta_hash = *blake3::hash(dup_bytes).as_bytes();
        pkg_bytes[288..320].copy_from_slice(&new_meta_hash);
        let new_hdr_hash = *blake3::hash(&pkg_bytes[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
        pkg_bytes[480..512].copy_from_slice(&new_hdr_hash);

        let err = parse_and_verify_npkg_integrity(&pkg_bytes)
            .expect_err("duplicate JSON key in metadata must fail closed");
        match err {
            NpkgError::InvalidMetadataJson(msg) => {
                assert!(
                    msg.contains("duplicate JSON"),
                    "expected duplicate JSON error, got: {msg}"
                );
            }
            other => panic!("expected InvalidMetadataJson, got {other}"),
        }
    }

    #[test]
    fn nostd_elf64_extractor_rejects_wx_segment() {
        let mut elf = build_synthetic_elf64(ELF_MACHINE_X86_64, &[0xC3u8; 16]);
        // Set PF_W | PF_X | PF_R (7) on PHDR 1
        elf[124..128].copy_from_slice(&7u32.to_le_bytes());
        assert_eq!(
            extract_elf64_exec(&elf),
            Err(ElfError::WritableAndExecutableSegment)
        );
    }

    #[test]
    fn nostd_unpkg_roundtrip_tamper_and_npkg_isolation() {
        use crate::unpkg::{
            pack_fat_unpkg, pack_unpkg, parse_and_verify_unpkg_integrity, E_UNPKG_CORRUPT,
            E_UNPKG_NOT_NPKG, UNPKG_MAGIC, UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE,
        };

        let code = [0xC3u8; 16];
        let elf = build_synthetic_elf64(ELF_MACHINE_X86_64, &code);
        let container = pack_unpkg(PackInputs {
            elf_bytes: &elf,
            metadata: sample_v1_metadata(),
            witness_bytes: None,
            approval_bytes: None,
        })
        .expect("pack_unpkg must succeed in no_std");

        assert_eq!(&container.as_bytes()[0..8], &UNPKG_MAGIC);
        assert!(!container.admitted());
        assert!(!container.proof_present());
        assert_eq!(
            container.evidence_depth(),
            UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
        );

        let verified = parse_and_verify_unpkg_integrity(container.as_bytes())
            .expect("reparse .unpkg must succeed");
        assert_eq!(verified, *container.integrity());
        assert!(!verified.admitted());
        assert!(!verified.proof_present());
        assert_eq!(
            verified.evidence_depth(),
            UNVERIFIED_UNPKG_INTEGRITY_ONLY_EVIDENCE
        );

        // .unpkg MUST fail closed in .npkg parser with E_UNPKG_NOT_NPKG!
        let npkg_err = parse_and_verify_npkg_integrity(container.as_bytes())
            .expect_err(".unpkg must be rejected by .npkg parser");
        assert_eq!(npkg_err, NpkgError::UnpkgNotNpkg);
        assert!(npkg_err.to_string().contains(E_UNPKG_NOT_NPKG));

        // 1-bit tamper in .unpkg MUST fail closed with E_UNPKG_CORRUPT!
        let mut tampered = container.as_bytes().to_vec();
        let exec_off = usize::try_from(verified.header().exec_text_off).expect("exec_off");
        tampered[exec_off] ^= 0x01;
        let corrupt = parse_and_verify_unpkg_integrity(&tampered)
            .expect_err("1-bit tamper in .unpkg must fail closed");
        assert_eq!(corrupt.code(), E_UNPKG_CORRUPT);
        assert!(corrupt.to_string().contains(E_UNPKG_CORRUPT));

        // Fat multi-ISA .unpkg roundtrip in no_std!
        let x86_base = build_synthetic_elf64(ELF_MACHINE_X86_64, &[0xCCu8; 16]);
        let wasm_mod = build_synthetic_wasm(&[0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]);
        let spec_id = "12".repeat(32);
        let contract_id = "34".repeat(32);
        let make_sym = |isa: &str| NpkgMetadataSymbol {
            name: "dispatch_fn".to_string(),
            vaddr: None,
            exec_offset: Some(0),
            size_bytes: 16,
            stack_bound_bytes: 32,
            isa_required: isa.to_string(),
            artifact_blake3: None,
            nssa_source: None,
            lean_proof: None,
            lean_def: None,
            verification_tier: None,
            evidence_scope: None,
            semantic_admission: None,
        };
        let fat = pack_fat_unpkg(FatPackInputs {
            package_name: "fat_unpkg_nostd".to_string(),
            git_commit: None,
            evidence_scope: None,
            semantic_admission: None,
            spec_id: spec_id.clone(),
            contract_id: contract_id.clone(),
            slices: vec![
                FatSliceInput {
                    isa_profile: IsaProfile::X86_64Baseline,
                    spec_id: spec_id.clone(),
                    contract_id: contract_id.clone(),
                    abi_id: "a1".repeat(32),
                    artifact_bytes: &x86_base,
                    stack_bound_bytes: 32,
                    verification_tier: None,
                    symbols: vec![make_sym("x86_64-baseline")],
                },
                FatSliceInput {
                    isa_profile: IsaProfile::Wasm32,
                    spec_id,
                    contract_id,
                    abi_id: "a5".repeat(32),
                    artifact_bytes: &wasm_mod,
                    stack_bound_bytes: 32,
                    verification_tier: None,
                    symbols: vec![make_sym("wasm32")],
                },
            ],
            recipe_provenance: None,
            witness_bytes: None,
            approval_bytes: None,
        })
        .expect("fat .unpkg pack must succeed in no_std");
        assert_eq!(&fat.as_bytes()[0..8], &UNPKG_MAGIC);
        assert!(fat.integrity().is_fat_multi_isa());
        assert!(!fat.admitted());
        assert!(!fat.proof_present());
        assert_eq!(
            parse_and_verify_npkg_integrity(fat.as_bytes()),
            Err(NpkgError::UnpkgNotNpkg)
        );
    }
}

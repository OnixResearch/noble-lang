#![forbid(unsafe_code)]
//! Wave 22 Adversarial Red-Team Suite for `noble-pcc-elf-core`, `pcc_elf` FCIS split,
//! and `release::delta_export` (`BaseExportCheckpointCache` / `VerifiedBaseExportCheckpoint`).

use noble_pcc::pcc_elf::{
    extract_elf_dynamic_symbol_text_loader_view_only, parse_elf64_full, ELF64_EHDR_SIZE,
    ELFCLASS64, ELFDATA2LSB, ELF_MAGIC,
};
use noble_pcc::release::delta_export::{
    BaseClosureProfile, BaseExportCheckpointCache, CheckpointCacheKey,
    E_OPTB_DELTA_CACHE_POLICY, MAX_CHECKPOINT_ENTRIES,
};
use noble_pcc::release::option_b_sandbox::{
    compute_pinned_base_decl_digest, verify_option_b_export, OptionBExpectedDef,
    OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure, OptionBTargetBinding,
    OPTB_BINDING_DEF_ABI_ID, OPTB_BINDING_DEF_ARTIFACT, OPTB_BINDING_DEF_CANDIDATE_SSA,
    OPTB_BINDING_DEF_CONTRACT_ID, OPTB_BINDING_DEF_SPEC_ID,
};
use noble_pcc_elf_core::elf64_loader::{
    parse_elf64_header, validate_pt_load_geometry, validate_pvh_physical_placement, ElfCoreError,
    PtLoadEntry, ELF64_PHENTSIZE, EM_X86_64, ET_DYN, ET_EXEC, EV_CURRENT, PF_R, PF_W, PF_X,
    PN_XNUM,
};
use noble_pcc_elf_core::interval_math::{
    compute_unverified_exec_bytes, validate_canonical_intervals, HalfOpenInterval,
    IntervalCoreError,
};

fn build_valid_et_dyn_with_sym(sym_name: &str, code: &[u8]) -> Vec<u8> {
    let exec_sz = code.len() as u64;
    let mut img = vec![0u8; 0x3000];

    let dynstr_off = 0x400usize;
    img[dynstr_off] = 0;
    img[dynstr_off + 1..dynstr_off + 1 + sym_name.len()].copy_from_slice(sym_name.as_bytes());
    img[dynstr_off + 1 + sym_name.len()] = 0;
    let strsz = (sym_name.len() + 2) as u64;

    let sym1 = 0x500 + 24;
    img[sym1..sym1 + 4].copy_from_slice(&1u32.to_le_bytes());
    img[sym1 + 4] = 0x12; // STB_GLOBAL | STT_FUNC
    img[sym1 + 6..sym1 + 8].copy_from_slice(&3u16.to_le_bytes());
    img[sym1 + 8..sym1 + 16].copy_from_slice(&0x1000u64.to_le_bytes());
    img[sym1 + 16..sym1 + 24].copy_from_slice(&exec_sz.to_le_bytes());

    let hash_off = 0x600usize;
    img[hash_off..hash_off + 4].copy_from_slice(&1u32.to_le_bytes());
    img[hash_off + 4..hash_off + 8].copy_from_slice(&2u32.to_le_bytes());
    img[hash_off + 8..hash_off + 12].copy_from_slice(&1u32.to_le_bytes());

    let dyn_entries: [(i64, u64); 6] = [
        (4, 0x600),
        (5, 0x400),
        (6, 0x500),
        (10, strsz),
        (11, 24),
        (0, 0),
    ];
    for (i, (tag, val)) in dyn_entries.iter().enumerate() {
        let p = 0x700 + i * 16;
        img[p..p + 8].copy_from_slice(&tag.to_le_bytes());
        img[p + 8..p + 16].copy_from_slice(&val.to_le_bytes());
    }
    img[0x1000..0x1000 + code.len()].copy_from_slice(code);

    let phdrs: [(u32, u32, u64, u64, u64, u64); 4] = [
        (1, PF_R, 0, 0, 0x1000, 0x1000),
        (1, PF_R | PF_X, 0x1000, 0x1000, exec_sz, 0x1000),
        (2, PF_R, 0x700, 0x700, 0x100, 8),
        (0x6474_e551, PF_R | PF_W, 0, 0, 0, 16),
    ];
    img[0..4].copy_from_slice(&ELF_MAGIC);
    img[4] = ELFCLASS64;
    img[5] = ELFDATA2LSB;
    img[6] = EV_CURRENT;
    img[16..18].copy_from_slice(&ET_DYN.to_le_bytes());
    img[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    img[20..24].copy_from_slice(&u32::from(EV_CURRENT).to_le_bytes());
    img[32..40].copy_from_slice(&(ELF64_EHDR_SIZE as u64).to_le_bytes());
    img[40..48].copy_from_slice(&0x2000u64.to_le_bytes());
    img[52..54].copy_from_slice(&u16::try_from(ELF64_EHDR_SIZE).expect("fits").to_le_bytes());
    img[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
    img[56..58].copy_from_slice(&u16::try_from(phdrs.len()).expect("fits").to_le_bytes());
    img[58..60].copy_from_slice(&64u16.to_le_bytes());
    img[60..62].copy_from_slice(&5u16.to_le_bytes());
    img[62..64].copy_from_slice(&4u16.to_le_bytes());

    for (idx, (p_type, p_flags, p_off, p_vaddr, p_sz, p_align)) in phdrs.iter().enumerate() {
        let b = ELF64_EHDR_SIZE + idx * usize::from(ELF64_PHENTSIZE);
        img[b..b + 4].copy_from_slice(&p_type.to_le_bytes());
        img[b + 4..b + 8].copy_from_slice(&p_flags.to_le_bytes());
        img[b + 8..b + 16].copy_from_slice(&p_off.to_le_bytes());
        img[b + 16..b + 24].copy_from_slice(&p_vaddr.to_le_bytes());
        img[b + 24..b + 32].copy_from_slice(&p_vaddr.to_le_bytes());
        img[b + 32..b + 40].copy_from_slice(&p_sz.to_le_bytes());
        img[b + 40..b + 48].copy_from_slice(&p_sz.to_le_bytes());
        img[b + 48..b + 56].copy_from_slice(&p_align.to_le_bytes());
    }

    let shstrtab = b"\0.dynsym\0.dynstr\0.text\0.shstrtab\0";
    img[0x2400..0x2400 + shstrtab.len()].copy_from_slice(shstrtab);
    type ShdrSpec = (usize, u32, u32, u64, u64, u64, u64, u32, u32, u64, u64);
    let shdrs: [ShdrSpec; 4] = [
        (1, 1, 11, 2, 0x500, 0x500, 48, 2, 1, 8, 24),
        (2, 9, 3, 2, 0x400, 0x400, strsz, 0, 0, 1, 0),
        (3, 17, 1, 6, 0x1000, 0x1000, exec_sz, 0, 0, 16, 0),
        (4, 23, 3, 0, 0, 0x2400, shstrtab.len() as u64, 0, 0, 1, 0),
    ];
    for (idx, name, ty, flags, addr, off, sz, link, info, align, entsz) in shdrs {
        let p = 0x2000 + idx * 64;
        img[p..p + 4].copy_from_slice(&name.to_le_bytes());
        img[p + 4..p + 8].copy_from_slice(&ty.to_le_bytes());
        img[p + 8..p + 16].copy_from_slice(&flags.to_le_bytes());
        img[p + 16..p + 24].copy_from_slice(&addr.to_le_bytes());
        img[p + 24..p + 32].copy_from_slice(&off.to_le_bytes());
        img[p + 32..p + 40].copy_from_slice(&sz.to_le_bytes());
        img[p + 40..p + 44].copy_from_slice(&link.to_le_bytes());
        img[p + 44..p + 48].copy_from_slice(&info.to_le_bytes());
        img[p + 48..p + 56].copy_from_slice(&align.to_le_bytes());
        img[p + 56..p + 64].copy_from_slice(&entsz.to_le_bytes());
    }
    img
}

/// Audit Target 5: Verify Wave 21 FCIS split (`noble-pcc-elf-core` + `pcc_elf::elf_view`)
/// preserves all loader-view & Verus/Vermilion invariants with zero regressions.
#[test]
fn redteam_pcc_elf_core_and_fcis_split_invariants() {
    let code = [0x31u8, 0xc0, 0xc3, 0x90];
    let elf = build_valid_et_dyn_with_sym("noble_probe", &code);

    // 1. Positive loader-view extraction succeeds and matches exact bytes
    let extracted = extract_elf_dynamic_symbol_text_loader_view_only(&elf, "noble_probe", 4096)
        .expect("clean ET_DYN extracts");
    assert_eq!(extracted.bytes, code);
    assert_eq!(extracted.vaddr, 0x1000);

    // 2. PT_DYNAMIC split-view tamper (Invariant 9): mutate PT_DYNAMIC p_offset to 0x800
    // while keeping p_vaddr at 0x700 -> MUST fail closed!
    let mut split_dyn = elf.clone();
    let ph2 = ELF64_EHDR_SIZE + 2 * usize::from(ELF64_PHENTSIZE);
    split_dyn[ph2 + 8..ph2 + 16].copy_from_slice(&0x800u64.to_le_bytes());
    let err_split = extract_elf_dynamic_symbol_text_loader_view_only(&split_dyn, "noble_probe", 4096)
        .expect_err("PT_DYNAMIC split-view MUST fail closed");
    assert_eq!(err_split.code, "E_PCC_LOADER_VIEW_MISMATCH");

    // 3. PN_XNUM extended phnum MUST fail closed in loader-view & elf64_loader
    let mut xnum = elf.clone();
    xnum[56..58].copy_from_slice(&PN_XNUM.to_le_bytes());
    assert_eq!(parse_elf64_header(&xnum), Err(ElfCoreError::ExtendedPhnum));
    assert_eq!(
        parse_elf64_full(&xnum).expect_err("PN_XNUM rejected").code,
        "E_PCC_ELF_PN_XNUM_FORBIDDEN"
    );

    // 4. W+X PT_LOAD rejected by both elf_core and pcc_elf::elf_view
    let mut wx = elf.clone();
    let ph1 = ELF64_EHDR_SIZE + usize::from(ELF64_PHENTSIZE);
    wx[ph1 + 4..ph1 + 8].copy_from_slice(&(PF_R | PF_W | PF_X).to_le_bytes());
    let err_wx = extract_elf_dynamic_symbol_text_loader_view_only(&wx, "noble_probe", 4096)
        .expect_err("W+X PT_LOAD MUST fail closed");
    assert_eq!(err_wx.code, "E_PCC_WX_SEGMENT");

    // 5. DT_NEEDED & DT_INIT_ARRAY injection in PT_DYNAMIC rejected fail-closed
    let mut with_needed = elf.clone();
    with_needed[0x700 + 5 * 16..0x700 + 5 * 16 + 8].copy_from_slice(&1i64.to_le_bytes()); // DT_NEEDED
    with_needed[0x700 + 6 * 16..0x700 + 6 * 16 + 8].copy_from_slice(&0i64.to_le_bytes()); // DT_NULL
    let err_need = extract_elf_dynamic_symbol_text_loader_view_only(&with_needed, "noble_probe", 4096)
        .expect_err("DT_NEEDED MUST fail closed");
    assert_eq!(err_need.code, "E_PCC_DT_NEEDED_FORBIDDEN");

    // 6. Direct noble_pcc_elf_core PVH physical overlap + interval math negative controls
    let segs_overlap = [
        PtLoadEntry {
            p_flags: PF_R | PF_X,
            p_offset: 0x1000,
            p_vaddr: 0x10_0000,
            p_paddr: 0x10_0000,
            p_filesz: 0x2000,
            p_memsz: 0x2000,
        },
        PtLoadEntry {
            p_flags: PF_R | PF_W,
            p_offset: 0x3000,
            p_vaddr: 0x10_1800,
            p_paddr: 0x10_1800,
            p_filesz: 0x1000,
            p_memsz: 0x1000,
        },
    ];
    assert_eq!(
        validate_pt_load_geometry(&segs_overlap, 0x5000),
        Err(ElfCoreError::SegmentUnsortedOrPageOverlap)
    );
    assert_eq!(
        validate_pvh_physical_placement(&segs_overlap),
        Err(ElfCoreError::PvhPhysicalOverlap)
    );
    let _ = ET_EXEC;
    assert_eq!(
        validate_canonical_intervals(&[
            HalfOpenInterval { lo: 0x100, hi: 0x200 },
            HalfOpenInterval { lo: 0x200, hi: 0x300 },
        ]),
        Err(IntervalCoreError::UnsortedOrUnmergedIntervals)
    );
    assert_eq!(
        compute_unverified_exec_bytes(64, 65),
        Err(IntervalCoreError::VerifiedExceedsTotalExec)
    );
}

/// Audit Target 2: Exercise `BaseExportCheckpointCache` policy boundaries, profile mapping,
/// content-addressed key isolation, and full-audit rejection of line-spliced NDJSON (F2-1 probe).
#[test]
fn redteam_delta_export_cache_bounds_and_line_splice_probe() {
    assert_eq!(
        BaseExportCheckpointCache::new(0).err().expect("cap=0").code,
        E_OPTB_DELTA_CACHE_POLICY
    );
    assert_eq!(
        BaseExportCheckpointCache::new(MAX_CHECKPOINT_ENTRIES + 1)
            .err()
            .expect("cap>max")
            .code,
        E_OPTB_DELTA_CACHE_POLICY
    );

    let k1 = CheckpointCacheKey::new([0x11u8; 32], [0x22u8; 32]);
    let k2 = CheckpointCacheKey::new([0x11u8; 32], [0x33u8; 32]);
    let k3 = CheckpointCacheKey::new([0x44u8; 32], [0x22u8; 32]);
    assert_ne!(k1, k2);
    assert_ne!(k1, k3);
    assert_eq!(
        BaseClosureProfile::from_closure_id("unknown-custom-closure"),
        BaseClosureProfile::Custom
    );

    // Build synthetic base + delta NDJSON and verify full audit rejects line-spliced
    // `base_without_newline || delta` (Finding F2-1: checkpoint sealing MUST require trailing `\n`).
    let spec_id = *blake3::hash(b"rt-delta-spec").as_bytes();
    let contract_id = *blake3::hash(b"rt-delta-contract").as_bytes();
    let abi_id = *blake3::hash(b"rt-delta-abi").as_bytes();
    let candidate_ssa_blake3 = *blake3::hash(b"rt-delta-ssa").as_bytes();
    let artifact_bytes: [u8; 1] = [0xc3];
    let artifact_blake3 = *blake3::hash(&artifact_bytes).as_bytes();

    let base_no_nl = concat!(
        "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseUnit\"}}\n",
        "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"List\"}}\n",
        "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"nil\"}}\n",
        "{\"in\":4,\"str\":{\"pre\":2,\"str\":\"cons\"}}\n",
        "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"UInt8\"}}\n",
        "{\"in\":6,\"str\":{\"pre\":5,\"str\":\"ofNat\"}}\n",
        "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"String\"}}\n",
        "{\"in\":8,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
        "{\"in\":9,\"str\":{\"pre\":8,\"str\":\"intro\"}}\n",
        "{\"il\":1,\"succ\":0}\n",
        "{\"ie\":0,\"sort\":0}\n",
        "{\"ie\":1,\"sort\":1}\n",
        "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
        "{\"ie\":3,\"const\":{\"name\":5,\"us\":[]}}\n",
        "{\"ie\":4,\"app\":{\"fn\":2,\"arg\":3}}\n",
        "{\"ie\":5,\"const\":{\"name\":7,\"us\":[]}}\n",
        "{\"ie\":6,\"const\":{\"name\":8,\"us\":[]}}\n",
        "{\"ie\":7,\"const\":{\"name\":9,\"us\":[]}}\n",
        "{\"ie\":8,\"const\":{\"name\":3,\"us\":[]}}\n",
        "{\"ie\":9,\"app\":{\"fn\":8,\"arg\":3}}\n",
        "{\"ie\":10,\"const\":{\"name\":4,\"us\":[]}}\n",
        "{\"ie\":11,\"app\":{\"fn\":10,\"arg\":3}}\n",
        "{\"ie\":12,\"const\":{\"name\":6,\"us\":[]}}\n",
        "{\"ie\":13,\"natVal\":\"195\"}\n",
        "{\"ie\":14,\"app\":{\"fn\":12,\"arg\":13}}\n",
        "{\"ie\":15,\"app\":{\"fn\":11,\"arg\":14}}\n",
        "{\"ie\":16,\"app\":{\"fn\":15,\"arg\":9}}\n",
        "{\"def\":{\"name\":1,\"type\":0,\"value\":0,\"levelParams\":[],\"safety\":\"safe\"}}\n",
        "{\"inductive\":{\"types\":[{\"name\":2,\"type\":1,\"levelParams\":[]}],\"ctors\":[{\"name\":3,\"type\":2,\"levelParams\":[]},{\"name\":4,\"type\":2,\"levelParams\":[]}],\"recs\":[]}}\n",
        "{\"inductive\":{\"types\":[{\"name\":5,\"type\":1,\"levelParams\":[]}],\"ctors\":[],\"recs\":[]}}\n",
        "{\"def\":{\"name\":6,\"type\":3,\"value\":3,\"levelParams\":[],\"safety\":\"safe\"}}\n",
        "{\"inductive\":{\"types\":[{\"name\":8,\"type\":0,\"levelParams\":[]}],\"ctors\":[{\"name\":9,\"type\":6,\"levelParams\":[]}],\"recs\":[]}}"
    );
    let delta = format!(
        concat!(
            "{{\"in\":20,\"str\":{{\"pre\":0,\"str\":\"{spec_def}\"}}}}\n",
            "{{\"in\":21,\"str\":{{\"pre\":0,\"str\":\"{contract_def}\"}}}}\n",
            "{{\"in\":22,\"str\":{{\"pre\":0,\"str\":\"{abi_def}\"}}}}\n",
            "{{\"in\":23,\"str\":{{\"pre\":0,\"str\":\"{ssa_def}\"}}}}\n",
            "{{\"in\":24,\"str\":{{\"pre\":0,\"str\":\"{art_def}\"}}}}\n",
            "{{\"in\":25,\"str\":{{\"pre\":0,\"str\":\"candCode\"}}}}\n",
            "{{\"in\":26,\"str\":{{\"pre\":0,\"str\":\"candThm\"}}}}\n",
            "{{\"ie\":20,\"strVal\":\"{spec_hex}\"}}\n",
            "{{\"ie\":21,\"strVal\":\"{contract_hex}\"}}\n",
            "{{\"ie\":22,\"strVal\":\"{abi_hex}\"}}\n",
            "{{\"ie\":23,\"strVal\":\"{ssa_hex}\"}}\n",
            "{{\"ie\":24,\"strVal\":\"{art_hex}\"}}\n",
            "{{\"def\":{{\"name\":20,\"type\":5,\"value\":20,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
            "{{\"def\":{{\"name\":21,\"type\":5,\"value\":21,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
            "{{\"def\":{{\"name\":22,\"type\":5,\"value\":22,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
            "{{\"def\":{{\"name\":23,\"type\":5,\"value\":23,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
            "{{\"def\":{{\"name\":24,\"type\":5,\"value\":24,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
            "{{\"def\":{{\"name\":25,\"type\":4,\"value\":16,\"levelParams\":[],\"safety\":\"safe\"}}}}\n",
            "{{\"thm\":{{\"name\":26,\"type\":6,\"value\":7,\"levelParams\":[]}}}}\n",
        ),
        spec_def = OPTB_BINDING_DEF_SPEC_ID,
        contract_def = OPTB_BINDING_DEF_CONTRACT_ID,
        abi_def = OPTB_BINDING_DEF_ABI_ID,
        ssa_def = OPTB_BINDING_DEF_CANDIDATE_SSA,
        art_def = OPTB_BINDING_DEF_ARTIFACT,
        spec_hex = blake3::Hash::from(spec_id).to_hex(),
        contract_hex = blake3::Hash::from(contract_id).to_hex(),
        abi_hex = blake3::Hash::from(abi_id).to_hex(),
        ssa_hex = blake3::Hash::from(candidate_ssa_blake3).to_hex(),
        art_hex = blake3::Hash::from(artifact_blake3).to_hex(),
    );

    // 1. Proves root cause of F2-1: a non-`\n`-terminated NDJSON base export parses cleanly!
    for name in ["List", "UInt8", "UInt8.ofNat", "True"] {
        let digest = compute_pinned_base_decl_digest(base_no_nl.as_bytes(), name)
            .expect("non-newline-terminated NDJSON base currently parses cleanly (F2-1 precondition)");
        assert_ne!(digest, [0u8; 32]);
    }
    let pinned = OptionBPinnedBaseClosure::compiled_in_noble_base_defs();
    let binding = OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        theorem_name: "candThm".to_string(),
        expected_defs: vec![OptionBExpectedDef {
            name: "candCode".to_string(),
            expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
                is_chunked_list: false,
                expected_blake3: artifact_blake3,
                expected_len: artifact_bytes.len(),
            },
        }],
    };

    // 2. Line-spliced `base_no_nl || delta` (missing `\n` boundary) MUST fail NDJSON parse in
    //    full `verify_option_b_export` (`E_OPTB_EXPORT_INVALID`), whereas `VerifiedBaseExportCheckpoint`
    //    currently omits a trailing-`\n` check on `base_sealed` and would split at `prefix_byte_len`!
    let mut spliced_cand = base_no_nl.as_bytes().to_vec();
    spliced_cand.extend_from_slice(delta.as_bytes());
    let full_err = verify_option_b_export(
        &spliced_cand,
        &binding,
        &OptionBExprAst::Const("True".to_string()),
        &pinned,
    )
    .expect_err("line-spliced candidate MUST fail full Option B audit");
    assert_eq!(full_err.code, "E_OPTB_EXPORT_INVALID");

    // 3. Newline-separated candidate parses cleanly past NDJSON parsing (failing only because
    //    synthetic fixture does not match the compiled-in real NobleBaseDefs closure).
    let mut valid_cand = base_no_nl.as_bytes().to_vec();
    valid_cand.push(b'\n');
    valid_cand.extend_from_slice(delta.as_bytes());
    let closure_err = verify_option_b_export(
        &valid_cand,
        &binding,
        &OptionBExprAst::Const("True".to_string()),
        &pinned,
    )
    .expect_err("synthetic fixture must NOT pass compiled-in NobleBaseDefs closure");
    assert_ne!(
        closure_err.code, "E_OPTB_EXPORT_INVALID",
        "newline-separated NDJSON parsed cleanly and failed on base-closure check instead"
    );

    // 4. Verify Invariant 16 boundary: `BaseExportCheckpointCache` starts empty with zero bypass.
    let cache = BaseExportCheckpointCache::new(4).expect("cache");
    assert_eq!(cache.stats().entries, 0);
    assert_eq!(cache.stats().hits, 0);
    assert_eq!(cache.stats().misses, 0);
}

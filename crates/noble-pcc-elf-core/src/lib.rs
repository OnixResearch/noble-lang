#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
pub mod admission_core;
pub mod blake3_core;
pub mod bound_dominance_core;
pub mod dag_scc_core;
pub mod elf64_loader;
pub mod extent_math;
pub mod interval_math;
pub mod lean_kernel_arena_core;
pub mod lean_kernel_ind_core;
pub mod lean_kernel_level_core;
pub mod lean_kernel_whnf_core;
pub mod linked_window_core;
pub mod meta_audit_core;
pub mod nld1_nfat_core;
pub mod npkg_header_core;
pub mod nssa_merkle_core;
pub mod optb_stmt_core;
pub mod pqc_lms_core;
pub mod receipt_admit_core;
pub mod store_link_core;
pub mod tcb_parsers;
pub mod text_early_cutoff;
pub mod vc_cert_checker_core;
pub mod wx_hotswap_core;
pub use text_early_cutoff::{blake3_hash_nostd, evaluate_floating_npkg_cutoff, evaluate_floating_npkg_cutoff_from_bytes, Blake3HasherNoStd, CutoffChangeReason, FloatingNpkgEarlyCutoff, TextEarlyCutoffError, TextManifestDigestV1, PINNED_SPEC_MANIFEST_SCHEMA_V2, TEXT_MANIFEST_CUTOFF_DOMAIN_V1};
#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
mod tests {
    extern crate std;
    use std::vec;

    use crate::elf64_loader::{
        elf_gnu_hash, elf_sysv_hash, find_containing_pt_load, parse_elf64_header, read_u16_le,
        read_u32_le, read_u64_le, validate_pt_load_geometry, validate_pvh_physical_placement,
        ElfCoreError, PtLoadEntry, ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB,
        ELF_MAGIC, EM_X86_64, ET_DYN, ET_EXEC, EV_CURRENT, PF_R, PF_W, PF_X, PN_XNUM,
    };
    use crate::extent_math::{
        check_ptr_nonnull_aligned_nowrap, check_three_region_call_geometry,
        checked_const_access_end_bytes, checked_loop_iter_extent_bytes,
        checked_monotone_loop_acc_extent_bytes, checked_nonnegative_i64,
        checked_stack_arena_range, half_open_ranges_disjoint, is_valid_pow2_align,
        ExtentCoreError, ThreeRegionCallGeometry, MAX_ADMISSIBLE_UNBOUNDED_LEN,
        UNBOUNDED_MAX_N_EXCLUSIVE,
    };
    use crate::interval_math::{
        check_monotonic_unverified_gate, compute_unverified_exec_bytes, ensure_ranges_disjoint,
        interval_contained_in_canonical, merge_sorted_intervals_in_place, point_in_canonical,
        range_end_checked, ranges_disjoint_checked, validate_canonical_intervals, HalfOpenInterval,
        IntervalCoreError,
    };

    fn make_valid_elf64_header(e_type: u16, phoff: u64, phnum: u16) -> [u8; 128] {
        let mut buf = [0u8; 128];
        buf[0..4].copy_from_slice(&ELF_MAGIC);
        buf[4] = ELFCLASS64;
        buf[5] = ELFDATA2LSB;
        buf[6] = EV_CURRENT;
        buf[16..18].copy_from_slice(&e_type.to_le_bytes());
        buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        buf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        buf[24..32].copy_from_slice(&0x1000u64.to_le_bytes());
        buf[32..40].copy_from_slice(&phoff.to_le_bytes());
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        buf[56..58].copy_from_slice(&phnum.to_le_bytes());
        buf
    }

    #[test]
    fn elf64_header_and_le_readers_edge_cases() {
        let buf = make_valid_elf64_header(ET_EXEC, 64, 1);
        let hdr = parse_elf64_header(&buf).expect("valid ELF64 header");
        assert_eq!(hdr.e_type, ET_EXEC);
        assert_eq!(hdr.e_entry, 0x1000);
        assert_eq!(hdr.e_phoff, 64);
        assert_eq!(hdr.e_phnum, 1);
        assert_eq!(hdr.phdr_table_end, 120);

        assert_eq!(read_u16_le(&buf, 16), Some(ET_EXEC));
        assert_eq!(read_u32_le(&buf, 20), Some(EV_CURRENT as u32));
        assert_eq!(read_u64_le(&buf, 24), Some(0x1000));
        assert_eq!(read_u16_le(&buf, buf.len() - 1), None);
        assert_eq!(read_u32_le(&buf, buf.len() - 3), None);
        assert_eq!(read_u64_le(&buf, buf.len() - 7), None);

        // Truncated header
        assert_eq!(
            parse_elf64_header(&buf[..63]),
            Err(ElfCoreError::TruncatedHeader)
        );
        // Extended PN_XNUM rejected fail-closed
        let xnum = make_valid_elf64_header(ET_DYN, 64, PN_XNUM);
        assert_eq!(parse_elf64_header(&xnum), Err(ElfCoreError::ExtendedPhnum));
        // Out-of-bounds PHDR table rejected
        let oob = make_valid_elf64_header(ET_DYN, 64, 2);
        assert_eq!(
            parse_elf64_header(&oob),
            Err(ElfCoreError::PhdrTableOutOfBounds)
        );
        // Bad version rejected
        let mut bad_ver = make_valid_elf64_header(ET_DYN, 64, 1);
        bad_ver[20..24].copy_from_slice(&2u32.to_le_bytes());
        assert_eq!(parse_elf64_header(&bad_ver), Err(ElfCoreError::BadVersion));
    }

    #[test]
    fn elf64_pt_load_geometry_pvh_containment_and_hashes() {
        let segs = [
            PtLoadEntry {
                p_flags: PF_R | PF_X,
                p_offset: 0x1000,
                p_vaddr: 0x10_0000,
                p_paddr: 0x10_0000,
                p_filesz: 0x200,
                p_memsz: 0x200,
            },
            PtLoadEntry {
                p_flags: PF_R | PF_W,
                p_offset: 0x2000,
                p_vaddr: 0x10_1000,
                p_paddr: 0x10_1000,
                p_filesz: 0x100,
                p_memsz: 0x200,
            },
        ];
        assert_eq!(validate_pt_load_geometry(&segs, 0x3000), Ok(()));
        assert_eq!(validate_pvh_physical_placement(&segs), Ok(()));
        assert_eq!(
            find_containing_pt_load(&segs, 0x10_0040, 0x80, PF_R | PF_X, PF_W),
            Ok(0)
        );
        assert_eq!(
            find_containing_pt_load(&segs, 0x10_1000, 0x10, PF_X, 0),
            Err(ElfCoreError::SegmentFlagsMismatch)
        );
        assert_eq!(
            find_containing_pt_load(&segs, 0x10_0200, 0x10, PF_R, 0),
            Err(ElfCoreError::VaddrNotContained)
        );
        assert_eq!(
            find_containing_pt_load(&segs, u64::MAX - 4, 8, PF_R, 0),
            Err(ElfCoreError::VaddrRangeOverflow)
        );

        // W+X rejected
        let wx = [PtLoadEntry {
            p_flags: PF_R | PF_W | PF_X,
            ..segs[0]
        }];
        assert_eq!(
            validate_pt_load_geometry(&wx, 0x3000),
            Err(ElfCoreError::SegmentWxViolation)
        );

        // 4 KiB page overlap rejected even when byte ranges are disjoint
        let page_overlap = [
            segs[0],
            PtLoadEntry {
                p_vaddr: 0x10_0800,
                p_paddr: 0x10_0800,
                ..segs[1]
            },
        ];
        assert_eq!(
            validate_pt_load_geometry(&page_overlap, 0x3000),
            Err(ElfCoreError::SegmentUnsortedOrPageOverlap)
        );

        // PVH p_paddr != p_vaddr rejected
        let pvh_mismatch = [PtLoadEntry {
            p_paddr: 0x20_0000,
            ..segs[0]
        }];
        assert_eq!(
            validate_pvh_physical_placement(&pvh_mismatch),
            Err(ElfCoreError::PvhPaddrVaddrMismatch)
        );

        // PVH physical overlap rejected
        let pvh_overlap = [
            segs[0],
            PtLoadEntry {
                p_vaddr: 0x10_0100,
                p_paddr: 0x10_0100,
                ..segs[1]
            },
        ];
        assert_eq!(
            validate_pvh_physical_placement(&pvh_overlap),
            Err(ElfCoreError::PvhPhysicalOverlap)
        );

        // Known SysV and GNU ELF symbol hash vectors
        assert_eq!(elf_sysv_hash(b""), 0);
        assert_eq!(elf_sysv_hash(b"printf"), 0x0779_05a6);
        assert_eq!(elf_sysv_hash(b"fnv1a_hash_u8") & 0xf000_0000, 0);
        assert_eq!(elf_gnu_hash(b""), 5381);
        assert_eq!(elf_gnu_hash(b"printf"), 0x156b_2bb8);
    }

    #[test]
    fn interval_math_merge_canonical_containment_and_monotonic_gate() {
        let mut ranges = vec![
            HalfOpenInterval { lo: 0x1000, hi: 0x1040 },
            HalfOpenInterval { lo: 0x1020, hi: 0x1060 },
            HalfOpenInterval { lo: 0x1060, hi: 0x1080 },
            HalfOpenInterval { lo: 0x2000, hi: 0x2020 },
        ];
        let out_len = merge_sorted_intervals_in_place(&mut ranges).expect("valid sorted merge");
        let canonical = &ranges[..out_len];
        assert_eq!(
            canonical,
            &[
                HalfOpenInterval { lo: 0x1000, hi: 0x1080 },
                HalfOpenInterval { lo: 0x2000, hi: 0x2020 },
            ]
        );
        assert_eq!(validate_canonical_intervals(canonical), Ok(0xa0));
        assert!(interval_contained_in_canonical(0x1010, 0x1070, canonical));
        assert!(!interval_contained_in_canonical(0x1070, 0x2010, canonical));
        assert!(point_in_canonical(0x107f, canonical));
        assert!(!point_in_canonical(0x1080, canonical));

        // Unmerged adjacent intervals rejected by validate_canonical_intervals
        let unmerged = [
            HalfOpenInterval { lo: 10, hi: 20 },
            HalfOpenInterval { lo: 20, hi: 30 },
        ];
        assert_eq!(
            validate_canonical_intervals(&unmerged),
            Err(IntervalCoreError::UnsortedOrUnmergedIntervals)
        );
        let empty = [HalfOpenInterval { lo: 10, hi: 10 }];
        assert_eq!(
            validate_canonical_intervals(&empty),
            Err(IntervalCoreError::EmptyOrInvertedInterval)
        );

        assert_eq!(range_end_checked(u64::MAX - 5, 5), Some(u64::MAX));
        assert_eq!(range_end_checked(u64::MAX - 5, 6), None);
        assert_eq!(ranges_disjoint_checked(10, 5, 15, 5), Ok(true));
        assert_eq!(ranges_disjoint_checked(10, 6, 15, 5), Ok(false));
        assert_eq!(
            ensure_ranges_disjoint(10, 6, 15, 5),
            Err(IntervalCoreError::RangesOverlap)
        );
        assert_eq!(compute_unverified_exec_bytes(1000, 350), Ok(650));
        assert_eq!(
            compute_unverified_exec_bytes(100, 101),
            Err(IntervalCoreError::VerifiedExceedsTotalExec)
        );
        assert!(check_monotonic_unverified_gate(650, 650));
        assert!(check_monotonic_unverified_gate(650, 600));
        assert!(!check_monotonic_unverified_gate(650, 651));
    }

    #[test]
    fn extent_math_loop_extents_stack_arena_and_three_region_geometry() {
        assert_eq!(UNBOUNDED_MAX_N_EXCLUSIVE, 1u64 << 62);
        assert_eq!(MAX_ADMISSIBLE_UNBOUNDED_LEN, (1u64 << 62) - 1);

        assert_eq!(checked_nonnegative_i64(0), Ok(0));
        assert_eq!(
            checked_nonnegative_i64(-1),
            Err(ExtentCoreError::NegativeSignedIndex)
        );

        // Constant access: (idx + base + 1) * stride
        assert_eq!(checked_const_access_end_bytes(0, 0, 8, 16), Ok(8));
        assert_eq!(
            checked_const_access_end_bytes(0, 0, 4, 16),
            Err(ExtentCoreError::InvalidStride)
        );
        assert_eq!(
            checked_const_access_end_bytes(u64::MAX, 0, 1, u64::MAX),
            Err(ExtentCoreError::ExtentOverflow)
        );

        // Zero-trip loop & MonotoneLoopAcc yield EXACTLY 0 bytes (zero +1 slack)
        assert_eq!(checked_loop_iter_extent_bytes(0, 100, 8, 0), Ok(0));
        assert_eq!(checked_monotone_loop_acc_extent_bytes(0, 100, 8, 0), Ok(0));
        assert_eq!(checked_monotone_loop_acc_extent_bytes(4, 3, 8, 64), Ok(56));
        assert_eq!(
            checked_monotone_loop_acc_extent_bytes(4, 3, 8, 55),
            Err(ExtentCoreError::ExceedsCap)
        );

        // Stack arena range
        assert_eq!(checked_stack_arena_range(0x1000, 64), Ok((0x0fc0, 72)));
        assert_eq!(
            checked_stack_arena_range(0, 0),
            Err(ExtentCoreError::NullOrZeroStackFrame)
        );
        assert_eq!(
            checked_stack_arena_range(64, 64),
            Err(ExtentCoreError::StackArenaOverflow)
        );
        assert_eq!(
            checked_stack_arena_range(u64::MAX - 7, 0),
            Err(ExtentCoreError::StackArenaOverflow)
        );

        // Alignment and 3-region preflight geometry
        assert!(is_valid_pow2_align(1));
        assert!(is_valid_pow2_align(8));
        assert!(!is_valid_pow2_align(0));
        assert!(!is_valid_pow2_align(6));
        assert_eq!(
            check_ptr_nonnull_aligned_nowrap(0x1008, 16, 8),
            Ok(0x1018)
        );
        assert_eq!(
            check_ptr_nonnull_aligned_nowrap(0x1004, 16, 8),
            Err(ExtentCoreError::MisalignedPointer)
        );
        assert!(half_open_ranges_disjoint(0x1000, 0x1010, 0x1010, 0x1020));
        assert!(!half_open_ranges_disjoint(0x1000, 0x1011, 0x1010, 0x1020));

        let valid_geom = ThreeRegionCallGeometry {
            rdi: 0x1000,
            rdx_len: 0x100,
            rdi_align: 1,
            rsi: 0x2000,
            out_bytes: 0x80,
            rsi_align: 8,
            rsp: 0x4000,
            stack_bytes: 0x100,
        };
        assert_eq!(check_three_region_call_geometry(valid_geom), Ok(()));

        let overlap_geom = ThreeRegionCallGeometry {
            rsi: 0x1080,
            ..valid_geom
        };
        assert_eq!(
            check_three_region_call_geometry(overlap_geom),
            Err(ExtentCoreError::RegionOverlap)
        );
    }

    #[test]
    fn wx_hotswap_core_state_machine_disjointness_and_fail_closed_controls() {
        use crate::wx_hotswap_core::{
            wx_begin_stage, wx_can_execute, wx_commit_hotswap, wx_mark_tlb_flushed,
            wx_seal_rx_after_verify, PagePermState, WxHotswapError, WX_MAX_PAGES,
            WX_PAGE_SIZE_4K,
        };

        // Geometry edge cases
        assert_eq!(wx_begin_stage(0, 1, 16, 1), Err(WxHotswapError::NullBaseVaddr));
        assert_eq!(
            wx_begin_stage(0x1001, 1, 16, 1),
            Err(WxHotswapError::UnalignedBaseVaddr)
        );
        assert_eq!(wx_begin_stage(0x1000, 0, 16, 1), Err(WxHotswapError::ZeroPages));
        assert_eq!(wx_begin_stage(0x1000, 1, 0, 1), Err(WxHotswapError::EmptyCode));
        assert_eq!(
            wx_begin_stage(0x1000, WX_MAX_PAGES + 1, 16, 1),
            Err(WxHotswapError::RangeSizeOverflow)
        );
        assert_eq!(
            wx_begin_stage(u64::MAX - (WX_PAGE_SIZE_4K - 1), 2, 16, 1),
            Err(WxHotswapError::RangeEndOverflow)
        );
        assert_eq!(
            wx_begin_stage(0x1000, 1, WX_PAGE_SIZE_4K + 1, 1),
            Err(WxHotswapError::CodeExceedsPages)
        );

        // Happy path: gen 1 -> gen 2 on adjacent disjoint pages
        let s1 = wx_begin_stage(0x10_0000, 2, 5000, 1).expect("stage gen 1");
        assert_eq!(s1.perm(), PagePermState::RwNx);
        assert_eq!(wx_can_execute(s1), Err(WxHotswapError::InvalidPermissionState));
        assert_eq!(
            wx_seal_rx_after_verify(s1, false, true),
            Err(WxHotswapError::AdmissionNotVerified)
        );
        assert_eq!(
            wx_seal_rx_after_verify(s1, true, false),
            Err(WxHotswapError::BytesHashMismatch)
        );
        let s1_rx = wx_seal_rx_after_verify(s1, true, true).expect("seal gen 1");
        assert_eq!(wx_can_execute(s1_rx), Err(WxHotswapError::TlbNotFlushed));
        let s1_ready = wx_mark_tlb_flushed(s1_rx).expect("flush gen 1");
        assert_eq!(wx_can_execute(s1_ready), Ok(()));

        // Overlapping staged slot rejected
        let s2_overlap = wx_mark_tlb_flushed(
            wx_seal_rx_after_verify(
                wx_begin_stage(0x10_1000, 1, 64, 2).expect("stage overlap"),
                true,
                true,
            )
            .expect("seal overlap"),
        )
        .expect("flush overlap");
        assert_eq!(
            wx_commit_hotswap(s1_ready, s2_overlap),
            Err(WxHotswapError::SlotsNotDisjoint)
        );

        // Adjacent disjoint slot [0x10_2000, 0x10_3000) succeeds
        let s2_ready = wx_mark_tlb_flushed(
            wx_seal_rx_after_verify(
                wx_begin_stage(0x10_2000, 1, 64, 2).expect("stage gen 2"),
                true,
                true,
            )
            .expect("seal gen 2"),
        )
        .expect("flush gen 2");
        let (new_active, revoked_old) =
            wx_commit_hotswap(s1_ready, s2_ready).expect("commit gen 1 -> 2");
        assert_eq!(new_active, s2_ready);
        assert_eq!(wx_can_execute(new_active), Ok(()));
        assert_eq!(revoked_old.perm(), PagePermState::Revoked);
        assert_eq!(wx_can_execute(revoked_old), Err(WxHotswapError::SlotRevoked));

        // Generation overflow rejected (minted strictly through sealed state machine transitions!)
        let gen_max = wx_mark_tlb_flushed(
            wx_seal_rx_after_verify(
                wx_begin_stage(0x20_0000, 1, 32, u64::MAX).expect("stage gen MAX"),
                true,
                true,
            )
            .expect("seal gen MAX"),
        )
        .expect("flush gen MAX");
        assert_eq!(
            wx_commit_hotswap(gen_max, s2_ready),
            Err(WxHotswapError::GenerationOverflow)
        );
    }

    #[test]
    fn dag_scc_core_ind_block_quot_str_seg_and_struct_proj() {
        use crate::dag_scc_core::{
            is_valid_delta_str_segment, is_valid_struct_proj_target, validate_ind_block_membership,
            validate_quot_eq_single_ctor, DagSccCoreError, IndBlockMemberDesc, IndBlockMemberKind,
        };

        // Valid mutual block [10, 20] with Ind, Ctor, Rec
        let block_types = [10u32, 20u32];
        let all_pool = [10u32, 20u32, 10u32, 20u32, 10u32, 20u32];
        let valid_members = [
            IndBlockMemberDesc { kind: IndBlockMemberKind::Ind, name: 10, induct: 0, all_start: 0, all_len: 2, listed_in_parent_ctors: false },
            IndBlockMemberDesc { kind: IndBlockMemberKind::Ind, name: 20, induct: 0, all_start: 2, all_len: 2, listed_in_parent_ctors: false },
            IndBlockMemberDesc { kind: IndBlockMemberKind::Ctor, name: 11, induct: 10, all_start: 0, all_len: 0, listed_in_parent_ctors: true },
            IndBlockMemberDesc { kind: IndBlockMemberKind::Rec, name: 12, induct: 0, all_start: 4, all_len: 2, listed_in_parent_ctors: false },
        ];
        assert_eq!(validate_ind_block_membership(&block_types, &valid_members, &all_pool), Ok(()));
        assert_eq!(validate_ind_block_membership(&[], &valid_members, &all_pool), Err(DagSccCoreError::EmptyBlockTypes));
        assert_eq!(
            validate_ind_block_membership(&[10u32, 30u32], &valid_members, &all_pool),
            Err(DagSccCoreError::MissingBlockTypeMember)
        );

        let mut bad_ind_all = valid_members;
        bad_ind_all[0].all_len = 1;
        assert_eq!(
            validate_ind_block_membership(&block_types, &bad_ind_all, &all_pool),
            Err(DagSccCoreError::IndAllMismatch)
        );

        let mut bad_ctor_parent = valid_members;
        bad_ctor_parent[2].induct = 99;
        assert_eq!(
            validate_ind_block_membership(&block_types, &bad_ctor_parent, &all_pool),
            Err(DagSccCoreError::CtorInductNotInBlockTypes)
        );

        let mut bad_ctor_unlisted = valid_members;
        bad_ctor_unlisted[2].listed_in_parent_ctors = false;
        assert_eq!(
            validate_ind_block_membership(&block_types, &bad_ctor_unlisted, &all_pool),
            Err(DagSccCoreError::CtorNotListedInParent)
        );

        let mut bad_rec_all = valid_members;
        bad_rec_all[3].all_len = 1;
        assert_eq!(
            validate_ind_block_membership(&block_types, &bad_rec_all, &all_pool),
            Err(DagSccCoreError::RecAllMismatch)
        );

        let mut non_ind = valid_members;
        non_ind[3].kind = IndBlockMemberKind::NonInductive;
        assert_eq!(
            validate_ind_block_membership(&block_types, &non_ind, &all_pool),
            Err(DagSccCoreError::NonInductiveMember)
        );

        // Quot.lift Eq ctor-slice panic-free validation
        assert_eq!(validate_quot_eq_single_ctor(&[42]), Ok(42));
        assert_eq!(validate_quot_eq_single_ctor(&[]), Err(DagSccCoreError::InvalidEqCtorCount));
        assert_eq!(validate_quot_eq_single_ctor(&[42, 43]), Err(DagSccCoreError::InvalidEqCtorCount));

        // SEG_STR vs SEG_NUM disjointness
        assert!(is_valid_delta_str_segment(b"Foo"));
        assert!(is_valid_delta_str_segment(b"#"));
        assert!(is_valid_delta_str_segment(b"#abc"));
        assert!(is_valid_delta_str_segment(b"#5a"));
        assert!(!is_valid_delta_str_segment(b""));
        assert!(!is_valid_delta_str_segment(b"a.b"));
        assert!(!is_valid_delta_str_segment(b"\x01"));
        assert!(!is_valid_delta_str_segment(b"\x7f"));
        assert!(!is_valid_delta_str_segment(b"#0"));
        assert!(!is_valid_delta_str_segment(b"#5"));
        assert!(!is_valid_delta_str_segment(b"#123456"));

        // Structure projection eligibility
        assert!(is_valid_struct_proj_target(false, 0, 1, 1, 0));
        assert!(!is_valid_struct_proj_target(true, 0, 1, 1, 0));
        assert!(!is_valid_struct_proj_target(false, 1, 1, 1, 0));
        assert!(!is_valid_struct_proj_target(false, 0, 2, 1, 0));
        assert!(!is_valid_struct_proj_target(false, 0, 1, 2, 0));
        assert!(!is_valid_struct_proj_target(false, 0, 1, 1, 1));
    }

    #[test]
    fn bound_dominance_core_affine_unbounded_overflow_and_siblings() {
        use crate::bound_dominance_core::{
            prove_affine_dominates_domain, prove_affine_no_u64_overflow,
            prove_nested_siblings_non_overlapping, BoundDominanceError,
        };

        // 2*x + 5 >= x + 5 on unbounded [0, +inf)
        assert_eq!(
            prove_affine_dominates_domain(5, &[2], 5, &[1], &[0], &[0], &[false]),
            Ok(())
        );
        // 100 vs x on unbounded [0, +inf) MUST fail closed
        assert_eq!(
            prove_affine_dominates_domain(100, &[0], 0, &[1], &[0], &[0], &[false]),
            Err(BoundDominanceError::UnboundedDeficit)
        );
        // Mixed-corner: x + y vs 2*x on [0, 10]^2 fails at (10, 0)
        assert_eq!(
            prove_affine_dominates_domain(0, &[1, 1], 0, &[2, 0], &[0, 0], &[10, 10], &[true, true]),
            Err(BoundDominanceError::NotDominated)
        );
        // x + y + 10 >= 2*x on [0, 10]^2 passes
        assert_eq!(
            prove_affine_dominates_domain(10, &[1, 1], 0, &[2, 0], &[0, 0], &[10, 10], &[true, true]),
            Ok(())
        );

        // u64 overflow checks
        assert_eq!(prove_affine_no_u64_overflow(5, &[2], &[10], &[true]), Ok(25));
        assert_eq!(prove_affine_no_u64_overflow(5, &[0], &[0], &[false]), Ok(5));
        assert_eq!(
            prove_affine_no_u64_overflow(1, &[2], &[0], &[false]),
            Err(BoundDominanceError::UnboundedVariable)
        );
        assert_eq!(
            prove_affine_no_u64_overflow(u64::MAX as u128, &[1], &[1], &[true]),
            Err(BoundDominanceError::U64Overflow)
        );

        // Sibling non-overlap
        assert_eq!(prove_nested_siblings_non_overlapping(&[100, 200, 150], &[50, 10, 50]), Ok(()));
        assert_eq!(
            prove_nested_siblings_non_overlapping(&[100, 140], &[50, 10]),
            Err(BoundDominanceError::SiblingRangesOverlap)
        );
        assert_eq!(
            prove_nested_siblings_non_overlapping(&[u64::MAX - 5], &[10]),
            Err(BoundDominanceError::SiblingRangeOverflow)
        );
    }

    #[test]
    fn elf64_static_pvh_shdr_dynamic_carrier_admission_and_store_dep_checks() {
        use crate::admission_core::{
            validate_proof_commit_offline_gate, validate_receipt_bound_authority_coupling,
            validate_stack_bound_against_evidence, CoreStatementAuthority, CoreVerificationDepth,
            ProofCommitGateError, ProofCommitKernelGateInput, ProofCommitOfflineGateInput,
            ReceiptBoundCoreError, StackBoundEvidenceInput, PROOF_COMMIT_NANODA_STACK_BYTES,
        };
        use crate::elf64_loader::{
            validate_dynamic_carrier_header_and_pt_loads, validate_static_pvh_phdr_and_shdr,
            ELF64_SHENTSIZE, PT_GNU_STACK, PT_TLS, SHT_RELA,
        };
        use crate::store_link_core::{
            check_hotswap_dep_not_evicted, parse_nsto_dep_record, validate_nsto_dep_graph_acyclic,
            ContractId256, NstoDepCoreError,
        };

        // StaticPvh stripped ELF passes; PT_TLS & exec PT_GNU_STACK & SHT_RELA fail closed
        let mut elf = make_valid_elf64_header(ET_EXEC, 64, 1);
        elf[64..68].copy_from_slice(&1u32.to_le_bytes()); // PT_LOAD
        let hdr = parse_elf64_header(&elf).expect("hdr");
        assert_eq!(validate_static_pvh_phdr_and_shdr(&elf, &hdr), Ok(()));

        let mut tls_elf = elf;
        tls_elf[64..68].copy_from_slice(&PT_TLS.to_le_bytes());
        assert_eq!(validate_static_pvh_phdr_and_shdr(&tls_elf, &hdr), Err(ElfCoreError::ForbiddenDynamicPhdr));

        let mut exec_stack = elf;
        exec_stack[64..68].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
        exec_stack[68..72].copy_from_slice(&(PF_R | PF_W | PF_X).to_le_bytes());
        assert_eq!(validate_static_pvh_phdr_and_shdr(&exec_stack, &hdr), Err(ElfCoreError::ExecutableGnuStack));

        let mut rela_elf = vec![0u8; 256];
        rela_elf[..128].copy_from_slice(&elf);
        rela_elf[40..48].copy_from_slice(&128u64.to_le_bytes());
        rela_elf[58..60].copy_from_slice(&ELF64_SHENTSIZE.to_le_bytes());
        rela_elf[60..62].copy_from_slice(&1u16.to_le_bytes());
        rela_elf[132..136].copy_from_slice(&SHT_RELA.to_le_bytes());
        let rela_hdr = parse_elf64_header(&rela_elf).expect("rela hdr");
        assert_eq!(
            validate_static_pvh_phdr_and_shdr(&rela_elf, &rela_hdr),
            Err(ElfCoreError::ForbiddenRelocOrDynamicShdr)
        );

        // DynamicCarrier header + page congruence
        let dyn_buf = make_valid_elf64_header(ET_DYN, 64, 1);
        let dyn_hdr = parse_elf64_header(&dyn_buf).expect("dyn hdr");
        let good_seg = PtLoadEntry { p_flags: PF_R | PF_X, p_offset: 0x1234, p_vaddr: 0x10_1234, p_paddr: 0x10_1234, p_filesz: 16, p_memsz: 16 };
        let bad_seg = PtLoadEntry { p_offset: 0x1235, ..good_seg };
        assert_eq!(validate_dynamic_carrier_header_and_pt_loads(&dyn_hdr, &[good_seg]), Ok(()));
        assert_eq!(
            validate_dynamic_carrier_header_and_pt_loads(&dyn_hdr, &[bad_seg]),
            Err(ElfCoreError::SegmentPageCongruenceViolation)
        );

        // Admission core: stack bound + receipt coupling + proof-commit offline gate
        let valid_sb = StackBoundEvidenceInput {
            theorem_verified: true, has_proved_max_stack: true, proved_max_stack_bytes: 512,
            is_stack_bytes_unit: true, is_static_peak_stack_rule: true, is_store_world_model: true,
            input_domain_empty: true, is_const_bound: true, declared_bound_bytes: 512,
        };
        assert_eq!(validate_stack_bound_against_evidence(&valid_sb), Ok(()));
        assert_eq!(
            validate_stack_bound_against_evidence(&StackBoundEvidenceInput { declared_bound_bytes: 511, ..valid_sb }),
            Err(ReceiptBoundCoreError::BoundUnproved)
        );
        assert_eq!(
            validate_receipt_bound_authority_coupling(true, true, CoreStatementAuthority::ConsumerGenerated, CoreVerificationDepth::CompilationVerified),
            Ok(())
        );
        assert_eq!(
            validate_receipt_bound_authority_coupling(true, true, CoreStatementAuthority::LegacyCallerSupplied, CoreVerificationDepth::CompilationVerified),
            Err(ReceiptBoundCoreError::LegacyStatementForbidden)
        );
        let k_ok = ProofCommitKernelGateInput {
            offline_sandbox: true, invocation_matches: true, lean_version_valid: true,
            kernel_binary_nonzero: true, kernel_binary_pin_matches: true, export_matches: true,
            sorry_count: 0, status_verified: true, verified_decl_count: 10,
            nanoda_stack_size_bytes: 0,
        };
        let gate_ok = ProofCommitOfflineGateInput {
            verus_verified: true,
            nanoda: ProofCommitKernelGateInput { nanoda_stack_size_bytes: PROOF_COMMIT_NANODA_STACK_BYTES, ..k_ok },
            con_ron: k_ok,
            leanchecker_paranoid: k_ok,
        };
        assert_eq!(validate_proof_commit_offline_gate(&gate_ok), Ok(()));
        assert_eq!(
            validate_proof_commit_offline_gate(&ProofCommitOfflineGateInput {
                nanoda: ProofCommitKernelGateInput { nanoda_stack_size_bytes: 16 * 1024 * 1024, ..k_ok },
                ..gate_ok
            }),
            Err(ProofCommitGateError::NanodaStackMismatch)
        );

        // Store-link core: dep record parser, hot-swap non-self-eviction, and cycle-freedom
        let mut dep_bytes = [0u8; 64];
        dep_bytes[0..8].copy_from_slice(&0x11u64.to_le_bytes());
        dep_bytes[32..40].copy_from_slice(&0x22u64.to_le_bytes());
        let dep_rec = parse_nsto_dep_record(&dep_bytes, 0).expect("dep rec");
        assert_eq!(dep_rec.dep_artifact_blake3.w0, 0x11);
        assert_eq!(dep_rec.dep_abi_id.w0, 0x22);
        assert_eq!(parse_nsto_dep_record(&dep_bytes[..63], 0), Err(NstoDepCoreError::DepRecordOutOfBounds));

        let k_old = ContractId256 { w0: 1, w1: 0, w2: 0, w3: 0 };
        let k_new = ContractId256 { w0: 2, w1: 0, w2: 0, w3: 0 };
        let k_other = ContractId256 { w0: 3, w1: 0, w2: 0, w3: 0 };
        assert_eq!(check_hotswap_dep_not_evicted(0, k_old, k_new, &[k_other], &[k_old, k_other]), Ok(()));
        assert_eq!(
            check_hotswap_dep_not_evicted(0, k_old, k_new, &[k_old], &[k_old, k_other]),
            Err(NstoDepCoreError::HotswapDepEvicted)
        );
        assert_eq!(check_hotswap_dep_not_evicted(0, k_old, k_new, &[k_old], &[k_old, k_old]), Ok(()));

        let mut ranks = [0usize; 4];
        assert_eq!(validate_nsto_dep_graph_acyclic(3, &[0, 1], &[1, 2], &mut ranks), Ok(()));
        assert_eq!(
            validate_nsto_dep_graph_acyclic(3, &[0, 1, 2], &[1, 2, 0], &mut ranks),
            Err(NstoDepCoreError::DepGraphCycle)
        );
        assert_eq!(
            validate_nsto_dep_graph_acyclic(2, &[0], &[0], &mut ranks),
            Err(NstoDepCoreError::DepGraphCycle)
        );
    }

    #[test]
    fn pqc_lms_core_fips202_kats_lms_hss_roundtrip_and_negative_controls() {
        use crate::pqc_lms_core::{
            ct_root_eq, keccak_sponge_checked, lmots_chain_step, lmots_derive_kc,
            lmots_q_with_cksm, lms_internal_hash, lms_leaf_hash, lms_max_leaves,
            parse_lms_pubkey_wire, sha3_384, sha3_512, shake256, shake256_32,
            validate_lms_signature_wire, verify_hss_l2_signature_wire, verify_lms_signature_wire,
            CoreHssL2Verified, CoreLmsTreeHeight, PqcLmsCoreError, D_MESG, HSS_L2_LEVELS,
            HSS_L2_NSP, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_MSG_BYTES, LMS_SHAKE_M32_H5,
        };

        // FIPS 202 KATs
        assert_eq!(
            sha3_384(b"abc"),
            [
                0xec, 0x01, 0x49, 0x82, 0x88, 0x51, 0x6f, 0xc9, 0x26, 0x45, 0x9f, 0x58,
                0xe2, 0xc6, 0xad, 0x8d, 0xf9, 0xb4, 0x73, 0xcb, 0x0f, 0xc0, 0x8c, 0x25,
                0x96, 0xda, 0x7c, 0xf0, 0xe4, 0x9b, 0xe4, 0xb2, 0x98, 0xd8, 0x8c, 0xea,
                0x92, 0x7a, 0xc7, 0xf5, 0x39, 0xf1, 0xed, 0xf2, 0x28, 0x37, 0x6d, 0x25,
            ]
        );
        assert_eq!(
            sha3_512(b"abc")[..8],
            [0xb7, 0x51, 0x85, 0x0b, 0x1a, 0x57, 0x16, 0x8a]
        );
        assert_eq!(
            shake256_32(b""),
            [
                0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13, 0x23, 0x3b, 0x3f, 0xeb,
                0x74, 0x3e, 0xeb, 0x24, 0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
                0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f,
            ]
        );
        let mut xof_out = [0u8; 200];
        shake256(&[0x42u8; 300], &mut xof_out);
        assert_ne!(xof_out, [0u8; 200]);
        assert!(!keccak_sponge_checked(0, 0x1f, b"x", &mut [0u8; 32]));
        assert!(!keccak_sponge_checked(200, 0x1f, b"x", &mut [0u8; 32]));

        // Constant-time root comparison
        let r_a = [0xabu8; 32];
        let mut r_b = r_a;
        assert!(ct_root_eq(&r_a, &r_b));
        r_b[0] ^= 1;
        assert!(!ct_root_eq(&r_a, &r_b));
        let mut r_c = r_a;
        r_c[31] ^= 0x80;
        assert!(!ct_root_eq(&r_a, &r_c));

        // Winternitz checksum bounds
        let ck_zero = lmots_q_with_cksm(&[0u8; 32]);
        assert_eq!([ck_zero[32], ck_zero[33]], (32u16 * 255u16).to_be_bytes());
        let ck_ff = lmots_q_with_cksm(&[0xffu8; 32]);
        assert_eq!([ck_ff[32], ck_ff[33]], 0u16.to_be_bytes());

        // Helper to build a tiny deterministic H5 LMS tree + wire pk + wire sig
        fn build_h5_tree(tree_i: [u8; 16], seed: [u8; 32], leaf_q: u32) -> (std::vec::Vec<[u8; 32]>, [u8; 56]) {
            let max_leaves = lms_max_leaves(CoreLmsTreeHeight::H5);
            let mut nodes = vec![[0u8; 32]; (max_leaves as usize) * 2];
            for q in 0..max_leaves {
                let kc = if q == leaf_q {
                    let q_be = q.to_be_bytes();
                    let mut zs = [[0u8; 32]; LMOTS_P];
                    for (i, slot) in zs.iter_mut().enumerate() {
                        let mut sbuf = [0u8; 55];
                        sbuf[0..16].copy_from_slice(&tree_i);
                        sbuf[16..20].copy_from_slice(&q_be);
                        sbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                        sbuf[22] = 0xff;
                        sbuf[23..55].copy_from_slice(&seed);
                        let mut tmp = shake256_32(&sbuf);
                        for j in 0..255u8 {
                            tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                        }
                        *slot = tmp;
                    }
                    lmots_derive_kc(&tree_i, &q_be, &zs)
                } else {
                    let mut tag = [0u8; 52];
                    tag[0..16].copy_from_slice(&tree_i);
                    tag[16..20].copy_from_slice(&q.to_be_bytes());
                    tag[20..52].copy_from_slice(&seed);
                    shake256_32(&tag)
                };
                nodes[(max_leaves + q) as usize] = lms_leaf_hash(&tree_i, CoreLmsTreeHeight::H5, q, &kc);
            }
            for r in (1..max_leaves as usize).rev() {
                nodes[r] = lms_internal_hash(&tree_i, r as u32, &nodes[2 * r], &nodes[2 * r + 1]);
            }
            let mut pk = [0u8; 56];
            pk[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            pk[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            pk[8..24].copy_from_slice(&tree_i);
            pk[24..56].copy_from_slice(&nodes[1]);
            (nodes, pk)
        }
        fn sign_h5(nodes: &[[u8; 32]], tree_i: [u8; 16], seed: [u8; 32], q: u32, c: [u8; 32], msg: &[u8]) -> std::vec::Vec<u8> {
            let q_be = q.to_be_bytes();
            let mut q_in = std::vec::Vec::new();
            q_in.extend_from_slice(&tree_i);
            q_in.extend_from_slice(&q_be);
            q_in.extend_from_slice(&D_MESG);
            q_in.extend_from_slice(&c);
            q_in.extend_from_slice(msg);
            let q_cksm = lmots_q_with_cksm(&shake256_32(&q_in));
            let mut sig = std::vec::Vec::new();
            sig.extend_from_slice(&q_be);
            sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            sig.extend_from_slice(&c);
            for (i, &q_step) in q_cksm.iter().enumerate().take(LMOTS_P) {
                let mut sbuf = [0u8; 55];
                sbuf[0..16].copy_from_slice(&tree_i);
                sbuf[16..20].copy_from_slice(&q_be);
                sbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                sbuf[22] = 0xff;
                sbuf[23..55].copy_from_slice(&seed);
                let mut tmp = shake256_32(&sbuf);
                for j in 0..q_step {
                    tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                sig.extend_from_slice(&tmp);
            }
            sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_num = (32 + q) as usize;
            for _ in 0..5 {
                sig.extend_from_slice(&nodes[node_num ^ 1]);
                node_num >>= 1;
            }
            sig
        }

        let (root_nodes, root_lms_pk) = build_h5_tree([0x11u8; 16], [0x22u8; 32], 3);
        let (child_nodes, child_lms_pk) = build_h5_tree([0x33u8; 16], [0x44u8; 32], 9);
        assert!(parse_lms_pubkey_wire(&root_lms_pk).is_ok());
        assert_eq!(parse_lms_pubkey_wire(&root_lms_pk[..55]), Err(PqcLmsCoreError::BadPubkeyLen));

        let msg = b"verus-verified-pqc-lms-core-message";
        let sig0 = sign_h5(&root_nodes, [0x11u8; 16], [0x22u8; 32], 3, [0x55u8; 32], &child_lms_pk);
        let sig1 = sign_h5(&child_nodes, [0x33u8; 16], [0x44u8; 32], 9, [0x66u8; 32], msg);
        assert!(validate_lms_signature_wire(&sig1).is_ok());
        assert!(verify_lms_signature_wire(&child_lms_pk, &sig1, msg).is_ok());

        // Single-level negative controls
        assert_eq!(
            verify_lms_signature_wire(&child_lms_pk, &sig1, &vec![0u8; LMS_MAX_MSG_BYTES + 1]),
            Err(PqcLmsCoreError::MsgTooLong)
        );
        let mut tampered_msg = msg.to_vec();
        tampered_msg[0] ^= 1;
        assert_eq!(
            verify_lms_signature_wire(&child_lms_pk, &sig1, &tampered_msg),
            Err(PqcLmsCoreError::RootMismatch)
        );
        let mut oob_sig = sig1.clone();
        oob_sig[0..4].copy_from_slice(&32u32.to_be_bytes());
        assert_eq!(
            verify_lms_signature_wire(&child_lms_pk, &oob_sig, msg),
            Err(PqcLmsCoreError::OobLeaf)
        );

        // 2-level HSS roundtrip & negative controls
        let mut hss_pk = [0u8; 60];
        hss_pk[0..4].copy_from_slice(&HSS_L2_LEVELS.to_be_bytes());
        hss_pk[4..60].copy_from_slice(&root_lms_pk);
        let mut hss_sig = std::vec::Vec::new();
        hss_sig.extend_from_slice(&HSS_L2_NSP.to_be_bytes());
        hss_sig.extend_from_slice(&sig0);
        hss_sig.extend_from_slice(&child_lms_pk);
        hss_sig.extend_from_slice(&sig1);

        assert_eq!(
            verify_hss_l2_signature_wire(&hss_pk, &hss_sig, msg),
            Ok(CoreHssL2Verified {
                height: CoreLmsTreeHeight::H5,
                level0_q: 3,
                level1_q: 9,
            })
        );
        assert_eq!(
            verify_hss_l2_signature_wire(&hss_pk, &hss_sig, &tampered_msg),
            Err(PqcLmsCoreError::RootMismatch)
        );
        let mut bad_levels_pk = hss_pk;
        bad_levels_pk[0..4].copy_from_slice(&3u32.to_be_bytes());
        assert_eq!(
            verify_hss_l2_signature_wire(&bad_levels_pk, &hss_sig, msg),
            Err(PqcLmsCoreError::BadHssLevels)
        );
        let mut bad_nsp_sig = hss_sig;
        bad_nsp_sig[0..4].copy_from_slice(&2u32.to_be_bytes());
        assert_eq!(
            verify_hss_l2_signature_wire(&hss_pk, &bad_nsp_sig, msg),
            Err(PqcLmsCoreError::BadHssNsp)
        );
    }

    #[test]
    fn nssa_merkle_core_nesting_def_init_and_injective_header_framing() {
        use crate::nssa_merkle_core::{
            blake3_domain_hash_nostd, check_enter_nesting_depth, check_stmt_after_ret,
            check_whole_input_exhausted, checked_usize_to_u32, decode_merkle_v2_header,
            def_init_after_for_loop, def_init_check_read, def_init_define_slot,
            def_init_from_arity, def_init_merge_if_else, encode_merkle_edge_builtin,
            encode_merkle_edge_sw, encode_merkle_v2_header, exit_nesting_depth,
            verify_merkle_v2_header_prefix_and_body, NssaMerkleCoreError, NssaMerkleHeaderV2,
            NSSA_MAX_NESTING_DEPTH, NSSA_MAX_SLOTS, NSSA_TAG_EDGE_BUILTIN,
            NSSA_TAG_EDGE_SW_CALLEE, NSSA_TAG_EDGE_SW_IMPORT,
        };
        use crate::text_early_cutoff::Blake3HasherNoStd;

        // Nesting depth cap <= 64
        assert_eq!(check_enter_nesting_depth(0), Ok(1));
        assert_eq!(check_enter_nesting_depth(63), Ok(64));
        assert_eq!(
            check_enter_nesting_depth(NSSA_MAX_NESTING_DEPTH),
            Err(NssaMerkleCoreError::NestingDepthExceeded)
        );
        assert_eq!(exit_nesting_depth(64), 63);
        assert_eq!(exit_nesting_depth(0), 0);

        // Terminal ret & whole-input exhaustion
        assert_eq!(check_stmt_after_ret(true, false), Ok(()));
        assert_eq!(check_stmt_after_ret(false, true), Ok(()));
        assert_eq!(check_stmt_after_ret(true, true), Err(NssaMerkleCoreError::UnreachableAfterRet));
        assert_eq!(check_whole_input_exhausted(12, 12), Ok(()));
        assert_eq!(
            check_whole_input_exhausted(11, 12),
            Err(NssaMerkleCoreError::TrailingSourceForbidden)
        );
        assert_eq!(checked_usize_to_u32(42), Ok(42));

        // Definite assignment monotonicity: if/else intersection & 0-trip loop preservation
        assert_eq!(def_init_from_arity(0), Err(NssaMerkleCoreError::InvalidArity));
        assert_eq!(def_init_from_arity(5), Err(NssaMerkleCoreError::InvalidArity));
        let pre = def_init_from_arity(2).expect("arity 2");
        assert_eq!(def_init_check_read(pre, 0), Ok(()));
        assert_eq!(def_init_check_read(pre, 1), Ok(()));
        assert_eq!(def_init_check_read(pre, 2), Err(NssaMerkleCoreError::UnassignedSlotRead));
        assert_eq!(def_init_check_read(pre, NSSA_MAX_SLOTS), Err(NssaMerkleCoreError::SlotOutOfRange));

        let then_bs = def_init_define_slot(def_init_define_slot(pre, 4).unwrap(), 5).unwrap();
        let else_bs = def_init_define_slot(def_init_define_slot(pre, 4).unwrap(), 6).unwrap();
        let joined = def_init_merge_if_else(then_bs, else_bs);
        assert_eq!(def_init_check_read(joined, 0), Ok(()));
        assert_eq!(def_init_check_read(joined, 4), Ok(()));
        assert_eq!(def_init_check_read(joined, 5), Err(NssaMerkleCoreError::UnassignedSlotRead));
        assert_eq!(def_init_check_read(joined, 6), Err(NssaMerkleCoreError::UnassignedSlotRead));

        // 0-trip for loop MUST NOT let loop-body-only definitions escape
        let loop_body_bs = def_init_define_slot(joined, 7).unwrap();
        let after_loop = def_init_after_for_loop(joined, loop_body_bs);
        assert_eq!(def_init_check_read(after_loop, 4), Ok(()));
        assert_eq!(def_init_check_read(after_loop, 7), Err(NssaMerkleCoreError::UnassignedSlotRead));

        // Canonical Merkle v2 header roundtrip & corruption rejection
        let hdr = NssaMerkleHeaderV2 {
            arity: 3,
            num_slots: 16,
            ret_slot: 15,
            entry_pre_blake3: [0x5au8; 32],
            edge_count: 2,
        };
        let encoded = encode_merkle_v2_header(&hdr);
        assert_eq!(decode_merkle_v2_header(&encoded), Ok(hdr));
        assert_eq!(decode_merkle_v2_header(&encoded[..70]), Err(NssaMerkleCoreError::TruncatedHeader));
        let mut bad_magic = encoded;
        bad_magic[0] ^= 1;
        assert_eq!(decode_merkle_v2_header(&bad_magic), Err(NssaMerkleCoreError::BadMagicHeader));
        let mut bad_tag = encoded;
        bad_tag[20] ^= 1;
        assert_eq!(decode_merkle_v2_header(&bad_tag), Err(NssaMerkleCoreError::BadNodeTag));
        let mut bad_ver = encoded;
        bad_ver[21] = 3;
        assert_eq!(decode_merkle_v2_header(&bad_ver), Err(NssaMerkleCoreError::BadFormatVersion));

        // Edges & prefix/body split
        let b_edge = encode_merkle_edge_builtin(1, 0x05, &[0x11u8; 32]);
        assert_eq!(b_edge[0], NSSA_TAG_EDGE_BUILTIN);
        assert!(encode_merkle_edge_sw(NSSA_TAG_EDGE_SW_IMPORT, 2, 1, 3, &[0x22u8; 32], &[0x33u8; 32]).is_ok());
        assert!(encode_merkle_edge_sw(NSSA_TAG_EDGE_SW_CALLEE, 3, 2, 4, &[0x44u8; 32], &[0x55u8; 32]).is_ok());
        assert_eq!(
            encode_merkle_edge_sw(NSSA_TAG_EDGE_BUILTIN, 0, 0, 1, &[0u8; 32], &[0u8; 32]),
            Err(NssaMerkleCoreError::BadEdgeTag)
        );

        let mut raw_full = encoded.to_vec();
        raw_full.push(0x99);
        assert_eq!(verify_merkle_v2_header_prefix_and_body(&raw_full, &encoded), Ok(encoded.len()));
        assert_eq!(
            verify_merkle_v2_header_prefix_and_body(&encoded, &encoded),
            Err(NssaMerkleCoreError::EmptyBodySlice)
        );
        assert_eq!(
            verify_merkle_v2_header_prefix_and_body(&bad_tag, &encoded),
            Err(NssaMerkleCoreError::HeaderPrefixMismatch)
        );

        // Domain-separated BLAKE3 parity
        let mut ref_h = Blake3HasherNoStd::new();
        ref_h.update(b"test-domain");
        ref_h.update(&[0u8]);
        ref_h.update(b"payload");
        assert_eq!(blake3_domain_hash_nostd(b"test-domain", b"payload"), ref_h.finalize());
    }

    #[test]
    fn receipt_admit_core_non_promotion_spec_join_claim_join_and_bound_non_forgery() {
        use crate::receipt_admit_core::{
            classify_receipt_evidence, receipt_state_is_admitted, receipt_state_is_spec_verified,
            transition_receipt_state_without_replay, validate_claim_registry_join_pair,
            validate_proven_bound_non_forgery, validate_spec_verified_join, ClaimJoinPairError,
            ClaimJoinPairInput, CoreClaimKind, CoreClaimProvenance, CoreReceiptAdmissionState,
            CoreReceiptEvidenceKind, ProvenBoundNonForgeryError, ProvenBoundNonForgeryInput,
            ReceiptAdmitCoreError, SpecVerifiedJoinInput,
        };

        // 1. authenticated_unreplayed and statement_checked_unadmitted can NEVER promote!
        for kind in [
            CoreReceiptEvidenceKind::OfflineFormatRevalidated,
            CoreReceiptEvidenceKind::OfflineLmsAuthenticated,
            CoreReceiptEvidenceKind::DiagnosticStatementReplay,
        ] {
            for spec_ok in [false, true] {
                let st = classify_receipt_evidence(kind, spec_ok);
                assert!(!receipt_state_is_admitted(st));
                assert!(!receipt_state_is_spec_verified(st));
            }
        }
        assert_eq!(
            transition_receipt_state_without_replay(
                CoreReceiptAdmissionState::AuthenticatedUnreplayed,
                CoreReceiptAdmissionState::CompilationVerifiedAdmitted,
            ),
            Err(ReceiptAdmitCoreError::CannotPromoteUnreplayed)
        );
        assert_eq!(
            transition_receipt_state_without_replay(
                CoreReceiptAdmissionState::AuthenticatedUnreplayed,
                CoreReceiptAdmissionState::SpecVerifiedAdmitted,
            ),
            Err(ReceiptAdmitCoreError::CannotPromoteUnreplayed)
        );
        assert_eq!(
            transition_receipt_state_without_replay(
                CoreReceiptAdmissionState::StatementCheckedUnadmitted,
                CoreReceiptAdmissionState::CompilationVerifiedAdmitted,
            ),
            Err(ReceiptAdmitCoreError::CannotPromoteStatementChecked)
        );
        assert_eq!(
            transition_receipt_state_without_replay(
                CoreReceiptAdmissionState::StatementCheckedUnadmitted,
                CoreReceiptAdmissionState::SpecVerifiedAdmitted,
            ),
            Err(ReceiptAdmitCoreError::CannotPromoteStatementChecked)
        );
        assert_eq!(
            transition_receipt_state_without_replay(
                CoreReceiptAdmissionState::AuthenticatedUnreplayed,
                CoreReceiptAdmissionState::Rejected,
            ),
            Ok(CoreReceiptAdmissionState::Rejected)
        );

        // 2. spec_verified strictly requires joined (translation + non-vacuity at exact signed stack + pinned spec eq) on identical 4-tuple
        let valid_spec_join = SpecVerifiedJoinInput {
            live_triple_kernel_replayed: true,
            consumer_owned_statement: true,
            has_translation_proof: true,
            has_non_vacuity_entry_witness: true,
            entry_witness_stack_bound_bytes: 4096,
            signed_stack_bound_bytes: 4096,
            has_pinned_spec_equality: true,
            translation_spec_id: [1u8; 32],
            spec_eq_spec_id: [1u8; 32],
            translation_contract_id: [2u8; 32],
            spec_eq_contract_id: [2u8; 32],
            translation_canonical_ssa_blake3: [3u8; 32],
            spec_eq_canonical_ssa_blake3: [3u8; 32],
            translation_artifact_blake3: [4u8; 32],
            spec_eq_artifact_blake3: [4u8; 32],
        };
        assert_eq!(
            validate_spec_verified_join(&valid_spec_join),
            Ok(CoreReceiptAdmissionState::SpecVerifiedAdmitted)
        );
        assert_eq!(
            validate_spec_verified_join(&SpecVerifiedJoinInput { live_triple_kernel_replayed: false, ..valid_spec_join }),
            Err(ReceiptAdmitCoreError::MissingLiveReplay)
        );
        assert_eq!(
            validate_spec_verified_join(&SpecVerifiedJoinInput { has_non_vacuity_entry_witness: false, ..valid_spec_join }),
            Err(ReceiptAdmitCoreError::MissingNonVacuityEntryWitness)
        );
        assert_eq!(
            validate_spec_verified_join(&SpecVerifiedJoinInput { entry_witness_stack_bound_bytes: 2048, ..valid_spec_join }),
            Err(ReceiptAdmitCoreError::StackBoundMismatch)
        );
        assert_eq!(
            validate_spec_verified_join(&SpecVerifiedJoinInput {
                entry_witness_stack_bound_bytes: u64::MAX,
                signed_stack_bound_bytes: u64::MAX,
                ..valid_spec_join
            }),
            Err(ReceiptAdmitCoreError::StackBoundMismatch)
        );
        assert_eq!(
            validate_spec_verified_join(&SpecVerifiedJoinInput { has_pinned_spec_equality: false, ..valid_spec_join }),
            Err(ReceiptAdmitCoreError::MissingPinnedSpecEquality)
        );
        assert_eq!(
            validate_spec_verified_join(&SpecVerifiedJoinInput { spec_eq_spec_id: [9u8; 32], ..valid_spec_join }),
            Err(ReceiptAdmitCoreError::SpecIdMismatch)
        );
        assert_eq!(
            validate_spec_verified_join(&SpecVerifiedJoinInput { spec_eq_contract_id: [9u8; 32], ..valid_spec_join }),
            Err(ReceiptAdmitCoreError::ContractIdMismatch)
        );
        assert_eq!(
            validate_spec_verified_join(&SpecVerifiedJoinInput { spec_eq_canonical_ssa_blake3: [9u8; 32], ..valid_spec_join }),
            Err(ReceiptAdmitCoreError::CanonicalSsaMismatch)
        );
        assert_eq!(
            validate_spec_verified_join(&SpecVerifiedJoinInput { spec_eq_artifact_blake3: [9u8; 32], ..valid_spec_join }),
            Err(ReceiptAdmitCoreError::ArtifactMismatch)
        );

        // 3. ClaimRegistry pairwise join & provenance monotonicity
        let valid_pair = ClaimJoinPairInput {
            br_kind: CoreClaimKind::ByteRefinement,
            sp_kind: CoreClaimKind::SourceProperty,
            target_spec_id: [1u8; 32],
            target_contract_id: [2u8; 32],
            target_canonical_ssa_blake3: [3u8; 32],
            target_artifact_blake3: [4u8; 32],
            br_spec_id: [1u8; 32],
            br_contract_id: [2u8; 32],
            br_canonical_ssa_blake3: [3u8; 32],
            br_artifact_blake3: [4u8; 32],
            sp_spec_id: [1u8; 32],
            sp_contract_id: [2u8; 32],
            sp_canonical_ssa_blake3: [3u8; 32],
            br_abi_id: [5u8; 32],
            sp_abi_id: [5u8; 32],
            entry_symbol_matches: true,
            sp_observation_model_nonempty: true,
            br_observation_model_nonempty: true,
            has_nonempty_composition_theorem: true,
            assumptions_match: true,
            br_provenance: CoreClaimProvenance::CheckerReplayed,
            sp_provenance: CoreClaimProvenance::CheckerReplayed,
        };
        assert_eq!(validate_claim_registry_join_pair(&valid_pair), Ok(CoreClaimProvenance::CheckerReplayed));
        assert_eq!(
            validate_claim_registry_join_pair(&ClaimJoinPairInput {
                sp_provenance: CoreClaimProvenance::DeclarativeDisplayOnly,
                ..valid_pair
            }),
            Ok(CoreClaimProvenance::DeclarativeDisplayOnly)
        );
        assert_eq!(
            validate_claim_registry_join_pair(&ClaimJoinPairInput { br_kind: CoreClaimKind::ObservedRun, ..valid_pair }),
            Err(ClaimJoinPairError::MissingByteRefinement)
        );
        assert_eq!(
            validate_claim_registry_join_pair(&ClaimJoinPairInput { sp_abi_id: [9u8; 32], ..valid_pair }),
            Err(ClaimJoinPairError::ClaimMetadataMismatch)
        );
        assert_eq!(
            validate_claim_registry_join_pair(&ClaimJoinPairInput { has_nonempty_composition_theorem: false, ..valid_pair }),
            Err(ClaimJoinPairError::MissingCompositionTheorem)
        );
        assert_eq!(
            validate_claim_registry_join_pair(&ClaimJoinPairInput { assumptions_match: false, ..valid_pair }),
            Err(ClaimJoinPairError::ClaimAssumptionMismatch)
        );

        // 4. ProvenBound non-forgery & cross-evidence rejection
        let valid_bound = ProvenBoundNonForgeryInput {
            live_triple_kernel_replayed: true,
            consumer_owned_statement: true,
            is_compilation_or_spec_depth: true,
            bound_claim_id: [7u8; 32],
            evidence_claim_id: [7u8; 32],
            bound_artifact_blake3: [8u8; 32],
            evidence_artifact_blake3: [8u8; 32],
            commitment_blake3: [9u8; 32],
            theorem_verified: true,
            has_proved_max_stack: true,
            proved_max_stack_bytes: 4096,
            is_stack_bytes_unit: true,
            is_static_peak_stack_rule: true,
            is_store_world_model: true,
            input_domain_empty: true,
            is_const_bound: true,
            declared_bound_bytes: 4096,
        };
        assert_eq!(validate_proven_bound_non_forgery(&valid_bound), Ok(()));
        assert_eq!(
            validate_proven_bound_non_forgery(&ProvenBoundNonForgeryInput { bound_claim_id: [1u8; 32], ..valid_bound }),
            Err(ProvenBoundNonForgeryError::EvidenceMismatch)
        );
        assert_eq!(
            validate_proven_bound_non_forgery(&ProvenBoundNonForgeryInput { commitment_blake3: [0u8; 32], ..valid_bound }),
            Err(ProvenBoundNonForgeryError::ZeroDigest)
        );
        assert_eq!(
            validate_proven_bound_non_forgery(&ProvenBoundNonForgeryInput { declared_bound_bytes: 4095, ..valid_bound }),
            Err(ProvenBoundNonForgeryError::Unproved)
        );
        assert_eq!(
            validate_proven_bound_non_forgery(&ProvenBoundNonForgeryInput { declared_bound_bytes: u64::MAX, ..valid_bound }),
            Err(ProvenBoundNonForgeryError::Unproved)
        );
        assert_eq!(
            validate_proven_bound_non_forgery(&ProvenBoundNonForgeryInput { live_triple_kernel_replayed: false, ..valid_bound }),
            Err(ProvenBoundNonForgeryError::MissingLiveReplay)
        );
    }

    #[test]
    fn lean_kernel_level_core_algebra_prop_guard_fuel_and_delta_non_shadowing() {
        use crate::lean_kernel_level_core::{
            check_depth_bound, classify_imax_rule, classify_max_rule, consume_fuel,
            is_definitely_nonzero, is_strict_prop_sort, level_eq, level_leq, level_node_imax,
            level_node_max, level_node_param, level_node_succ, level_node_zero, norm_level,
            to_offset_checked, validate_delta_dag_acyclic_with_ranks, validate_delta_non_shadowing,
            validate_level_dag_wf, IMaxReduction, LeanKernelLevelError, MaxReduction,
            NormLevelResult,
        };

        // Layered DAG: base = [0: Zero, 1: Succ(0), 2: Param(7)], delta = [3: Succ(2), 4: Max(0, 2), 5: IMax(2, 0), 6: IMax(2, 1), 7: IMax(0, 2)]
        let base = [
            level_node_zero(),
            level_node_succ(0),
            level_node_param(7),
        ];
        let delta = [
            level_node_succ(2),
            level_node_max(0, 2),
            level_node_imax(2, 0),
            level_node_imax(2, 1),
            level_node_imax(0, 2),
        ];
        assert_eq!(validate_level_dag_wf(&base, &delta), Ok(()));
        // Cyclic DAG fails closed
        let cyclic = [level_node_zero(), level_node_succ(1)];
        assert_eq!(
            validate_level_dag_wf(&cyclic, &[]),
            Err(LeanKernelLevelError::LevelDagCycle)
        );

        // Fuel & depth guards fail closed
        assert_eq!(consume_fuel(0, 1), Ok(1));
        assert_eq!(consume_fuel(1, 1), Err(LeanKernelLevelError::FuelExhausted));
        assert_eq!(check_depth_bound(256, 256), Ok(()));
        assert_eq!(
            check_depth_bound(257, 256),
            Err(LeanKernelLevelError::DepthExceeded)
        );
        assert_eq!(
            level_leq(&base, &delta, 0, 1, 0, 0),
            Err(LeanKernelLevelError::FuelExhausted)
        );
        assert_eq!(
            is_strict_prop_sort(&base, &delta, 0, 0),
            Err(LeanKernelLevelError::FuelExhausted)
        );

        // Normalization, IMax zero/succ laws, level_leq, level_eq
        assert_eq!(is_definitely_nonzero(&base, &delta, 0, 16), Ok(false));
        assert_eq!(is_definitely_nonzero(&base, &delta, 1, 16), Ok(true));
        assert_eq!(is_definitely_nonzero(&base, &delta, 2, 16), Ok(false));
        assert_eq!(is_definitely_nonzero(&base, &delta, 3, 16), Ok(true));
        assert_eq!(to_offset_checked(&base, &delta, 3, 16), Ok((2, 1)));
        assert_eq!(
            norm_level(&base, &delta, 4, 16),
            Ok(NormLevelResult { base: 2, offset: 0 })
        );
        assert_eq!(
            norm_level(&base, &delta, 5, 16),
            Ok(NormLevelResult { base: 0, offset: 0 })
        );
        assert_eq!(
            classify_imax_rule(&base, &delta, 2, 0, 16),
            Ok(IMaxReduction::Zero)
        );
        assert_eq!(
            classify_imax_rule(&base, &delta, 2, 1, 16),
            Ok(IMaxReduction::MaxOfBoth)
        );
        assert_eq!(
            classify_imax_rule(&base, &delta, 0, 2, 16),
            Ok(IMaxReduction::Second)
        );
        assert_eq!(
            classify_max_rule(&base, &delta, 2, 3, 16),
            Ok(MaxReduction::Second)
        );
        assert_eq!(level_leq(&base, &delta, 2, 3, 0, 16), Ok(true));
        assert_eq!(level_leq(&base, &delta, 3, 2, 0, 16), Ok(false));
        assert_eq!(level_eq(&base, &delta, 4, 2, 16), Ok(true));
        assert_eq!(level_eq(&base, &delta, 5, 0, 16), Ok(true));
        assert_eq!(level_eq(&base, &delta, 7, 2, 16), Ok(true));

        // Sort 0-only Prop guard rejects Param(7) and Succ(0) fail-closed
        assert_eq!(is_strict_prop_sort(&base, &delta, 0, 16), Ok(true));
        assert_eq!(is_strict_prop_sort(&base, &delta, 5, 16), Ok(true));
        assert_eq!(is_strict_prop_sort(&base, &delta, 1, 16), Ok(false));
        assert_eq!(is_strict_prop_sort(&base, &delta, 2, 16), Ok(false));

        // NLD1 delta non-shadowing & rank-order acyclicity
        let h = [0xABu8; 32];
        let mut bad_h = h;
        bad_h[0] ^= 1;
        assert_eq!(
            validate_delta_non_shadowing(&h, &h, 3, 3, &[10, 20, 30], &[15, 25]),
            Ok(())
        );
        assert_eq!(
            validate_delta_non_shadowing(&h, &bad_h, 3, 3, &[10, 20, 30], &[15, 25]),
            Err(LeanKernelLevelError::DeltaBaseHashMismatch)
        );
        assert_eq!(
            validate_delta_non_shadowing(&h, &h, 3, 4, &[10, 20, 30], &[15, 25]),
            Err(LeanKernelLevelError::DeltaBaseCountMismatch)
        );
        assert_eq!(
            validate_delta_non_shadowing(&h, &h, 3, 3, &[10, 20, 30], &[15, 20]),
            Err(LeanKernelLevelError::DeltaShadowsBaseDecl)
        );
        assert_eq!(
            validate_delta_non_shadowing(&h, &h, 3, 3, &[10, 20, 30], &[15, 15]),
            Err(LeanKernelLevelError::DeltaDuplicateDecl)
        );

        assert_eq!(
            validate_delta_dag_acyclic_with_ranks(3, &[0, 1], &[1, 2], &[0, 1, 2]),
            Ok(())
        );
        assert_eq!(
            validate_delta_dag_acyclic_with_ranks(3, &[0, 1, 2], &[1, 2, 0], &[0, 1, 2]),
            Err(LeanKernelLevelError::DeltaDagCycle)
        );
        assert_eq!(
            validate_delta_dag_acyclic_with_ranks(2, &[0], &[0], &[0, 1]),
            Err(LeanKernelLevelError::DeltaDagCycle)
        );
    }

    #[test]
    fn lean_kernel_arena_core_hashcons_debruijn_memo_and_capacity() {
        use crate::lean_kernel_arena_core::{
            can_skip_abstract_fvar, can_skip_instantiate, check_arena_alloc_capacity,
            checked_next_binder_offset, classify_instantiate_rev_bvar, compute_expr_meta,
            is_expr_closed_for_memo, lookup_hashcons_slot, memo_key_matches_query,
            resolve_layered_expr_slot, shift_bvar_up_for_abstract, ArenaCoreError,
            ArenaSlotLocation, ClosedTermCacheKey, ExprMeta, ExprNodeKind, ExprShapeKey,
            MemoCacheKind, SubstBVarAction,
        };

        // Capacity & layered slot resolution
        assert_eq!(check_arena_alloc_capacity(10, 5, 6), Ok(15));
        assert_eq!(
            check_arena_alloc_capacity(10, 6, 6),
            Err(ArenaCoreError::ArenaCapacityExceeded)
        );
        assert_eq!(
            check_arena_alloc_capacity(u32::MAX as usize, 1, 2),
            Err(ArenaCoreError::ArenaIdOverflow)
        );
        assert_eq!(
            resolve_layered_expr_slot(9, 10, 5),
            Ok(ArenaSlotLocation::Base(9))
        );
        assert_eq!(
            resolve_layered_expr_slot(10, 10, 5),
            Ok(ArenaSlotLocation::Delta(0))
        );
        assert_eq!(
            resolve_layered_expr_slot(14, 10, 5),
            Ok(ArenaSlotLocation::Delta(4))
        );
        assert_eq!(
            resolve_layered_expr_slot(15, 10, 5),
            Err(ArenaCoreError::ExprIdOutOfBounds)
        );

        // Hash-consing injectivity lookup across (base, delta)
        let k0 = ExprShapeKey {
            kind: ExprNodeKind::Sort,
            a: 0,
            b: 0,
            c: 0,
            d: 0,
            aux_tag: 0,
        };
        let k1 = ExprShapeKey {
            kind: ExprNodeKind::BVar,
            a: 0,
            b: 0,
            c: 0,
            d: 0,
            aux_tag: 0,
        };
        let k2 = ExprShapeKey {
            kind: ExprNodeKind::App,
            a: 0,
            b: 1,
            c: 0,
            d: 0,
            aux_tag: 0,
        };
        assert_eq!(lookup_hashcons_slot(&[k0], &[k1], k0), Some(0));
        assert_eq!(lookup_hashcons_slot(&[k0], &[k1], k1), Some(1));
        assert_eq!(lookup_hashcons_slot(&[k0], &[k1], k2), None);

        // ExprMeta computation & BVar overflow rejection
        let zero_meta = ExprMeta {
            loose_bvar_range: 0,
            has_fvar: false,
        };
        let bvar0 = compute_expr_meta(ExprNodeKind::BVar, 0, zero_meta, zero_meta, zero_meta)
            .expect("bvar0");
        assert_eq!(bvar0, ExprMeta { loose_bvar_range: 1, has_fvar: false });
        assert_eq!(
            compute_expr_meta(ExprNodeKind::BVar, u32::MAX, zero_meta, zero_meta, zero_meta),
            Err(ArenaCoreError::BVarIndexOverflow)
        );
        let lam_closed = compute_expr_meta(ExprNodeKind::Lam, 0, zero_meta, bvar0, zero_meta)
            .expect("lam closes bvar0");
        assert_eq!(lam_closed, ExprMeta { loose_bvar_range: 0, has_fvar: false });

        // De Bruijn instantiate_rev & abstract_fvar round-trip + overflow controls
        assert!(can_skip_instantiate(2, 2, 1));
        assert!(!can_skip_instantiate(3, 2, 1));
        assert!(can_skip_abstract_fvar(false, 1, 1));
        assert!(!can_skip_abstract_fvar(true, 0, 1));
        assert_eq!(checked_next_binder_offset(7), Ok(8));
        assert_eq!(
            checked_next_binder_offset(u32::MAX),
            Err(ArenaCoreError::BinderOffsetOverflow)
        );
        assert_eq!(
            classify_instantiate_rev_bvar(0, 1, 2),
            Ok(SubstBVarAction::KeepBound)
        );
        assert_eq!(
            classify_instantiate_rev_bvar(1, 1, 2),
            Ok(SubstBVarAction::ReplaceWithSubst { subst_pos: 1 })
        );
        assert_eq!(
            classify_instantiate_rev_bvar(2, 1, 2),
            Ok(SubstBVarAction::ReplaceWithSubst { subst_pos: 0 })
        );
        assert_eq!(
            classify_instantiate_rev_bvar(3, 1, 2),
            Ok(SubstBVarAction::ShiftDown { new_idx: 1 })
        );
        assert_eq!(
            classify_instantiate_rev_bvar(0, u32::MAX, 1),
            Err(ArenaCoreError::SubstLenOverflow)
        );
        assert_eq!(shift_bvar_up_for_abstract(0, 1), Ok(0));
        assert_eq!(shift_bvar_up_for_abstract(1, 1), Ok(2));
        assert_eq!(
            shift_bvar_up_for_abstract(u32::MAX, 0),
            Err(ArenaCoreError::BVarIndexOverflow)
        );

        // Closed-term memoization key transparency
        assert!(is_expr_closed_for_memo(0, false));
        assert!(!is_expr_closed_for_memo(1, false));
        assert!(!is_expr_closed_for_memo(0, true));
        let base_entry = ClosedTermCacheKey {
            env_epoch: 100,
            univ_context_hash: 42,
            expr_id: 7,
            kind: MemoCacheKind::CheckedType,
        };
        let delta_query = ClosedTermCacheKey {
            env_epoch: 200,
            univ_context_hash: 42,
            expr_id: 7,
            kind: MemoCacheKind::CheckedType,
        };
        assert!(memo_key_matches_query(base_entry, delta_query, 0, false, true, 100));
        assert!(!memo_key_matches_query(base_entry, delta_query, 0, false, false, 100));
        assert!(!memo_key_matches_query(base_entry, delta_query, 1, false, true, 100));
        assert!(!memo_key_matches_query(base_entry, delta_query, 0, true, true, 100));
        let wrong_univ = ClosedTermCacheKey {
            env_epoch: 200,
            univ_context_hash: 43,
            expr_id: 7,
            kind: MemoCacheKind::CheckedType,
        };
        assert!(!memo_key_matches_query(base_entry, wrong_univ, 0, false, true, 100));
        let wrong_kind = ClosedTermCacheKey {
            env_epoch: 200,
            univ_context_hash: 42,
            expr_id: 7,
            kind: MemoCacheKind::InferredType,
        };
        assert!(!memo_key_matches_query(base_entry, wrong_kind, 0, false, true, 100));
    }

    #[test]
    fn lean_kernel_arena_core_open_addressing_injectivity_and_probe_cap() {
        use crate::lean_kernel_arena_core::{
            open_addr_advance_slot, open_addr_initial_slot, open_addr_probe_slot,
            open_addr_should_grow, ExprNodeKind, ExprShapeKey, OpenAddrProbeOutcome,
            HASHCONS_EMPTY_SLOT, HASHCONS_MAX_PROBES, HASHCONS_MIN_TABLE_CAP,
        };

        assert_eq!(HASHCONS_EMPTY_SLOT, u32::MAX);
        assert_eq!(HASHCONS_MAX_PROBES, 64);
        assert_eq!(HASHCONS_MIN_TABLE_CAP, 512);

        assert_eq!(open_addr_initial_slot(123, 0), None);
        assert_eq!(open_addr_initial_slot(10, 8), Some(2));
        assert_eq!(open_addr_advance_slot(0, 0), None);
        assert_eq!(open_addr_advance_slot(8, 8), None);
        assert_eq!(open_addr_advance_slot(6, 8), Some(7));
        assert_eq!(open_addr_advance_slot(7, 8), Some(0));

        assert!(open_addr_should_grow(0, 0));
        assert!(!open_addr_should_grow(3, 8));
        assert!(open_addr_should_grow(4, 8));

        let k0 = ExprShapeKey {
            kind: ExprNodeKind::Sort,
            a: 0,
            b: 0,
            c: 0,
            d: 0,
            aux_tag: 0,
        };
        let k1 = ExprShapeKey {
            kind: ExprNodeKind::BVar,
            a: 1,
            b: 0,
            c: 0,
            d: 0,
            aux_tag: 0,
        };
        let k2 = ExprShapeKey {
            kind: ExprNodeKind::App,
            a: 0,
            b: 1,
            c: 0,
            d: 0,
            aux_tag: 0,
        };
        let k3 = ExprShapeKey {
            kind: ExprNodeKind::Const,
            a: 42,
            b: 0,
            c: 0,
            d: 0,
            aux_tag: 7,
        };
        let keys = [k0, k1, k2];
        // Simulate hash collision at slot 2 -> wraps around slot 3 -> slot 0 -> slot 1 empty.
        let table = [2u32, HASHCONS_EMPTY_SLOT, 0u32, 1u32];

        // Full structural == finds k0, k1, k2 across the collision chain.
        assert_eq!(
            open_addr_probe_slot(&table, &keys, 2, HASHCONS_MAX_PROBES, k0),
            OpenAddrProbeOutcome::Hit { expr_id: 0 }
        );
        assert_eq!(
            open_addr_probe_slot(&table, &keys, 2, HASHCONS_MAX_PROBES, k1),
            OpenAddrProbeOutcome::Hit { expr_id: 1 }
        );
        assert_eq!(
            open_addr_probe_slot(&table, &keys, 2, HASHCONS_MAX_PROBES, k2),
            OpenAddrProbeOutcome::Hit { expr_id: 2 }
        );
        // Unseen colliding key k3 MUST NOT alias any existing entry; lands at empty slot 1.
        assert_eq!(
            open_addr_probe_slot(&table, &keys, 2, HASHCONS_MAX_PROBES, k3),
            OpenAddrProbeOutcome::Empty { slot: 1 }
        );
        // Tight probe cap (2 steps) on collision chain MUST fail closed with ProbeCapExceeded.
        assert_eq!(
            open_addr_probe_slot(&table, &keys, 2, 2, k2),
            OpenAddrProbeOutcome::ProbeCapExceeded
        );
        assert_eq!(
            open_addr_probe_slot(&table, &keys, 2, 0, k0),
            OpenAddrProbeOutcome::ProbeCapExceeded
        );
    }

    #[test]
    fn lean_kernel_whnf_core_reduction_guards_and_def_eq_soundness() {
        use crate::lean_kernel_level_core::{level_node_param, level_node_succ, level_node_zero};
        use crate::lean_kernel_whnf_core::{
            checked_pow_u128, choose_delta_unfold_side, compute_beta_batch_count,
            compute_rec_reduction_layout, eval_pinned_nat_builtin, guard_delta_unfold,
            guard_k_like_reduction, guard_nat_lit_expand, guard_proj_reduction,
            guard_proof_irrelevance, guard_quot_reduction, guard_struct_eta_def_eq,
            guard_struct_eta_expand, guard_zeta_fvar_step, step_def_eq_budget,
            validate_iota_ctor_args, verify_def_eq_trace_fuel_bounded, CoreNatBuiltinOp,
            CoreQuotKind, CoreReducibilityHint, DefEqStepEvidence, DeltaUnfoldSide,
            NatBuiltinOutcome, ProofIrrelDecision, QuotReductionLayout, RecReductionLayout,
            WhnfCoreError, WhnfRuleKind,
        };

        // Fuel & depth budget guard
        assert_eq!(step_def_eq_budget(0, 10, 5, 5), Ok(1));
        assert_eq!(
            step_def_eq_budget(0, 10, 6, 5),
            Err(WhnfCoreError::DepthExceeded)
        );
        assert_eq!(
            step_def_eq_budget(10, 10, 5, 5),
            Err(WhnfCoreError::FuelExhausted)
        );

        // Beta, Zeta, Delta guards
        assert_eq!(compute_beta_batch_count(3, 5), 3);
        assert_eq!(compute_beta_batch_count(5, 2), 2);
        assert!(guard_zeta_fvar_step(true));
        assert!(!guard_zeta_fvar_step(false));
        assert_eq!(guard_delta_unfold(true, true, 2, 2), Ok(true));
        assert_eq!(guard_delta_unfold(false, true, 2, 1), Ok(false));
        assert_eq!(
            guard_delta_unfold(true, true, 2, 1),
            Err(WhnfCoreError::UniverseArityMismatch)
        );
        assert_eq!(
            choose_delta_unfold_side(
                Some(CoreReducibilityHint::Regular(10)),
                Some(CoreReducibilityHint::Abbrev)
            ),
            DeltaUnfoldSide::UnfoldRight
        );
        assert_eq!(
            choose_delta_unfold_side(
                Some(CoreReducibilityHint::Regular(10)),
                Some(CoreReducibilityHint::Regular(5))
            ),
            DeltaUnfoldSide::UnfoldLeft
        );

        // Iota recursor, K-like, structure-eta, Quot, Proj
        assert_eq!(
            compute_rec_reduction_layout(1, 1, 2, 1, 7, 1, 1),
            Ok(Some(RecReductionLayout {
                pm_end: 4,
                major_idx: 5,
                tail_start: 6,
            }))
        );
        assert_eq!(
            compute_rec_reduction_layout(1, 1, 2, 1, 5, 1, 1),
            Ok(None)
        );
        assert_eq!(
            compute_rec_reduction_layout(1, 1, 2, 1, 7, 1, 2),
            Err(WhnfCoreError::UniverseArityMismatch)
        );
        assert!(guard_k_like_reduction(true, 1, 0, 1, true, true, true));
        assert!(!guard_k_like_reduction(true, 1, 1, 1, true, true, true));
        assert_eq!(validate_iota_ctor_args(2, 3, 5), Some((2, 5)));
        assert_eq!(validate_iota_ctor_args(2, 3, 4), None);

        // Structure eta NEVER expands a Prop structure
        assert!(guard_struct_eta_expand(true, false, true, 2, 2));
        assert!(!guard_struct_eta_expand(true, true, true, 2, 2));
        assert_eq!(guard_struct_eta_def_eq(true, 4, 1, 3, true), Some(1));
        assert_eq!(guard_struct_eta_def_eq(true, 4, 1, 3, false), None);

        // Quot & Proj
        assert_eq!(
            guard_quot_reduction(CoreQuotKind::Lift, 6, true, 3),
            Some(QuotReductionLayout {
                f_idx: 3,
                major_idx: 5,
                tail_start: 6,
            })
        );
        assert_eq!(guard_quot_reduction(CoreQuotKind::Lift, 5, true, 3), None);
        assert_eq!(guard_proj_reduction(10, 10, 1, 2, 3, 5), Some(3));
        assert_eq!(guard_proj_reduction(10, 11, 1, 2, 3, 5), None);

        // Nat builtin fast-path requires pin; div/mod 0 semantics + checked pow
        assert_eq!(
            eval_pinned_nat_builtin(CoreNatBuiltinOp::Add, false, 2, 3),
            NatBuiltinOutcome::FallbackToCic
        );
        assert_eq!(
            eval_pinned_nat_builtin(CoreNatBuiltinOp::Add, true, 2, 3),
            NatBuiltinOutcome::NatVal(5)
        );
        assert_eq!(
            eval_pinned_nat_builtin(CoreNatBuiltinOp::Div, true, 9, 0),
            NatBuiltinOutcome::NatVal(0)
        );
        assert_eq!(
            eval_pinned_nat_builtin(CoreNatBuiltinOp::Mod, true, 9, 0),
            NatBuiltinOutcome::NatVal(9)
        );
        assert_eq!(checked_pow_u128(3, 5), Some(243));
        assert_eq!(checked_pow_u128(2, 128), None);
        assert_eq!(guard_nat_lit_expand(false, true), Err(WhnfCoreError::InvalidNatLit));
        assert_eq!(guard_nat_lit_expand(true, false), Ok(false));
        assert_eq!(guard_nat_lit_expand(true, true), Ok(true));

        // Sort 0-guarded proof irrelevance & fuel-bounded def_eq trace
        let levels = [level_node_zero(), level_node_succ(0), level_node_param(9)];
        assert_eq!(
            guard_proof_irrelevance(&levels, &[], false, false, 0, 16),
            Ok(ProofIrrelDecision::ApplyRequireTypesEq)
        );
        assert_eq!(
            guard_proof_irrelevance(&levels, &[], false, false, 2, 16),
            Ok(ProofIrrelDecision::NotApplicable)
        );
        assert_eq!(
            guard_proof_irrelevance(&levels, &[], true, false, 0, 16),
            Ok(ProofIrrelDecision::NotApplicable)
        );

        let steps = [
            DefEqStepEvidence::WhnfLeft {
                next_lhs: 11,
                rule: WhnfRuleKind::Beta,
            },
            DefEqStepEvidence::ProofIrrel {
                t_ty: 50,
                s_ty: 50,
                sort_level: 0,
            },
        ];
        assert_eq!(
            verify_def_eq_trace_fuel_bounded(&levels, &[], 10, 20, &steps, 0, 4),
            Ok(true)
        );
        assert_eq!(
            verify_def_eq_trace_fuel_bounded(&levels, &[], 10, 20, &steps, 0, 0),
            Err(WhnfCoreError::FuelExhausted)
        );
        let spoofed_param_irrel = [DefEqStepEvidence::ProofIrrel {
            t_ty: 50,
            s_ty: 50,
            sort_level: 2,
        }];
        assert_eq!(
            verify_def_eq_trace_fuel_bounded(&levels, &[], 10, 20, &spoofed_param_irrel, 0, 4),
            Ok(false)
        );
    }

    #[test]
    fn lean_kernel_ind_core_typing_positivity_nested_literals_and_axioms() {
        use crate::lean_kernel_ind_core::{
            check_app_typing, check_const_universe_arity, check_let_typing,
            check_nat_literal_typing, check_pi_typing, check_proj_header_typing,
            check_proj_prop_field_guard, check_strictly_positive_step, check_string_literal_typing,
            check_theorem_typing, classify_permitted_axiom_name, is_canonical_decimal_nat_bytes,
            validate_ctor_telescope_and_metadata, validate_ind_all_mutual_scc,
            validate_rec_telescope_and_elim, verify_nested_inductive_admission,
            verify_permitted_axiom_admission, verify_pinned_nat_digest,
            verify_pinned_nat_op_digest, verify_pinned_nested_decl_digests,
            verify_pinned_string_digest, IndCoreError, PermittedAxiomKind, PinnedNestedDeclKind,
            ProjTypingInput, RecElimMode, RecTelescopeInput, StrictPosOccurrence,
            PINNED_AXIOM_CLASSICAL_CHOICE_DIGEST, PINNED_AXIOM_PROPEXT_DIGEST,
            PINNED_AXIOM_QUOT_SOUND_DIGEST, PINNED_LEAN435_NAT_ADD_DIGEST,
            PINNED_LEAN435_NAT_DIGEST, PINNED_LEAN435_STRING_DIGEST, PINNED_NESTED_SYNTAX_DETAIL,
            PINNED_NESTED_SYNTAX_MERKLE,
        };

        // Typing guards
        assert_eq!(check_const_universe_arity(2, 2), Ok(()));
        assert_eq!(
            check_const_universe_arity(2, 1),
            Err(IndCoreError::LevelArityMismatch)
        );
        assert_eq!(check_app_typing(true, true, true), Ok(()));
        assert_eq!(
            check_app_typing(false, true, true),
            Err(IndCoreError::NotAFunction)
        );
        assert_eq!(
            check_app_typing(true, true, false),
            Err(IndCoreError::TypeMismatch)
        );
        assert_eq!(check_pi_typing(true, true), Ok(()));
        assert_eq!(check_pi_typing(true, false), Err(IndCoreError::NotAType));
        assert_eq!(check_let_typing(true, true, true), Ok(()));
        assert_eq!(
            check_let_typing(true, true, false),
            Err(IndCoreError::TypeMismatch)
        );
        assert_eq!(check_theorem_typing(true, true, true), Ok(()));
        assert_eq!(
            check_theorem_typing(true, false, true),
            Err(IndCoreError::TheoremNotProp)
        );

        // Literal canonical decimal & Nat/String pins
        assert!(is_canonical_decimal_nat_bytes(b"0"));
        assert!(is_canonical_decimal_nat_bytes(b"42"));
        assert!(!is_canonical_decimal_nat_bytes(b""));
        assert!(!is_canonical_decimal_nat_bytes(b"00"));
        assert!(!is_canonical_decimal_nat_bytes(b"01"));
        assert_eq!(check_nat_literal_typing(b"7", true, true), Ok(()));
        assert_eq!(
            check_nat_literal_typing(b"00", true, true),
            Err(IndCoreError::InvalidNatLit)
        );
        assert_eq!(
            check_nat_literal_typing(b"7", true, false),
            Err(IndCoreError::UnpinnedLiteralType)
        );
        assert_eq!(check_string_literal_typing(true, true), Ok(()));
        assert_eq!(
            check_string_literal_typing(true, false),
            Err(IndCoreError::UnpinnedLiteralType)
        );
        assert!(verify_pinned_nat_digest(true, &PINNED_LEAN435_NAT_DIGEST));
        assert!(!verify_pinned_nat_digest(false, &PINNED_LEAN435_NAT_DIGEST));
        assert!(verify_pinned_string_digest(true, &PINNED_LEAN435_STRING_DIGEST));
        assert!(verify_pinned_nat_op_digest(0, true, &PINNED_LEAN435_NAT_ADD_DIGEST));
        assert!(!verify_pinned_nat_op_digest(0, false, &PINNED_LEAN435_NAT_ADD_DIGEST));

        // Proj header & Prop field elimination guard
        let proj_ok = ProjTypingInput {
            ind_matches_type_name: true,
            is_rec: false,
            num_indices: 0,
            ctors_len: 1,
            all_len: 1,
            num_nested: 0,
            ty_args_len: 2,
            num_params: 2,
            proj_idx: 0,
            num_fields: 2,
            ind_us_len: 1,
            ctor_lps_len: 1,
        };
        assert_eq!(check_proj_header_typing(proj_ok), Ok(()));
        assert_eq!(check_proj_prop_field_guard(true, true), Ok(()));
        assert_eq!(
            check_proj_prop_field_guard(true, false),
            Err(IndCoreError::IllegalPropElim)
        );

        // Strict positivity, mutual Ind.all, nested admission, ctor & rec telescopes
        assert_eq!(
            check_strictly_positive_step(StrictPosOccurrence::NoIndMention),
            Ok(false)
        );
        assert_eq!(
            check_strictly_positive_step(StrictPosOccurrence::ForallArrow {
                dom_mentions_ind: true
            }),
            Err(IndCoreError::NonStrictlyPositive)
        );
        assert_eq!(
            check_strictly_positive_step(StrictPosOccurrence::AppliedHead {
                head_is_const: true,
                head_in_ind_all: true,
                us_len: 1,
                ind_lps_len: 1,
                all_us_eq_params: true,
                args_len: 2,
                target_num_params: 1,
                target_num_indices: 1,
                param_fvs_len: 1,
                all_params_def_eq: true,
                any_index_mentions_ind: false,
            }),
            Ok(true)
        );
        assert_eq!(
            validate_ind_all_mutual_scc(10, &[10, 20], false, 0, false, false, false),
            Ok(())
        );
        assert_eq!(
            validate_ind_all_mutual_scc(10, &[10, 10], false, 0, false, false, false),
            Err(IndCoreError::InvalidInd)
        );
        assert_eq!(
            verify_nested_inductive_admission(2, true, false, true, true),
            Ok(true)
        );
        assert_eq!(
            verify_nested_inductive_admission(2, true, true, true, true),
            Err(IndCoreError::UnpinnedNestedInductive)
        );
        assert!(verify_pinned_nested_decl_digests(
            PinnedNestedDeclKind::LeanSyntax,
            &PINNED_NESTED_SYNTAX_MERKLE,
            &PINNED_NESTED_SYNTAX_DETAIL
        ));
        assert_eq!(
            validate_ctor_telescope_and_metadata(
                false,
                100,
                0,
                1,
                2,
                &[7],
                1,
                &[100],
                &[7],
                false,
                256,
                0,
                false,
                false,
                false
            ),
            Ok((2, false))
        );
        let rec_in = RecTelescopeInput {
            has_value_expr: false,
            all_len: 1,
            num_params: 1,
            ind_num_params: 1,
            num_indices: 0,
            ind_num_indices: 0,
            num_motives: 1,
            num_minors: 2,
            total_minors: 2,
            rules_len: 2,
            target_ctors_len: 2,
            ind_is_prop: false,
            can_large_elim: true,
            k_flag: false,
            k_single_ctor_zero_fields: false,
        };
        assert_eq!(
            validate_rec_telescope_and_elim(rec_in, &[99, 7], &[7]),
            Ok(RecElimMode::LargeElimParam)
        );
        assert_eq!(
            validate_rec_telescope_and_elim(
                RecTelescopeInput {
                    has_value_expr: false,
                    all_len: 1,
                    num_params: 1,
                    ind_num_params: 1,
                    num_indices: 0,
                    ind_num_indices: 0,
                    num_motives: 1,
                    num_minors: 2,
                    total_minors: 2,
                    rules_len: 2,
                    target_ctors_len: 2,
                    ind_is_prop: true,
                    can_large_elim: false,
                    k_flag: false,
                    k_single_ctor_zero_fields: false,
                },
                &[99, 7],
                &[7],
            ),
            Err(IndCoreError::IllegalPropElim)
        );

        // Permitted axiom subset (⊆ [propext, Classical.choice, Quot.sound])
        assert_eq!(
            classify_permitted_axiom_name(b"propext"),
            Some(PermittedAxiomKind::Propext)
        );
        assert_eq!(classify_permitted_axiom_name(b"sorryAx"), None);
        assert_eq!(
            verify_permitted_axiom_admission(b"propext", &PINNED_AXIOM_PROPEXT_DIGEST),
            Ok(PermittedAxiomKind::Propext)
        );
        assert_eq!(
            verify_permitted_axiom_admission(
                b"Classical.choice",
                &PINNED_AXIOM_CLASSICAL_CHOICE_DIGEST
            ),
            Ok(PermittedAxiomKind::ClassicalChoice)
        );
        assert_eq!(
            verify_permitted_axiom_admission(b"Quot.sound", &PINNED_AXIOM_QUOT_SOUND_DIGEST),
            Ok(PermittedAxiomKind::QuotSound)
        );
        let mut forged = PINNED_AXIOM_PROPEXT_DIGEST;
        forged[0] ^= 0xff;
        assert_eq!(
            verify_permitted_axiom_admission(b"propext", &forged),
            Err(IndCoreError::ForgedAxiomDigest)
        );
        assert_eq!(
            verify_permitted_axiom_admission(b"Lean.ofReduceBool", &PINNED_AXIOM_PROPEXT_DIGEST),
            Err(IndCoreError::ForbiddenAxiom)
        );
    }

    #[test]
    fn blake3_core_matches_lean_kats_official_vectors_and_domain_framing() {
        use crate::blake3_core::{
            blake3_compress_bytes, blake3_digest_eq, blake3_hash_256, blake3_hash_domain_framed,
            blake3_hash_domain_nul_payload, blake3_hash_domain_pair, blake3_parent_cv,
            blake3_words_from_le_bytes, Blake3CoreHasher, BLAKE3_CHUNK_END, BLAKE3_CHUNK_START,
            BLAKE3_IV, BLAKE3_ROOT,
        };

        // 1. Exact parity with NobleBlake3FastByteProof.lean `blake3_kat_empty_vector`
        let kat_empty_expected: [u8; 64] = [
            0xaf, 0x13, 0x49, 0xb9, 0xf5, 0xf9, 0xa1, 0xa6, 0xa0, 0x40, 0x4d, 0xea, 0x36, 0xdc,
            0xc9, 0x49, 0x9b, 0xcb, 0x25, 0xc9, 0xad, 0xc1, 0x12, 0xb7, 0xcc, 0x9a, 0x93, 0xca,
            0xe4, 0x1f, 0x32, 0x62, 0xe0, 0x0f, 0x03, 0xe7, 0xb6, 0x9a, 0xf2, 0x6b, 0x7f, 0xaa,
            0xf0, 0x9f, 0xcd, 0x33, 0x30, 0x50, 0x33, 0x8d, 0xdf, 0xe0, 0x85, 0xb8, 0xcc, 0x86,
            0x9c, 0xa9, 0x8b, 0x20, 0x6c, 0x08, 0x24, 0x3a,
        ];
        assert_eq!(
            blake3_compress_bytes(
                &BLAKE3_IV,
                &[0u32; 16],
                0,
                0,
                BLAKE3_CHUNK_START | BLAKE3_CHUNK_END | BLAKE3_ROOT
            ),
            kat_empty_expected
        );
        assert_eq!(blake3_hash_256(b""), kat_empty_expected[..32]);

        // 2. Exact parity with NobleBlake3FastByteProof.lean `blake3_kat_64b_vector`
        let mut seq64 = [0u8; 64];
        for (i, slot) in seq64.iter_mut().enumerate() {
            *slot = i as u8;
        }
        let kat_64b_expected: [u8; 64] = [
            0x4e, 0xed, 0x71, 0x41, 0xea, 0x4a, 0x5c, 0xd4, 0xb7, 0x88, 0x60, 0x6b, 0xd2, 0x3f,
            0x46, 0xe2, 0x12, 0xaf, 0x9c, 0xac, 0xeb, 0xac, 0xdc, 0x7d, 0x1f, 0x4c, 0x6d, 0xc7,
            0xf2, 0x51, 0x1b, 0x98, 0xfc, 0x9c, 0xc5, 0x6c, 0xb8, 0x31, 0xff, 0xe3, 0x3e, 0xa8,
            0xe7, 0xe1, 0xd1, 0xdf, 0x09, 0xb2, 0x6e, 0xfd, 0x27, 0x67, 0x67, 0x00, 0x66, 0xaa,
            0x82, 0xd0, 0x23, 0xb1, 0xdf, 0xe8, 0xab, 0x1b,
        ];
        let words64 = blake3_words_from_le_bytes(&seq64);
        assert_eq!(blake3_compress_bytes(&BLAKE3_IV, &words64, 0, 64, 11), kat_64b_expected);
        assert_eq!(blake3_hash_256(&seq64), kat_64b_expected[..32]);

        // 3. Exact parity with NobleBlake3FastByteProof.lean `blake3_kat_multichunk_vector`
        let kat_mc_cv: [u32; 8] = [
            0x1122_3344, 0x5566_7788, 0x99aa_bbcc, 0xddee_ff00, 0x0f1e_2d3c, 0x4b5a_6978,
            0x8796_a5b4, 0xc3d2_e1f0,
        ];
        let kat_mc_block: [u32; 16] = [
            0x0101_0101, 0x0202_0202, 0x0303_0303, 0x0404_0404, 0x0505_0505, 0x0606_0606,
            0x0707_0707, 0x0808_0808, 0x0909_0909, 0x0a0a_0a0a, 0x0b0b_0b0b, 0x0c0c_0c0c,
            0x0d0d_0d0d, 0x0e0e_0e0e, 0x0f0f_0f0f, 0x1010_1010,
        ];
        let kat_mc_expected: [u8; 64] = [
            0xb1, 0xb4, 0xd8, 0x31, 0xcd, 0xd6, 0x89, 0x05, 0xf1, 0x9d, 0x31, 0x23, 0xf6, 0xf6,
            0x08, 0x5f, 0x59, 0xc2, 0x89, 0xa5, 0x99, 0xc9, 0xee, 0xa8, 0x07, 0x2c, 0x60, 0x25,
            0x50, 0x4a, 0x23, 0x4b, 0x29, 0x56, 0xab, 0x8b, 0xb0, 0x2b, 0xfc, 0xc4, 0x08, 0x46,
            0x58, 0x1e, 0x5e, 0xbb, 0xd2, 0xd2, 0x49, 0x80, 0xa6, 0x54, 0x57, 0xfb, 0x45, 0xb9,
            0x63, 0x56, 0x6b, 0xca, 0x05, 0xb6, 0x20, 0xd2,
        ];
        assert_eq!(
            blake3_compress_bytes(&kat_mc_cv, &kat_mc_block, 0x0102_0304_0506_0708, 64, 5),
            kat_mc_expected
        );

        // 4. Official BLAKE3 1-byte [0x00] vector + multi-chunk parity (2048B and 3073B)
        let expected_one: [u8; 32] = [
            0x2d, 0x3a, 0xde, 0xdf, 0xf1, 0x1b, 0x61, 0xf1, 0x4c, 0x88, 0x6e, 0x35, 0xaf, 0xa0,
            0x36, 0x73, 0x6d, 0xcd, 0x87, 0xa7, 0x4d, 0x27, 0xb5, 0xc1, 0x51, 0x02, 0x25, 0xd0,
            0xf5, 0x92, 0xe2, 0x13,
        ];
        assert_eq!(blake3_hash_256(&[0u8]), expected_one);
        let v2048: std::vec::Vec<u8> = (0..2048usize).map(|i| (i % 251) as u8).collect();
        let expected_2048: [u8; 32] = [
            0xe7, 0x76, 0xb6, 0x02, 0x8c, 0x7c, 0xd2, 0x2a, 0x4d, 0x0b, 0xa1, 0x82, 0xa8, 0xbf,
            0x62, 0x20, 0x5d, 0x2e, 0xf5, 0x76, 0x46, 0x7e, 0x83, 0x8e, 0xd6, 0xf2, 0x52, 0x9b,
            0x85, 0xfb, 0xa2, 0x4a,
        ];
        assert_eq!(blake3_hash_256(&v2048), expected_2048);
        assert_eq!(blake3_hash_256(&v2048), crate::blake3_hash_nostd(&v2048));

        // Streaming chunked update matches one-shot exactly across arbitrary splits
        let v3073: std::vec::Vec<u8> = (0..3073usize).map(|i| (i % 251) as u8).collect();
        let oneshot = blake3_hash_256(&v3073);
        let mut h = Blake3CoreHasher::new();
        h.update(&v3073[..17]);
        h.update(&v3073[17..1024]);
        h.update(&v3073[1024..2049]);
        h.update(&v3073[2049..]);
        assert_eq!(h.finalize(), oneshot);
        assert_eq!(oneshot, crate::blake3_hash_nostd(&v3073));

        // 5. Domain framing & CV parent chaining & digest_eq
        let df1 = blake3_hash_domain_framed(b"dom/v1", b"abc");
        let df2 = blake3_hash_domain_framed(b"dom/v2", b"abc");
        assert!(blake3_digest_eq(&df1, &df1));
        assert!(!blake3_digest_eq(&df1, &df2));
        assert_ne!(
            blake3_hash_domain_pair(b"pair/v1", b"ab", b"c"),
            blake3_hash_domain_pair(b"pair/v1", b"a", b"bc")
        );
        assert_ne!(
            blake3_hash_domain_nul_payload(b"dom/v1", b"abc"),
            df1
        );
        let pcv = blake3_parent_cv(BLAKE3_IV, BLAKE3_IV, BLAKE3_IV, 0);
        assert_ne!(pcv, BLAKE3_IV);
    }

    #[test]
    fn optb_stmt_core_binding_linked_companion_refusal_dag_acyclicity_and_axioms() {
        use crate::optb_stmt_core::{
            check_optb_dag_visit_step, classify_permitted_axiom,
            compute_optb_base_decl_frame_digest, core_residual_assumption_bit,
            parse_core_residual_assumption, validate_artifact_byte_binding,
            validate_consumer_statement_binding, validate_dag_axiom_subset,
            validate_optb_dag_acyclic, validate_option_b_theorem_shape,
            validate_permitted_axiom_and_pin, validate_pinned_base_decl_digest,
            validate_protected_namespace_membership, validate_residual_assumption_mask,
            verify_optb_base_decl_frame_digest, CoreOptionBTheoremShape, CorePermittedAxiom,
            CoreProgBindingMode, CoreResidualAssumption, CoreStatementBindingInput,
            OptBDagVisitAction, OptBDagVisitState, OptBStmtCoreError, OPTB_MAX_DAG_DECL_DEPTH,
        };

        let base_in = CoreStatementBindingInput {
            theorem_name_nonempty: true,
            artifact_def_name_nonempty: true,
            prog_def_name_nonempty: true,
            entry_pre_def_name_nonempty: true,
            nonvacuous_theorem_name_nonempty: true,
            prog_binding_mode: CoreProgBindingMode::DirectExactDef,
            companion_theorem_name_nonempty: false,
            is_linked: false,
            caller_def_name_nonempty: false,
            caller_equals_artifact_def: false,
            direct_callees_empty: true,
            caller_ssa_matches: true,
            linked_image_matches: true,
            caller_code_matches_artifact: true,
            composed_stack_bytes: 128,
            max_stack_bytes: 256,
            has_behavioral_spec: false,
        };
        let v = validate_consumer_statement_binding(&base_in).expect("valid direct unlinked");
        assert!(!v.requires_caller_def);
        assert!(!v.is_spec_verified);
        assert!(!v.uses_companion_prog_eq);

        // Linked graph MUST refuse CompanionProgEq fail-closed
        let linked_companion = CoreStatementBindingInput {
            prog_binding_mode: CoreProgBindingMode::CompanionProgEq,
            companion_theorem_name_nonempty: true,
            is_linked: true,
            caller_def_name_nonempty: true,
            ..base_in
        };
        assert_eq!(
            validate_consumer_statement_binding(&linked_companion),
            Err(OptBStmtCoreError::LinkedCompanionForbidden)
        );
        // Linked stack overflow / SSA mismatch / image substitution rejected
        let linked_ok = CoreStatementBindingInput {
            is_linked: true,
            caller_def_name_nonempty: true,
            has_behavioral_spec: true,
            ..base_in
        };
        let vl = validate_consumer_statement_binding(&linked_ok).expect("valid linked spec");
        assert!(vl.requires_caller_def && vl.is_spec_verified);
        assert_eq!(
            validate_consumer_statement_binding(&CoreStatementBindingInput {
                composed_stack_bytes: 257,
                ..linked_ok
            }),
            Err(OptBStmtCoreError::LinkedStackBudgetExceeded)
        );
        assert_eq!(
            validate_consumer_statement_binding(&CoreStatementBindingInput {
                caller_ssa_matches: false,
                ..linked_ok
            }),
            Err(OptBStmtCoreError::LinkedContractMismatch)
        );
        assert_eq!(
            validate_consumer_statement_binding(&CoreStatementBindingInput {
                linked_image_matches: false,
                ..linked_ok
            }),
            Err(OptBStmtCoreError::LinkedCalleeSubstitution)
        );

        // Quarantined RegAllocLinked & missing artifact byte binding
        assert_eq!(
            validate_option_b_theorem_shape(CoreOptionBTheoremShape::StoreWorldLinked),
            Ok(())
        );
        assert_eq!(
            validate_option_b_theorem_shape(CoreOptionBTheoremShape::RegAllocLinked),
            Err(OptBStmtCoreError::RegAllocLinkedQuarantined)
        );
        assert_eq!(validate_artifact_byte_binding(true), Ok(()));
        assert_eq!(
            validate_artifact_byte_binding(false),
            Err(OptBStmtCoreError::MissingArtifactByteDef)
        );

        // Permitted axiom subset & pin verification
        assert_eq!(classify_permitted_axiom(b"propext"), Some(CorePermittedAxiom::Propext));
        assert_eq!(
            classify_permitted_axiom(b"Classical.choice"),
            Some(CorePermittedAxiom::ClassicalChoice)
        );
        assert_eq!(classify_permitted_axiom(b"Quot.sound"), Some(CorePermittedAxiom::QuotSound));
        assert_eq!(classify_permitted_axiom(b"sorryAx"), None);
        assert_eq!(classify_permitted_axiom(b"Lean.ofReduceBool"), None);

        let pin = [0x5au8; 32];
        let mut bad_pin = pin;
        bad_pin[31] ^= 1;
        assert_eq!(
            validate_permitted_axiom_and_pin(b"propext", true, &pin, &pin),
            Ok(CorePermittedAxiom::Propext)
        );
        assert_eq!(
            validate_permitted_axiom_and_pin(b"sorryAx", true, &pin, &pin),
            Err(OptBStmtCoreError::ForbiddenAxiom)
        );
        assert_eq!(
            validate_permitted_axiom_and_pin(b"propext", false, &pin, &pin),
            Err(OptBStmtCoreError::MissingAxiomPin)
        );
        assert_eq!(
            validate_permitted_axiom_and_pin(b"propext", true, &bad_pin, &pin),
            Err(OptBStmtCoreError::PinnedDigestMismatch)
        );
        assert_eq!(validate_dag_axiom_subset(&[true, true], &[true, true]), Ok(2));
        assert_eq!(
            validate_dag_axiom_subset(&[true, false], &[true, true]),
            Err(OptBStmtCoreError::ForbiddenAxiom)
        );

        // Pinned prelude digest & protected namespace checks
        assert_eq!(validate_pinned_base_decl_digest(true, true, &pin, &pin), Ok(true));
        assert_eq!(validate_pinned_base_decl_digest(false, false, &pin, &pin), Ok(false));
        assert_eq!(
            validate_pinned_base_decl_digest(true, false, &pin, &pin),
            Err(OptBStmtCoreError::MissingRequiredBaseDecl)
        );
        assert_eq!(
            validate_pinned_base_decl_digest(true, true, &bad_pin, &pin),
            Err(OptBStmtCoreError::PinnedDigestMismatch)
        );
        assert_eq!(validate_protected_namespace_membership(true, true), Ok(()));
        assert_eq!(
            validate_protected_namespace_membership(true, false),
            Err(OptBStmtCoreError::UnpinnedProtectedNamespaceDecl)
        );
        let fd = compute_optb_base_decl_frame_digest(b"axiom", b"propext", &pin);
        assert_eq!(verify_optb_base_decl_frame_digest(b"axiom", b"propext", &pin, &fd), Ok(()));
        assert_eq!(
            verify_optb_base_decl_frame_digest(b"axiom", b"propext", &bad_pin, &fd),
            Err(OptBStmtCoreError::PinnedDigestMismatch)
        );

        // Transitive DAG closure acyclicity & DFS visit guards
        assert_eq!(
            check_optb_dag_visit_step(OptBDagVisitState::Unvisited, 0, OPTB_MAX_DAG_DECL_DEPTH),
            Ok(OptBDagVisitAction::EnterAndRecurse)
        );
        assert_eq!(
            check_optb_dag_visit_step(OptBDagVisitState::Done, 0, OPTB_MAX_DAG_DECL_DEPTH),
            Ok(OptBDagVisitAction::UseMemoized)
        );
        assert_eq!(
            check_optb_dag_visit_step(OptBDagVisitState::Visiting, 0, OPTB_MAX_DAG_DECL_DEPTH),
            Err(OptBStmtCoreError::DagCycleDetected)
        );
        assert_eq!(
            check_optb_dag_visit_step(
                OptBDagVisitState::Unvisited,
                OPTB_MAX_DAG_DECL_DEPTH,
                OPTB_MAX_DAG_DECL_DEPTH
            ),
            Err(OptBStmtCoreError::DagDepthExceeded)
        );
        let mut ranks = [0usize; 4];
        assert_eq!(validate_optb_dag_acyclic(4, &[0, 0, 1, 2], &[1, 2, 3, 3], &mut ranks), Ok(()));
        assert_eq!(
            validate_optb_dag_acyclic(3, &[0, 1, 2], &[1, 2, 0], &mut ranks),
            Err(OptBStmtCoreError::DagCycleDetected)
        );
        assert_eq!(
            validate_optb_dag_acyclic(2, &[1], &[1], &mut ranks),
            Err(OptBStmtCoreError::DagCycleDetected)
        );

        // Closed residual assumption parser & bitmask
        assert_eq!(
            parse_core_residual_assumption(b"physical_cpu_silicon"),
            Some(CoreResidualAssumption::PhysicalCpuSilicon)
        );
        assert_eq!(parse_core_residual_assumption(b"trust_me_bro"), None);
        let mask = core_residual_assumption_bit(CoreResidualAssumption::PhysicalCpuSilicon)
            | core_residual_assumption_bit(CoreResidualAssumption::PinnedExternalVerifierBinaries);
        assert_eq!(validate_residual_assumption_mask(mask), Ok(mask));
        assert_eq!(
            validate_residual_assumption_mask(0),
            Err(OptBStmtCoreError::ResidualAssumptionsEmpty)
        );
        assert_eq!(
            validate_residual_assumption_mask(0x81),
            Err(OptBStmtCoreError::ResidualAssumptionUnknown)
        );
    }

    #[test]
    fn meta_audit_core_lean_rust_cfg_evasion_and_dogfood_controls() {
        use crate::meta_audit_core::{
            canonical_pin_bytes_eq, cfg_predicate_bypasses_verus, scan_lean_forbidden_tokens,
            scan_rust_forbidden_tokens, LeanAuditError, LeanForbiddenToken, RustAuditError,
            RustForbiddenToken,
        };

        // --- Lean scanner: comments/strings allowed, code tokens & unclosed delimiters fail closed ---
        let lean_clean = concat!(
            "-- line comment mentioning sorry and bv_decide\n",
            "/- outer comment /- nested sorry -/ still in outer comment admit -/\n",
            "def msg : String := \"escaped \\\" sorry native_decide\"\n",
            "def raw : String := r##\"raw \"# bv_decide \"##\n",
            "theorem ok_sorry_suffix : True := trivial\n",
        );
        assert_eq!(scan_lean_forbidden_tokens(lean_clean.as_bytes()), Ok(()));

        // Adversarial smuggling right after nested comment closes
        let lean_smuggled = b"/- outer /- inner -/ -/ sorry";
        assert_eq!(
            scan_lean_forbidden_tokens(lean_smuggled),
            Err(LeanAuditError::ForbiddenToken {
                token: LeanForbiddenToken::Sorry,
                offset: 24,
                len: 5,
            })
        );
        assert!(matches!(
            scan_lean_forbidden_tokens(b"theorem t : True := by admit"),
            Err(LeanAuditError::ForbiddenToken { token: LeanForbiddenToken::Admit, .. })
        ));
        assert!(matches!(
            scan_lean_forbidden_tokens(b"theorem t : True := by native_decide"),
            Err(LeanAuditError::ForbiddenToken { token: LeanForbiddenToken::NativeDecide, .. })
        ));
        assert!(matches!(
            scan_lean_forbidden_tokens(b"theorem t : True := by bv_decide"),
            Err(LeanAuditError::ForbiddenToken { token: LeanForbiddenToken::BvDecide, .. })
        ));
        // Unclosed nested comment & unclosed string MUST fail closed
        assert!(matches!(
            scan_lean_forbidden_tokens(b"/- outer /- inner -/ sorry"),
            Err(LeanAuditError::UnclosedBlockComment { offset: 0 })
        ));
        assert!(matches!(
            scan_lean_forbidden_tokens(b"def s := \"unclosed sorry"),
            Err(LeanAuditError::UnclosedStringLiteral { offset: 9 })
        ));

        // --- Rust scanner: nested comments/raw strings/lifetimes allowed, bypasses fail closed ---
        let rust_clean = concat!(
            "// comment with unsafe and assume and #[allow(all)]\n",
            "/* outer /* nested external_body */ still comment admit */\n",
            "pub fn f<'a, 'static>(x: &'a u8) -> char {\n",
            "    let s = r#\"raw \" unsafe assume \"#;\n",
            "    let b = br##\"raw \"# external_body \"##;\n",
            "    let c = '\\'';\n",
            "    let h = '\\x7f';\n",
            "    let u = '\\u{1234}';\n",
            "    let _ = (x, s, b, h, u);\n",
            "    c\n",
            "}\n",
        );
        assert_eq!(scan_rust_forbidden_tokens(rust_clean.as_bytes()), Ok(()));

        assert!(matches!(
            scan_rust_forbidden_tokens(b"/* outer /* inner */ */ assume(false);"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::Assume, .. })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"fn f() { admit(); }"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::Admit, .. })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"#[verifier::external_body] fn f() {}"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::ExternalBody, .. })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"fn f() { unsafe { } }"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::Unsafe, .. })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"fn f() { # ! [ allow (dead_code) ] let x = 1; }"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::AllowAttr, .. })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"fn f() { #[expect(warnings)] let x = 1; }"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::ExpectAttr, .. })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"#[verifier::axiom] proof fn ax() {}"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::VerifierAxiom, .. })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"axiom proof fn ax() {}"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::AxiomFn, .. })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"/* unclosed /* inner */ unsafe"),
            Err(RustAuditError::UnclosedBlockComment { offset: 0 })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"let s = r#\"unclosed unsafe"),
            Err(RustAuditError::UnclosedStringLiteral { offset: 8 })
        ));

        // --- Boolean #[cfg(...)] Verus-bypass truth-table evaluator ---
        assert!(!cfg_predicate_bypasses_verus(b"verus_keep_ghost"));
        assert!(!cfg_predicate_bypasses_verus(b"all(test, not(verus_keep_ghost))"));
        assert!(!cfg_predicate_bypasses_verus(b"target_arch = \"x86_64\""));
        assert!(!cfg_predicate_bypasses_verus(b"all(verus_keep_ghost, feature = \"ghost\")"));
        assert!(cfg_predicate_bypasses_verus(b"not(verus_keep_ghost)"));
        assert!(cfg_predicate_bypasses_verus(b"any(test, not(verus_keep_ghost))"));
        assert!(cfg_predicate_bypasses_verus(
            b"all(not(target_arch = \"arm\"), any(foo, not(verus_keep_ghost)))"
        ));
        assert!(cfg_predicate_bypasses_verus(b"not(all(verus_keep_ghost, foo))"));
        // Malformed / unparseable / >12 atoms mentioning verus_keep_ghost MUST fail closed (`true`)
        assert!(cfg_predicate_bypasses_verus(b"not(verus_keep_ghost"));
        assert!(cfg_predicate_bypasses_verus(b"unknown_macro(verus_keep_ghost)"));
        assert!(cfg_predicate_bypasses_verus(
            b"all(a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,verus_keep_ghost)"
        ));

        // Canonical pin byte equality
        assert!(canonical_pin_bytes_eq(b"fn foo(x: u64) -> u64", b"fn foo(x: u64) -> u64"));
        assert!(!canonical_pin_bytes_eq(b"fn foo(x: u64) -> u64", b"fn foo(x: u64) -> u32"));
    }

    #[test]
    fn vc_cert_checker_core_soundness_and_forged_cert_negative_controls() {
        use crate::vc_cert_checker_core::{
            local_vc_receipt_permits_spec_verified, verify_bitmask_interval_cert, verify_cc_cert,
            verify_farkas_lia_cert, verify_vc_proof_cert, CcBinOp, CcCert, CcProofStep,
            CcStepRule, CcTerm, FarkasLiaCert, FarkasMode, IntervalBitmaskCert,
            LocalVcEvidenceStatus, RangeExpr, RangeFact, RangeHyp, RangeProofStep, RangeStepRule,
            VcCertError, VcProofCert, VcProofCertKind,
        };

        // --- 1. Farkas LIA: (i <= len - 1) /\ (len <= cap) ==> i + 1 <= cap ---
        // Variables: [i, len, cap]
        // H0:  i - len <= -1
        // H1:  len - cap <= 0
        // Goal: i - cap <= -1
        let hyp_coeffs = [1i64, -1, 0, 0, 1, -1];
        let hyp_rhs = [-1i128, 0i128];
        let goal_coeffs = [1i64, 0, -1];
        let mults = [1u64, 1u64];
        let lia_ok = FarkasLiaCert {
            num_vars: 3,
            hyp_coeffs: &hyp_coeffs,
            hyp_rhs: &hyp_rhs,
            goal_coeffs: &goal_coeffs,
            goal_rhs: -1,
            multipliers: &mults,
            mode: FarkasMode::ImpliesGoal { scale: 1 },
        };
        let r_lia = verify_vc_proof_cert(&VcProofCert::FarkasLia(lia_ok)).expect("valid LIA cert");
        assert_eq!(r_lia.status, LocalVcEvidenceStatus::LocalVcCheckedUnreplayed);
        assert!(!r_lia.admitted_for_release);
        assert!(!r_lia.spec_verified);
        assert_eq!(r_lia.kind, VcProofCertKind::FarkasLia);
        assert!(!local_vc_receipt_permits_spec_verified(r_lia));

        // Forged LIA certs: flipped multiplier, zero scale, tightened RHS
        let bad_mults = [1u64, 0u64];
        assert_eq!(
            verify_farkas_lia_cert(&FarkasLiaCert { multipliers: &bad_mults, ..lia_ok }),
            Err(VcCertError::FarkasCoeffNotDominated)
        );
        assert_eq!(
            verify_farkas_lia_cert(&FarkasLiaCert {
                mode: FarkasMode::ImpliesGoal { scale: 0 },
                ..lia_ok
            }),
            Err(VcCertError::ZeroScale)
        );
        assert_eq!(
            verify_farkas_lia_cert(&FarkasLiaCert { goal_rhs: -2, ..lia_ok }),
            Err(VcCertError::FarkasRhsNotBounded)
        );

        // Unsat hypotheses: x <= 5 /\ -x <= -10 ==> anything
        let unsat_cert = FarkasLiaCert {
            num_vars: 1,
            hyp_coeffs: &[1i64, -1],
            hyp_rhs: &[5i128, -10],
            goal_coeffs: &[1i64],
            goal_rhs: -999,
            multipliers: &[1u64, 1u64],
            mode: FarkasMode::HypothesesUnsat,
        };
        assert!(verify_farkas_lia_cert(&unsat_cert).is_ok());
        assert_eq!(
            verify_farkas_lia_cert(&FarkasLiaCert { hyp_rhs: &[10i128, -10], ..unsat_cert }),
            Err(VcCertError::FarkasUnsatNotStrictNegative)
        );

        // --- 2. Congruence Closure: x == y ==> (x + z) == (z + y) ---
        let cc_terms = [
            CcTerm::Var { var_idx: 0 }, // 0: x
            CcTerm::Var { var_idx: 1 }, // 1: y
            CcTerm::Var { var_idx: 2 }, // 2: z
            CcTerm::Binary { op: CcBinOp::AddWrap, lhs: 0, rhs: 2 }, // 3: x + z
            CcTerm::Binary { op: CcBinOp::AddWrap, lhs: 1, rhs: 2 }, // 4: y + z
            CcTerm::Binary { op: CcBinOp::AddWrap, lhs: 2, rhs: 1 }, // 5: z + y
        ];
        let cc_steps = [
            CcProofStep { lhs: 0, rhs: 1, rule: CcStepRule::Hyp { hyp_idx: 0 } },
            CcProofStep { lhs: 2, rhs: 2, rule: CcStepRule::Refl },
            CcProofStep { lhs: 3, rhs: 4, rule: CcStepRule::CongBinary { lhs_step: 0, rhs_step: 1 } },
            CcProofStep { lhs: 4, rhs: 5, rule: CcStepRule::CommBinary },
            CcProofStep { lhs: 3, rhs: 5, rule: CcStepRule::Trans { left_step: 2, right_step: 3 } },
        ];
        let cc_ok = CcCert {
            num_vars: 3,
            terms: &cc_terms,
            hyp_eqs: &[(0, 1)],
            goal_lhs: 3,
            goal_rhs: 5,
            steps: &cc_steps,
        };
        let r_cc = verify_vc_proof_cert(&VcProofCert::CongruenceClosure(cc_ok)).expect("valid CC cert");
        assert!(!local_vc_receipt_permits_spec_verified(r_cc));

        // Forged CC: self-referential step & broken congruence edge
        let forged_cc_steps = [
            CcProofStep { lhs: 3, rhs: 5, rule: CcStepRule::Symm { prev_step: 0 } },
        ];
        assert_eq!(
            verify_cc_cert(&CcCert { steps: &forged_cc_steps, ..cc_ok }),
            Err(VcCertError::StepNotPrior)
        );
        let forged_comm = [
            CcProofStep { lhs: 0, rhs: 1, rule: CcStepRule::CommBinary },
        ];
        assert_eq!(
            verify_cc_cert(&CcCert { steps: &forged_comm, ..cc_ok }),
            Err(VcCertError::CcRuleMismatch)
        );

        // --- 3. Interval & Bitmask: 8-byte aligned base + (idx << 3) stays aligned & bounded ---
        let r_exprs = [
            RangeExpr::Var { var_idx: 0 },                      // 0: base in [0x1000, 0x2000], align 8 (mz=7)
            RangeExpr::Var { var_idx: 1 },                      // 1: idx in [0, 63]
            RangeExpr::ShlConst { arg: 1, shift: 3 },           // 2: idx << 3 in [0, 504], align 8 (mz=7)
            RangeExpr::Add { lhs: 0, rhs: 2 },                  // 3: base + (idx << 3) in [0x1000, 0x21f8], mz=7
        ];
        let r_hyps = [
            RangeHyp { var_idx: 0, fact: RangeFact { lo: 0x1000, hi: 0x2000, must_zero: 7, must_one: 0 } },
            RangeHyp { var_idx: 1, fact: RangeFact { lo: 0, hi: 63, must_zero: !63u64, must_one: 0 } },
        ];
        let r_steps = [
            RangeProofStep {
                expr_id: 0,
                fact: RangeFact { lo: 0x1000, hi: 0x2000, must_zero: 7, must_one: 0 },
                rule: RangeStepRule::Hyp { hyp_idx: 0 },
            },
            RangeProofStep {
                expr_id: 1,
                fact: RangeFact { lo: 0, hi: 63, must_zero: !63u64, must_one: 0 },
                rule: RangeStepRule::Hyp { hyp_idx: 1 },
            },
            RangeProofStep {
                expr_id: 2,
                fact: RangeFact { lo: 0, hi: 504, must_zero: (!63u64 << 3) | 7, must_one: 0 },
                rule: RangeStepRule::ShlConstRule { arg_step: 1 },
            },
            RangeProofStep {
                expr_id: 3,
                fact: RangeFact { lo: 0x1000, hi: 0x21f8, must_zero: 7, must_one: 0 },
                rule: RangeStepRule::AddNoOverflow { lhs_step: 0, rhs_step: 2, align_bits: 3 },
            },
        ];
        let r_ok = IntervalBitmaskCert {
            num_vars: 2,
            exprs: &r_exprs,
            hyps: &r_hyps,
            goal_expr_id: 3,
            goal_fact: RangeFact { lo: 0x1000, hi: 0x2200, must_zero: 7, must_one: 0 },
            steps: &r_steps,
        };
        let r_bm = verify_vc_proof_cert(&VcProofCert::IntervalBitmask(r_ok)).expect("valid bitmask cert");
        assert!(!local_vc_receipt_permits_spec_verified(r_bm));

        // Forged bitmask: claiming 16-byte alignment (must_zero = 15) fails closed!
        assert_eq!(
            verify_bitmask_interval_cert(&IntervalBitmaskCert {
                goal_fact: RangeFact { lo: 0x1000, hi: 0x2200, must_zero: 15, must_one: 0 },
                ..r_ok
            }),
            Err(VcCertError::RangeGoalNotImplied)
        );
        // Forged interval: claiming tighter upper bound fails closed!
        assert_eq!(
            verify_bitmask_interval_cert(&IntervalBitmaskCert {
                goal_fact: RangeFact { lo: 0x1000, hi: 0x21f7, must_zero: 7, must_one: 0 },
                ..r_ok
            }),
            Err(VcCertError::RangeGoalNotImplied)
        );
    }

    #[test]
    fn tcb_parsers_strict_json_and_export_dag_cores() {
        use crate::tcb_parsers::export_dag_parse_core::{
            check_export_id_insert, check_export_json_depth, check_ndjson_record_eof,
            check_parent_ref_strictly_prior, decode_hex32_nostd, is_canonical_nat_val_bytes,
            validate_export_id_table_order, validate_export_str_segment, ExportDagParseCoreError,
            EXPORT_DAG_MAX_JSON_DEPTH,
        };
        use crate::tcb_parsers::strict_json_core::{
            check_no_duplicate_key_spans, parse_strict_u64_decimal, validate_strict_json_document,
            StrictJsonCoreError, STRICT_JSON_MAX_DEPTH,
        };

        // Strict JSON positive & negative controls
        assert_eq!(
            validate_strict_json_document(br#"{"a":1,"b":[true,false,null,"hi\n\u0041\uD83D\uDE00",-42]}"#, STRICT_JSON_MAX_DEPTH),
            Ok(())
        );
        assert_eq!(
            validate_strict_json_document(br#"{"a":1,"a":2}"#, STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::DuplicateKey)
        );
        assert_eq!(
            validate_strict_json_document(br#"{"a":1} trailing"#, STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::TrailingGarbage)
        );
        assert_eq!(
            validate_strict_json_document(br#"{"a":01}"#, STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::LeadingZeroNumber)
        );
        assert_eq!(
            validate_strict_json_document(br#"{"a":1.5}"#, STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::FloatForbidden)
        );
        assert_eq!(
            validate_strict_json_document(br#""\x41""#, STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::InvalidEscape)
        );
        assert_eq!(
            validate_strict_json_document(br#""\uD800""#, STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::InvalidSurrogate)
        );
        assert_eq!(
            validate_strict_json_document(b"\"a\x07b\"", STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::UnescapedControlChar)
        );
        let depth32 = std::format!("{}{}", "[".repeat(32), "]".repeat(32));
        let depth33 = std::format!("{}{}", "[".repeat(33), "]".repeat(33));
        assert_eq!(validate_strict_json_document(depth32.as_bytes(), STRICT_JSON_MAX_DEPTH), Ok(()));
        assert_eq!(
            validate_strict_json_document(depth33.as_bytes(), STRICT_JSON_MAX_DEPTH),
            Err(StrictJsonCoreError::DepthExceeded)
        );

        assert_eq!(parse_strict_u64_decimal(b"0"), Ok(0));
        assert_eq!(parse_strict_u64_decimal(b"18446744073709551615"), Ok(u64::MAX));
        assert_eq!(
            parse_strict_u64_decimal(b"18446744073709551616"),
            Err(StrictJsonCoreError::IntegerOverflow)
        );
        assert_eq!(parse_strict_u64_decimal(b"-1"), Err(StrictJsonCoreError::NegativeInteger));
        assert_eq!(parse_strict_u64_decimal(b"00"), Err(StrictJsonCoreError::LeadingZeroNumber));
        assert_eq!(check_no_duplicate_key_spans(b"a,b,a", &[0, 2, 4], &[1, 3, 5], 3), Err(StrictJsonCoreError::DuplicateKey));

        // ExportDag core positive & negative controls
        assert!(is_canonical_nat_val_bytes(b"0"));
        assert!(is_canonical_nat_val_bytes(b"42"));
        assert!(!is_canonical_nat_val_bytes(b""));
        assert!(!is_canonical_nat_val_bytes(b"00"));
        assert!(!is_canonical_nat_val_bytes(b"01"));
        assert_eq!(validate_export_str_segment(b"Nat"), Ok(()));
        assert_eq!(validate_export_str_segment(b"#abc"), Ok(()));
        assert_eq!(validate_export_str_segment(b"#42"), Err(ExportDagParseCoreError::InvalidStrSegment));
        assert_eq!(validate_export_str_segment(b"a.b"), Err(ExportDagParseCoreError::InvalidStrSegment));
        assert_eq!(validate_export_id_table_order(&[1, 2, 3], &[0, 1, 2]), Ok(()));
        assert_eq!(validate_export_id_table_order(&[1, 1], &[0, 0]), Err(ExportDagParseCoreError::DuplicateId));
        assert_eq!(validate_export_id_table_order(&[1, 2], &[2, 0]), Err(ExportDagParseCoreError::OutOfOrderParentRef));
        assert_eq!(check_parent_ref_strictly_prior(5, 5, true), Err(ExportDagParseCoreError::OutOfOrderParentRef));
        assert_eq!(check_export_id_insert(1, 1, false, false), Ok(true));
        assert_eq!(check_export_id_insert(1, 1, false, true), Err(ExportDagParseCoreError::DuplicateId));
        assert_eq!(check_export_json_depth(EXPORT_DAG_MAX_JSON_DEPTH), Err(ExportDagParseCoreError::JsonDepthExceeded));
        assert_eq!(check_ndjson_record_eof(b"{}  ", 2), Ok(()));
        assert_eq!(check_ndjson_record_eof(b"{} x", 2), Err(ExportDagParseCoreError::TrailingTokens));
        assert_eq!(decode_hex32_nostd(&[b'a'; 64]), Ok([0xaau8; 32]));
        assert_eq!(decode_hex32_nostd(&[b'g'; 64]), Err(ExportDagParseCoreError::InvalidHexDigest));
    }

    #[test]
    fn tcb_parsers_nssa_and_refine_type_id_early_cutoff() {
        use crate::nssa_merkle_core::{
            compute_refine_type_id_nostd, evaluate_refine_contract_early_cutoff,
            fold_refine_type_ids_into_contract_id_nostd, CoreRefineAtom, CoreRefineCmpOp,
            CoreRefinePrimType, CoreRefineSurfaceClause,
        };
        use crate::tcb_parsers::nssa_parser_core::{
            find_call_parens_and_hash, parse_nssa_u64_imm, validate_nssa_ident,
            validate_nssa_source_structure, validate_nssa_var_name, validate_utf8_bytes,
            NssaParserCoreError,
        };
        use crate::text_early_cutoff::{CutoffChangeReason, FloatingNpkgEarlyCutoff};

        // `.nssa` lexer & structural parser checks
        assert_eq!(validate_utf8_bytes("fn ok(%x: i64)".as_bytes()), Ok(()));
        assert_eq!(validate_utf8_bytes(&[0xed, 0xa0, 0x80]), Err(NssaParserCoreError::InvalidUtf8)); // surrogate
        assert_eq!(validate_utf8_bytes(&[0xc0, 0xaf]), Err(NssaParserCoreError::InvalidUtf8)); // overlong
        assert_eq!(validate_nssa_ident(b"my_fn_1"), Ok(()));
        assert_eq!(validate_nssa_ident(b"1bad"), Err(NssaParserCoreError::InvalidIdent));
        assert_eq!(validate_nssa_var_name(b"%v.0"), Ok(()));
        assert_eq!(validate_nssa_var_name(b"v0"), Err(NssaParserCoreError::MissingVarPrefix));
        assert_eq!(parse_nssa_u64_imm(b"0xff_00"), Ok(0xff00));
        assert_eq!(parse_nssa_u64_imm(b"-1"), Ok(u64::MAX));
        assert_eq!(parse_nssa_u64_imm(b"+1"), Err(NssaParserCoreError::LeadingPlusForbidden));
        assert_eq!(find_call_parens_and_hash(b"foo#abcd(%x)"), Ok((3, 8, 11)));
        assert_eq!(find_call_parens_and_hash(b"foo#abcd(%x) junk"), Err(NssaParserCoreError::TrailingSource));
        assert_eq!(find_call_parens_and_hash(b"foo(%x)"), Err(NssaParserCoreError::MissingCallHashBinding));

        let valid_nssa = b"@pre has_world_token false\nfn f(%x: i64) -> i64 {\n  for %i in 0..4 {\n    break_if %i\n  }\n  ret %x\n}\n";
        assert!(validate_nssa_source_structure(valid_nssa).is_ok());
        let trailing_nssa = b"fn f(%x: i64) -> i64 {\n  ret %x\n}\n%y = 1\n";
        assert_eq!(validate_nssa_source_structure(trailing_nssa), Err(NssaParserCoreError::TrailingSource));
        let non_top_ret = b"fn f(%x: i64) -> i64 {\n  if %x {\n    ret %x\n  }\n  ret %x\n}\n";
        assert_eq!(validate_nssa_source_structure(non_top_ret), Err(NssaParserCoreError::RetNotAtTopLevel));
        let after_ret = b"fn f(%x: i64) -> i64 {\n  ret %x\n  %y = 1\n}\n";
        assert_eq!(validate_nssa_source_structure(after_ret), Err(NssaParserCoreError::UnreachableAfterRet));
        let bad_break = b"fn f(%x: i64) -> i64 {\n  break_if %x\n  ret %x\n}\n";
        assert_eq!(validate_nssa_source_structure(bad_break), Err(NssaParserCoreError::BreakOutsideLoop));

        // `r[NREF-CANON-01]`: `Port` (1 <= p && p <= 65535) vs `TcpPort` (x <= 65535 && x >= 1)
        let db0 = CoreRefineAtom::DeBruijn(0);
        let port_clauses = [
            CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Le, lhs: CoreRefineAtom::Imm(1), rhs: db0 },
            CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Le, lhs: db0, rhs: CoreRefineAtom::Imm(65535) },
        ];
        let tcp_port_clauses = [
            CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Le, lhs: db0, rhs: CoreRefineAtom::Imm(65535) },
            CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Ge, lhs: db0, rhs: CoreRefineAtom::Imm(1) },
            // Duplicate clause & tautology folded away
            CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Lt, lhs: CoreRefineAtom::Imm(1), rhs: CoreRefineAtom::Imm(2) },
            CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Ge, lhs: db0, rhs: CoreRefineAtom::Imm(1) },
        ];
        let port_tid = compute_refine_type_id_nostd(CoreRefinePrimType::U64, &port_clauses).expect("port tid");
        let tcp_tid = compute_refine_type_id_nostd(CoreRefinePrimType::U64, &tcp_port_clauses).expect("tcp tid");
        assert_eq!(port_tid, tcp_tid, "alias rename + reordered conjuncts must produce bit-identical refine_type_id");

        let spec_digest = [0x42u8; 32];
        let cid_port = fold_refine_type_ids_into_contract_id_nostd(&spec_digest, &[port_tid], &port_tid).expect("cid port");
        let cid_tcp = fold_refine_type_ids_into_contract_id_nostd(&spec_digest, &[tcp_tid], &tcp_tid).expect("cid tcp");
        assert_eq!(cid_port, cid_tcp, "folded contract_id must be invariant to alias rename + conjunct reordering");

        // Early cutoff MUST hit `ReuseSignedNpkgEarlyCutoff` (SKIP_ALL_CALLERS) on alias rename + reorder!
        let text = b"\x55\x48\x89\xe5\x5d\xc3";
        let cutoff = evaluate_refine_contract_early_cutoff(
            text, cid_port, [0x11u8; 32], [0x22u8; 32], text, cid_tcp, [0x33u8; 32],
        ).expect("early cutoff");
        assert!(matches!(
            cutoff,
            FloatingNpkgEarlyCutoff::ReuseSignedNpkgEarlyCutoff { proof_only_refactor: true, .. }
        ));

        // Tightened upper bound (65534) MUST change `refine_type_id`, `contract_id`, and force ceremony!
        let tighter_clauses = [
            CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Le, lhs: CoreRefineAtom::Imm(1), rhs: db0 },
            CoreRefineSurfaceClause::Cmp { op: CoreRefineCmpOp::Le, lhs: db0, rhs: CoreRefineAtom::Imm(65534) },
        ];
        let tighter_tid = compute_refine_type_id_nostd(CoreRefinePrimType::U64, &tighter_clauses).expect("tighter");
        assert_ne!(port_tid, tighter_tid);
        let cid_tighter = fold_refine_type_ids_into_contract_id_nostd(&spec_digest, &[tighter_tid], &tighter_tid).expect("cid tighter");
        let changed = evaluate_refine_contract_early_cutoff(
            text, cid_port, [0x11u8; 32], [0x22u8; 32], text, cid_tighter, [0x33u8; 32],
        ).expect("changed cutoff");
        assert!(matches!(
            changed,
            FloatingNpkgEarlyCutoff::EmitNewNpkgRequiresLmsCeremony {
                change_reason: CutoffChangeReason::ManifestSpecChanged,
                ..
            }
        ));
    }

    #[test]
    fn tcb_parsers_staging_seccomp_cbpf_and_release_checker_cores() {
        use crate::tcb_parsers::base_olean_stage_core::{
            audit_stage_file_metadata, compute_base_olean_stage_cache_key_nostd,
            validate_base_olean_manifest_integrity, validate_enumerated_stage_entries,
            validate_sandbox_lean_path_order, validate_staged_lean_path_order,
            BaseOleanManifestAuditInput, BaseOleanManifestVersion, BaseOleanStageCoreError,
            LeanPathEntryKind, BASE_OLEAN_MAX_SINGLE_BYTES,
        };
        use crate::tcb_parsers::release_checker_core::{
            check_no_olean_cache_configured, classify_con_ron_exit_code, is_permitted_axiom_bytes,
            validate_option_b_cutover_admission, validate_pinned_toolchain_custody,
            validate_triple_kernel_quorum, validate_verified_stack_bound_mint, CoreConRonExitKind,
            OptionBCutoverAdmissionInput, ReleaseCheckerCoreError, TripleKernelQuorumInput,
            RELEASE_CORE_NANODA_STACK_BYTES,
        };
        use crate::tcb_parsers::seccomp_cbpf_core::{
            build_sandbox_denylist_seccomp_cbpf, build_sandbox_denylist_seccomp_cbpf_bytes,
            build_strict_allowlist_seccomp_cbpf, build_strict_allowlist_seccomp_cbpf_bytes,
            eval_cbpf_program, validate_cbpf_program_bounds, AUDIT_ARCH_X86_64,
            OPENAT_FORBIDDEN_WRITE_FLAGS, OPTB_BLOCKED_SYSCALLS, OPTB_DENYLIST_BYTES_LEN,
            SECCOMP_RET_ALLOW, SECCOMP_RET_ERRNO_EPERM, SECCOMP_RET_KILL_PROCESS,
            STRICT_ALLOWLIST_BYTES_LEN, SYS_CONNECT, SYS_EXECVE, SYS_OPENAT, SYS_PTRACE,
            SYS_SOCKET, X32_SYSCALL_BIT,
        };

        // 1. Base `.olean` staging core
        assert_eq!(
            validate_staged_lean_path_order(&[LeanPathEntryKind::OutOleanDir, LeanPathEntryKind::StagedBaseDir]),
            Ok(())
        );
        assert_eq!(
            validate_staged_lean_path_order(&[LeanPathEntryKind::StagedBaseDir, LeanPathEntryKind::OutOleanDir]),
            Err(BaseOleanStageCoreError::InvalidLeanPathOrder)
        );
        assert_eq!(
            validate_staged_lean_path_order(&[LeanPathEntryKind::OutOleanDir, LeanPathEntryKind::RawUntrustedOleanDir]),
            Err(BaseOleanStageCoreError::RawOleanDirForbidden)
        );
        assert_eq!(
            validate_sandbox_lean_path_order(true, &[LeanPathEntryKind::StagedBaseDir, LeanPathEntryKind::OutOleanDir]),
            Ok(())
        );
        assert_eq!(
            validate_sandbox_lean_path_order(true, &[LeanPathEntryKind::OutOleanDir, LeanPathEntryKind::StagedBaseDir]),
            Err(BaseOleanStageCoreError::InvalidLeanPathOrder)
        );
        assert_eq!(validate_enumerated_stage_entries(11, 11, false, false, false), Ok(()));
        assert_eq!(validate_enumerated_stage_entries(11, 11, true, false, false), Err(BaseOleanStageCoreError::SymlinkForbidden));
        assert_eq!(validate_enumerated_stage_entries(11, 10, false, false, false), Err(BaseOleanStageCoreError::MissingRequiredFile));
        assert_eq!(audit_stage_file_metadata(false, true, 0o400, 1024, BASE_OLEAN_MAX_SINGLE_BYTES), Ok(true));
        assert_eq!(audit_stage_file_metadata(false, true, 0o644, 1024, BASE_OLEAN_MAX_SINGLE_BYTES), Ok(false));
        assert_eq!(audit_stage_file_metadata(true, true, 0o400, 1024, BASE_OLEAN_MAX_SINGLE_BYTES), Err(BaseOleanStageCoreError::SymlinkForbidden));
        let manifest_ok = BaseOleanManifestAuditInput {
            is_schema_v1: false, is_schema_v2: true, has_blake3_map: true,
            expected_module_count: 10, sha256_map_len: 10, blake3_map_len: 10,
            lean_sha256_matches: true, libleanshared_sha256_matches: true,
            base_closure_matches: true, cache_key_matches: true, manifest_blake3_matches: true,
        };
        assert_eq!(validate_base_olean_manifest_integrity(&manifest_ok), Ok(BaseOleanManifestVersion::V2WithBlake3));
        assert_eq!(
            validate_base_olean_manifest_integrity(&BaseOleanManifestAuditInput { manifest_blake3_matches: false, ..manifest_ok }),
            Err(BaseOleanStageCoreError::ManifestDigestMismatch)
        );
        assert_ne!(compute_base_olean_stage_cache_key_nostd(b"a", b"b", b"c"), [0u8; 32]);

        // 2. cBPF seccomp strict default-kill allowlist & sandbox denylist
        let strict_prog = build_strict_allowlist_seccomp_cbpf();
        assert_eq!(validate_cbpf_program_bounds(&strict_prog), Ok(()));
        assert_eq!(build_strict_allowlist_seccomp_cbpf_bytes().len(), STRICT_ALLOWLIST_BYTES_LEN);
        assert_eq!(eval_cbpf_program(&strict_prog, 0x4000_0003, 0, 0), SECCOMP_RET_KILL_PROCESS); // i386 arch killed
        assert_eq!(eval_cbpf_program(&strict_prog, AUDIT_ARCH_X86_64, X32_SYSCALL_BIT, 0), SECCOMP_RET_KILL_PROCESS); // x32 killed
        for killed_nr in [SYS_EXECVE, SYS_SOCKET, SYS_CONNECT, SYS_PTRACE, 56, 321, 999] {
            assert_eq!(eval_cbpf_program(&strict_prog, AUDIT_ARCH_X86_64, killed_nr, 0), SECCOMP_RET_KILL_PROCESS);
        }
        assert_eq!(eval_cbpf_program(&strict_prog, AUDIT_ARCH_X86_64, SYS_OPENAT, 0), SECCOMP_RET_ALLOW); // RO openat allowed
        assert_eq!(eval_cbpf_program(&strict_prog, AUDIT_ARCH_X86_64, SYS_OPENAT, 0x80000), SECCOMP_RET_ALLOW); // O_CLOEXEC allowed
        assert_eq!(eval_cbpf_program(&strict_prog, AUDIT_ARCH_X86_64, SYS_OPENAT, 1), SECCOMP_RET_KILL_PROCESS); // O_WRONLY killed
        assert_eq!(eval_cbpf_program(&strict_prog, AUDIT_ARCH_X86_64, SYS_OPENAT, OPENAT_FORBIDDEN_WRITE_FLAGS), SECCOMP_RET_KILL_PROCESS);
        assert_eq!(eval_cbpf_program(&strict_prog, AUDIT_ARCH_X86_64, 0, 0), SECCOMP_RET_ALLOW); // read allowed

        let deny_prog = build_sandbox_denylist_seccomp_cbpf();
        assert_eq!(validate_cbpf_program_bounds(&deny_prog), Ok(()));
        assert_eq!(build_sandbox_denylist_seccomp_cbpf_bytes().len(), OPTB_DENYLIST_BYTES_LEN);
        for &blocked in &OPTB_BLOCKED_SYSCALLS {
            assert_eq!(eval_cbpf_program(&deny_prog, AUDIT_ARCH_X86_64, blocked, 0), SECCOMP_RET_ERRNO_EPERM);
        }

        // 3. Release checker triple-kernel quorum & receipt admission core
        assert_eq!(check_no_olean_cache_configured(false), Ok(()));
        assert_eq!(check_no_olean_cache_configured(true), Err(ReleaseCheckerCoreError::OleanCacheForbidden));
        assert_eq!(validate_pinned_toolchain_custody(false, true, &[true; 14]), Ok(()));
        let mut bad_pins = [true; 14];
        bad_pins[13] = false;
        assert_eq!(validate_pinned_toolchain_custody(false, true, &bad_pins), Err(ReleaseCheckerCoreError::ToolPinMismatch));
        assert!(is_permitted_axiom_bytes(b"propext"));
        assert!(is_permitted_axiom_bytes(b"Classical.choice"));
        assert!(is_permitted_axiom_bytes(b"Quot.sound"));
        assert!(!is_permitted_axiom_bytes(b"sorryAx"));
        assert!(!is_permitted_axiom_bytes(b"Lean.ofReduceBool"));
        assert!(!is_permitted_axiom_bytes(b"Lean.trustCompiler"));

        let q_ok = TripleKernelQuorumInput {
            nanoda_passed: true, nanoda_stack_bytes: RELEASE_CORE_NANODA_STACK_BYTES,
            nanoda_decls_checked: 100, expected_dag_decls: 100,
            con_ron_passed: true, con_ron_verified_mode: true,
            con_ron_decls_checked: 80, expected_top_level_decls: 80,
            paranoid_passed: true, paranoid_fresh_sentinel: true,
        };
        assert_eq!(validate_triple_kernel_quorum(&q_ok), Ok(()));
        assert_eq!(
            validate_triple_kernel_quorum(&TripleKernelQuorumInput { nanoda_stack_bytes: 16 * 1024 * 1024, ..q_ok }),
            Err(ReleaseCheckerCoreError::NanodaStackLimitInvalid)
        );
        assert_eq!(
            validate_triple_kernel_quorum(&TripleKernelQuorumInput { paranoid_fresh_sentinel: false, ..q_ok }),
            Err(ReleaseCheckerCoreError::ParanoidFailed)
        );

        let cut_ok = OptionBCutoverAdmissionInput {
            export_blake3_matches: true, binding_matches: true, verification_depth_matches: true,
            statement_authority_matches: true, trust_model_matches: true,
            replay_nanoda_stack_bytes: RELEASE_CORE_NANODA_STACK_BYTES,
            toolchain_nanoda_stack_bytes: RELEASE_CORE_NANODA_STACK_BYTES,
            paranoid_passed: true, nanoda_decls_checked: 10, dag_decl_count: 10,
            con_ron_decls_checked: 8, dag_top_level_decl_count: 8,
            axioms_match_export: true, all_axioms_permitted: true,
            manifest_spec_id_matches: true, manifest_contract_id_matches: true,
            manifest_abi_id_matches: true, manifest_closure_matches: true,
            manifest_theorem_ast_matches: true,
        };
        assert!(validate_option_b_cutover_admission(&cut_ok).is_ok());
        assert_eq!(
            validate_option_b_cutover_admission(&OptionBCutoverAdmissionInput { all_axioms_permitted: false, ..cut_ok }),
            Err(ReleaseCheckerCoreError::ForbiddenAxiom)
        );
        assert_eq!(validate_verified_stack_bound_mint(true, false, true, true), Ok(()));
        assert_eq!(validate_verified_stack_bound_mint(false, false, true, true), Err(ReleaseCheckerCoreError::LegacyStatementForbidden));
        assert_eq!(classify_con_ron_exit_code(true, true, 0), CoreConRonExitKind::Accepted);
        assert_eq!(classify_con_ron_exit_code(false, true, 1), CoreConRonExitKind::Rejected);
        assert_eq!(classify_con_ron_exit_code(false, true, 2), CoreConRonExitKind::Declined);
        assert_eq!(classify_con_ron_exit_code(false, false, -1), CoreConRonExitKind::Failed);
    }
}

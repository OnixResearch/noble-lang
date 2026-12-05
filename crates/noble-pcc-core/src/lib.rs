#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

pub mod cap_arena;
pub mod elf64_loader;
pub mod extent_math;
pub mod interval_math;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    extern crate std;
    use std::vec;

    use crate::cap_arena::{
        attenuate_rights, delegate_cap_handle, lookup_cap_handle, lookup_scheme_provider,
        transfer_arena_ownership, validate_arena_table_disjoint, validate_scheme_registry,
        ArenaDescriptor, CapArenaError, CapEntry, CapHandle, SchemeBinding, SchemeKind,
        ARENA_FLAG_EXEC, ARENA_FLAG_READ, ARENA_FLAG_WRITE, CAP_RIGHT_ALL, CAP_RIGHT_DELEGATE,
        CAP_RIGHT_EXEC, CAP_RIGHT_READ, CAP_RIGHT_SCHEME_BIND, CAP_RIGHT_WRITE, PAGE_SIZE_4K,
    };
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
    fn cap_arena_attenuation_and_disjoint_wx_arenas() {
        assert_eq!(
            CAP_RIGHT_READ
                | CAP_RIGHT_WRITE
                | CAP_RIGHT_EXEC
                | CAP_RIGHT_DELEGATE
                | CAP_RIGHT_SCHEME_BIND,
            CAP_RIGHT_ALL
        );

        // Monotone capability attenuation
        let parent = CAP_RIGHT_READ | CAP_RIGHT_WRITE | CAP_RIGHT_DELEGATE;
        let child = attenuate_rights(parent, CAP_RIGHT_READ | CAP_RIGHT_EXEC)
            .expect("valid attenuation");
        assert_eq!(child, CAP_RIGHT_READ);
        assert_eq!(child & !parent, 0);
        assert_eq!(
            attenuate_rights(parent, 0),
            Ok(0)
        );
        assert_eq!(
            attenuate_rights(CAP_RIGHT_ALL | (1 << 5), CAP_RIGHT_READ),
            Err(CapArenaError::InvalidRightsMask)
        );
        assert_eq!(
            attenuate_rights(parent, 1 << 31),
            Err(CapArenaError::InvalidRightsMask)
        );

        // Valid disjoint W^X arena table (adjacent 4 KiB arenas are disjoint)
        let mut arenas = [
            ArenaDescriptor {
                base: 0x10_0000,
                len: PAGE_SIZE_4K * 4,
                owner_sip: 1,
                flags: ARENA_FLAG_READ | ARENA_FLAG_EXEC,
            },
            ArenaDescriptor {
                base: 0x10_4000,
                len: PAGE_SIZE_4K * 2,
                owner_sip: 1,
                flags: ARENA_FLAG_READ | ARENA_FLAG_WRITE,
            },
            ArenaDescriptor {
                base: 0x20_0000,
                len: PAGE_SIZE_4K,
                owner_sip: 2,
                flags: ARENA_FLAG_READ,
            },
        ];
        assert_eq!(validate_arena_table_disjoint(&[]), Ok(()));
        assert_eq!(validate_arena_table_disjoint(&arenas), Ok(()));

        // Null or zero length rejected
        assert_eq!(
            validate_arena_table_disjoint(&[ArenaDescriptor {
                base: 0,
                ..arenas[0]
            }]),
            Err(CapArenaError::NullOrZeroArena)
        );
        assert_eq!(
            validate_arena_table_disjoint(&[ArenaDescriptor {
                len: 0,
                ..arenas[0]
            }]),
            Err(CapArenaError::NullOrZeroArena)
        );

        // Unaligned base or length rejected
        assert_eq!(
            validate_arena_table_disjoint(&[ArenaDescriptor {
                base: 0x10_0001,
                ..arenas[0]
            }]),
            Err(CapArenaError::UnalignedArena)
        );
        assert_eq!(
            validate_arena_table_disjoint(&[ArenaDescriptor {
                len: PAGE_SIZE_4K + 64,
                ..arenas[0]
            }]),
            Err(CapArenaError::UnalignedArena)
        );

        // Overflow rejected
        assert_eq!(
            validate_arena_table_disjoint(&[ArenaDescriptor {
                base: u64::MAX - (PAGE_SIZE_4K - 1),
                len: PAGE_SIZE_4K * 2,
                owner_sip: 1,
                flags: ARENA_FLAG_READ,
            }]),
            Err(CapArenaError::ArenaOverflow)
        );

        // Strict W^X violation rejected
        assert_eq!(
            validate_arena_table_disjoint(&[ArenaDescriptor {
                flags: ARENA_FLAG_READ | ARENA_FLAG_WRITE | ARENA_FLAG_EXEC,
                ..arenas[0]
            }]),
            Err(CapArenaError::ArenaWxViolation)
        );

        // Pairwise overlap rejected
        let overlapping = [
            arenas[0],
            ArenaDescriptor {
                base: 0x10_3000,
                len: PAGE_SIZE_4K * 2,
                owner_sip: 2,
                flags: ARENA_FLAG_READ | ARENA_FLAG_WRITE,
            },
        ];
        assert_eq!(
            validate_arena_table_disjoint(&overlapping),
            Err(CapArenaError::ArenaOverlap)
        );

        // Linear arena ownership transfer & conservation
        assert_eq!(transfer_arena_ownership(&mut arenas, 1, 1, 3), Ok(()));
        assert_eq!(arenas[1].owner_sip, 3);
        assert_eq!(arenas[0].owner_sip, 1);
        assert_eq!(arenas[2].owner_sip, 2);
        assert_eq!(validate_arena_table_disjoint(&arenas), Ok(()));

        // Out-of-bounds index and wrong owner rejected without mutation
        let snapshot = arenas;
        assert_eq!(
            transfer_arena_ownership(&mut arenas, 3, 1, 2),
            Err(CapArenaError::InvalidArenaIndex)
        );
        assert_eq!(
            transfer_arena_ownership(&mut arenas, 1, 1, 2),
            Err(CapArenaError::NotArenaOwner)
        );
        assert_eq!(arenas, snapshot);
    }

    #[test]
    fn cap_arena_generational_handles_delegation_and_scheme_registry() {
        let mut table = [
            CapEntry {
                active: true,
                gen: 7,
                owner_sip: 10,
                arena_id: 2,
                rights: CAP_RIGHT_READ | CAP_RIGHT_WRITE | CAP_RIGHT_DELEGATE,
            },
            CapEntry {
                active: false,
                gen: 4,
                owner_sip: 0,
                arena_id: 0,
                rights: 0,
            },
            CapEntry {
                active: false,
                gen: u32::MAX,
                owner_sip: 0,
                arena_id: 0,
                rights: 0,
            },
        ];

        let root_handle = CapHandle {
            slot: 0,
            gen: 7,
            rights: CAP_RIGHT_READ | CAP_RIGHT_WRITE | CAP_RIGHT_DELEGATE,
        };
        assert_eq!(
            lookup_cap_handle(&table, root_handle, 10, CAP_RIGHT_READ | CAP_RIGHT_WRITE),
            Ok(table[0])
        );

        // Generational ABA, inactive, slot OOB, owner mismatch, rights & mask rejections
        assert_eq!(
            lookup_cap_handle(
                &table,
                CapHandle { gen: 6, ..root_handle },
                10,
                CAP_RIGHT_READ
            ),
            Err(CapArenaError::GenerationMismatch)
        );
        assert_eq!(
            lookup_cap_handle(
                &table,
                CapHandle { slot: 1, gen: 4, rights: CAP_RIGHT_READ },
                10,
                CAP_RIGHT_READ
            ),
            Err(CapArenaError::InactiveCap)
        );
        assert_eq!(
            lookup_cap_handle(
                &table,
                CapHandle { slot: 9, ..root_handle },
                10,
                CAP_RIGHT_READ
            ),
            Err(CapArenaError::InvalidCapSlot)
        );
        assert_eq!(
            lookup_cap_handle(&table, root_handle, 99, CAP_RIGHT_READ),
            Err(CapArenaError::NotArenaOwner)
        );
        assert_eq!(
            lookup_cap_handle(&table, root_handle, 10, CAP_RIGHT_EXEC),
            Err(CapArenaError::InsufficientRights)
        );
        assert_eq!(
            lookup_cap_handle(
                &table,
                CapHandle { rights: CAP_RIGHT_READ, ..root_handle },
                10,
                CAP_RIGHT_WRITE
            ),
            Err(CapArenaError::InsufficientRights)
        );
        assert_eq!(
            lookup_cap_handle(&table, root_handle, 10, 1 << 10),
            Err(CapArenaError::InvalidRightsMask)
        );

        // Delegate with attenuation into inactive slot 1 -> gen advances 4 -> 5
        let child_handle = delegate_cap_handle(
            &mut table,
            root_handle,
            10,
            1,
            20,
            CAP_RIGHT_READ | CAP_RIGHT_EXEC,
        )
        .expect("delegation succeeds");
        assert_eq!(child_handle.slot, 1);
        assert_eq!(child_handle.gen, 5);
        assert_eq!(child_handle.rights, CAP_RIGHT_READ);
        assert!(table[1].active);
        assert_eq!(table[1].gen, 5);
        assert_eq!(table[1].owner_sip, 20);
        assert_eq!(table[1].arena_id, 2);
        assert_eq!(table[1].rights, CAP_RIGHT_READ);

        // Child handle validates for SIP 20 with READ, but NOT WRITE or DELEGATE
        assert_eq!(
            lookup_cap_handle(&table, child_handle, 20, CAP_RIGHT_READ),
            Ok(table[1])
        );
        assert_eq!(
            lookup_cap_handle(&table, child_handle, 20, CAP_RIGHT_WRITE),
            Err(CapArenaError::InsufficientRights)
        );

        // Stale ABA handle to slot 1 (gen 4) is rejected
        let stale_slot1 = CapHandle {
            slot: 1,
            gen: 4,
            rights: CAP_RIGHT_ALL,
        };
        assert_eq!(
            lookup_cap_handle(&table, stale_slot1, 20, CAP_RIGHT_READ),
            Err(CapArenaError::GenerationMismatch)
        );

        // Saturated generation slot 2, occupied slot 1, and non-delegatable child fail closed
        let snapshot = table;
        assert_eq!(
            delegate_cap_handle(&mut table, root_handle, 10, 2, 30, CAP_RIGHT_READ),
            Err(CapArenaError::GenerationMismatch)
        );
        assert_eq!(
            delegate_cap_handle(&mut table, root_handle, 10, 1, 30, CAP_RIGHT_READ),
            Err(CapArenaError::InvalidCapSlot)
        );
        assert_eq!(
            delegate_cap_handle(&mut table, child_handle, 20, 2, 30, CAP_RIGHT_READ),
            Err(CapArenaError::InsufficientRights)
        );
        assert_eq!(table, snapshot);

        // Scheme registry uniqueness and provider lookup
        let valid_schemes = [
            SchemeBinding {
                active: false,
                scheme: SchemeKind::Net,
                provider_sip: 1,
                cap_slot: 0,
            },
            SchemeBinding {
                active: true,
                scheme: SchemeKind::Net,
                provider_sip: 2,
                cap_slot: 1,
            },
            SchemeBinding {
                active: true,
                scheme: SchemeKind::Kv,
                provider_sip: 3,
                cap_slot: 2,
            },
        ];
        assert_eq!(validate_scheme_registry(&valid_schemes), Ok(()));
        assert_eq!(
            lookup_scheme_provider(&valid_schemes, SchemeKind::Net),
            Ok(valid_schemes[1])
        );
        assert_eq!(
            lookup_scheme_provider(&valid_schemes, SchemeKind::Tty),
            Err(CapArenaError::SchemeNotBound)
        );

        let dup_schemes = [
            valid_schemes[1],
            SchemeBinding {
                active: true,
                scheme: SchemeKind::Net,
                provider_sip: 9,
                cap_slot: 4,
            },
        ];
        assert_eq!(
            validate_scheme_registry(&dup_schemes),
            Err(CapArenaError::DuplicateSchemeBinding)
        );
    }
}

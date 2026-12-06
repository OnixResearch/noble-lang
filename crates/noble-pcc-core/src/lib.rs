#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

pub mod ca_fs;
pub mod cap_arena;
pub mod elf64_loader;
pub mod extent_math;
pub mod interval_math;
pub mod linear_ring;
pub mod mesh_proto;
pub mod pvh_pt_audit;
pub mod sip_loader;

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    extern crate std;
    use std::vec;

    use crate::ca_fs::{
        blocks_for_bytes, plan_append_extent, validate_cafs_extents, validate_superblock,
        CaFsError, CaFsFileExtent, CaFsSuperblock, CAFS_BLOCK_SIZE, CAFS_DATA_START_BLOCK,
        CAFS_MAGIC, CAFS_MAX_ENTRIES, CAFS_MAX_FILE_BYTES, CAFS_VERSION,
    };
    use crate::cap_arena::{
        attenuate_rights, delegate_cap_handle, lookup_cap_handle, lookup_scheme_provider,
        scheme_kind_eq,
        transfer_arena_ownership, validate_arena_table_disjoint, validate_scheme_registry,
        ArenaDescriptor, CapArenaError, CapEntry, CapHandle, SchemeBinding, SchemeKind,
        ARENA_FLAG_EXEC, ARENA_FLAG_READ, ARENA_FLAG_WRITE, CAP_RIGHT_ALL, CAP_RIGHT_DELEGATE,
        CAP_RIGHT_EXEC, CAP_RIGHT_READ, CAP_RIGHT_SCHEME_BIND, CAP_RIGHT_WRITE, PAGE_SIZE_4K,
    };
    use crate::mesh_proto::{
        check_mesh_delegation_attenuated, decode_mesh_header, delegate_mesh_capability,
        encode_mesh_header, mesh_op_from_u8, mesh_op_to_u8, MeshHeader, MeshOp, MeshProtoError,
        MESH_HEADER_BYTES, MESH_MAGIC, MESH_MAX_HOPS, MESH_MAX_PAYLOAD_BYTES, MESH_VERSION,
    };
    use crate::sip_loader::{
        check_hotswap_subsumption, transition_migration_state, validate_sip_admission,
        validate_sip_contract, SipContract, SipLoaderError, SipRunState, SIP_CODE_FLAGS,
        SIP_LOADER_OWNER, SIP_MAX_CODE_BYTES, SIP_MAX_WORLD_PAGES, SIP_WORLD_FLAGS,
    };
    use crate::linear_ring::{
        init_linear_ring, ring_in_flight, ring_try_consume, ring_try_produce,
        validate_ring_ownership, LinearRingError, LinearRingState, RingDescriptor, SlotOwner,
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

        // All 7 OS-2 schemes including Blk and Fs are distinct and first-class
        let all_seven = [
            SchemeBinding { active: true, scheme: SchemeKind::Tty, provider_sip: 1, cap_slot: 0 },
            SchemeBinding { active: true, scheme: SchemeKind::Sys, provider_sip: 2, cap_slot: 1 },
            SchemeBinding { active: true, scheme: SchemeKind::Net, provider_sip: 3, cap_slot: 2 },
            SchemeBinding { active: true, scheme: SchemeKind::Kv, provider_sip: 4, cap_slot: 3 },
            SchemeBinding { active: true, scheme: SchemeKind::Proc, provider_sip: 5, cap_slot: 4 },
            SchemeBinding { active: true, scheme: SchemeKind::Blk, provider_sip: 6, cap_slot: 5 },
            SchemeBinding { active: true, scheme: SchemeKind::Fs, provider_sip: 7, cap_slot: 6 },
        ];
        assert_eq!(validate_scheme_registry(&all_seven), Ok(()));
        assert_eq!(
            lookup_scheme_provider(&all_seven, SchemeKind::Blk),
            Ok(all_seven[5])
        );
        assert_eq!(
            lookup_scheme_provider(&all_seven, SchemeKind::Fs),
            Ok(all_seven[6])
        );
        let dup_fs = [all_seven[5], all_seven[6], all_seven[6]];
        assert_eq!(
            validate_scheme_registry(&dup_fs),
            Err(CapArenaError::DuplicateSchemeBinding)
        );
    }

    #[test]
    fn linear_ring_wraparound_produce_consume_and_ownership_conservation() {
        assert_eq!(init_linear_ring(0), Err(LinearRingError::InvalidCapacity));
        assert_eq!(init_linear_ring(15), Err(LinearRingError::InvalidCapacity));
        assert_eq!(init_linear_ring(512), Err(LinearRingError::InvalidCapacity));

        let mut state = init_linear_ring(16).expect("cap=16 valid");
        assert_eq!(state.cap, 16);
        assert_eq!(state.mask, 15);
        assert_eq!(ring_in_flight(&state), 0);

        let empty_desc = RingDescriptor {
            owner: SlotOwner::Producer,
            arena_id: 0,
            byte_len: 0,
            seq: 0,
        };
        let mut slots = [empty_desc; 16];
        assert_eq!(validate_ring_ownership(&state, &slots), Ok(()));
        assert_eq!(
            ring_try_consume(&mut state, &mut slots),
            Err(LinearRingError::RingEmpty)
        );

        // Fill ring completely and verify RingFull + exact conservation
        for i in 0..16u32 {
            let slot_idx =
                ring_try_produce(&mut state, &mut slots, i as u16, 64 + i).expect("produce ok");
            assert_eq!(slot_idx, i as usize);
            assert_eq!(slots[slot_idx].owner, SlotOwner::Consumer);
            assert_eq!(slots[slot_idx].seq, i);
            let prod_n = slots.iter().filter(|s| s.owner == SlotOwner::Producer).count();
            let cons_n = slots.iter().filter(|s| s.owner == SlotOwner::Consumer).count();
            assert_eq!(prod_n + cons_n, slots.len());
            assert_eq!(cons_n, ring_in_flight(&state) as usize);
            assert_eq!(validate_ring_ownership(&state, &slots), Ok(()));
        }
        assert_eq!(
            ring_try_produce(&mut state, &mut slots, 99, 128),
            Err(LinearRingError::RingFull)
        );

        // Drain all 16 slots
        for i in 0..16u32 {
            let (slot_idx, arena_id, byte_len) =
                ring_try_consume(&mut state, &mut slots).expect("consume ok");
            assert_eq!(slot_idx, i as usize);
            assert_eq!(arena_id, i as u16);
            assert_eq!(byte_len, 64 + i);
            assert_eq!(slots[slot_idx].owner, SlotOwner::Producer);
            assert_eq!(validate_ring_ownership(&state, &slots), Ok(()));
        }
        assert_eq!(ring_in_flight(&state), 0);

        // Exact u32::MAX -> 0 wraparound test
        let mut wrap_state = LinearRingState {
            cap: 16,
            mask: 15,
            prod_idx: u32::MAX - 2,
            cons_idx: u32::MAX - 2,
        };
        let mut wrap_slots = [empty_desc; 16];
        for step in 0..8u32 {
            let expected_seq = (u32::MAX - 2).wrapping_add(step);
            let expected_slot = (expected_seq as usize) & 15;
            let s = ring_try_produce(&mut wrap_state, &mut wrap_slots, 100 + step as u16, 4096)
                .expect("wrap produce ok");
            assert_eq!(s, expected_slot);
            assert_eq!(wrap_slots[s].seq, expected_seq);
            assert_eq!(ring_in_flight(&wrap_state), step + 1);
            assert_eq!(validate_ring_ownership(&wrap_state, &wrap_slots), Ok(()));
        }
        assert!(wrap_state.prod_idx < wrap_state.cons_idx);
        assert_eq!(ring_in_flight(&wrap_state), 8);

        for step in 0..8u32 {
            let expected_slot = ((u32::MAX - 2).wrapping_add(step) as usize) & 15;
            let (s, arena_id, byte_len) =
                ring_try_consume(&mut wrap_state, &mut wrap_slots).expect("wrap consume ok");
            assert_eq!(s, expected_slot);
            assert_eq!(arena_id, 100 + step as u16);
            assert_eq!(byte_len, 4096);
            assert_eq!(validate_ring_ownership(&wrap_state, &wrap_slots), Ok(()));
        }
        assert_eq!(ring_in_flight(&wrap_state), 0);
        assert_eq!(wrap_state.prod_idx, 5);
        assert_eq!(wrap_state.cons_idx, 5);

        // Corrupted slot ownership rejected fail-closed without mutation
        let bad_slot = (wrap_state.prod_idx as usize) & wrap_state.mask;
        wrap_slots[bad_slot].owner = SlotOwner::Consumer;
        assert_eq!(
            validate_ring_ownership(&wrap_state, &wrap_slots),
            Err(LinearRingError::OwnershipCorrupted)
        );
        let snap_state = wrap_state;
        let snap_slots = wrap_slots;
        assert_eq!(
            ring_try_produce(&mut wrap_state, &mut wrap_slots, 1, 1),
            Err(LinearRingError::SlotNotOwnedByProducer)
        );
        assert_eq!(wrap_state, snap_state);
        assert_eq!(wrap_slots, snap_slots);

        wrap_slots[bad_slot].owner = SlotOwner::Producer;
        let _ = ring_try_produce(&mut wrap_state, &mut wrap_slots, 7, 128).expect("produce ok");
        wrap_slots[bad_slot].owner = SlotOwner::Producer;
        let snap_state2 = wrap_state;
        let snap_slots2 = wrap_slots;
        assert_eq!(
            ring_try_consume(&mut wrap_state, &mut wrap_slots),
            Err(LinearRingError::SlotNotOwnedByConsumer)
        );
        assert_eq!(wrap_state, snap_state2);
        assert_eq!(wrap_slots, snap_slots2);
    }

    #[test]
    fn cafs_geometry_validation_overlap_rejection_and_crash_safe_append() {
        assert_eq!(blocks_for_bytes(0), Ok(0));
        assert_eq!(blocks_for_bytes(1), Ok(1));
        assert_eq!(blocks_for_bytes(CAFS_BLOCK_SIZE), Ok(1));
        assert_eq!(blocks_for_bytes(CAFS_BLOCK_SIZE + 1), Ok(2));
        assert_eq!(blocks_for_bytes(CAFS_MAX_FILE_BYTES), Ok(u64::MAX / CAFS_BLOCK_SIZE));
        assert_eq!(
            blocks_for_bytes(CAFS_MAX_FILE_BYTES + 1),
            Err(CaFsError::FileTooLarge)
        );
        assert_eq!(blocks_for_bytes(u64::MAX), Err(CaFsError::FileTooLarge));

        let sb = CaFsSuperblock {
            magic: CAFS_MAGIC,
            version: CAFS_VERSION,
            total_blocks: 128,
            data_start_block: CAFS_DATA_START_BLOCK,
            next_free_block: 14,
            entry_count: 2,
        };
        assert_eq!(validate_superblock(&sb, 128), Ok(()));
        assert_eq!(
            validate_superblock(&CaFsSuperblock { magic: 0, ..sb }, 128),
            Err(CaFsError::BadMagic)
        );
        assert_eq!(
            validate_superblock(&CaFsSuperblock { version: 2, ..sb }, 128),
            Err(CaFsError::BadVersion)
        );
        assert_eq!(
            validate_superblock(&sb, 127),
            Err(CaFsError::InvalidBlockGeometry)
        );
        assert_eq!(
            validate_superblock(&CaFsSuperblock { data_start_block: 7, ..sb }, 128),
            Err(CaFsError::InvalidBlockGeometry)
        );
        assert_eq!(
            validate_superblock(&CaFsSuperblock { next_free_block: 7, ..sb }, 128),
            Err(CaFsError::InvalidBlockGeometry)
        );
        assert_eq!(
            validate_superblock(&CaFsSuperblock { next_free_block: 129, ..sb }, 128),
            Err(CaFsError::InvalidBlockGeometry)
        );
        assert_eq!(
            validate_superblock(
                &CaFsSuperblock {
                    entry_count: (CAFS_MAX_ENTRIES as u32) + 1,
                    ..sb
                },
                128
            ),
            Err(CaFsError::EntryCountExceedsMax)
        );

        let valid_entries = [
            CaFsFileExtent {
                active: true,
                start_block: 8,
                block_count: 2,
                byte_len: 5000,
            },
            CaFsFileExtent {
                active: true,
                start_block: 10,
                block_count: 4,
                byte_len: 16_384,
            },
            CaFsFileExtent {
                active: true,
                start_block: 0,
                block_count: 0,
                byte_len: 0,
            },
            CaFsFileExtent {
                active: false,
                start_block: 0,
                block_count: 999,
                byte_len: 999_999,
            },
        ];
        assert_eq!(validate_cafs_extents(&valid_entries, &sb), Ok(()));

        // Reject out-of-range, length-exceeds-blocks, overflow, and overlap
        assert_eq!(
            validate_cafs_extents(
                &[CaFsFileExtent {
                    active: true,
                    start_block: 7,
                    block_count: 1,
                    byte_len: 100,
                }],
                &sb
            ),
            Err(CaFsError::FileExtentOutOfRange)
        );
        assert_eq!(
            validate_cafs_extents(
                &[CaFsFileExtent {
                    active: true,
                    start_block: 13,
                    block_count: 2,
                    byte_len: 5000,
                }],
                &sb
            ),
            Err(CaFsError::FileExtentOutOfRange)
        );
        assert_eq!(
            validate_cafs_extents(
                &[CaFsFileExtent {
                    active: true,
                    start_block: 8,
                    block_count: 1,
                    byte_len: CAFS_BLOCK_SIZE + 1,
                }],
                &sb
            ),
            Err(CaFsError::FileLengthExceedsBlocks)
        );
        assert_eq!(
            validate_cafs_extents(
                &[CaFsFileExtent {
                    active: true,
                    start_block: 8,
                    block_count: u64::MAX,
                    byte_len: 1,
                }],
                &sb
            ),
            Err(CaFsError::FileTooLarge)
        );
        let overlapping = [
            valid_entries[0],
            CaFsFileExtent {
                active: true,
                start_block: 9,
                block_count: 2,
                byte_len: 5000,
            },
        ];
        assert_eq!(
            validate_cafs_extents(&overlapping, &sb),
            Err(CaFsError::FileExtentsOverlap)
        );

        // Crash-safe append planning: new extent starts strictly at next_free_block (14),
        // disjoint from all committed extents [8, 10) and [10, 14)
        let (new_ext, new_next_free) =
            plan_append_extent(&sb, 10_000).expect("append 10_000 bytes succeeds");
        assert!(new_ext.active);
        assert_eq!(new_ext.start_block, 14);
        assert_eq!(new_ext.block_count, 3);
        assert_eq!(new_ext.byte_len, 10_000);
        assert_eq!(new_next_free, 17);

        let updated_sb = CaFsSuperblock {
            next_free_block: new_next_free,
            entry_count: sb.entry_count + 1,
            ..sb
        };
        assert_eq!(validate_superblock(&updated_sb, 128), Ok(()));
        let extended = [valid_entries[0], valid_entries[1], valid_entries[2], new_ext];
        assert_eq!(validate_cafs_extents(&extended, &updated_sb), Ok(()));

        // Zero-byte append advances 0 blocks and remains valid
        let (zero_ext, zero_next) = plan_append_extent(&updated_sb, 0).expect("zero-byte append");
        assert_eq!(zero_ext.block_count, 0);
        assert_eq!(zero_next, updated_sb.next_free_block);

        // NoSpaceLeft, DirectoryFull, and FileTooLarge fail closed
        assert_eq!(
            plan_append_extent(&sb, (128 - 14) * CAFS_BLOCK_SIZE + 1),
            Err(CaFsError::NoSpaceLeft)
        );
        assert_eq!(
            plan_append_extent(
                &CaFsSuperblock {
                    entry_count: CAFS_MAX_ENTRIES as u32,
                    ..sb
                },
                16
            ),
            Err(CaFsError::DirectoryFull)
        );
        assert_eq!(
            plan_append_extent(&sb, u64::MAX),
            Err(CaFsError::FileTooLarge)
        );
    }

    fn base_sip_contract() -> SipContract {
        SipContract {
            code_len: 1024,
            world_arena_pages: 4,
            max_stack_bytes: 8192,
            required_caps: CAP_RIGHT_READ | CAP_RIGHT_WRITE,
            step_budget: 10_000,
        }
    }

    #[test]
    fn sip_loader_admission_wx_disjointness_and_conflicts() {
        let c = base_sip_contract();
        let existing = [
            ArenaDescriptor { base: 0x10_0000, len: 0x2000, owner_sip: 1, flags: ARENA_FLAG_READ | ARENA_FLAG_EXEC },
            ArenaDescriptor { base: 0x20_0000, len: 0x4000, owner_sip: 2, flags: ARENA_FLAG_READ | ARENA_FLAG_WRITE },
        ];
        assert_eq!(validate_arena_table_disjoint(&existing), Ok(()));

        let (rx, rw) = validate_sip_admission(&c, 0x30_0000, 0x40_0000, &existing).expect("admit");
        assert_eq!(rx, ArenaDescriptor { base: 0x30_0000, len: PAGE_SIZE_4K, owner_sip: SIP_LOADER_OWNER, flags: SIP_CODE_FLAGS });
        assert_eq!(rw, ArenaDescriptor { base: 0x40_0000, len: 4 * PAGE_SIZE_4K, owner_sip: SIP_LOADER_OWNER, flags: SIP_WORLD_FLAGS });
        assert_eq!(rx.flags & ARENA_FLAG_WRITE, 0);
        assert_ne!(rx.flags & ARENA_FLAG_EXEC, 0);
        assert_eq!(rw.flags & ARENA_FLAG_EXEC, 0);
        assert_ne!(rw.flags & ARENA_FLAG_WRITE, 0);
        let extended = [existing[0], existing[1], rx, rw];
        assert_eq!(validate_arena_table_disjoint(&extended), Ok(()));

        // Adjacent placement (touching, not overlapping) is admitted.
        assert!(validate_sip_admission(&c, 0x10_2000, 0x20_4000, &existing).is_ok());
        // Empty existing table and max-size contract.
        let max_c = SipContract { code_len: SIP_MAX_CODE_BYTES, world_arena_pages: SIP_MAX_WORLD_PAGES, ..c };
        let (_, max_rw) = validate_sip_admission(&max_c, 0x1000, 0x2000, &[]).expect("max admit");
        assert_eq!(max_rw.len, 64 * PAGE_SIZE_4K);

        // Contract shape errors.
        assert_eq!(validate_sip_admission(&SipContract { code_len: 0, ..c }, 0x30_0000, 0x40_0000, &existing), Err(SipLoaderError::InvalidCodeLen));
        assert_eq!(validate_sip_admission(&SipContract { code_len: 4097, ..c }, 0x30_0000, 0x40_0000, &existing), Err(SipLoaderError::InvalidCodeLen));
        assert_eq!(validate_sip_admission(&SipContract { world_arena_pages: 0, ..c }, 0x30_0000, 0x40_0000, &existing), Err(SipLoaderError::InvalidWorldArena));
        assert_eq!(validate_sip_admission(&SipContract { world_arena_pages: 65, ..c }, 0x30_0000, 0x40_0000, &existing), Err(SipLoaderError::InvalidWorldArena));
        assert_eq!(validate_sip_admission(&SipContract { required_caps: 0x20, ..c }, 0x30_0000, 0x40_0000, &existing), Err(SipLoaderError::InvalidCaps));
        assert_eq!(validate_sip_contract(&c), Ok(()));

        // Base placement errors.
        assert_eq!(validate_sip_admission(&c, 0, 0x40_0000, &existing), Err(SipLoaderError::CodePageUnalignedOrNull));
        assert_eq!(validate_sip_admission(&c, 0x30_0010, 0x40_0000, &existing), Err(SipLoaderError::CodePageUnalignedOrNull));
        assert_eq!(validate_sip_admission(&c, u64::MAX - 0xFFF, 0x40_0000, &existing), Err(SipLoaderError::CodePageUnalignedOrNull));
        assert_eq!(validate_sip_admission(&c, 0x30_0000, 0, &existing), Err(SipLoaderError::WorldArenaUnalignedOrNull));
        assert_eq!(validate_sip_admission(&c, 0x30_0000, 0x40_0800, &existing), Err(SipLoaderError::WorldArenaUnalignedOrNull));
        assert_eq!(validate_sip_admission(&c, 0x30_0000, u64::MAX - 0x2FFF, &existing), Err(SipLoaderError::WorldArenaUnalignedOrNull));

        // Code/world overlap and conflicts with existing arenas.
        assert_eq!(validate_sip_admission(&c, 0x40_1000, 0x40_0000, &existing), Err(SipLoaderError::CodeWorldOverlap));
        assert_eq!(validate_sip_admission(&c, 0x30_0000, 0x30_0000, &existing), Err(SipLoaderError::CodeWorldOverlap));
        assert_eq!(validate_sip_admission(&c, 0x10_1000, 0x40_0000, &existing), Err(SipLoaderError::ArenaConflict));
        assert_eq!(validate_sip_admission(&c, 0x30_0000, 0x1F_F000, &existing), Err(SipLoaderError::ArenaConflict));
        // An invalid (wrapping) existing arena still conflicts with anything above its base.
        let wrapping = [ArenaDescriptor { base: 0x50_0000, len: u64::MAX, owner_sip: 3, flags: ARENA_FLAG_READ }];
        assert_eq!(validate_sip_admission(&c, 0x60_0000, 0x1000, &wrapping), Err(SipLoaderError::ArenaConflict));
        assert!(validate_sip_admission(&c, 0x2000, 0x10_0000, &wrapping).is_ok());
    }

    #[test]
    fn sip_loader_hotswap_subsumption_and_split_brain_rejection() {
        let old_c = base_sip_contract();
        assert_eq!(check_hotswap_subsumption(&old_c, &old_c), Ok(()));
        let smaller = SipContract { code_len: 4096, world_arena_pages: 2, max_stack_bytes: 4096, required_caps: CAP_RIGHT_READ, step_budget: 5_000 };
        assert_eq!(check_hotswap_subsumption(&old_c, &smaller), Ok(()));
        // Transitivity witness: smallest ⊑ smaller ⊑ old.
        let smallest = SipContract { required_caps: 0, step_budget: 1, ..smaller };
        assert_eq!(check_hotswap_subsumption(&smaller, &smallest), Ok(()));
        assert_eq!(check_hotswap_subsumption(&old_c, &smallest), Ok(()));

        assert_eq!(check_hotswap_subsumption(&old_c, &SipContract { required_caps: CAP_RIGHT_READ | CAP_RIGHT_EXEC, ..old_c }), Err(SipLoaderError::SubsumptionCapEscalation));
        assert_eq!(check_hotswap_subsumption(&old_c, &SipContract { required_caps: CAP_RIGHT_ALL, ..old_c }), Err(SipLoaderError::SubsumptionCapEscalation));
        assert_eq!(check_hotswap_subsumption(&old_c, &SipContract { max_stack_bytes: 8193, ..old_c }), Err(SipLoaderError::SubsumptionStackExceeded));
        assert_eq!(check_hotswap_subsumption(&old_c, &SipContract { step_budget: 10_001, ..old_c }), Err(SipLoaderError::SubsumptionBudgetExceeded));
        assert_eq!(check_hotswap_subsumption(&old_c, &SipContract { world_arena_pages: 5, ..old_c }), Err(SipLoaderError::SubsumptionArenaExceeded));
        assert_eq!(check_hotswap_subsumption(&old_c, &SipContract { code_len: 0, ..old_c }), Err(SipLoaderError::InvalidCodeLen));
        assert_eq!(check_hotswap_subsumption(&old_c, &SipContract { required_caps: 0x40, ..old_c }), Err(SipLoaderError::InvalidCaps));
        assert_eq!(check_hotswap_subsumption(&SipContract { world_arena_pages: 0, ..old_c }, &smaller), Err(SipLoaderError::InvalidWorldArena));

        use SipRunState::{ActiveOnPeer, Frozen, Running, Transferred};
        // Full linear migration path.
        let s = transition_migration_state(Running, Frozen).expect("freeze");
        let s = transition_migration_state(s, Transferred).expect("transfer");
        let s = transition_migration_state(s, ActiveOnPeer).expect("activate on peer");
        assert_eq!(s, ActiveOnPeer);
        // Abort before transfer.
        assert_eq!(transition_migration_state(Frozen, Running), Ok(Running));
        // Skipping freeze and split-brain resume are rejected.
        let all = [Running, Frozen, Transferred, ActiveOnPeer];
        let allowed = [(Running, Frozen), (Frozen, Transferred), (Transferred, ActiveOnPeer), (Frozen, Running)];
        for cur in all {
            for target in all {
                let res = transition_migration_state(cur, target);
                if allowed.contains(&(cur, target)) {
                    assert_eq!(res, Ok(target));
                } else {
                    assert_eq!(res, Err(SipLoaderError::InvalidMigrationTransition), "{cur:?} -> {target:?}");
                }
            }
        }
        assert_eq!(transition_migration_state(Running, ActiveOnPeer), Err(SipLoaderError::InvalidMigrationTransition));
        assert_eq!(transition_migration_state(Transferred, Running), Err(SipLoaderError::InvalidMigrationTransition));
        assert_eq!(transition_migration_state(ActiveOnPeer, Running), Err(SipLoaderError::InvalidMigrationTransition));
        assert!(scheme_kind_eq(SchemeKind::Exec, SchemeKind::Exec));
        assert!(scheme_kind_eq(SchemeKind::Mesh, SchemeKind::Mesh));
        assert!(!scheme_kind_eq(SchemeKind::Mesh, SchemeKind::Exec));
        assert!(!scheme_kind_eq(SchemeKind::Fs, SchemeKind::Exec));
    }

    #[test]
    fn mesh_proto_header_roundtrip_validation_and_delegation() {
        for b in 0u8..=255 {
            match mesh_op_from_u8(b) {
                Some(op) => assert_eq!(mesh_op_to_u8(op), b),
                None => assert!(b == 0 || b > 8),
            }
        }
        let ops = [MeshOp::Ping, MeshOp::KvGet, MeshOp::KvSet, MeshOp::FsRead, MeshOp::FsWrite, MeshOp::SipLoad, MeshOp::SipMigrate, MeshOp::CapDelegate];
        for (i, op) in ops.iter().enumerate() {
            assert_eq!(mesh_op_to_u8(*op) as usize, i + 1);
            assert_eq!(*op as u8, mesh_op_to_u8(*op));
        }

        let hdr = MeshHeader { op: MeshOp::KvSet, src_node: 0x1234, dst_node: 0xABCD, hop_count: 3, cap_rights: CAP_RIGHT_READ | CAP_RIGHT_WRITE, seq: 0xDEAD_BEEF, payload_len: 512 };
        let mut out = [0xEEu8; 32];
        assert_eq!(encode_mesh_header(&hdr, &mut out), Ok(MESH_HEADER_BYTES));
        assert_eq!(&out[0..4], &MESH_MAGIC.to_le_bytes());
        assert_eq!(&out[0..4], b"HSMN");
        assert_eq!(&out[4..6], &MESH_VERSION.to_le_bytes());
        assert_eq!(out[6], 3);
        assert_eq!(out[7], 3);
        assert_eq!(&out[8..10], &[0x34, 0x12]);
        assert_eq!(&out[10..12], &[0xCD, 0xAB]);
        assert_eq!(&out[12..16], &3u32.to_le_bytes());
        assert_eq!(&out[16..20], &[0xEF, 0xBE, 0xAD, 0xDE]);
        assert_eq!(&out[20..24], &512u32.to_le_bytes());
        assert_eq!(&out[24..], &[0xEE; 8]);
        assert_eq!(decode_mesh_header(&out), Ok(hdr));
        assert_eq!(decode_mesh_header(&out[0..24]), Ok(hdr));

        // Boundary round-trips for every op.
        for op in ops {
            let h = MeshHeader { op, src_node: u16::MAX, dst_node: 0, hop_count: MESH_MAX_HOPS, cap_rights: CAP_RIGHT_ALL, seq: u32::MAX, payload_len: MESH_MAX_PAYLOAD_BYTES };
            let mut buf = [0u8; 24];
            assert_eq!(encode_mesh_header(&h, &mut buf), Ok(24));
            assert_eq!(decode_mesh_header(&buf), Ok(h));
        }

        // Encode fails closed and leaves `out` untouched.
        let mut untouched = [0x55u8; 24];
        assert_eq!(encode_mesh_header(&MeshHeader { hop_count: 9, ..hdr }, &mut untouched), Err(MeshProtoError::HopLimitExceeded));
        assert_eq!(encode_mesh_header(&MeshHeader { cap_rights: 0x20, ..hdr }, &mut untouched), Err(MeshProtoError::InvalidCapRights));
        assert_eq!(encode_mesh_header(&MeshHeader { payload_len: MESH_MAX_PAYLOAD_BYTES + 1, ..hdr }, &mut untouched), Err(MeshProtoError::PayloadTooLarge));
        assert_eq!(untouched, [0x55u8; 24]);
        let mut short = [0u8; 23];
        assert_eq!(encode_mesh_header(&hdr, &mut short), Err(MeshProtoError::BufferTooShort));
        assert_eq!(short, [0u8; 23]);

        // Decode rejects every malformed field.
        let good = out;
        assert_eq!(decode_mesh_header(&good[0..23]), Err(MeshProtoError::BufferTooShort));
        assert_eq!(decode_mesh_header(&[]), Err(MeshProtoError::BufferTooShort));
        let mut bad = good;
        bad[3] ^= 1;
        assert_eq!(decode_mesh_header(&bad), Err(MeshProtoError::BadMagic));
        let mut bad = good;
        bad[4] = 2;
        assert_eq!(decode_mesh_header(&bad), Err(MeshProtoError::BadVersion));
        let mut bad = good;
        bad[6] = 0;
        assert_eq!(decode_mesh_header(&bad), Err(MeshProtoError::UnknownOp));
        bad[6] = 9;
        assert_eq!(decode_mesh_header(&bad), Err(MeshProtoError::UnknownOp));
        let mut bad = good;
        bad[7] = MESH_MAX_HOPS + 1;
        assert_eq!(decode_mesh_header(&bad), Err(MeshProtoError::HopLimitExceeded));
        let mut bad = good;
        bad[12] = 0x20;
        assert_eq!(decode_mesh_header(&bad), Err(MeshProtoError::InvalidCapRights));
        let mut bad = good;
        bad[20..24].copy_from_slice(&(MESH_MAX_PAYLOAD_BYTES + 1).to_le_bytes());
        assert_eq!(decode_mesh_header(&bad), Err(MeshProtoError::PayloadTooLarge));

        // Cross-node capability delegation: monotone attenuation + strict hop increment.
        let parent = CAP_RIGHT_READ | CAP_RIGHT_WRITE | CAP_RIGHT_DELEGATE;
        let (child, hops) = delegate_mesh_capability(parent, CAP_RIGHT_READ | CAP_RIGHT_EXEC, 0).expect("delegate");
        assert_eq!(child, CAP_RIGHT_READ);
        assert_eq!(hops, 1);
        assert_eq!(child & !parent, 0);
        assert_eq!(check_mesh_delegation_attenuated(parent, child), Ok(()));
        assert_eq!(check_mesh_delegation_attenuated(CAP_RIGHT_READ, CAP_RIGHT_READ | CAP_RIGHT_WRITE), Err(MeshProtoError::DelegationEscalation));
        assert_eq!(check_mesh_delegation_attenuated(0x40, 0), Err(MeshProtoError::InvalidCapRights));
        let mut rights = CAP_RIGHT_ALL;
        let mut h = 0u8;
        while h < MESH_MAX_HOPS {
            let (r, nh) = delegate_mesh_capability(rights, CAP_RIGHT_ALL & !(1 << (h % 5)), h).expect("hop");
            assert_eq!(r & !rights, 0);
            assert_eq!(nh, h + 1);
            rights = r;
            h = nh;
        }
        assert_eq!(h, MESH_MAX_HOPS);
        assert_eq!(rights, 0);
        assert_eq!(delegate_mesh_capability(CAP_RIGHT_ALL, CAP_RIGHT_ALL, MESH_MAX_HOPS), Err(MeshProtoError::HopLimitExceeded));
        assert_eq!(delegate_mesh_capability(0x20, CAP_RIGHT_READ, 0), Err(MeshProtoError::InvalidCapRights));
        assert_eq!(delegate_mesh_capability(CAP_RIGHT_READ, 0x80, 0), Err(MeshProtoError::InvalidCapRights));
        assert_eq!(delegate_mesh_capability(CAP_RIGHT_ALL, CAP_RIGHT_ALL, MESH_MAX_HOPS - 1), Ok((CAP_RIGHT_ALL, MESH_MAX_HOPS)));
    }
}

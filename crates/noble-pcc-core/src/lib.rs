#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
pub mod boot_attest_core;
pub mod ca_fs;
pub mod canonical_encode_core;
pub mod cap_arena;
pub mod ceremony_journal_core;
pub mod daemon_shell_trace_core;
pub mod dossier_gate_core;
pub mod egress_core;
pub mod execd_slot_core;
pub mod firewall_http_core;
pub mod gossip_peer_core;
pub mod hss_state_core;
#[cfg(not(verus_keep_ghost))]
pub use noble_pcc_elf_core::{
    admission_core, blake3_core, bound_dominance_core, dag_scc_core, elf64_loader, extent_math,
    interval_math, lean_kernel_arena_core, lean_kernel_ind_core, lean_kernel_level_core,
    lean_kernel_whnf_core, linked_window_core, meta_audit_core, nld1_nfat_core, npkg_header_core,
    nssa_merkle_core, optb_stmt_core, pqc_lms_core, receipt_admit_core, store_link_core,
    tcb_parsers, text_early_cutoff, vc_cert_checker_core, wx_hotswap_core,
};
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/admission_core.rs"] pub mod admission_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/blake3_core.rs"] pub mod blake3_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/bound_dominance_core.rs"] pub mod bound_dominance_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/dag_scc_core.rs"] pub mod dag_scc_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/elf64_loader.rs"] pub mod elf64_loader;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/extent_math.rs"] pub mod extent_math;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/interval_math.rs"] pub mod interval_math;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/lean_kernel_arena_core.rs"] pub mod lean_kernel_arena_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/lean_kernel_ind_core.rs"] pub mod lean_kernel_ind_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/lean_kernel_level_core.rs"] pub mod lean_kernel_level_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/lean_kernel_whnf_core.rs"] pub mod lean_kernel_whnf_core;
pub mod linear_ring;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/linked_window_core.rs"] pub mod linked_window_core;
pub mod mesh_proto;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/meta_audit_core.rs"] pub mod meta_audit_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/nld1_nfat_core.rs"] pub mod nld1_nfat_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/npkg_header_core.rs"] pub mod npkg_header_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/nssa_merkle_core.rs"] pub mod nssa_merkle_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/optb_stmt_core.rs"] pub mod optb_stmt_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/pqc_lms_core.rs"] pub mod pqc_lms_core;
pub mod pvh_pt_audit;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/receipt_admit_core.rs"] pub mod receipt_admit_core;
pub mod sip_loader;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/store_link_core.rs"] pub mod store_link_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/tcb_parsers/mod.rs"] pub mod tcb_parsers;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/text_early_cutoff.rs"] pub mod text_early_cutoff;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/vc_cert_checker_core.rs"] pub mod vc_cert_checker_core;
#[cfg(verus_keep_ghost)] #[path = "../../noble-pcc-elf-core/src/wx_hotswap_core.rs"] pub mod wx_hotswap_core;
#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
mod tests {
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
            entry_count: 3,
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

        // [P2-15] Regression: validate_cafs_extents & plan_append_extent enforce superblock
        // self-consistency and active entry count == sb.entry_count.
        assert_eq!(
            validate_cafs_extents(
                &valid_entries,
                &CaFsSuperblock {
                    entry_count: 2,
                    ..sb
                }
            ),
            Err(CaFsError::EntryCountMismatch)
        );
        assert_eq!(
            validate_cafs_extents(
                &valid_entries,
                &CaFsSuperblock { magic: 0, ..sb }
            ),
            Err(CaFsError::BadMagic)
        );
        assert_eq!(
            validate_cafs_extents(
                &valid_entries,
                &CaFsSuperblock {
                    next_free_block: 129,
                    ..sb
                }
            ),
            Err(CaFsError::InvalidBlockGeometry)
        );
        assert_eq!(
            plan_append_extent(&CaFsSuperblock { magic: 0, ..sb }, 16),
            Err(CaFsError::BadMagic)
        );
        assert_eq!(
            plan_append_extent(
                &CaFsSuperblock {
                    next_free_block: 129,
                    ..sb
                },
                16
            ),
            Err(CaFsError::InvalidBlockGeometry)
        );
        assert_eq!(
            plan_append_extent(
                &CaFsSuperblock {
                    entry_count: (CAFS_MAX_ENTRIES as u32) + 1,
                    ..sb
                },
                16
            ),
            Err(CaFsError::EntryCountExceedsMax)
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
        assert_eq!(check_hotswap_subsumption(&old_c, &SipContract { required_caps: CAP_RIGHT_READ | CAP_RIGHT_WRITE | CAP_RIGHT_DELEGATE, ..old_c }), Err(SipLoaderError::SubsumptionCapEscalation));
        // [P2-13] W^X simultaneous WRITE | EXEC is rejected as InvalidCaps.
        assert_eq!(check_hotswap_subsumption(&old_c, &SipContract { required_caps: CAP_RIGHT_ALL, ..old_c }), Err(SipLoaderError::InvalidCaps));
        // [P2-13] Stack & step-budget bounds are enforced fail-closed.
        assert_eq!(validate_sip_contract(&SipContract { max_stack_bytes: 0, ..old_c }), Err(SipLoaderError::InvalidStackBound));
        assert_eq!(validate_sip_contract(&SipContract { max_stack_bytes: crate::sip_loader::SIP_MAX_STACK_BYTES + 1, ..old_c }), Err(SipLoaderError::InvalidStackBound));
        assert_eq!(validate_sip_contract(&SipContract { step_budget: 0, ..old_c }), Err(SipLoaderError::InvalidStepBudget));
        assert_eq!(validate_sip_contract(&SipContract { step_budget: u64::MAX, ..old_c }), Err(SipLoaderError::InvalidStepBudget));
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
        // [P1-10] Regression: missing CAP_RIGHT_DELEGATE fails closed on both delegation and attenuation checks.
        assert_eq!(
            delegate_mesh_capability(CAP_RIGHT_READ | CAP_RIGHT_WRITE, CAP_RIGHT_READ, 0),
            Err(MeshProtoError::MissingDelegateRight)
        );
        assert_eq!(
            check_mesh_delegation_attenuated(CAP_RIGHT_READ, CAP_RIGHT_READ),
            Err(MeshProtoError::MissingDelegateRight)
        );
        assert_eq!(
            check_mesh_delegation_attenuated(CAP_RIGHT_READ, CAP_RIGHT_READ | CAP_RIGHT_WRITE),
            Err(MeshProtoError::MissingDelegateRight)
        );
        assert_eq!(
            check_mesh_delegation_attenuated(
                CAP_RIGHT_READ | CAP_RIGHT_DELEGATE,
                CAP_RIGHT_READ | CAP_RIGHT_WRITE
            ),
            Err(MeshProtoError::DelegationEscalation)
        );
        assert_eq!(check_mesh_delegation_attenuated(0x40, 0), Err(MeshProtoError::InvalidCapRights));
        // Multi-hop attenuation preserving CAP_RIGHT_DELEGATE across intermediate hops, then dropping it.
        let mut rights = CAP_RIGHT_ALL;
        let mut h = 0u8;
        let strip_order = [CAP_RIGHT_EXEC, CAP_RIGHT_WRITE, CAP_RIGHT_SCHEME_BIND, CAP_RIGHT_READ];
        while h < MESH_MAX_HOPS {
            let mask = if (h as usize) < strip_order.len() {
                CAP_RIGHT_ALL & !strip_order[h as usize]
            } else {
                CAP_RIGHT_DELEGATE
            };
            let (r, nh) = delegate_mesh_capability(rights, mask, h).expect("hop");
            assert_eq!(r & !rights, 0);
            assert_eq!(nh, h + 1);
            rights = r;
            h = nh;
        }
        assert_eq!(h, MESH_MAX_HOPS);
        assert_eq!(rights, CAP_RIGHT_DELEGATE);
        // Dropping CAP_RIGHT_DELEGATE yields a terminal leaf handle that cannot re-delegate.
        let (leaf, nh) = delegate_mesh_capability(rights, CAP_RIGHT_READ, 0).expect("drop delegate");
        assert_eq!(leaf, 0);
        assert_eq!(nh, 1);
        assert_eq!(
            delegate_mesh_capability(leaf, 0, nh),
            Err(MeshProtoError::MissingDelegateRight)
        );
        assert_eq!(delegate_mesh_capability(CAP_RIGHT_ALL, CAP_RIGHT_ALL, MESH_MAX_HOPS), Err(MeshProtoError::HopLimitExceeded));
        assert_eq!(delegate_mesh_capability(0x20, CAP_RIGHT_READ, 0), Err(MeshProtoError::InvalidCapRights));
        assert_eq!(delegate_mesh_capability(CAP_RIGHT_READ | CAP_RIGHT_DELEGATE, 0x80, 0), Err(MeshProtoError::InvalidCapRights));
        assert_eq!(delegate_mesh_capability(CAP_RIGHT_ALL, CAP_RIGHT_ALL, MESH_MAX_HOPS - 1), Ok((CAP_RIGHT_ALL, MESH_MAX_HOPS)));
    }

    #[test]
    fn admission_core_policy_leakage_and_checked_bounds() {
        use crate::admission_core::{
            admit_policy_decision, check_nested_leakage_monotonicity,
            check_witness_leakage_coherence, checked_bound_add_u64, checked_bound_eval_affine,
            checked_bound_mul_u64, required_props_for_profile, AdmissionCoreError,
            AdmissionPolicyInput, CoreExecutionModelKind, CoreProofScope, CoreReleaseProfile,
            PROP_LEAKAGE, REQUIRED_PROPS_CALLABLE, REQUIRED_PROPS_COMPILATION,
            REQUIRED_PROPS_SECRET, REQUIRED_PROPS_SPEC,
        };

        assert_eq!(
            required_props_for_profile(CoreReleaseProfile::CompilationVerified),
            REQUIRED_PROPS_COMPILATION
        );
        assert_eq!(
            required_props_for_profile(CoreReleaseProfile::SpecVerified),
            REQUIRED_PROPS_SPEC
        );
        assert_eq!(
            required_props_for_profile(CoreReleaseProfile::CallableCallee),
            REQUIRED_PROPS_CALLABLE
        );
        assert_eq!(
            required_props_for_profile(CoreReleaseProfile::SecretHandlingExecution),
            REQUIRED_PROPS_SECRET
        );

        let full_secret_input = AdmissionPolicyInput {
            profile: CoreReleaseProfile::SecretHandlingExecution,
            checker_digest_nonzero: true,
            checker_digest_matches: true,
            consumer_owned_statement: true,
            proof_scope: CoreProofScope::UnboundedSymbolic,
            allow_bounded_domain: false,
            allowed_bounded_domain: 0,
            model_kind: CoreExecutionModelKind::DirectAdmitted,
            target_model_admitted: true,
            bridge_registered: false,
            bridge_transferred_mask: 0,
            has_proven_bound: true,
            bound_sample_value: 1024,
            bound_model_matches: true,
            stack_bound_model_matches: true,
            has_return_value: true,
            has_access_safety: true,
            has_abi_restoration: true,
            has_termination: true,
            has_spec_agreement: true,
            spec_id_matches: true,
            has_complete_final_memory: true,
            has_leakage_policy: true,
            required_leakage_observer: 2,
            evidence_leakage_observer: 2,
            required_leakage_rank: 2,
            evidence_leakage_rank: 2,
        };
        assert_eq!(admit_policy_decision(&full_secret_input), Ok(()));

        // Bridged model requires registered bridge covering EVERY profile property.
        let mut bridged = full_secret_input;
        bridged.model_kind = CoreExecutionModelKind::BridgedToAdmitted;
        bridged.bridge_registered = false;
        assert_eq!(
            admit_policy_decision(&bridged),
            Err(AdmissionCoreError::UntrustedBridge)
        );
        bridged.bridge_registered = true;
        bridged.bridge_transferred_mask = REQUIRED_PROPS_SECRET & !PROP_LEAKAGE;
        assert_eq!(
            admit_policy_decision(&bridged),
            Err(AdmissionCoreError::BridgePropertyNotTransferred)
        );
        bridged.bridge_transferred_mask = REQUIRED_PROPS_SECRET;
        assert_eq!(admit_policy_decision(&bridged), Ok(()));

        // Model-only, placeholder u64::MAX bound, BoundedDomain on release, and weak leakage fail closed.
        let mut model_only = full_secret_input;
        model_only.model_kind = CoreExecutionModelKind::ModelOnly;
        assert_eq!(
            admit_policy_decision(&model_only),
            Err(AdmissionCoreError::ModelNotAdmitted)
        );

        let mut placeholder_bound = full_secret_input;
        placeholder_bound.bound_sample_value = u64::MAX;
        assert_eq!(
            admit_policy_decision(&placeholder_bound),
            Err(AdmissionCoreError::BoundPlaceholderForbidden)
        );

        let mut bounded_release = full_secret_input;
        bounded_release.proof_scope = CoreProofScope::BoundedDomain {
            max_input_measure: 64,
        };
        assert_eq!(
            admit_policy_decision(&bounded_release),
            Err(AdmissionCoreError::BoundedDomainRejected)
        );
        bounded_release.allow_bounded_domain = true;
        bounded_release.allowed_bounded_domain = 64;
        assert_eq!(admit_policy_decision(&bounded_release), Ok(()));

        let mut weak_leakage = full_secret_input;
        weak_leakage.evidence_leakage_rank = 1;
        assert_eq!(
            admit_policy_decision(&weak_leakage),
            Err(AdmissionCoreError::LeakagePolicyWeakened)
        );
        weak_leakage.evidence_leakage_observer = 1;
        assert_eq!(
            admit_policy_decision(&weak_leakage),
            Err(AdmissionCoreError::LeakageObserverMismatch)
        );

        // Nested leakage monotonicity & witness coherence.
        assert_eq!(
            check_nested_leakage_monotonicity(2, 1, false, 2, 2, false),
            Ok(())
        );
        assert_eq!(
            check_nested_leakage_monotonicity(2, 1, true, 2, 1, false),
            Ok(())
        );
        assert_eq!(
            check_nested_leakage_monotonicity(2, 1, false, 1, 2, false),
            Err(AdmissionCoreError::LeakageObserverMismatch)
        );
        assert_eq!(
            check_nested_leakage_monotonicity(2, 2, false, 2, 1, false),
            Err(AdmissionCoreError::LeakagePolicyWeakened)
        );
        assert_eq!(
            check_nested_leakage_monotonicity(2, 1, false, 2, 1, true),
            Err(AdmissionCoreError::LeakageDeclassificationEscalation)
        );
        assert_eq!(
            check_witness_leakage_coherence(2, 2, false, true, 2, true, 2, 1, false),
            Ok(())
        );
        assert_eq!(
            check_witness_leakage_coherence(2, 1, false, true, 2, true, 2, 1, false),
            Err(AdmissionCoreError::LeakagePolicyWeakened)
        );
        assert_eq!(
            check_witness_leakage_coherence(1, 2, false, true, 1, true, 2, 1, false),
            Err(AdmissionCoreError::LeakageObserverMismatch)
        );

        // Checked bound arithmetic: exact results, zero overflow, u64::MAX sentinel rejection.
        assert_eq!(checked_bound_add_u64(10, 32), Ok(42));
        assert_eq!(
            checked_bound_add_u64(u64::MAX, 0),
            Err(AdmissionCoreError::PlaceholderSentinel)
        );
        assert_eq!(
            checked_bound_add_u64(u64::MAX - 5, 5),
            Err(AdmissionCoreError::PlaceholderSentinel)
        );
        assert_eq!(
            checked_bound_add_u64(u64::MAX - 1, 10),
            Err(AdmissionCoreError::BoundOverflow)
        );
        assert_eq!(checked_bound_mul_u64(7, 9), Ok(63));
        assert_eq!(
            checked_bound_mul_u64(3, u64::MAX / 3),
            Err(AdmissionCoreError::PlaceholderSentinel)
        );
        assert_eq!(
            checked_bound_mul_u64(20, u64::MAX / 10),
            Err(AdmissionCoreError::BoundOverflow)
        );
        assert_eq!(checked_bound_eval_affine(12, 100, 7), Ok(1207));
        assert_eq!(
            checked_bound_eval_affine(1, u64::MAX - 1, 1),
            Err(AdmissionCoreError::PlaceholderSentinel)
        );
        assert_eq!(
            checked_bound_eval_affine(20, u64::MAX / 10, 1),
            Err(AdmissionCoreError::BoundOverflow)
        );
    }

    #[test]
    fn linked_window_core_placement_stack_and_step_sum() {
        use crate::linked_window_core::{
            check_composed_stack_budget, check_inclusive_step_sum,
            validate_callee_placement_window, LinkedWindowError,
        };

        assert_eq!(
            validate_callee_placement_window(32, 256, 64, 48, 32, 128),
            Ok(112)
        );
        assert_eq!(
            validate_callee_placement_window(32, 256, 64, 0, 32, 128),
            Err(LinkedWindowError::EmptyCallee)
        );
        assert_eq!(
            validate_callee_placement_window(32, 256, 16, 48, 32, 128),
            Err(LinkedWindowError::TargetInsideCallerCode)
        );
        assert_eq!(
            validate_callee_placement_window(32, 256, u64::MAX - 4, 16, 32, 256),
            Err(LinkedWindowError::TargetEndOverflow)
        );
        assert_eq!(
            validate_callee_placement_window(32, 256, 96, 48, 32, 128),
            Err(LinkedWindowError::OutsideParentWindow)
        );
        assert_eq!(
            validate_callee_placement_window(32, 256, 48, 16, 64, 128),
            Err(LinkedWindowError::OutsideParentWindow)
        );
        assert_eq!(
            validate_callee_placement_window(32, 128, 64, 16, 32, 256),
            Err(LinkedWindowError::InvalidWindowBounds)
        );

        assert_eq!(check_composed_stack_budget(64, 128, 256), Ok(192));
        assert_eq!(
            check_composed_stack_budget(128, 136, 256),
            Err(LinkedWindowError::StackBudgetExceeded)
        );
        assert_eq!(
            check_composed_stack_budget(u64::MAX - 8, 16, u64::MAX),
            Err(LinkedWindowError::StackBudgetOverflow)
        );

        assert_eq!(check_inclusive_step_sum(100, 250), Ok(350));
        assert_eq!(
            check_inclusive_step_sum(u64::MAX, 0),
            Err(LinkedWindowError::StepPlaceholderSentinel)
        );
        assert_eq!(
            check_inclusive_step_sum(u64::MAX - 1, 1),
            Err(LinkedWindowError::StepPlaceholderSentinel)
        );
        assert_eq!(
            check_inclusive_step_sum(u64::MAX - 1, 2),
            Err(LinkedWindowError::StepSumOverflow)
        );
    }

    #[test]
    fn npkg_header_core_file_geometry_and_v2_slices() {
        use crate::npkg_header_core::{
            validate_npkg_file_sections_disjoint, validate_npkg_header_geometry,
            validate_npkg_v2_slice_entry, NpkgHeaderCoreError, ValidatedNpkgHeaderGeometry,
            ValidatedNpkgSliceEntry,
        };

        assert_eq!(
            validate_npkg_header_geometry(16384, 512, 4096, 8192, 64, 128),
            Ok(ValidatedNpkgHeaderGeometry {
                payload_end: 12288,
                text_abs_start: 4160,
                text_abs_end: 4288,
            })
        );
        assert_eq!(
            validate_npkg_header_geometry(16384, 0, 4096, 8192, 0, 128),
            Err(NpkgHeaderCoreError::InvalidHeaderLen)
        );
        assert_eq!(
            validate_npkg_header_geometry(256, 512, 512, 64, 0, 0),
            Err(NpkgHeaderCoreError::HeaderExceedsFile)
        );
        assert_eq!(
            validate_npkg_header_geometry(16384, 512, 256, 8192, 0, 64),
            Err(NpkgHeaderCoreError::PayloadOverlapsHeader)
        );
        assert_eq!(
            validate_npkg_header_geometry(16384, 512, u64::MAX - 4, 16, 0, 0),
            Err(NpkgHeaderCoreError::PayloadOverflow)
        );
        assert_eq!(
            validate_npkg_header_geometry(8192, 512, 4096, 8192, 0, 64),
            Err(NpkgHeaderCoreError::PayloadExceedsFile)
        );
        assert_eq!(
            validate_npkg_header_geometry(16384, 512, 4096, 128, 100, 64),
            Err(NpkgHeaderCoreError::TextExceedsPayload)
        );

        assert_eq!(
            validate_npkg_v2_slice_entry(144, 256, 512, 32, 64),
            Ok(ValidatedNpkgSliceEntry {
                slice_end: 400,
                entry_abs_start: 176,
                entry_abs_end: 240,
            })
        );
        assert_eq!(
            validate_npkg_v2_slice_entry(144, 0, 512, 0, 0),
            Err(NpkgHeaderCoreError::EmptySlice)
        );
        assert_eq!(
            validate_npkg_v2_slice_entry(u64::MAX - 8, 16, u64::MAX, 0, 0),
            Err(NpkgHeaderCoreError::SliceOverflow)
        );
        assert_eq!(
            validate_npkg_v2_slice_entry(400, 200, 512, 0, 64),
            Err(NpkgHeaderCoreError::SliceExceedsPayload)
        );
        assert_eq!(
            validate_npkg_v2_slice_entry(144, 256, 512, 240, 32),
            Err(NpkgHeaderCoreError::EntryExceedsSlice)
        );

        assert_eq!(
            validate_npkg_file_sections_disjoint(16384, 512, 8192, 4096, 4096, 2048),
            Ok((12288, 6144))
        );
        assert_eq!(
            validate_npkg_file_sections_disjoint(16384, 512, 4096, 4096, 6144, 2048),
            Err(NpkgHeaderCoreError::PayloadExecTextOverlap)
        );
        assert_eq!(
            validate_npkg_file_sections_disjoint(16384, 512, 256, 512, 4096, 2048),
            Err(NpkgHeaderCoreError::PayloadOverlapsHeader)
        );
    }

    #[test]
    fn nld1_nfat_core_framing_geometry_and_negative_controls() {
        use crate::nld1_nfat_core::{
            check_zero_byte_span, nld1_effective_wire_cap, parse_and_validate_nld1_header,
            parse_nfat_header, parse_nfat_slice_record, parse_nld1_header_envelope,
            validate_nfat_directory_strict_16, validate_nfat_slice_table,
            validate_nld1_contiguous_sections, validate_nld1_cursor_advance,
            validate_nld1_section_layout, validate_nld1_stream_exhaustion,
            validate_nld1_table_bounds, verify_nfat_slice_table_and_zero_gaps, NfatCoreError,
            NfatSliceEntry, Nld1CoreError, ValidatedNld1SectionLayout, MAX_NFAT_SLICES,
            MAX_NLD1_DECLS, MAX_NLD1_EXPRS, MAX_NLD1_WIRE_BYTES, NFAT_HEADER_BYTES, NFAT_MAGIC,
            NFAT_RECORD_BYTES, NFAT_SLICE_ALIGN_16, NLD1_HEADER_BYTES, NLD1_MAGIC, NLD1_VERSION,
        };

        assert_eq!(nld1_effective_wire_cap(1024), 1024);
        assert_eq!(
            nld1_effective_wire_cap(MAX_NLD1_WIRE_BYTES + 1024),
            MAX_NLD1_WIRE_BYTES
        );

        // Build a valid 128-byte NLD1 header + 32-byte payload
        let mut nld1 = [0u8; 128];
        nld1[0..4].copy_from_slice(&NLD1_MAGIC);
        nld1[4..6].copy_from_slice(&NLD1_VERSION.to_le_bytes());
        nld1[40..44].copy_from_slice(&4096u32.to_le_bytes());
        nld1[44..48].copy_from_slice(&12u32.to_le_bytes());
        nld1[48..52].copy_from_slice(&20u32.to_le_bytes());
        nld1[52..56].copy_from_slice(&25u32.to_le_bytes());
        nld1[56..60].copy_from_slice(&5u32.to_le_bytes());
        nld1[60..64].copy_from_slice(&40u32.to_le_bytes());

        let env = parse_and_validate_nld1_header(&nld1, MAX_NLD1_WIRE_BYTES).expect("valid NLD1");
        assert_eq!(env.version, 1);
        assert_eq!(env.flags, 0);
        assert_eq!(env.base_decl_count, 4096);
        assert_eq!(env.delta_decl_count, 12);
        assert_eq!(env.payload_off, NLD1_HEADER_BYTES);
        assert_eq!(env.payload_len, 32);
        assert_eq!(env.total_len, 128);
        assert_eq!(validate_nld1_table_bounds(env), Ok(()));

        // NLD1 negative controls: cap, truncated, magic, version, flags, table caps
        assert_eq!(
            parse_nld1_header_envelope(&nld1, 127),
            Err(Nld1CoreError::WireTooLarge)
        );
        assert_eq!(
            parse_nld1_header_envelope(&nld1[..95], MAX_NLD1_WIRE_BYTES),
            Err(Nld1CoreError::TruncatedHeader)
        );
        let mut bad_magic = nld1;
        bad_magic[3] = b'2';
        assert_eq!(
            parse_nld1_header_envelope(&bad_magic, MAX_NLD1_WIRE_BYTES),
            Err(Nld1CoreError::BadMagic)
        );
        let mut bad_ver = nld1;
        bad_ver[4..6].copy_from_slice(&2u16.to_le_bytes());
        assert_eq!(
            parse_nld1_header_envelope(&bad_ver, MAX_NLD1_WIRE_BYTES),
            Err(Nld1CoreError::UnsupportedVersion)
        );
        let mut bad_flags = nld1;
        bad_flags[6..8].copy_from_slice(&1u16.to_le_bytes());
        assert_eq!(
            parse_nld1_header_envelope(&bad_flags, MAX_NLD1_WIRE_BYTES),
            Err(Nld1CoreError::NonZeroFlags)
        );
        let mut too_many_decls = nld1;
        too_many_decls[44..48].copy_from_slice(&(MAX_NLD1_DECLS + 1).to_le_bytes());
        assert_eq!(
            parse_and_validate_nld1_header(&too_many_decls, MAX_NLD1_WIRE_BYTES),
            Err(Nld1CoreError::DeclCountExceedsMax)
        );
        let mut too_many_exprs = nld1;
        too_many_exprs[60..64].copy_from_slice(&(MAX_NLD1_EXPRS + 1).to_le_bytes());
        assert_eq!(
            parse_and_validate_nld1_header(&too_many_exprs, MAX_NLD1_WIRE_BYTES),
            Err(Nld1CoreError::ExprTableExceedsMax)
        );

        // NLD1 contiguous section layout + cursor + exhaustion
        assert_eq!(
            validate_nld1_section_layout(256, 96, 32, 128, 64, 192, 64, 12),
            Ok(ValidatedNld1SectionLayout {
                header_end: 96,
                base_pin_end: 128,
                decl_table_end: 192,
                proof_payload_end: 256,
                decl_count: 12,
            })
        );
        assert_eq!(
            validate_nld1_section_layout(256, 100, 32, 132, 64, 196, 60, 12),
            Err(Nld1CoreError::SectionNotContiguous)
        );
        assert_eq!(
            validate_nld1_section_layout(256, 96, u64::MAX, 128, 64, 192, 64, 12),
            Err(Nld1CoreError::SectionOverflow)
        );
        assert_eq!(
            validate_nld1_section_layout(256, 96, 32, 128, 64, 192, 60, 12),
            Err(Nld1CoreError::LengthNotExhausted)
        );
        assert_eq!(validate_nld1_cursor_advance(96, 32, 128), Ok(128));
        assert_eq!(
            validate_nld1_cursor_advance(usize::MAX - 2, 8, usize::MAX),
            Err(Nld1CoreError::SectionOverflow)
        );
        assert_eq!(
            validate_nld1_cursor_advance(100, 30, 128),
            Err(Nld1CoreError::TruncatedPayload)
        );
        assert_eq!(validate_nld1_stream_exhaustion(128, 128), Ok(()));
        assert_eq!(
            validate_nld1_stream_exhaustion(127, 128),
            Err(Nld1CoreError::TrailingBytes)
        );
        assert_eq!(
            validate_nld1_contiguous_sections(96, 128, &[100, 110, 110, 120, 128]),
            Ok(())
        );
        assert_eq!(
            validate_nld1_contiguous_sections(96, 128, &[100, 99, 128]),
            Err(Nld1CoreError::SectionNotContiguous)
        );
        assert_eq!(
            validate_nld1_contiguous_sections(96, 128, &[100, 127]),
            Err(Nld1CoreError::TrailingBytes)
        );

        // NFAT multi-ISA directory geometry: 2 slices aligned to 16 bytes
        // dir_end = 16 + 2*64 = 144; slice0 = [144..154) (10 B), 6 B zero gap, slice1 = [160..172) (12 B)
        let mut nfat = [0u8; 176];
        nfat[0..8].copy_from_slice(&NFAT_MAGIC);
        nfat[8..12].copy_from_slice(&2u32.to_le_bytes());
        // Record 0: wire_id=1, off=144, len=10
        let r0 = NFAT_HEADER_BYTES;
        nfat[r0..r0 + 4].copy_from_slice(&1u32.to_le_bytes());
        nfat[r0 + 8..r0 + 16].copy_from_slice(&144u64.to_le_bytes());
        nfat[r0 + 16..r0 + 24].copy_from_slice(&10u64.to_le_bytes());
        // Record 1: wire_id=4, off=160, len=12
        let r1 = NFAT_HEADER_BYTES + NFAT_RECORD_BYTES;
        nfat[r1..r1 + 4].copy_from_slice(&4u32.to_le_bytes());
        nfat[r1 + 8..r1 + 16].copy_from_slice(&160u64.to_le_bytes());
        nfat[r1 + 16..r1 + 24].copy_from_slice(&12u64.to_le_bytes());
        // Populate non-zero slice payload bytes while keeping gaps strictly zero
        nfat[144..154].fill(0xAA);
        nfat[160..172].fill(0xBB);

        let hdr = parse_nfat_header(&nfat).expect("valid NFAT header");
        assert_eq!(hdr.slice_count, 2);
        assert_eq!(hdr.dir_end, 144);
        assert_eq!(hdr.payload_len, 176);

        let e0 = parse_nfat_slice_record(&nfat, 0, hdr.slice_count).expect("rec 0");
        let e1 = parse_nfat_slice_record(&nfat, 1, hdr.slice_count).expect("rec 1");
        assert_eq!(e0, NfatSliceEntry { isa_wire_id: 1, offset: 144, len: 10 });
        assert_eq!(e1, NfatSliceEntry { isa_wire_id: 4, offset: 160, len: 12 });

        let entries = [e0, e1];
        let tbl = validate_nfat_directory_strict_16(&entries, hdr.dir_end as u64, nfat.len() as u64)
            .expect("strict 16-byte NFAT table");
        assert_eq!(tbl.slice_count, 2);
        assert_eq!(tbl.total_slice_bytes, 22);
        assert_eq!(tbl.total_gap_bytes, 10); // 6 inter-slice + 4 trailing
        assert_eq!(tbl.last_slice_end, 172);

        assert_eq!(
            verify_nfat_slice_table_and_zero_gaps(&nfat, hdr.dir_end, &entries, NFAT_SLICE_ALIGN_16, 15),
            Ok(tbl)
        );
        assert_eq!(check_zero_byte_span(&nfat, 154, 160), Ok(()));

        // NFAT negative controls: non-zero padding, overlap, misalignment, duplicate ISA, zero/max slices
        let mut dirty_gap = nfat;
        dirty_gap[155] = 0x01;
        assert_eq!(
            verify_nfat_slice_table_and_zero_gaps(&dirty_gap, hdr.dir_end, &entries, NFAT_SLICE_ALIGN_16, 15),
            Err(NfatCoreError::NonZeroPaddingByte)
        );
        let misaligned = [
            e0,
            NfatSliceEntry { isa_wire_id: 4, offset: 156, len: 12 },
        ];
        assert_eq!(
            validate_nfat_directory_strict_16(&misaligned, 144, 176),
            Err(NfatCoreError::SliceMisaligned)
        );
        let overlapping = [
            NfatSliceEntry { isa_wire_id: 1, offset: 144, len: 20 },
            NfatSliceEntry { isa_wire_id: 4, offset: 160, len: 12 },
        ];
        assert_eq!(
            validate_nfat_directory_strict_16(&overlapping, 144, 176),
            Err(NfatCoreError::SliceOrderOrOverlap)
        );
        let dup_isa = [
            e0,
            NfatSliceEntry { isa_wire_id: 1, offset: 160, len: 12 },
        ];
        assert_eq!(
            validate_nfat_directory_strict_16(&dup_isa, 144, 176),
            Err(NfatCoreError::DuplicateIsaWireId)
        );
        let huge_gap = [
            e0,
            NfatSliceEntry { isa_wire_id: 4, offset: 176, len: 12 },
        ];
        assert_eq!(
            validate_nfat_directory_strict_16(&huge_gap, 144, 188),
            Err(NfatCoreError::PaddingGapExceedsMax)
        );
        assert_eq!(
            validate_nfat_slice_table(&[], 16, 128, NFAT_SLICE_ALIGN_16, 15),
            Err(NfatCoreError::ZeroSlices)
        );
        let mut too_many = nfat;
        too_many[8..12].copy_from_slice(&(MAX_NFAT_SLICES + 1).to_le_bytes());
        assert_eq!(parse_nfat_header(&too_many), Err(NfatCoreError::SliceCountExceedsMax));
        let mut zero_slices = nfat;
        zero_slices[8..12].copy_from_slice(&0u32.to_le_bytes());
        assert_eq!(parse_nfat_header(&zero_slices), Err(NfatCoreError::ZeroSlices));
    }

    #[test]
    fn store_link_core_nsto_header_trampolines_base_table_and_hotswap_subsumption() {
        use crate::store_link_core::{
            align_up_16_u64, check_nsto_hotswap_subsumption, parse_nsto_entry_record,
            parse_nsto_header, resolve_base_table_slot_addr, validate_a64_trampoline_b_imm26,
            validate_base_table_disjoint_wx, validate_nsto_code_gaps,
            validate_nsto_contract_ids_unique, validate_nsto_entry_record,
            validate_nsto_entry_table, validate_nsto_layout_bounds, validate_nsto_trampolines,
            validate_x86_trampoline_jmp_rel32, ContractId256, NstoBaseRegion, NstoCoreError,
            NstoEntryRecord, NSTO_A64_BRK0, NSTO_A64_B_OPCODE_VAL, NSTO_A64_NOP,
            NSTO_HEADER_BYTES, NSTO_ISA_AARCH64_NEON, NSTO_ISA_X86_64_BASELINE, NSTO_MAGIC,
            NSTO_MAX_ENTRIES, NSTO_TRAMPOLINE_STRIDE, NSTO_VERSION, NSTO_X86_INT3,
            NSTO_X86_JMP_REL32_OPCODE,
        };

        assert_eq!(align_up_16_u64(48), Ok(48));
        assert_eq!(align_up_16_u64(49), Ok(64));
        assert_eq!(align_up_16_u64(u64::MAX), Err(NstoCoreError::LayoutOverflow));

        // Build a minimal 2-entry x86-64 NSTO buffer (dep_count = 0, entry_count = 2)
        // table_end = 48 + 0 + 128 = 176 (16B aligned). tramp_end = 16.
        // body 0 at 16 (len 4), 12 bytes INT3 gap, body 1 at 32 (len 5), 0 tail -> code_len = 37.
        let mut buf = [0u8; 176 + 37];
        buf[0..8].copy_from_slice(&NSTO_MAGIC);
        buf[8..12].copy_from_slice(&NSTO_VERSION.to_le_bytes());
        buf[12..16].copy_from_slice(&0u32.to_le_bytes());
        buf[16..20].copy_from_slice(&NSTO_ISA_X86_64_BASELINE.to_le_bytes());
        buf[20..24].copy_from_slice(&2u32.to_le_bytes());
        buf[24..28].copy_from_slice(&0u32.to_le_bytes());
        buf[28..32].copy_from_slice(&NSTO_TRAMPOLINE_STRIDE.to_le_bytes());
        buf[32..40].copy_from_slice(&176u64.to_le_bytes());
        buf[40..48].copy_from_slice(&37u64.to_le_bytes());

        // Entry 0 at 48
        buf[48..56].copy_from_slice(&1u64.to_le_bytes());
        buf[48 + 32..48 + 36].copy_from_slice(&0u32.to_le_bytes());
        buf[48 + 36..48 + 40].copy_from_slice(&16u32.to_le_bytes());
        buf[48 + 40..48 + 44].copy_from_slice(&4u32.to_le_bytes());
        buf[48 + 44..48 + 48].copy_from_slice(&128u32.to_le_bytes());
        buf[48 + 48..48 + 56].copy_from_slice(&0b0111u64.to_le_bytes());

        // Entry 1 at 112
        buf[112..120].copy_from_slice(&2u64.to_le_bytes());
        buf[112 + 32..112 + 36].copy_from_slice(&1u32.to_le_bytes());
        buf[112 + 36..112 + 40].copy_from_slice(&32u32.to_le_bytes());
        buf[112 + 40..112 + 44].copy_from_slice(&5u32.to_le_bytes());
        buf[112 + 44..112 + 48].copy_from_slice(&64u32.to_le_bytes());
        buf[112 + 48..112 + 56].copy_from_slice(&0b0011u64.to_le_bytes());

        // Code image at 176:
        // Slot 0 (off 0): jmp rel32 to 16 => rel32 = 16 - 5 = 11
        buf[176] = NSTO_X86_JMP_REL32_OPCODE;
        buf[177..181].copy_from_slice(&11u32.to_le_bytes());
        buf[181..184].copy_from_slice(&[NSTO_X86_INT3; 3]);
        // Slot 1 (off 8): jmp rel32 to 32 => rel32 = 32 - 13 = 19
        buf[184] = NSTO_X86_JMP_REL32_OPCODE;
        buf[185..189].copy_from_slice(&19u32.to_le_bytes());
        buf[189..192].copy_from_slice(&[NSTO_X86_INT3; 3]);
        // Body 0 [16..20), gap [20..32) = INT3, Body 1 [32..37)
        buf[176 + 16..176 + 20].copy_from_slice(&[0x8D, 0x04, 0x37, 0xC3]);
        buf[176 + 20..176 + 32].fill(NSTO_X86_INT3);
        buf[176 + 32..176 + 37].copy_from_slice(&[0x89, 0xF8, 0x29, 0xF0, 0xC3]);

        let hdr = parse_nsto_header(&buf).expect("valid NSTO header");
        assert_eq!(hdr.entry_count, 2);
        assert_eq!(hdr.table_end, 176);
        assert_eq!(hdr.trampoline_end, 16);
        assert!(validate_nsto_layout_bounds(2, 0, 176, 37, (176 + 37) as u64).is_ok());

        let e0 = parse_nsto_entry_record(&buf, NSTO_HEADER_BYTES).expect("e0");
        let e1 = parse_nsto_entry_record(&buf, NSTO_HEADER_BYTES + 64).expect("e1");
        assert_eq!(
            validate_nsto_entry_record(e0, 0, 16, 37, NSTO_ISA_X86_64_BASELINE, 16),
            Ok(20)
        );
        let entries = [e0, e1];
        assert_eq!(
            validate_nsto_entry_table(&entries, 16, 37, NSTO_ISA_X86_64_BASELINE),
            Ok(37)
        );
        assert_eq!(validate_nsto_contract_ids_unique(&entries), Ok(()));
        let code = &buf[176..];
        assert_eq!(validate_x86_trampoline_jmp_rel32(code, 0, 16, 2), Ok(11));
        assert_eq!(validate_x86_trampoline_jmp_rel32(code, 1, 32, 2), Ok(19));
        assert_eq!(validate_nsto_trampolines(code, &entries, NSTO_ISA_X86_64_BASELINE), Ok(()));
        assert_eq!(validate_nsto_code_gaps(code, &entries, NSTO_ISA_X86_64_BASELINE), Ok(()));

        // AArch64 trampoline + gap verification
        let mut a64_code = [0u8; 24];
        // Slot 0 -> body_offset 16 (delta = 16 -> imm26 = 4)
        a64_code[0..4].copy_from_slice(&(NSTO_A64_B_OPCODE_VAL | 4u32).to_le_bytes());
        a64_code[4..8].copy_from_slice(&NSTO_A64_BRK0.to_le_bytes());
        // Leading gap [8..16) = 2x NOP
        a64_code[8..12].copy_from_slice(&NSTO_A64_NOP.to_le_bytes());
        a64_code[12..16].copy_from_slice(&NSTO_A64_NOP.to_le_bytes());
        // Body [16..24)
        a64_code[16..24].copy_from_slice(&[0x00, 0x00, 0x01, 0x0B, 0xC0, 0x03, 0x5F, 0xD6]);
        assert_eq!(validate_a64_trampoline_b_imm26(&a64_code, 0, 16, 1), Ok(4));
        let a64_e = [NstoEntryRecord {
            contract_id: ContractId256 { w0: 9, w1: 0, w2: 0, w3: 0 },
            slot_index: 0,
            body_offset: 16,
            body_len: 8,
            stack_bound_bytes: 32,
            cap_mask: 1,
            reserved: 0,
        }];
        assert_eq!(
            validate_nsto_entry_table(&a64_e, 8, 24, NSTO_ISA_AARCH64_NEON),
            Ok(24)
        );
        assert_eq!(validate_nsto_code_gaps(&a64_code, &a64_e, NSTO_ISA_AARCH64_NEON), Ok(()));

        // Base table W^X disjointness & slot resolution
        let regions = [
            NstoBaseRegion { base_addr: 0x10_0000, code_len: 37, entry_count: 2 },
            NstoBaseRegion { base_addr: 0x10_1000, code_len: 24, entry_count: 1 },
        ];
        assert_eq!(validate_base_table_disjoint_wx(&regions), Ok(()));
        assert_eq!(resolve_base_table_slot_addr(&regions, 0, 1), Ok(0x10_0008));
        assert_eq!(
            resolve_base_table_slot_addr(&regions, 0, 2),
            Err(NstoCoreError::InvalidEntrySlotIndex)
        );
        let overlap_regions = [
            NstoBaseRegion { base_addr: 0x10_0000, code_len: 5000, entry_count: 2 },
            NstoBaseRegion { base_addr: 0x10_1000, code_len: 24, entry_count: 1 },
        ];
        assert_eq!(
            validate_base_table_disjoint_wx(&overlap_regions),
            Err(NstoCoreError::BaseRegionsOverlap)
        );

        // Hot-swap monotone subsumption with shifted body_offset + tightened caps/stack
        let upgraded = [
            NstoEntryRecord {
                contract_id: e0.contract_id,
                slot_index: 0,
                body_offset: 96,
                body_len: 12,
                stack_bound_bytes: 64,
                cap_mask: 0b0011,
                reserved: 0,
            },
            NstoEntryRecord {
                contract_id: e1.contract_id,
                slot_index: 1,
                body_offset: 112,
                body_len: 12,
                stack_bound_bytes: 64,
                cap_mask: 0b0001,
                reserved: 0,
            },
            NstoEntryRecord {
                contract_id: ContractId256 { w0: 3, w1: 0, w2: 0, w3: 0 },
                slot_index: 2,
                body_offset: 128,
                body_len: 8,
                stack_bound_bytes: 32,
                cap_mask: 0b0001,
                reserved: 0,
            },
        ];
        assert_eq!(check_nsto_hotswap_subsumption(&upgraded, &entries), Ok(()));
        // Reject cap escalation, stack widening, contract mismatch, entry count shrink, > max entries
        let bad_cap = [
            NstoEntryRecord {
                contract_id: e0.contract_id,
                slot_index: 0,
                body_offset: 96,
                body_len: 12,
                stack_bound_bytes: 64,
                cap_mask: 0b1111,
                reserved: 0,
            },
            e1,
        ];
        assert_eq!(
            check_nsto_hotswap_subsumption(&bad_cap, &entries),
            Err(NstoCoreError::HotswapCapEscalation)
        );
        assert_eq!(
            validate_nsto_layout_bounds(NSTO_MAX_ENTRIES + 1, 0, 0, 0, 0),
            Err(NstoCoreError::EntryCountExceedsMax)
        );
    }

    #[test]
    fn linear_ring_positional_ownership_and_invalid_state_fail_closed() {
        let mut st = LinearRingState {
            cap: 16,
            mask: 15,
            prod_idx: 2,
            cons_idx: 0,
        };
        let prod_desc = RingDescriptor {
            owner: SlotOwner::Producer,
            arena_id: 0,
            byte_len: 0,
            seq: 0,
        };
        let cons_desc = RingDescriptor {
            owner: SlotOwner::Consumer,
            arena_id: 0,
            byte_len: 64,
            seq: 1,
        };
        // Valid positional ownership: slots 0, 1 are Consumer; slots 2..16 are Producer.
        let mut good = [prod_desc; 16];
        good[0] = cons_desc;
        good[1] = cons_desc;
        assert_eq!(validate_ring_ownership(&st, &good), Ok(()));

        // [P2-12] Same counts (2 Consumer, 14 Producer) but swapped into wrong positions -> OwnershipCorrupted!
        let mut swapped = [prod_desc; 16];
        swapped[2] = cons_desc;
        swapped[3] = cons_desc;
        assert_eq!(
            validate_ring_ownership(&st, &swapped),
            Err(LinearRingError::OwnershipCorrupted)
        );

        // [P2-12] Runtime fail-closed on invalid ring state or mismatched slice (no panic when Verus requires erased).
        let mut bad_st = LinearRingState {
            cap: 3,
            mask: 2,
            prod_idx: 0,
            cons_idx: 0,
        };
        let mut slots3 = [prod_desc; 3];
        assert_eq!(
            ring_try_produce(&mut bad_st, &mut slots3, 0, 64),
            Err(LinearRingError::InvalidCapacity)
        );
        assert_eq!(
            ring_try_consume(&mut bad_st, &mut slots3),
            Err(LinearRingError::InvalidCapacity)
        );
        let mut short_slots = [prod_desc; 2];
        assert_eq!(
            ring_try_produce(&mut st, &mut short_slots, 0, 64),
            Err(LinearRingError::InvalidCapacity)
        );
        assert_eq!(
            ring_try_consume(&mut st, &mut short_slots),
            Err(LinearRingError::InvalidCapacity)
        );
    }

    #[test]
    fn cap_arena_unknown_flags_wx_revoke_and_scheme_consistency() {
        use crate::cap_arena::{revoke_cap_handle, validate_cap_and_scheme_consistency};

        // [P2-13] Reject unknown arena flags above ARENA_FLAG_ALL.
        let bad_flag_arena = ArenaDescriptor {
            base: 0x10_0000,
            len: PAGE_SIZE_4K,
            owner_sip: 1,
            flags: ARENA_FLAG_READ | 0x8,
        };
        assert_eq!(
            validate_arena_table_disjoint(&[bad_flag_arena]),
            Err(CapArenaError::InvalidArenaFlags)
        );

        // [P2-13] Reject simultaneous CAP_RIGHT_WRITE | CAP_RIGHT_EXEC in attenuated output.
        assert_eq!(
            attenuate_rights(
                CAP_RIGHT_WRITE | CAP_RIGHT_EXEC,
                CAP_RIGHT_WRITE | CAP_RIGHT_EXEC
            ),
            Err(CapArenaError::CapWxViolation)
        );
        let mut caps = [
            CapEntry {
                active: true,
                gen: 1,
                owner_sip: 5,
                arena_id: 0,
                rights: CAP_RIGHT_READ | CAP_RIGHT_SCHEME_BIND,
            },
            CapEntry {
                active: true,
                gen: 2,
                owner_sip: 6,
                arena_id: 1,
                rights: CAP_RIGHT_WRITE | CAP_RIGHT_EXEC,
            },
        ];
        assert_eq!(
            lookup_cap_handle(
                &caps,
                CapHandle {
                    slot: 1,
                    gen: 2,
                    rights: CAP_RIGHT_READ
                },
                6,
                CAP_RIGHT_READ
            ),
            Err(CapArenaError::CapWxViolation)
        );

        // [P2-13] validate_cap_and_scheme_consistency positive + negative controls.
        let good_schemes = [SchemeBinding {
            active: true,
            scheme: SchemeKind::Fs,
            provider_sip: 5,
            cap_slot: 0,
        }];
        assert_eq!(validate_cap_and_scheme_consistency(&caps, &good_schemes), Ok(()));
        // Wrong owner
        assert_eq!(
            validate_cap_and_scheme_consistency(
                &caps,
                &[SchemeBinding {
                    active: true,
                    scheme: SchemeKind::Fs,
                    provider_sip: 99,
                    cap_slot: 0,
                }]
            ),
            Err(CapArenaError::NotArenaOwner)
        );
        // Out-of-bounds cap_slot
        assert_eq!(
            validate_cap_and_scheme_consistency(
                &caps,
                &[SchemeBinding {
                    active: true,
                    scheme: SchemeKind::Fs,
                    provider_sip: 5,
                    cap_slot: 9,
                }]
            ),
            Err(CapArenaError::InvalidCapSlot)
        );
        // W^X violation on bound slot
        assert_eq!(
            validate_cap_and_scheme_consistency(
                &caps,
                &[SchemeBinding {
                    active: true,
                    scheme: SchemeKind::Fs,
                    provider_sip: 6,
                    cap_slot: 1,
                }]
            ),
            Err(CapArenaError::CapWxViolation)
        );

        // [P2-13] revoke_cap_handle clears active, increments gen, and invalidates scheme binding.
        let h0 = CapHandle {
            slot: 0,
            gen: 1,
            rights: CAP_RIGHT_READ | CAP_RIGHT_SCHEME_BIND,
        };
        assert_eq!(revoke_cap_handle(&mut caps, h0, 99), Err(CapArenaError::NotArenaOwner));
        assert_eq!(revoke_cap_handle(&mut caps, h0, 5), Ok(2));
        assert!(!caps[0].active);
        assert_eq!(caps[0].gen, 2);
        assert_eq!(
            lookup_cap_handle(&caps, h0, 5, CAP_RIGHT_READ),
            Err(CapArenaError::InactiveCap)
        );
        assert_eq!(
            validate_cap_and_scheme_consistency(&caps, &good_schemes),
            Err(CapArenaError::InactiveCap)
        );
    }

    #[test]
    fn store_link_core_page_rounding_wraparound_and_runtime_fail_closed() {
        use crate::store_link_core::{
            resolve_base_table_slot_addr, validate_base_region, validate_nsto_code_gaps,
            ContractId256, NstoBaseRegion, NstoCoreError, NstoEntryRecord, NSTO_ISA_X86_64_BASELINE,
        };

        // [P2-11] 4 KiB page-rounding wraparound: base_addr + code_len fits in u64,
        // but base_addr + align_up_4k(code_len) wraps u64::MAX!
        let wrap_base = NstoBaseRegion {
            base_addr: u64::MAX - 4095,
            code_len: 16,
            entry_count: 1,
        };
        assert_eq!(
            validate_base_region(wrap_base),
            Err(NstoCoreError::BaseRegionOverflow)
        );
        // Also fails closed at runtime in resolve_base_table_slot_addr on slot address overflow!
        let overflow_slot_base = NstoBaseRegion {
            base_addr: u64::MAX - 4,
            code_len: 16,
            entry_count: 1,
        };
        assert_eq!(
            resolve_base_table_slot_addr(&[overflow_slot_base], 0, 0),
            Err(NstoCoreError::SlotAddressOverflow)
        );

        // [P2-11] validate_nsto_code_gaps fails closed at runtime on invalid ISA / empty entries / OOB.
        let e = NstoEntryRecord {
            contract_id: ContractId256 { w0: 1, w1: 0, w2: 0, w3: 0 },
            slot_index: 0,
            body_offset: 16,
            body_len: 4,
            stack_bound_bytes: 64,
            cap_mask: 0,
            reserved: 0,
        };
        let code = [0x90u8; 32];
        assert_eq!(
            validate_nsto_code_gaps(&code, &[], NSTO_ISA_X86_64_BASELINE),
            Err(NstoCoreError::ZeroEntries)
        );
        assert_eq!(
            validate_nsto_code_gaps(&code, &[e], 0xFF),
            Err(NstoCoreError::UnsupportedIsa)
        );
        let oob_entry = NstoEntryRecord { body_offset: 32, ..e };
        assert_eq!(
            validate_nsto_code_gaps(&code, &[oob_entry], NSTO_ISA_X86_64_BASELINE),
            Err(NstoCoreError::BodyOutOfBounds)
        );
    }

    #[test]
    fn wx_hotswap_core_forged_slot_geometry_rejected_on_seal_flush_and_exec() {
        use crate::wx_hotswap_core::{
            wx_begin_stage, wx_can_execute, wx_mark_tlb_flushed, wx_seal_rx_after_verify,
            PagePermState, WxHotswapError,
        };

        // [P2-14] WxPageSlot fields are private (raw struct literal forgery is a compile error);
        // invalid geometries are rejected fail-closed at wx_begin_stage and getters match state.
        assert_eq!(
            wx_begin_stage(0x10_0001, 1, 64, 1),
            Err(WxHotswapError::UnalignedBaseVaddr)
        );
        assert_eq!(
            wx_begin_stage(0x10_0000, 0, 64, 1),
            Err(WxHotswapError::ZeroPages)
        );
        let staged = wx_begin_stage(0x10_0000, 1, 64, 1).expect("valid stage");
        assert_eq!(staged.base_vaddr(), 0x10_0000);
        assert_eq!(staged.num_pages(), 1);
        assert_eq!(staged.code_len(), 64);
        assert_eq!(staged.generation(), 1);
        assert_eq!(staged.perm(), PagePermState::RwNx);
        assert!(!staged.admission_verified());
        assert!(!staged.bytes_hash_matched());
        assert!(!staged.tlb_flushed());
        let sealed = wx_seal_rx_after_verify(staged, true, true).expect("seal");
        assert_eq!(sealed.perm(), PagePermState::RxClean);
        assert!(!sealed.tlb_flushed());
        let flushed = wx_mark_tlb_flushed(sealed).expect("flush");
        assert!(flushed.tlb_flushed());
        assert_eq!(wx_can_execute(flushed), Ok(()));
    }

    #[test]
    fn admission_core_full_witness_leakage_coherence() {
        use crate::admission_core::{check_witness_leakage_coherence_full, AdmissionCoreError};

        // [P2-17] Full witness leakage coherence enforces observer, rank, AND declassification.
        assert_eq!(
            check_witness_leakage_coherence_full(1, 2, false, true, 1, 2, false, true, 1, 2, false),
            Ok(())
        );
        // Witness observer mismatch -> LeakageObserverMismatch
        assert_eq!(
            check_witness_leakage_coherence_full(1, 2, false, true, 2, 2, false, true, 1, 2, false),
            Err(AdmissionCoreError::LeakageObserverMismatch)
        );
        // Witness rank weakening (witness_rank=3 > nested_rank=2) -> LeakagePolicyWeakened
        assert_eq!(
            check_witness_leakage_coherence_full(1, 2, false, true, 1, 3, false, true, 1, 2, false),
            Err(AdmissionCoreError::LeakagePolicyWeakened)
        );
        // Witness declassification escalation (nested allows declass, witness does not) -> LeakageDeclassificationEscalation
        assert_eq!(
            check_witness_leakage_coherence_full(1, 2, true, true, 1, 2, false, true, 1, 2, true),
            Err(AdmissionCoreError::LeakageDeclassificationEscalation)
        );
        // Callee contract declassification escalation -> LeakageDeclassificationEscalation
        assert_eq!(
            check_witness_leakage_coherence_full(1, 2, true, true, 1, 2, true, true, 1, 2, false),
            Err(AdmissionCoreError::LeakageDeclassificationEscalation)
        );
    }

    #[test]
    fn elf64_loader_rejects_header_phoff_overlap_and_zero_len_query() {
        use crate::elf64_loader::{
            find_containing_pt_load, parse_elf64_header, ElfCoreError, PtLoadEntry,
            ELF64_EHDR_SIZE, ELF64_PHENTSIZE, PF_R, PF_W, PF_X,
        };

        // [P3-6] Reject e_phoff < 64 when e_phnum > 0 (overlapping ELF64 header).
        let mut buf = [0u8; 128];
        buf[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
        buf[4] = 2; // ELFCLASS64
        buf[5] = 1; // ELFDATA2LSB
        buf[6] = 1; // EV_CURRENT
        buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
        buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
        buf[20..24].copy_from_slice(&1u32.to_le_bytes());
        buf[32..40].copy_from_slice(&32u64.to_le_bytes()); // e_phoff = 32 < 64!
        buf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        buf[54..56].copy_from_slice(&(ELF64_PHENTSIZE as u16).to_le_bytes());
        buf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum = 1
        assert_eq!(
            parse_elf64_header(&buf),
            Err(ElfCoreError::PhdrTableOutOfBounds)
        );

        // [P3-6] find_containing_pt_load rejects len == 0 at runtime.
        let segs = [PtLoadEntry {
            p_flags: PF_R | PF_X,
            p_offset: 0x1000,
            p_vaddr: 0x20_0000,
            p_paddr: 0x20_0000,
            p_filesz: 0x1000,
            p_memsz: 0x1000,
        }];
        assert_eq!(
            find_containing_pt_load(&segs, 0x20_0000, 0, PF_R | PF_X, PF_W),
            Err(ElfCoreError::VaddrNotContained)
        );
    }

    #[test]
    fn nld1_rejects_excessive_base_decl_count() {
        use crate::nld1_nfat_core::{
            parse_and_validate_nld1_header, validate_nld1_base_decl_count, Nld1CoreError,
            ValidatedNld1HeaderEnvelope, MAX_NLD1_BASE_DECLS, NLD1_HEADER_BYTES, NLD1_MAGIC,
            NLD1_VERSION,
        };

        // [P3-7] Reject base_decl_count > MAX_NLD1_BASE_DECLS.
        let bad_hdr = ValidatedNld1HeaderEnvelope {
            version: NLD1_VERSION,
            flags: 0,
            base_decl_count: MAX_NLD1_BASE_DECLS + 1,
            delta_decl_count: 1,
            string_table_len: 8,
            name_table_len: 8,
            level_table_len: 8,
            expr_table_len: 8,
            payload_off: NLD1_HEADER_BYTES,
            payload_len: 16,
            total_len: NLD1_HEADER_BYTES + 16,
        };
        assert_eq!(
            validate_nld1_base_decl_count(bad_hdr),
            Err(Nld1CoreError::DeclCountExceedsMax)
        );

        let mut bytes = [0u8; NLD1_HEADER_BYTES + 16];
        bytes[0..4].copy_from_slice(&NLD1_MAGIC);
        bytes[4..6].copy_from_slice(&NLD1_VERSION.to_le_bytes());
        bytes[6..8].copy_from_slice(&0u16.to_le_bytes());
        bytes[40..44].copy_from_slice(&(MAX_NLD1_BASE_DECLS + 1).to_le_bytes());
        bytes[44..48].copy_from_slice(&1u32.to_le_bytes());
        assert_eq!(
            parse_and_validate_nld1_header(&bytes, bytes.len()),
            Err(Nld1CoreError::DeclCountExceedsMax)
        );
    }

    #[test]
    fn hss_state_core_monotonic_anti_reuse_journal_and_child_cache() {
        use crate::hss_state_core::{
            advance_hss_leaf_cursor, validate_hss_leaf_cursor, verify_child_cache_matches_l0,
            verify_journal_matches_cursor, HssLeafCursor, HssStateError,
        };

        let mut cur = HssLeafCursor {
            level0_q: 0,
            level1_q: 0,
            total_signatures_issued: 0,
        };
        let max_leaves = 4u32;
        assert_eq!(validate_hss_leaf_cursor(cur, max_leaves), Ok(()));
        assert_eq!(
            validate_hss_leaf_cursor(cur, 0),
            Err(HssStateError::InvalidMaxLeaves)
        );

        for step in 0u64..16 {
            let next = advance_hss_leaf_cursor(cur, max_leaves).expect("valid advance");
            assert_eq!(next.total_signatures_issued, step + 1);
            assert!((next.level0_q, next.level1_q) > (cur.level0_q, cur.level1_q));
            assert_eq!(
                u64::from(next.level0_q) * u64::from(max_leaves) + u64::from(next.level1_q),
                next.total_signatures_issued
            );
            assert_eq!(verify_journal_matches_cursor(next, next, max_leaves), Ok(()));
            assert_eq!(
                verify_journal_matches_cursor(cur, next, max_leaves),
                Err(HssStateError::RollbackDetected)
            );
            assert_eq!(
                verify_journal_matches_cursor(next, cur, max_leaves),
                Err(HssStateError::JournalDisagreement)
            );
            cur = next;
        }
        assert_eq!(cur.level0_q, 4);
        assert_eq!(cur.level1_q, 0);
        assert_eq!(cur.total_signatures_issued, 16);
        assert_eq!(
            advance_hss_leaf_cursor(cur, max_leaves),
            Err(HssStateError::KeyExhausted)
        );
        assert_eq!(
            validate_hss_leaf_cursor(
                HssLeafCursor {
                    level0_q: 1,
                    level1_q: 2,
                    total_signatures_issued: 5,
                },
                max_leaves
            ),
            Err(HssStateError::CounterInvariantViolated)
        );
        assert_eq!(
            validate_hss_leaf_cursor(
                HssLeafCursor {
                    level0_q: 1,
                    level1_q: 4,
                    total_signatures_issued: 8,
                },
                max_leaves
            ),
            Err(HssStateError::Level1OutOfRange)
        );

        assert_eq!(verify_child_cache_matches_l0(3, 3, 3), Ok(()));
        assert_eq!(
            verify_child_cache_matches_l0(2, 3, 3),
            Err(HssStateError::ChildCacheMismatch)
        );
        assert_eq!(
            verify_child_cache_matches_l0(3, 2, 3),
            Err(HssStateError::ChildCacheMismatch)
        );
    }

    #[test]
    fn egress_core_path_normalization_sensitive_paths_and_url_authority() {
        use crate::egress_core::{
            classify_sensitive_normalized_path, has_url_authority_at_sign,
            is_sensitive_normalized_path, normalize_posix_path_segments, EgressCoreError,
            SensitivePathRule,
        };

        let mut buf = [0u8; 128];
        let n = normalize_posix_path_segments(b"/etc/foo/.././shadow", &mut buf)
            .expect("normalize ok");
        assert_eq!(&buf[..n], b"/etc/shadow");
        assert!(is_sensitive_normalized_path(&buf[..n]));
        assert_eq!(
            classify_sensitive_normalized_path(&buf[..n]),
            Some(SensitivePathRule::EtcShadow)
        );

        let n2 = normalize_posix_path_segments(b"//var//run/./secrets/a/../", &mut buf)
            .expect("normalize trailing slash");
        assert_eq!(&buf[..n2], b"/var/run/secrets/");
        assert_eq!(
            classify_sensitive_normalized_path(&buf[..n2]),
            Some(SensitivePathRule::VarRunSecrets)
        );

        let n3 = normalize_posix_path_segments(b"/../../../..", &mut buf).expect("root clamp");
        assert_eq!(&buf[..n3], b"/");
        assert!(!is_sensitive_normalized_path(&buf[..n3]));

        assert_eq!(
            normalize_posix_path_segments(b"relative/path", &mut buf),
            Err(EgressCoreError::NotAbsolutePath)
        );
        assert_eq!(
            normalize_posix_path_segments(b"/etc/shadow", &mut [0u8; 4]),
            Err(EgressCoreError::OutputBufferTooSmall)
        );

        assert_eq!(
            classify_sensitive_normalized_path(b"cat /proc/42/environ"),
            Some(SensitivePathRule::ProcPidEnviron)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"cat /proc/thread-self/cmdline"),
            Some(SensitivePathRule::ProcPidCmdline)
        );
        assert!(!is_sensitive_normalized_path(b"/proc/42/environment"));
        assert!(!is_sensitive_normalized_path(b"/tmp/safe/file.txt"));

        // [P2-20] Unconditionally catches :pass@host, token@host, user:pass@host
        assert!(has_url_authority_at_sign(b"https://:pass@host/api"));
        assert!(has_url_authority_at_sign(b"https://token@host"));
        assert!(has_url_authority_at_sign(b"https://user:pass@host:8443/x"));
        assert!(has_url_authority_at_sign(b"ok https://good.example/x bad https://:secret@evil.example/y"));
        assert!(!has_url_authority_at_sign(b"https://example.com/user@host"));
        assert!(!has_url_authority_at_sign(b"https://example.com/?email=alice@example.com"));
        assert!(!has_url_authority_at_sign(b"alice@example.com"));

        // [R2-P2-4] Trailing-slash-optional directory rules, /proc/<pid>/task/<tid>/,
        // backslash & tab/control URL credentials, and U+00AD / invisible confusables.
        assert_eq!(
            classify_sensitive_normalized_path(b"/root"),
            Some(SensitivePathRule::RootDir)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"ls /.ssh"),
            Some(SensitivePathRule::SshDir)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"/.aws"),
            Some(SensitivePathRule::AwsDir)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"/.gnupg"),
            Some(SensitivePathRule::GnupgDir)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"/home"),
            Some(SensitivePathRule::HomeDir)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"/users"),
            Some(SensitivePathRule::UsersDir)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"/var/run/secrets"),
            Some(SensitivePathRule::VarRunSecrets)
        );
        assert!(!is_sensitive_normalized_path(b"/rootkit"));
        assert!(!is_sensitive_normalized_path(b"/homepage"));
        assert!(!is_sensitive_normalized_path(b"/userspace"));

        assert_eq!(
            classify_sensitive_normalized_path(b"/proc/42/task/43/environ"),
            Some(SensitivePathRule::ProcPidEnviron)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"/proc/self/task/1/cmdline"),
            Some(SensitivePathRule::ProcPidCmdline)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"/proc/1/task/99/maps"),
            Some(SensitivePathRule::ProcPidMaps)
        );
        assert_eq!(
            classify_sensitive_normalized_path(b"/proc/thread-self/task/7/mem"),
            Some(SensitivePathRule::ProcPidMem)
        );
        assert!(!is_sensitive_normalized_path(b"/proc/42/task/43/environment"));

        assert!(has_url_authority_at_sign(b"https:\\\\user:pass@host/path"));
        assert!(has_url_authority_at_sign(b"https:\\/user:pass@host"));
        assert!(has_url_authority_at_sign(b"https:/\\user:pass@host"));
        assert!(has_url_authority_at_sign(b"https://user\t:pass@host/api"));
        assert!(has_url_authority_at_sign(b"https://user\r\n:pass@host/api"));
        assert!(has_url_authority_at_sign(b"https://user\x01:pass@host/api"));
        assert!(!has_url_authority_at_sign(b"https://example.com\\user@host"));

        use crate::egress_core::{
            invisible_utf8_confusable_len_at, strip_invisible_utf8_confusables,
        };
        let shy_path = "/etc/sh\u{00AD}adow";
        assert_eq!(invisible_utf8_confusable_len_at(shy_path.as_bytes(), 7), 2);
        let mut clean_buf = [0u8; 128];
        let clean_len = strip_invisible_utf8_confusables(shy_path.as_bytes(), &mut clean_buf)
            .expect("strip soft hyphen");
        assert_eq!(&clean_buf[..clean_len], b"/etc/shadow");
        assert!(is_sensitive_normalized_path(&clean_buf[..clean_len]));

        let invis_url = "https://us\u{200B}er\u{202E}\u{2060}\u{FEFF}:pass@host";
        let url_len = strip_invisible_utf8_confusables(invis_url.as_bytes(), &mut clean_buf)
            .expect("strip invisible confusables");
        assert_eq!(&clean_buf[..url_len], b"https://user:pass@host");
        assert!(has_url_authority_at_sign(&clean_buf[..url_len]));
    }

    #[test]
    fn dossier_gate_core_mutation_kill_and_sparse_grade_subsumption() {
        use crate::dossier_gate_core::{
            check_mutation_kill_gate, check_sparse_grade_subsumption, DossierGateError,
            FloatPrecisionMode, SparseGradeProfile,
        };

        assert_eq!(check_mutation_kill_gate(3, 3, 0, &[true, true, true]), Ok(()));
        assert_eq!(
            check_mutation_kill_gate(0, 0, 0, &[]),
            Err(DossierGateError::EmptyMutationResults)
        );
        assert_eq!(
            check_mutation_kill_gate(2, 1, 1, &[true, false]),
            Err(DossierGateError::NonZeroSurvivedCount)
        );
        assert_eq!(
            check_mutation_kill_gate(2, 2, 0, &[true, false]),
            Err(DossierGateError::MutantSurvived)
        );
        assert_eq!(
            check_mutation_kill_gate(3, 2, 0, &[true, true]),
            Err(DossierGateError::DeclaredTotalMismatch)
        );
        assert_eq!(
            check_mutation_kill_gate(2, 1, 0, &[true, true]),
            Err(DossierGateError::DeclaredKilledMismatch)
        );

        let old_g = SparseGradeProfile {
            max_steps: Some(1000),
            exact_cycles_wcet: None,
            initiation_interval_cycles: None,
            lut_budget: Some(500),
            bram_bytes: None,
            max_heap_alloc_bytes: Some(0),
            max_scratch_bytes: Some(4096),
            float_mode: Some(FloatPrecisionMode::Approx),
        };
        let mid_g = SparseGradeProfile {
            max_steps: Some(800),
            exact_cycles_wcet: Some(400),
            initiation_interval_cycles: None,
            lut_budget: Some(400),
            bram_bytes: Some(1024),
            max_heap_alloc_bytes: Some(0),
            max_scratch_bytes: Some(2048),
            float_mode: Some(FloatPrecisionMode::Exact),
        };
        let new_g = SparseGradeProfile {
            max_steps: Some(500),
            exact_cycles_wcet: Some(300),
            initiation_interval_cycles: Some(1),
            lut_budget: Some(300),
            bram_bytes: Some(512),
            max_heap_alloc_bytes: Some(0),
            max_scratch_bytes: Some(1024),
            float_mode: Some(FloatPrecisionMode::Exact),
        };
        assert_eq!(check_sparse_grade_subsumption(&old_g, &old_g), Ok(()));
        assert_eq!(check_sparse_grade_subsumption(&old_g, &mid_g), Ok(()));
        assert_eq!(check_sparse_grade_subsumption(&mid_g, &new_g), Ok(()));
        assert_eq!(check_sparse_grade_subsumption(&old_g, &new_g), Ok(()));

        // Fail closed on missing required grade, escalated upper bound, or weakened float mode
        let missing_steps = SparseGradeProfile {
            max_steps: None,
            exact_cycles_wcet: mid_g.exact_cycles_wcet,
            initiation_interval_cycles: mid_g.initiation_interval_cycles,
            lut_budget: mid_g.lut_budget,
            bram_bytes: mid_g.bram_bytes,
            max_heap_alloc_bytes: mid_g.max_heap_alloc_bytes,
            max_scratch_bytes: mid_g.max_scratch_bytes,
            float_mode: mid_g.float_mode,
        };
        assert_eq!(
            check_sparse_grade_subsumption(&old_g, &missing_steps),
            Err(DossierGateError::MissingRequiredGrade)
        );
        let escalated_steps = SparseGradeProfile {
            max_steps: Some(1001),
            exact_cycles_wcet: mid_g.exact_cycles_wcet,
            initiation_interval_cycles: mid_g.initiation_interval_cycles,
            lut_budget: mid_g.lut_budget,
            bram_bytes: mid_g.bram_bytes,
            max_heap_alloc_bytes: mid_g.max_heap_alloc_bytes,
            max_scratch_bytes: mid_g.max_scratch_bytes,
            float_mode: mid_g.float_mode,
        };
        assert_eq!(
            check_sparse_grade_subsumption(&old_g, &escalated_steps),
            Err(DossierGateError::GradeBoundExceeded)
        );
        assert_eq!(
            check_sparse_grade_subsumption(&mid_g, &old_g),
            Err(DossierGateError::GradeBoundExceeded)
        );
        let weakened_float = SparseGradeProfile {
            max_steps: new_g.max_steps,
            exact_cycles_wcet: new_g.exact_cycles_wcet,
            initiation_interval_cycles: new_g.initiation_interval_cycles,
            lut_budget: new_g.lut_budget,
            bram_bytes: new_g.bram_bytes,
            max_heap_alloc_bytes: new_g.max_heap_alloc_bytes,
            max_scratch_bytes: new_g.max_scratch_bytes,
            float_mode: Some(FloatPrecisionMode::Approx),
        };
        assert_eq!(
            check_sparse_grade_subsumption(&mid_g, &weakened_float),
            Err(DossierGateError::FloatPrecisionWeakened)
        );
    }

    #[test]
    fn canonical_encode_core_roundtrip_and_pair_injectivity() {
        use crate::canonical_encode_core::{
            decode_lp_frame, encode_lp_frame, encode_lp_pair, CanonicalEncodeError,
            LP_LEN_HEADER_BYTES,
        };

        let mut buf = [0u8; 64];
        let end = encode_lp_frame(b"noble-domain", &mut buf, 0).expect("encode frame");
        assert_eq!(end, LP_LEN_HEADER_BYTES + 12);
        let dec = decode_lp_frame(&buf[..end], 0).expect("decode frame");
        assert_eq!(&buf[dec.payload_start..dec.next_off], b"noble-domain");
        assert_eq!(dec.next_off, end);

        let mut pair1 = [0u8; 64];
        let mut pair2 = [0u8; 64];
        let end1 = encode_lp_pair(b"ab", b"c", &mut pair1, 0).expect("encode pair 1");
        let end2 = encode_lp_pair(b"a", b"bc", &mut pair2, 0).expect("encode pair 2");
        assert_ne!(&pair1[..end1], &pair2[..end2]);

        let f1 = decode_lp_frame(&pair1[..end1], 0).expect("dec a");
        let f2 = decode_lp_frame(&pair1[..end1], f1.next_off).expect("dec b");
        assert_eq!(&pair1[f1.payload_start..f1.next_off], b"ab");
        assert_eq!(&pair1[f2.payload_start..f2.next_off], b"c");
        assert_eq!(f2.next_off, end1);

        // Fail closed on truncated header, truncated payload, and undersized buffer (without mutation)
        assert_eq!(
            decode_lp_frame(&pair1[..3], 0),
            Err(CanonicalEncodeError::TruncatedLengthHeader)
        );
        assert_eq!(
            decode_lp_frame(&pair1[..5], 0),
            Err(CanonicalEncodeError::TruncatedPayload)
        );
        let mut small = [0xAAu8; 7];
        assert_eq!(
            encode_lp_pair(b"ab", b"c", &mut small, 0),
            Err(CanonicalEncodeError::BufferTooSmall)
        );
        assert_eq!(small, [0xAAu8; 7]);
    }

    #[test]
    fn boot_attest_core_rejects_in_guest_diagnostic_for_release_gate() {
        use crate::boot_attest_core::{
            attestation_satisfies_release_gate, BootAttestationGateError, PvhBootAttestation,
        };

        assert_eq!(
            attestation_satisfies_release_gate(PvhBootAttestation::HostPreBootVerified {
                pvh_pt_audit_passed: true,
                boot_image_blake3_verified: true,
            }),
            Ok(())
        );
        assert_eq!(
            attestation_satisfies_release_gate(PvhBootAttestation::HardwareRootAttested {
                hardware_quote_verified: true,
                pvh_pt_audit_passed: true,
            }),
            Ok(())
        );
        assert_eq!(
            attestation_satisfies_release_gate(PvhBootAttestation::HostPreBootVerified {
                pvh_pt_audit_passed: true,
                boot_image_blake3_verified: false,
            }),
            Err(BootAttestationGateError::IncompleteHostPreBootVerification)
        );
        assert_eq!(
            attestation_satisfies_release_gate(PvhBootAttestation::HardwareRootAttested {
                hardware_quote_verified: false,
                pvh_pt_audit_passed: true,
            }),
            Err(BootAttestationGateError::IncompleteHardwareAttestation)
        );
        // Even when guest self-reported RX hash matched, diagnostic self-measurement
        // MUST NEVER satisfy hardware/pre-boot release attestation!
        assert_eq!(
            attestation_satisfies_release_gate(PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
                guest_rx_hash_matched: true,
            }),
            Err(BootAttestationGateError::DiagnosticSelfMeasurementForbidden)
        );
        assert_eq!(
            attestation_satisfies_release_gate(PvhBootAttestation::InGuestSelfMeasuredDiagnostic {
                guest_rx_hash_matched: false,
            }),
            Err(BootAttestationGateError::DiagnosticSelfMeasurementForbidden)
        );
    }

    #[test]
    fn execd_slot_core_recovery_integrity_monotone_generation_and_budget_conservation() {
        use crate::execd_slot_core::{
            advance_slot_generation, normalize_in_flight_reservation, plan_in_flight_acquire,
            plan_in_flight_release, validate_slot_recovery_integrity,
            verify_slot_generation_monotone, InFlightBudgetError, SlotRecoveryDigestCheck,
            SlotRecoveryError,
        };

        let valid = SlotRecoveryDigestCheck {
            artifact_len: 4096,
            max_artifact_bytes: 16 * 1024 * 1024,
            declared_artifact_blake3: [0x11u8; 32],
            actual_artifact_blake3: [0x11u8; 32],
            layout_has_fragment_binding: false,
            declared_layout_binding_blake3: [0x22u8; 32],
            recomputed_no_frag_layout_blake3: [0x22u8; 32],
            declared_slot_receipt_blake3: [0x33u8; 32],
            recomputed_slot_receipt_blake3: [0x33u8; 32],
        };
        assert_eq!(validate_slot_recovery_integrity(&valid), Ok(()));

        // Fragment-bound layout MUST differ from no-fragment recomputation
        let frag_ok = SlotRecoveryDigestCheck {
            layout_has_fragment_binding: true,
            declared_layout_binding_blake3: [0x44u8; 32],
            ..valid
        };
        assert_eq!(validate_slot_recovery_integrity(&frag_ok), Ok(()));
        let frag_aliased = SlotRecoveryDigestCheck {
            layout_has_fragment_binding: true,
            ..valid
        };
        assert_eq!(
            validate_slot_recovery_integrity(&frag_aliased),
            Err(SlotRecoveryError::FragmentBindingIndistinguishable)
        );
        assert_eq!(
            validate_slot_recovery_integrity(&SlotRecoveryDigestCheck {
                declared_slot_receipt_blake3: [0x99u8; 32],
                ..valid
            }),
            Err(SlotRecoveryError::SlotReceiptMismatch)
        );
        assert_eq!(
            validate_slot_recovery_integrity(&SlotRecoveryDigestCheck {
                declared_artifact_blake3: [0x99u8; 32],
                ..valid
            }),
            Err(SlotRecoveryError::ArtifactDigestMismatch)
        );
        assert_eq!(
            validate_slot_recovery_integrity(&SlotRecoveryDigestCheck {
                artifact_len: 0,
                ..valid
            }),
            Err(SlotRecoveryError::ArtifactLenZero)
        );

        // Monotone generation counter
        assert_eq!(advance_slot_generation(0), Ok(1));
        assert_eq!(advance_slot_generation(u64::MAX), Err(SlotRecoveryError::GenerationOverflow));
        assert_eq!(verify_slot_generation_monotone(1, 2), Ok(()));
        assert_eq!(
            verify_slot_generation_monotone(2, 2),
            Err(SlotRecoveryError::GenerationNotMonotone)
        );
        assert_eq!(
            verify_slot_generation_monotone(5, 3),
            Err(SlotRecoveryError::GenerationNotMonotone)
        );

        // InFlightByteGuard conservation
        assert_eq!(normalize_in_flight_reservation(0), 1);
        assert_eq!(normalize_in_flight_reservation(512), 512);
        let (after_acq, reserved) = plan_in_flight_acquire(100, 1024, 512).expect("acquire");
        assert_eq!((after_acq, reserved), (612, 512));
        assert_eq!(
            plan_in_flight_acquire(612, 1024, 512),
            Err(InFlightBudgetError::BudgetExceeded)
        );
        assert_eq!(
            plan_in_flight_acquire(u64::MAX, u64::MAX, 1),
            Err(InFlightBudgetError::BudgetOverflow)
        );
        let after_rel = plan_in_flight_release(after_acq, 1024, reserved).expect("release");
        assert_eq!(after_rel, 100);
        assert_eq!(
            plan_in_flight_release(50, 1024, 51),
            Err(InFlightBudgetError::ReleaseUnderflow)
        );
    }

    #[test]
    fn firewall_http_core_rejects_duplicate_headers_rebinding_and_enforces_bearer_and_admit() {
        use crate::firewall_http_core::{
            extract_bearer_token_start, is_allowed_loopback_origin_bytes,
            is_valid_loopback_host_bytes, new_security_header_seen, parse_and_record_http_header,
            parse_http11_request_line, parse_strict_content_length_bytes,
            verify_execd_library_admit_binding, ExecdAdmitDigestBinding, HttpCoreError,
            HttpHeaderKind,
        };

        let rl = parse_http11_request_line(b"POST /mcp HTTP/1.1").expect("valid request line");
        assert_eq!((rl.method_end, rl.path_start, rl.path_end), (4, 5, 9));
        assert_eq!(
            parse_http11_request_line(b"POST /mcp HTTP/1.0"),
            Err(HttpCoreError::UnsupportedHttpVersion)
        );
        assert_eq!(
            parse_http11_request_line(b"POST /mcp\x00 HTTP/1.1"),
            Err(HttpCoreError::ControlCharForbidden)
        );

        let mut seen = new_security_header_seen();
        let h1 = parse_and_record_http_header(b"Host: 127.0.0.1:8080", &mut seen).expect("host");
        assert_eq!(h1.kind, HttpHeaderKind::Host);
        assert_eq!(
            parse_and_record_http_header(b"host: localhost", &mut seen),
            Err(HttpCoreError::DuplicateHost)
        );
        let h2 = parse_and_record_http_header(b"Origin: http://127.0.0.1:3000", &mut seen)
            .expect("origin");
        assert_eq!(h2.kind, HttpHeaderKind::Origin);
        assert_eq!(
            parse_and_record_http_header(b"Origin: https://evil.example", &mut seen),
            Err(HttpCoreError::DuplicateOrigin)
        );
        let h3 = parse_and_record_http_header(b"Authorization: BEARER tok123", &mut seen)
            .expect("auth");
        assert_eq!(h3.kind, HttpHeaderKind::Authorization);
        assert_eq!(
            parse_and_record_http_header(b"Authorization: Bearer other", &mut seen),
            Err(HttpCoreError::DuplicateAuthorization)
        );
        assert_eq!(
            parse_and_record_http_header(b"Transfer-Encoding: chunked", &mut seen),
            Err(HttpCoreError::TransferEncodingForbidden)
        );
        assert_eq!(
            parse_and_record_http_header(b" Host: 127.0.0.1", &mut seen),
            Err(HttpCoreError::ObsFoldForbidden)
        );

        assert_eq!(parse_strict_content_length_bytes(b"4096"), Ok(4096));
        assert_eq!(
            parse_strict_content_length_bytes(b"99999999999999999999999999"),
            Err(HttpCoreError::ContentLengthOverflow)
        );

        assert!(is_valid_loopback_host_bytes(b"127.0.0.1:8080"));
        assert!(is_valid_loopback_host_bytes(b"LOCALHOST:3000"));
        assert!(is_valid_loopback_host_bytes(b"[::1]:9000"));
        assert!(!is_valid_loopback_host_bytes(b"evil.example"));
        assert!(!is_valid_loopback_host_bytes(b"127.0.0.1:99999"));
        assert!(is_allowed_loopback_origin_bytes(b"http://127.0.0.1:8080"));
        assert!(is_allowed_loopback_origin_bytes(b"https://[::1]"));
        assert!(!is_allowed_loopback_origin_bytes(b"https://evil.example"));

        assert_eq!(extract_bearer_token_start(b"BeArEr secret"), Some(7));
        assert_eq!(extract_bearer_token_start(b"Bearer\tsecret"), None);
        assert_eq!(extract_bearer_token_start(b"Basic secret"), None);

        let binding = ExecdAdmitDigestBinding {
            computed_npkg_blake3: [0x10u8; 32],
            admitted_npkg_blake3: [0x10u8; 32],
            core_header_blake3: [0x20u8; 32],
            admitted_header_blake3: [0x20u8; 32],
            core_spec_id: [0x30u8; 32],
            admitted_spec_id: [0x30u8; 32],
            core_contract_id: [0x40u8; 32],
            admitted_contract_id: [0x40u8; 32],
            core_abi_id: [0x50u8; 32],
            admitted_abi_id: [0x50u8; 32],
            core_artifact_blake3: [0x60u8; 32],
            admitted_artifact_blake3: [0x60u8; 32],
            policy_blake3: [0x70u8; 32],
            has_pinned_policy_digest: true,
            pinned_policy_blake3: [0x70u8; 32],
            require_policy_pin: true,
        };
        assert_eq!(verify_execd_library_admit_binding(&binding), Ok(()));
        assert_eq!(
            verify_execd_library_admit_binding(&ExecdAdmitDigestBinding {
                pinned_policy_blake3: [0x71u8; 32],
                ..binding
            }),
            Err(HttpCoreError::PolicyDigestMismatch)
        );
        assert_eq!(
            verify_execd_library_admit_binding(&ExecdAdmitDigestBinding {
                has_pinned_policy_digest: false,
                ..binding
            }),
            Err(HttpCoreError::PolicyPinRequired)
        );
    }

    #[test]
    fn ceremony_journal_core_forward_burn_and_anti_reuse_rejection() {
        use crate::ceremony_journal_core::{
            decide_ceremony_forward_burn, decide_hss_forward_burn, CeremonyRecoveryDecision,
            CeremonyRecoveryError, CeremonyRecoveryInput, HssRecoveryDecision,
        };
        use crate::hss_state_core::HssLeafCursor;

        let consistent = CeremonyRecoveryInput {
            state_next_leaf: 3,
            journal_next_leaf: 3,
            max_leaves: 32,
            has_tail_entry: true,
            tail_reserved_leaf: 2,
            state_chain_matches_journal: true,
            tail_prev_chain_matches_state: false,
            tail_chain_matches_journal: true,
        };
        assert_eq!(
            decide_ceremony_forward_burn(consistent),
            Ok(CeremonyRecoveryDecision::AlreadyConsistent { next_leaf_index: 3 })
        );

        let one_step = CeremonyRecoveryInput {
            state_next_leaf: 3,
            journal_next_leaf: 4,
            max_leaves: 32,
            has_tail_entry: true,
            tail_reserved_leaf: 3,
            state_chain_matches_journal: false,
            tail_prev_chain_matches_state: true,
            tail_chain_matches_journal: true,
        };
        assert_eq!(
            decide_ceremony_forward_burn(one_step),
            Ok(CeremonyRecoveryDecision::ForwardBurnOneLeaf {
                burned_leaf_index: 3,
                recovered_next_leaf_index: 4,
            })
        );

        // Gap > 1, rollback, and chain tamper MUST fail closed
        assert_eq!(
            decide_ceremony_forward_burn(CeremonyRecoveryInput {
                journal_next_leaf: 5,
                ..one_step
            }),
            Err(CeremonyRecoveryError::GapExceedsOneStep)
        );
        assert_eq!(
            decide_ceremony_forward_burn(CeremonyRecoveryInput {
                state_next_leaf: 5,
                journal_next_leaf: 4,
                ..one_step
            }),
            Err(CeremonyRecoveryError::RollbackOrStateAhead)
        );
        assert_eq!(
            decide_ceremony_forward_burn(CeremonyRecoveryInput {
                tail_prev_chain_matches_state: false,
                ..one_step
            }),
            Err(CeremonyRecoveryError::ChainLinkMismatch)
        );

        // 2-level HSS 1-step forward-burn across level-1 rollover
        let st = HssLeafCursor {
            level0_q: 0,
            level1_q: 31,
            total_signatures_issued: 31,
        };
        let jr = HssLeafCursor {
            level0_q: 1,
            level1_q: 0,
            total_signatures_issued: 32,
        };
        assert_eq!(
            decide_hss_forward_burn(st, jr, 32, true, 0, 31),
            Ok(HssRecoveryDecision::ForwardBurnOneLeaf {
                burned_level0_q: 0,
                burned_level1_q: 31,
                recovered_cursor: jr,
            })
        );
        let jr_gap2 = HssLeafCursor {
            level0_q: 1,
            level1_q: 1,
            total_signatures_issued: 33,
        };
        assert_eq!(
            decide_hss_forward_burn(st, jr_gap2, 32, true, 0, 31),
            Err(CeremonyRecoveryError::GapExceedsOneStep)
        );
    }

    #[test]
    fn gossip_peer_core_seed_immutability_and_stream_byte_quota_conservation() {
        use crate::gossip_peer_core::{
            decide_learned_peer_upsert, decide_peer_eviction, decide_seed_peer_register,
            evaluate_existing_peer_quota, evaluate_new_peer_quota, plan_peer_stream_acquire,
            plan_peer_stream_release, validate_peer_quota_config, PeerBookAction, PeerQuotaConfig,
            PeerQuotaError, PeerTableSnapshot, PeerWindowState, SeedPeerPolicy, StreamQuotaError,
        };

        let policy = SeedPeerPolicy {
            max_persisted_peers: 256,
            max_reserved_seed_peers: 64,
        };
        let seed_snap = PeerTableSnapshot {
            total_peers: 10,
            seed_peers: 2,
            target_is_seed: true,
            target_exists: true,
            evictable_non_seed_available: true,
        };
        // Untrusted gossip MUST NEVER overwrite or evict a seed peer
        assert_eq!(
            decide_learned_peer_upsert(policy, seed_snap),
            PeerBookAction::RejectSeedImmutable
        );
        assert!(!decide_peer_eviction(true, true));
        assert!(decide_peer_eviction(false, true));
        assert_eq!(
            decide_seed_peer_register(
                policy,
                PeerTableSnapshot {
                    total_peers: 256,
                    seed_peers: 2,
                    target_is_seed: false,
                    target_exists: false,
                    evictable_non_seed_available: true,
                }
            ),
            PeerBookAction::EvictNonSeedThenInsert
        );

        let qcfg = PeerQuotaConfig {
            max_messages_per_window: 2,
            max_bytes_per_window: 1024,
            window_secs: 60,
            max_tracked_peers: 4,
        };
        assert_eq!(validate_peer_quota_config(qcfg), Ok(()));
        let w1 = evaluate_new_peer_quota(qcfg, 3, 600, 100).expect("new peer ok");
        assert_eq!(
            w1,
            PeerWindowState {
                window_start_secs: 100,
                messages: 1,
                bytes: 600,
            }
        );
        assert_eq!(
            evaluate_new_peer_quota(qcfg, 4, 100, 100),
            Err(PeerQuotaError::TrackedPeerCapacityExceeded)
        );
        assert_eq!(
            evaluate_existing_peer_quota(qcfg, w1, 500, 120),
            Err(PeerQuotaError::ByteLimitExceeded)
        );
        let w2 = evaluate_existing_peer_quota(qcfg, w1, 424, 120).expect("within byte cap");
        assert_eq!(w2.messages, 2);
        assert_eq!(w2.bytes, 1024);
        assert_eq!(
            evaluate_existing_peer_quota(qcfg, w2, 1, 120),
            Err(PeerQuotaError::MessageLimitExceeded)
        );
        // Window reset at t=160 restores full budget
        let w3 = evaluate_existing_peer_quota(qcfg, w2, 512, 160).expect("window reset");
        assert_eq!(w3.messages, 1);
        assert_eq!(w3.bytes, 512);

        // Stream quota conservation
        let (s1, t1) = plan_peer_stream_acquire(0, 0, false, 2, 4).expect("first stream");
        assert_eq!((s1, t1), (1, 1));
        let (s2, t2) = plan_peer_stream_acquire(s1, t1, true, 2, 4).expect("second stream");
        assert_eq!((s2, t2), (2, 1));
        assert_eq!(
            plan_peer_stream_acquire(s2, t2, true, 2, 4),
            Err(StreamQuotaError::PerPeerStreamLimitExceeded)
        );
        let (r1, rt1) = plan_peer_stream_release(s2, t2).expect("release 1");
        assert_eq!((r1, rt1), (1, 1));
        let (r2, rt2) = plan_peer_stream_release(r1, rt1).expect("release 2");
        assert_eq!((r2, rt2), (0, 0));
        assert_eq!(
            plan_peer_stream_release(0, 0),
            Err(StreamQuotaError::StreamReleaseUnderflow)
        );
    }

    #[test]
    fn daemon_shell_trace_core_all_five_daemons_crash_safe_and_negatives() {
        use crate::daemon_shell_trace_core::{
            init_execd_slot_trace, init_firewall_trace, init_iroh_blob_trace,
            init_pack_emit_trace, init_signer_trace, step_execd_slot_trace, step_firewall_trace,
            step_iroh_blob_trace, step_pack_emit_trace, step_signer_trace, verify_execd_slot_trace,
            verify_firewall_trace, verify_iroh_blob_trace, verify_pack_emit_trace,
            verify_signer_trace, DaemonTraceError, ExecdSlotOp, FirewallOp, IrohBlobOp,
            PackEmitOp, SignerOp,
        };

        // 1. noble-execd
        let execd_ok = verify_execd_slot_trace(
            1,
            &[
                ExecdSlotOp::WriteTmp { target_gen: 2 },
                ExecdSlotOp::FsyncTmp,
                ExecdSlotOp::Rename,
                ExecdSlotOp::Crash {
                    rename_persisted: true,
                },
                ExecdSlotOp::Recover,
                ExecdSlotOp::WriteTmp { target_gen: 3 },
                ExecdSlotOp::FsyncTmp,
                ExecdSlotOp::Rename,
                ExecdSlotOp::FsyncDir,
            ],
        )
        .expect("execd trace ok");
        assert_eq!(execd_ok.committed_generation, 3);
        assert!(!execd_ok.exposed_corrupt && !execd_ok.partial_visible);
        let ew = step_execd_slot_trace(
            init_execd_slot_trace(1),
            ExecdSlotOp::WriteTmp { target_gen: 2 },
        )
        .expect("write tmp");
        assert_eq!(
            step_execd_slot_trace(ew, ExecdSlotOp::Rename),
            Err(DaemonTraceError::RenameBeforeFsync)
        );

        // 2. noble-agent-firewall
        let fw_ok = verify_firewall_trace(&[
            FirewallOp::ParseHttp,
            FirewallOp::PolicyVerify {
                policy_allowed: true,
            },
            FirewallOp::Crash,
            FirewallOp::ParseHttp,
            FirewallOp::PolicyVerify {
                policy_allowed: true,
            },
            FirewallOp::EgressScan { egress_clean: true },
            FirewallOp::AuditAppend,
            FirewallOp::Forward,
        ])
        .expect("firewall trace ok");
        assert_eq!(fw_ok.forwarded_count, 1);
        assert_eq!(fw_ok.audited_forwarded_count, 1);
        assert!(!fw_ok.unauthenticated_forward);
        assert_eq!(
            step_firewall_trace(init_firewall_trace(), FirewallOp::Forward),
            Err(DaemonTraceError::ForwardBeforePolicyVerify)
        );

        // 3. noble-human-signer
        let sg_ok = verify_signer_trace(
            32,
            &[
                SignerOp::BurnLeafJournal { leaf_idx: 0 },
                SignerOp::FsyncJournal,
                SignerOp::SignLmots { leaf_idx: 0 },
                SignerOp::Crash {
                    uncommitted_io_persisted: true,
                },
                SignerOp::RecoverForwardBurn,
                SignerOp::BurnLeafJournal { leaf_idx: 1 },
                SignerOp::FsyncJournal,
                SignerOp::SignLmots { leaf_idx: 1 },
                SignerOp::CommitState,
                SignerOp::FsyncStateDir,
            ],
        )
        .expect("signer trace ok");
        assert_eq!(sg_ok.state_cursor, 2);
        assert!(!sg_ok.ots_leaf_reused);
        let sa = step_signer_trace(
            init_signer_trace(32).expect("init signer"),
            SignerOp::BurnLeafJournal { leaf_idx: 0 },
        )
        .expect("append");
        assert_eq!(
            step_signer_trace(sa, SignerOp::SignLmots { leaf_idx: 0 }),
            Err(DaemonTraceError::SignBeforeFsyncJournal)
        );

        // 4. noble-iroh-store
        let ir_ok = verify_iroh_blob_trace(&[
            IrohBlobOp::WriteBlobTmp {
                digest_matches: true,
            },
            IrohBlobOp::VerifyBlake3,
            IrohBlobOp::Crash,
            IrohBlobOp::WriteBlobTmp {
                digest_matches: true,
            },
            IrohBlobOp::VerifyBlake3,
            IrohBlobOp::FsyncTmp,
            IrohBlobOp::AtomicRename,
            IrohBlobOp::FsyncDir,
        ])
        .expect("iroh trace ok");
        assert_eq!(ir_ok.published_valid_blobs, 1);
        assert!(!ir_ok.corrupt_blob_published);
        let iw = step_iroh_blob_trace(
            init_iroh_blob_trace(),
            IrohBlobOp::WriteBlobTmp {
                digest_matches: true,
            },
        )
        .expect("write blob");
        assert_eq!(
            step_iroh_blob_trace(iw, IrohBlobOp::AtomicRename),
            Err(DaemonTraceError::RenameBeforeDigestVerify)
        );

        // 5. noble-pack
        let pk_ok = verify_pack_emit_trace(&[
            PackEmitOp::StageSections,
            PackEmitOp::ComputeDigests,
            PackEmitOp::Crash,
            PackEmitOp::StageSections,
            PackEmitOp::ComputeDigests,
            PackEmitOp::SealHeader,
            PackEmitOp::Sign,
        ])
        .expect("pack trace ok");
        assert_eq!(pk_ok.emitted_packages, 1);
        assert!(!pk_ok.unsealed_or_corrupt_emit);
        assert_eq!(
            step_pack_emit_trace(init_pack_emit_trace(), PackEmitOp::Sign),
            Err(DaemonTraceError::SignBeforeSeal)
        );
    }
}

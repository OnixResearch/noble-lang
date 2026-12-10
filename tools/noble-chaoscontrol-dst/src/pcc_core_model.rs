//! Stateful deterministic model exercising Verus-verified `#![no_std]`
//! `noble_pcc_core` primitives (`cap_arena`, `linear_ring`, `elf64_loader`)
//! inside ChaosControl KVM simulation campaigns.

use std::collections::VecDeque;

use noble_pcc_core::cap_arena::{
    attenuate_rights, delegate_cap_handle, lookup_cap_handle, lookup_scheme_provider,
    transfer_arena_ownership, validate_arena_table_disjoint, validate_scheme_registry,
    ArenaDescriptor, CapEntry, CapHandle, SchemeBinding, SchemeKind, ARENA_FLAG_EXEC,
    ARENA_FLAG_READ, ARENA_FLAG_WRITE, CAP_RIGHT_ALL, CAP_RIGHT_DELEGATE, CAP_RIGHT_READ,
    CAP_RIGHT_WRITE, PAGE_SIZE_4K,
};
use noble_pcc_core::elf64_loader::{
    parse_elf64_header, validate_pvh_physical_placement, PtLoadEntry, ELF64_EHDR_SIZE,
    ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_EXEC, EV_CURRENT, PF_R,
    PF_W, PF_X,
};
use noble_pcc_core::linear_ring::{
    init_linear_ring, ring_in_flight, ring_try_consume, ring_try_produce, validate_ring_ownership,
    LinearRingState, RingDescriptor, SlotOwner,
};

pub const ARENA_COUNT: usize = 8;
pub const CAP_TABLE_LEN: usize = 16;
pub const RING_CAP: usize = 32;
pub const NUM_SIPS: u16 = 4;

#[derive(Clone, Debug)]
pub struct PccCoreModel {
    pub arenas: [ArenaDescriptor; ARENA_COUNT],
    pub caps: [CapEntry; CAP_TABLE_LEN],
    pub handles: Vec<(u16, CapHandle)>,
    pub schemes: [SchemeBinding; 4],
    pub ring_state: LinearRingState,
    pub ring_slots: [RingDescriptor; RING_CAP],
    pub ring_shadow: VecDeque<(u16, u32)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapStepOutcome {
    pub table_disjoint_ok: bool,
    pub scheme_unique_ok: bool,
    pub no_privilege_escalation: bool,
    pub stale_or_forged_rejected: bool,
    pub arena_count_conserved: bool,
    pub wx_probe_rejected: bool,
    pub delegated: bool,
    pub transferred: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingStepOutcome {
    pub ownership_valid: bool,
    pub count_conserved: bool,
    pub fifo_matched: bool,
    pub produced: bool,
    pub consumed: bool,
    pub wrapped_u32: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ElfStepOutcome {
    pub valid_pvh_accepted: bool,
    pub overlap_rejected: bool,
    pub paddr_mismatch_rejected: bool,
    pub truncated_header_rejected: bool,
}

impl PccCoreModel {
    pub fn new() -> Self {
        let mut arenas = [ArenaDescriptor {
            base: PAGE_SIZE_4K,
            len: PAGE_SIZE_4K,
            owner_sip: 0,
            flags: ARENA_FLAG_READ,
        }; ARENA_COUNT];
        for (i, arena) in arenas.iter_mut().enumerate() {
            let flags = if i % 2 == 0 {
                ARENA_FLAG_READ | ARENA_FLAG_WRITE
            } else {
                ARENA_FLAG_READ | ARENA_FLAG_EXEC
            };
            *arena = ArenaDescriptor {
                base: 0x0010_0000 + (i as u64) * 0x0001_0000,
                len: 4 * PAGE_SIZE_4K,
                owner_sip: (i as u16) % NUM_SIPS,
                flags,
            };
        }

        let mut caps = [CapEntry {
            active: false,
            gen: 0,
            owner_sip: 0,
            arena_id: 0,
            rights: 0,
        }; CAP_TABLE_LEN];
        let mut handles = Vec::new();
        for i in 0..4usize {
            caps[i] = CapEntry {
                active: true,
                gen: 1,
                owner_sip: i as u16,
                arena_id: i as u16,
                rights: CAP_RIGHT_ALL,
            };
            handles.push((
                i as u16,
                CapHandle {
                    slot: i as u16,
                    gen: 1,
                    rights: CAP_RIGHT_ALL,
                },
            ));
        }

        let schemes = [
            SchemeBinding {
                active: true,
                scheme: SchemeKind::Blk,
                provider_sip: 0,
                cap_slot: 0,
            },
            SchemeBinding {
                active: true,
                scheme: SchemeKind::Fs,
                provider_sip: 1,
                cap_slot: 1,
            },
            SchemeBinding {
                active: true,
                scheme: SchemeKind::Kv,
                provider_sip: 2,
                cap_slot: 2,
            },
            SchemeBinding {
                active: true,
                scheme: SchemeKind::Exec,
                provider_sip: 3,
                cap_slot: 3,
            },
        ];

        // Start indices right near u32::MAX to deterministically exercise wrapping arithmetic!
        let mut ring_state = match init_linear_ring(RING_CAP) {
            Ok(s) => s,
            Err(_) => LinearRingState {
                cap: RING_CAP,
                mask: RING_CAP - 1,
                prod_idx: 0,
                cons_idx: 0,
            },
        };
        ring_state.prod_idx = u32::MAX - 8;
        ring_state.cons_idx = u32::MAX - 8;

        let ring_slots = [RingDescriptor {
            owner: SlotOwner::Producer,
            arena_id: 0,
            byte_len: 0,
            seq: 0,
        }; RING_CAP];

        Self {
            arenas,
            caps,
            handles,
            schemes,
            ring_state,
            ring_slots,
            ring_shadow: VecDeque::new(),
        }
    }

    pub fn step_cap_arena(&mut self, rand_a: u64, rand_b: u64) -> CapStepOutcome {
        let mut delegated = false;
        let mut transferred = false;
        let mut no_privilege_escalation = true;

        // 1. Attempt capability delegation with attenuated mask into a free slot (or revoke a child slot if full).
        let free_slot = (4..CAP_TABLE_LEN).find(|&s| !self.caps[s].active);
        if let Some(dst_slot) = free_slot {
            let parent_idx = (rand_a as usize) % self.handles.len();
            let (parent_sip, parent_handle) = self.handles[parent_idx];
            let to_sip = ((rand_b as u16) % NUM_SIPS) as u16;
            let mask = ((rand_b >> 8) as u32) & CAP_RIGHT_ALL;
            let expected_effective =
                self.caps[parent_handle.slot as usize].rights & parent_handle.rights;

            match delegate_cap_handle(
                &mut self.caps,
                parent_handle,
                parent_sip,
                dst_slot,
                to_sip,
                mask,
            ) {
                Ok(child) => {
                    delegated = true;
                    // Strictly monotonic attenuation check: no new right bit may ever appear.
                    if (child.rights & !expected_effective) != 0 || (child.rights & !mask) != 0 {
                        no_privilege_escalation = false;
                    }
                    if attenuate_rights(expected_effective, mask) != Ok(child.rights) {
                        no_privilege_escalation = false;
                    }
                    self.handles.push((to_sip, child));
                }
                Err(_) => {
                    // Acceptable when parent lacked CAP_RIGHT_DELEGATE.
                    if (expected_effective & CAP_RIGHT_DELEGATE) != 0
                        && self.caps[dst_slot].gen < u32::MAX
                    {
                        no_privilege_escalation = false;
                    }
                }
            }
        } else if self.handles.len() > 4 {
            // Revoke a delegated child slot to exercise generational reuse & stale-handle rejection.
            let victim_pos = 4 + ((rand_a as usize) % (self.handles.len() - 4));
            let (_, victim_handle) = self.handles.swap_remove(victim_pos);
            self.caps[victim_handle.slot as usize].active = false;
        }

        // 2. Transfer arena ownership and verify strict conservation across SIPs.
        let arena_idx = (rand_a as usize) % ARENA_COUNT;
        let from_sip = self.arenas[arena_idx].owner_sip;
        let to_sip = (from_sip + 1 + ((rand_b as u16) % (NUM_SIPS - 1))) % NUM_SIPS;
        let before_total: usize = (0..NUM_SIPS)
            .map(|s| self.arenas.iter().filter(|a| a.owner_sip == s).count())
            .sum();
        if transfer_arena_ownership(&mut self.arenas, arena_idx, from_sip, to_sip).is_ok() {
            transferred = true;
        }
        let after_total: usize = (0..NUM_SIPS)
            .map(|s| self.arenas.iter().filter(|a| a.owner_sip == s).count())
            .sum();
        let arena_count_conserved = before_total == ARENA_COUNT && after_total == ARENA_COUNT;

        // 3. Adversarial forged / wrong-generation / wrong-SIP handle MUST be rejected fail-closed.
        let forged_gen = CapHandle {
            slot: 0,
            gen: self.caps[0].gen.wrapping_add(7),
            rights: CAP_RIGHT_READ,
        };
        let wrong_sip = CapHandle {
            slot: 0,
            gen: self.caps[0].gen,
            rights: CAP_RIGHT_READ,
        };
        let bad_rights = CapHandle {
            slot: 0,
            gen: self.caps[0].gen,
            rights: CAP_RIGHT_WRITE,
        };
        let stale_or_forged_rejected =
            lookup_cap_handle(&self.caps, forged_gen, 0, CAP_RIGHT_READ).is_err()
                && lookup_cap_handle(&self.caps, wrong_sip, 1, CAP_RIGHT_READ).is_err()
                && lookup_cap_handle(&self.caps, bad_rights, 0, CAP_RIGHT_ALL | 0x80).is_err();

        // 4. Adversarial W^X violation MUST be rejected fail-closed by Verus-verified arena validator.
        let mut wx_probe = self.arenas;
        wx_probe[0].flags = ARENA_FLAG_READ | ARENA_FLAG_WRITE | ARENA_FLAG_EXEC;
        let wx_probe_rejected = validate_arena_table_disjoint(&wx_probe).is_err();

        let table_disjoint_ok = validate_arena_table_disjoint(&self.arenas).is_ok();
        let scheme_unique_ok = validate_scheme_registry(&self.schemes).is_ok()
            && lookup_scheme_provider(&self.schemes, SchemeKind::Fs).is_ok();

        CapStepOutcome {
            table_disjoint_ok,
            scheme_unique_ok,
            no_privilege_escalation,
            stale_or_forged_rejected,
            arena_count_conserved,
            wx_probe_rejected,
            delegated,
            transferred,
        }
    }

    pub fn step_linear_ring(&mut self, rand_a: u64, rand_b: u64) -> RingStepOutcome {
        let mut produced = false;
        let mut consumed = false;
        let mut fifo_matched = true;

        let want_produce = (rand_a & 1) == 0;
        let prev_prod = self.ring_state.prod_idx;

        if want_produce {
            let arena_id = (rand_b as u16) % (ARENA_COUNT as u16);
            let byte_len = (((rand_b >> 16) as u32) % 4096) + 1;
            if ring_try_produce(&mut self.ring_state, &mut self.ring_slots, arena_id, byte_len)
                .is_ok()
            {
                self.ring_shadow.push_back((arena_id, byte_len));
                produced = true;
            }
        } else if let Ok((_, arena_id, byte_len)) =
            ring_try_consume(&mut self.ring_state, &mut self.ring_slots)
        {
            consumed = true;
            match self.ring_shadow.pop_front() {
                Some((exp_arena, exp_len)) => {
                    if arena_id != exp_arena || byte_len != exp_len {
                        fifo_matched = false;
                    }
                }
                None => fifo_matched = false,
            }
        }

        let ownership_valid = validate_ring_ownership(&self.ring_state, &self.ring_slots).is_ok();
        let prod_count = self
            .ring_slots
            .iter()
            .filter(|s| matches!(s.owner, SlotOwner::Producer))
            .count();
        let cons_count = self
            .ring_slots
            .iter()
            .filter(|s| matches!(s.owner, SlotOwner::Consumer))
            .count();
        let in_flight = ring_in_flight(&self.ring_state) as usize;
        let count_conserved = prod_count + cons_count == RING_CAP
            && cons_count == in_flight
            && in_flight == self.ring_shadow.len();
        let wrapped_u32 = self.ring_state.prod_idx < prev_prod;

        RingStepOutcome {
            ownership_valid,
            count_conserved,
            fifo_matched,
            produced,
            consumed,
            wrapped_u32,
        }
    }

    pub fn step_elf64_pvh_checks(&self, rand_a: u64) -> ElfStepOutcome {
        let base_a = 0x0010_0000 + ((rand_a & 0xF) * 0x2000);
        let seg_a = PtLoadEntry {
            p_flags: PF_R | PF_X,
            p_offset: 0x1000,
            p_vaddr: base_a,
            p_paddr: base_a,
            p_filesz: 0x2000,
            p_memsz: 0x2000,
        };
        let seg_b = PtLoadEntry {
            p_flags: PF_R | PF_W,
            p_offset: 0x3000,
            p_vaddr: base_a + 0x4000,
            p_paddr: base_a + 0x4000,
            p_filesz: 0x1000,
            p_memsz: 0x2000,
        };
        let valid_pvh_accepted = validate_pvh_physical_placement(&[seg_a, seg_b]).is_ok();

        // Overlapping physical extents MUST fail closed.
        let overlap_b = PtLoadEntry {
            p_vaddr: base_a + 0x1000,
            p_paddr: base_a + 0x1000,
            ..seg_b
        };
        let overlap_rejected = validate_pvh_physical_placement(&[seg_a, overlap_b]).is_err();

        // p_paddr != p_vaddr on non-exec segment MUST fail closed (Invariant #8).
        let mismatch_b = PtLoadEntry {
            p_paddr: base_a + 0x8000,
            ..seg_b
        };
        let paddr_mismatch_rejected =
            validate_pvh_physical_placement(&[seg_a, mismatch_b]).is_err();

        // Valid vs truncated ELF64 header check.
        let mut hdr = [0u8; 128];
        hdr[0..4].copy_from_slice(&ELF_MAGIC);
        hdr[4] = ELFCLASS64;
        hdr[5] = ELFDATA2LSB;
        hdr[6] = EV_CURRENT;
        hdr[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        hdr[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        hdr[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        hdr[24..32].copy_from_slice(&base_a.to_le_bytes());
        hdr[32..40].copy_from_slice(&64u64.to_le_bytes());
        hdr[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        hdr[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        hdr[56..58].copy_from_slice(&1u16.to_le_bytes());
        let truncated_header_rejected =
            parse_elf64_header(&hdr).is_ok() && parse_elf64_header(&hdr[..63]).is_err();

        ElfStepOutcome {
            valid_pvh_accepted,
            overlap_rejected,
            paddr_mismatch_rejected,
            truncated_header_rejected,
        }
    }
}

impl Default for PccCoreModel {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pcc_core_model_preserves_all_invariants_across_wraparound() {
        let mut model = PccCoreModel::new();
        let mut saw_wrap = false;
        let mut saw_delegate = false;
        let mut saw_transfer = false;

        for step in 0..200u64 {
            let ra = step.wrapping_mul(6364136223846793005).wrapping_add(1);
            let rb = step.wrapping_mul(1442695040888963407).wrapping_add(7);

            let cap = model.step_cap_arena(ra, rb);
            assert!(cap.table_disjoint_ok);
            assert!(cap.scheme_unique_ok);
            assert!(cap.no_privilege_escalation);
            assert!(cap.stale_or_forged_rejected);
            assert!(cap.arena_count_conserved);
            assert!(cap.wx_probe_rejected);
            saw_delegate |= cap.delegated;
            saw_transfer |= cap.transferred;

            // Bias early steps toward produce to guarantee u32::MAX wrap-around!
            let ring_ra = if step < 20 { 0 } else { ra };
            let ring = model.step_linear_ring(ring_ra, rb);
            assert!(ring.ownership_valid);
            assert!(ring.count_conserved);
            assert!(ring.fifo_matched);
            saw_wrap |= ring.wrapped_u32;

            let elf = model.step_elf64_pvh_checks(ra);
            assert!(elf.valid_pvh_accepted);
            assert!(elf.overlap_rejected);
            assert!(elf.paddr_mismatch_rejected);
            assert!(elf.truncated_header_rejected);
        }

        assert!(saw_delegate);
        assert!(saw_transfer);
        assert!(saw_wrap, "expected u32::MAX wrap-around in linear_ring");
    }
}

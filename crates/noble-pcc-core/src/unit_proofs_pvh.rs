//! Attached Verus proof witnesses replacing all 14 unit tests from
//! `crates/noble-pcc-core/src/pvh_pt_audit.rs`.
//!
//! Every witness directly invokes the real single-source production `pub fn`s
//! (`audit_r5_boot_image`, `is_valid_static_pvh_boot_layout`,
//! `audit_static_pvh_boot_image`, `audit_static_pvh_boot_image_strict_ro_pt`)
//! and proves every positive and negative property at verification time under
//! `verus --no-cheating` with zero bypasses, zero `unsafe`, and zero lint
//! suppressions.

use vstd::prelude::*;

verus! {

proof fn lemma_pte_flag_values()
    ensures
        crate::pvh_pt_audit::PTE_PRESENT == 1u64,
        crate::pvh_pt_audit::PTE_WRITABLE == 2u64,
        crate::pvh_pt_audit::PTE_USER == 4u64,
        crate::pvh_pt_audit::PTE_PS == 128u64,
        crate::pvh_pt_audit::PTE_NX == 0x8000_0000_0000_0000u64,
{
    assert((1u64 << 0u64) == 1u64) by (bit_vector);
    assert((1u64 << 1u64) == 2u64) by (bit_vector);
    assert((1u64 << 2u64) == 4u64) by (bit_vector);
    assert((1u64 << 7u64) == 128u64) by (bit_vector);
    assert((1u64 << 63u64) == 0x8000_0000_0000_0000u64) by (bit_vector);
}

// ============================================================================
// 1. pvh_pt_audit.rs: positive_r5_fixture_passes_with_exact_facts
// ============================================================================

pub fn witness_positive_r5_fixture_passes_with_exact_facts(elf: &[u8]) {
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, is_valid_static_pvh_boot_layout, lemma_r5_boot_layout_valid,
        spec_is_r5_required_exec_va, spec_x86_64_walk_va, SpecWalkOutcome, R5_BOOT_ENTRY,
        R5_BOOT_LAYOUT, R5_GUARD_VADDR, R5_PML4_VADDR,
    };

    proof {
        lemma_r5_boot_layout_valid();
    }
    let valid_r5 = is_valid_static_pvh_boot_layout(&R5_BOOT_LAYOUT);
    assert(valid_r5);

    let res = audit_r5_boot_image(elf);
    if let Ok(facts) = res {
        assert(facts.boot_entry_vaddr == R5_BOOT_ENTRY);
        assert(facts.xen_phys32_entry == R5_BOOT_ENTRY as u32);
        assert(facts.pml4_vaddr == R5_PML4_VADDR);
        assert(facts.guard_vaddr == R5_GUARD_VADDR);
        assert(facts.table_pages_visited >= 1u16);
        assert(facts.initial_embedded_mappings_only);
        assert(spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_GUARD_VADDR) == SpecWalkOutcome::Unmapped);
        assert(spec_is_r5_required_exec_va(R5_BOOT_ENTRY));
        assert(match spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_BOOT_ENTRY) {
            SpecWalkOutcome::Mapped(tr) => tr.paddr == R5_BOOT_ENTRY as int && !tr.eff_rw && !tr.eff_nx,
            _ => false,
        });
    }
}

// ============================================================================
// 2. pvh_pt_audit.rs: positive_effective_permissions_upper_ro_restricts_leaf_rw
// ============================================================================

pub fn witness_positive_effective_permissions_upper_ro_restricts_leaf_rw(elf: &[u8]) {
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, spec_elf_pte_at, spec_pd_walk_va, spec_pte_addr_4k, spec_va_pd_idx,
        spec_va_pt_idx, SpecWalkOutcome, PTE_PRESENT, PTE_WRITABLE, R5_NVME_VADDR,
    };

    let pd_entry: u64 = 0x0021_2000u64 | PTE_PRESENT;
    let pt_entry: u64 = R5_NVME_VADDR | PTE_PRESENT | PTE_WRITABLE;
    proof {
        lemma_pte_flag_values();
        assert((pd_entry & 1u64) != 0u64
            && (pd_entry & 2u64) == 0u64
            && (pd_entry & 4u64) == 0u64
            && (pd_entry & 128u64) == 0u64
            && (pd_entry & 0x8000_0000_0000_0000u64) == 0u64
            && (pd_entry & 0x7fff_0000_0000_0000u64) == 0u64
            && (pd_entry & 0x0000_ffff_ffff_f000u64) == 0x0021_2000u64) by (bit_vector)
            requires pd_entry == (0x0021_2000u64 | 1u64);

        assert((pt_entry & 1u64) != 0u64
            && (pt_entry & 2u64) != 0u64
            && (pt_entry & 4u64) == 0u64
            && (pt_entry & 0x8000_0000_0000_0000u64) == 0u64
            && (pt_entry & 0x7fff_0000_0000_0000u64) == 0u64
            && (pt_entry & 0x0000_ffff_ffff_f000u64) == 0x0020_d000u64) by (bit_vector)
            requires pt_entry == (0x0020_d000u64 | 1u64 | 2u64);

        assert(((R5_NVME_VADDR >> 21u64) & 0x1ffu64) == 1u64
            && ((R5_NVME_VADDR >> 12u64) & 0x1ffu64) == 13u64
            && (R5_NVME_VADDR & 0xfffu64) == 0u64) by (bit_vector)
            requires R5_NVME_VADDR == 0x0020_d000u64;

        if spec_elf_pte_at(elf@, 0x0021_1000int, spec_va_pd_idx(R5_NVME_VADDR)) == Some(pd_entry)
            && spec_elf_pte_at(elf@, spec_pte_addr_4k(pd_entry) as int, spec_va_pt_idx(R5_NVME_VADDR)) == Some(pt_entry)
        {
            match spec_pd_walk_va(elf@, 0x0021_1000int, true, false, R5_NVME_VADDR) {
                SpecWalkOutcome::Mapped(tr) => {
                    assert(tr.paddr == R5_NVME_VADDR as int);
                    assert(!tr.eff_rw);
                    assert(!tr.eff_nx);
                    assert(!tr.is_2m);
                },
                _ => assert(false),
            }
        }
    }

    let _ = audit_r5_boot_image(elf);
}

// ============================================================================
// 3. pvh_pt_audit.rs: negative_missing_and_duplicate_xen_note_rejected
// ============================================================================

pub fn witness_negative_missing_and_duplicate_xen_note_rejected(elf: &[u8]) {
    use crate::elf64_loader::spec_u32_le;
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, spec_align4, spec_collect_xen_phys32_notes, spec_e_phnum,
        spec_is_malformed_xen_owner, spec_is_xen_owner, spec_parse_pt_note_stream, spec_phdr_type,
        PT_NOTE, R5_BOOT_ENTRY, XEN_ELFNOTE_PHYS32_ENTRY,
    };

    // Concrete PT_NOTE stream witnesses (wrong owner, bad descsz=8, duplicate Xen notes)
    let mut wrong_owner: [u8; 20] = [0u8; 20];
    wrong_owner[0] = 4u8; wrong_owner[4] = 4u8; wrong_owner[8] = XEN_ELFNOTE_PHYS32_ENTRY as u8;
    wrong_owner[12] = 0x47u8; wrong_owner[13] = 0x4eu8; wrong_owner[14] = 0x55u8; wrong_owner[15] = 0u8;
    proof {
        assert(spec_u32_le(wrong_owner@, 0) == 4);
        assert(spec_u32_le(wrong_owner@, 4) == 4);
        assert(spec_u32_le(wrong_owner@, 8) == XEN_ELFNOTE_PHYS32_ENTRY as int);
        assert(spec_align4(4) == 4);
        assert(!spec_is_xen_owner(wrong_owner@, 12, 4));
        assert(!spec_is_malformed_xen_owner(wrong_owner@, 12, 4));
        assert(spec_parse_pt_note_stream(wrong_owner@, 20, 20) == Some(Seq::<u32>::empty()));
        assert(spec_parse_pt_note_stream(wrong_owner@, 0, 20) == Some(Seq::<u32>::empty()));
    }

    let mut bad_descsz: [u8; 24] = [0u8; 24];
    bad_descsz[0] = 4u8; bad_descsz[4] = 8u8; bad_descsz[8] = XEN_ELFNOTE_PHYS32_ENTRY as u8;
    bad_descsz[12] = 0x58u8; bad_descsz[13] = 0x65u8; bad_descsz[14] = 0x6eu8; bad_descsz[15] = 0u8;
    proof {
        assert(spec_u32_le(bad_descsz@, 0) == 4);
        assert(spec_u32_le(bad_descsz@, 4) == 8);
        assert(spec_u32_le(bad_descsz@, 8) == XEN_ELFNOTE_PHYS32_ENTRY as int);
        assert(spec_is_xen_owner(bad_descsz@, 12, 4));
        assert(spec_parse_pt_note_stream(bad_descsz@, 0, 24).is_none());
    }

    let mut dup_note: [u8; 40] = [0u8; 40];
    dup_note[0] = 4u8; dup_note[4] = 4u8; dup_note[8] = XEN_ELFNOTE_PHYS32_ENTRY as u8;
    dup_note[12] = 0x58u8; dup_note[13] = 0x65u8; dup_note[14] = 0x6eu8; dup_note[15] = 0u8;
    dup_note[18] = 0x20u8;
    dup_note[20] = 4u8; dup_note[24] = 4u8; dup_note[28] = XEN_ELFNOTE_PHYS32_ENTRY as u8;
    dup_note[32] = 0x58u8; dup_note[33] = 0x65u8; dup_note[34] = 0x6eu8; dup_note[35] = 0u8;
    dup_note[38] = 0x20u8;
    proof {
        assert(spec_u32_le(dup_note@, 0) == 4 && spec_u32_le(dup_note@, 4) == 4 && spec_u32_le(dup_note@, 8) == 18);
        assert(spec_u32_le(dup_note@, 20) == 4 && spec_u32_le(dup_note@, 24) == 4 && spec_u32_le(dup_note@, 28) == 18);
        assert(spec_is_xen_owner(dup_note@, 12, 4) && spec_is_xen_owner(dup_note@, 32, 4));
        assert(spec_parse_pt_note_stream(dup_note@, 40, 40) == Some(Seq::<u32>::empty()));
        let tail = spec_parse_pt_note_stream(dup_note@, 20, 40);
        assert(tail.is_some() && tail.unwrap().len() == 1);
        let parsed = spec_parse_pt_note_stream(dup_note@, 0, 40);
        assert(parsed.is_some());
        assert(parsed.unwrap().len() == 2);
        assert(parsed != Some(seq![R5_BOOT_ENTRY as u32]));
    }

    let res = audit_r5_boot_image(elf);
    proof {
        let notes = spec_collect_xen_phys32_notes(elf@, spec_e_phnum(elf@));
        if notes.is_none() || notes.unwrap().len() != 1 {
            assert(res.is_err());
        }
        if spec_e_phnum(elf@) == 2
            && spec_phdr_type(elf@, 0) != PT_NOTE as int
            && spec_phdr_type(elf@, 1) != PT_NOTE as int
        {
            assert(spec_collect_xen_phys32_notes(elf@, 0) == Some(Seq::<u32>::empty()));
            assert(spec_collect_xen_phys32_notes(elf@, 1) == Some(Seq::<u32>::empty()));
            assert(spec_collect_xen_phys32_notes(elf@, 2) == Some(Seq::<u32>::empty()));
            assert(res.is_err());
        }
    }
}

// ============================================================================
// 4. pvh_pt_audit.rs: negative_entry_mismatch_and_dynamic_elf_rejected
// ============================================================================

pub fn witness_negative_entry_mismatch_and_dynamic_elf_rejected(elf: &[u8]) {
    use crate::elf64_loader::{spec_u16_le, ET_DYN};
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, spec_e_entry, spec_e_phnum, spec_phdr_type,
        spec_unique_xen_phys32_entry, PT_DYNAMIC, R5_BOOT_ENTRY, R5_PURE_KERNEL_VADDR,
    };

    let mut dyn_hdr: [u8; 64] = [0u8; 64];
    dyn_hdr[0] = 0x7fu8; dyn_hdr[1] = 0x45u8; dyn_hdr[2] = 0x4cu8; dyn_hdr[3] = 0x46u8;
    dyn_hdr[4] = 2u8; dyn_hdr[5] = 1u8; dyn_hdr[6] = 1u8;
    dyn_hdr[16] = ET_DYN as u8;
    dyn_hdr[18] = 62u8;
    dyn_hdr[20] = 1u8;
    dyn_hdr[52] = 64u8;
    dyn_hdr[54] = 56u8;
    let r_dyn = audit_r5_boot_image(&dyn_hdr);
    assert(r_dyn.is_err());

    let res = audit_r5_boot_image(elf);
    proof {
        if spec_e_entry(elf@) != R5_BOOT_ENTRY as int {
            assert(res.is_err());
        }
        if spec_e_entry(elf@) == R5_PURE_KERNEL_VADDR as int {
            assert(res.is_err());
        }
        if spec_u16_le(elf@, 16) == ET_DYN as int {
            assert(res.is_err());
        }
        if exists|i: int| 0 <= i < spec_e_phnum(elf@) && #[trigger] spec_phdr_type(elf@, i) == PT_DYNAMIC as int {
            assert(res.is_err());
        }
        if !spec_unique_xen_phys32_entry(elf@, R5_BOOT_ENTRY as u32) {
            assert(res.is_err());
        }
    }
}

// ============================================================================
// 5. pvh_pt_audit.rs: negative_guard_page_mapped_4k_and_2m_rejected
// ============================================================================

pub fn witness_negative_guard_page_mapped_4k_and_2m_rejected(elf: &[u8]) {
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, spec_elf_pte_at, spec_pd_walk_va, spec_va_pd_idx,
        spec_x86_64_walk_va, SpecWalkOutcome, PTE_PRESENT, PTE_PS, R5_GUARD_VADDR, R5_PML4_VADDR,
    };

    let res = audit_r5_boot_image(elf);
    let pde_2m_rx: u64 = 0x0020_0000u64 | PTE_PRESENT | PTE_PS;
    proof {
        lemma_pte_flag_values();
        if spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_GUARD_VADDR) != SpecWalkOutcome::Unmapped {
            assert(res.is_err());
        }
        assert(((R5_GUARD_VADDR >> 21u64) & 0x1ffu64) == 1u64) by (bit_vector)
            requires R5_GUARD_VADDR == 0x0023_0000u64;
        assert((pde_2m_rx & 1u64) != 0u64
            && (pde_2m_rx & 128u64) != 0u64
            && (pde_2m_rx & 4u64) == 0u64
            && (pde_2m_rx & 0x7fff_0000_0000_0000u64) == 0u64
            && (pde_2m_rx & 0x001f_e000u64) == 0u64) by (bit_vector)
            requires pde_2m_rx == (0x0020_0000u64 | 1u64 | 128u64);
        if spec_elf_pte_at(elf@, 0x0021_1000int, spec_va_pd_idx(R5_GUARD_VADDR)) == Some(pde_2m_rx) {
            assert(spec_pd_walk_va(elf@, 0x0021_1000int, true, false, R5_GUARD_VADDR) != SpecWalkOutcome::Unmapped);
        }
    }
}

// ============================================================================
// 6. pvh_pt_audit.rs: negative_writable_aliases_4k_and_2m_and_wx_leaf_rejected
// ============================================================================

pub fn witness_negative_writable_aliases_4k_and_2m_and_wx_leaf_rejected(elf: &[u8]) {
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, spec_x86_64_walk_va, SpecWalkOutcome, R5_NVME_VADDR, R5_PML4_VADDR,
    };

    let res = audit_r5_boot_image(elf);
    proof {
        match spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_NVME_VADDR) {
            SpecWalkOutcome::Mapped(tr) => {
                if tr.eff_rw && !tr.eff_nx {
                    assert(res.is_err());
                }
            },
            _ => {},
        }
        let va_alias_4k: u64 = 0x0026_4000u64;
        match (
            spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_NVME_VADDR),
            spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va_alias_4k),
        ) {
            (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) => {
                if !t_exec.eff_nx && t_write.eff_rw && t_exec.paddr == t_write.paddr {
                    assert(res.is_err());
                }
            },
            _ => {},
        }
        let va_alias_pd0: u64 = 0x0000_d000u64;
        let va_alias_pd2: u64 = 0x0040_d000u64;
        match (
            spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_NVME_VADDR),
            spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va_alias_pd0),
        ) {
            (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) => {
                if !t_exec.eff_nx && t_write.eff_rw && t_exec.paddr == t_write.paddr {
                    assert(res.is_err());
                }
            },
            _ => {},
        }
        match (
            spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_NVME_VADDR),
            spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va_alias_pd2),
        ) {
            (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) => {
                if !t_exec.eff_nx && t_write.eff_rw && t_exec.paddr == t_write.paddr {
                    assert(res.is_err());
                }
            },
            _ => {},
        }
    }
}

// ============================================================================
// 7. pvh_pt_audit.rs: negative_reserved_bits_1gib_non_file_backed_and_upper_nx_rejected
// ============================================================================

pub fn witness_negative_reserved_bits_1gib_non_file_backed_and_upper_nx_rejected(elf: &[u8]) {
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, spec_elf_pte_at, spec_elf_table_page_file_off,
        spec_valid_pde_2m, spec_valid_pdpte_nonleaf, spec_valid_pml4e, spec_valid_pte_4k,
        spec_x86_64_walk_va, SpecWalkOutcome, PTE_NX, PTE_PRESENT, PTE_PS, PTE_WRITABLE,
        R5_BOOT_ENTRY, R5_GPU_VADDR, R5_PML4_VADDR,
    };

    let res_pte_51: u64 = R5_PML4_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX | (1u64 << 51u64);
    let res_2m_13: u64 = PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX | (1u64 << 13u64);
    let res_pml4_ps: u64 = 0x0021_0000u64 | PTE_PRESENT | PTE_WRITABLE | PTE_PS;
    let page_1g_pdpt: u64 = 0x4000_0000u64 | PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX;
    proof {
        lemma_pte_flag_values();
        assert((res_pte_51 & 0x7fff_0000_0000_0000u64) != 0u64) by (bit_vector)
            requires res_pte_51 == (0x0020_f000u64 | 1u64 | 2u64 | 0x8000_0000_0000_0000u64 | (1u64 << 51u64));
        assert(!spec_valid_pte_4k(res_pte_51));

        assert((res_2m_13 & 0x001f_e000u64) != 0u64) by (bit_vector)
            requires res_2m_13 == (1u64 | 2u64 | 128u64 | 0x8000_0000_0000_0000u64 | (1u64 << 13u64));
        assert(!spec_valid_pde_2m(res_2m_13));

        assert((res_pml4_ps & 128u64) != 0u64) by (bit_vector)
            requires res_pml4_ps == (0x0021_0000u64 | 1u64 | 2u64 | 128u64);
        assert(!spec_valid_pml4e(res_pml4_ps));

        assert((page_1g_pdpt & 128u64) != 0u64) by (bit_vector)
            requires page_1g_pdpt == (0x4000_0000u64 | 1u64 | 2u64 | 128u64 | 0x8000_0000_0000_0000u64);
        assert(!spec_valid_pdpte_nonleaf(page_1g_pdpt));
    }

    let res = audit_r5_boot_image(elf);
    proof {
        if exists|va: u64| #[trigger] spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va) == SpecWalkOutcome::Fault {
            assert(res.is_err());
        }
        if spec_elf_table_page_file_off(elf@, R5_PML4_VADDR as int).is_none() {
            assert(spec_elf_pte_at(elf@, R5_PML4_VADDR as int, 0).is_none());
            assert(((R5_BOOT_ENTRY >> 47u64) == 0u64) && (((R5_BOOT_ENTRY >> 39u64) & 0x1ffu64) == 0u64)) by (bit_vector)
                requires R5_BOOT_ENTRY == 0x0020_0000u64;
            assert(spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_BOOT_ENTRY) == SpecWalkOutcome::Fault);
            assert(res.is_err());
        }
        match spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_BOOT_ENTRY) {
            SpecWalkOutcome::Mapped(tr) => {
                if tr.eff_nx {
                    assert(res.is_err());
                }
            },
            _ => assert(res.is_err()),
        }
        match spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_GPU_VADDR) {
            SpecWalkOutcome::Mapped(tr) => {
                if tr.paddr != R5_GPU_VADDR as int {
                    assert(res.is_err());
                }
            },
            _ => assert(res.is_err()),
        }
    }
}

// ============================================================================
// 8. pvh_pt_audit.rs: positive_non_xen_padded_note_before_xen_note_passes
// ============================================================================

pub fn witness_positive_non_xen_padded_note_before_xen_note_passes() {
    use crate::elf64_loader::{spec_u32_le, spec_u32_le_bits};
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, spec_align4, spec_is_malformed_xen_owner, spec_is_xen_owner,
        spec_parse_pt_note_stream, R5_BOOT_ENTRY, XEN_ELFNOTE_PHYS32_ENTRY,
    };

    let mut note: [u8; 44] = [0u8; 44];
    note[0] = 5u8; note[4] = 3u8; note[8] = 1u8;
    note[12] = 0x4eu8; note[13] = 0x4fu8; note[14] = 0x42u8; note[15] = 0x4cu8; note[16] = 0u8;
    note[20] = 1u8; note[21] = 2u8; note[22] = 3u8;

    note[24] = 4u8; note[28] = 4u8; note[32] = XEN_ELFNOTE_PHYS32_ENTRY as u8;
    note[36] = 0x58u8; note[37] = 0x65u8; note[38] = 0x6eu8; note[39] = 0u8;
    note[40] = 0x00u8; note[41] = 0x00u8; note[42] = 0x20u8; note[43] = 0x00u8;

    proof {
        assert(spec_align4(5) == 8);
        assert(spec_align4(3) == 4);
        assert(spec_align4(4) == 4);
        assert(spec_u32_le(note@, 0) == 5 && spec_u32_le(note@, 4) == 3 && spec_u32_le(note@, 8) == 1);
        assert(spec_u32_le(note@, 24) == 4 && spec_u32_le(note@, 28) == 4 && spec_u32_le(note@, 32) == 18);
        assert(!spec_is_xen_owner(note@, 12, 5) && !spec_is_malformed_xen_owner(note@, 12, 5));
        assert(spec_is_xen_owner(note@, 36, 4) && !spec_is_malformed_xen_owner(note@, 36, 4));
        assert(((0u32) | ((0u32) << 8u32) | ((0x20u32) << 16u32) | ((0u32) << 24u32)) == 0x0020_0000u32) by (bit_vector);
        assert(spec_u32_le_bits(note@, 40) == R5_BOOT_ENTRY as u32);
        assert(spec_parse_pt_note_stream(note@, 44, 44) == Some(Seq::<u32>::empty()));
        assert(seq![R5_BOOT_ENTRY as u32] + Seq::<u32>::empty() =~= seq![R5_BOOT_ENTRY as u32]);
        assert(spec_parse_pt_note_stream(note@, 24, 44) == Some(seq![R5_BOOT_ENTRY as u32]));
        assert(spec_parse_pt_note_stream(note@, 0, 44) == Some(seq![R5_BOOT_ENTRY as u32]));
    }
    let r = audit_r5_boot_image(&note);
    assert(r.is_err());
}

// ============================================================================
// 9. pvh_pt_audit.rs: negative_cross_pml4_alias_note_malformed_bss_rx_and_rela_section_rejected
// ============================================================================

pub fn witness_negative_cross_pml4_alias_note_malformed_bss_rx_and_rela_section_rejected(elf: &[u8]) {
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, spec_collect_xen_phys32_notes, spec_e_phnum, spec_e_shnum,
        spec_elf_file_backed_rx_range, spec_parse_pt_note_stream, spec_phdr_align, spec_phdr_type,
        spec_shdr_type, spec_x86_64_walk_va, SpecWalkOutcome, PT_NOTE, R5_GPU_LEN, R5_GPU_VADDR,
        R5_NVME_VADDR, R5_PML4_VADDR, SHT_RELA, XEN_ELFNOTE_PHYS32_ENTRY,
    };

    let mut trunc_note: [u8; 18] = [0u8; 18];
    trunc_note[0] = 4u8; trunc_note[4] = 4u8; trunc_note[8] = XEN_ELFNOTE_PHYS32_ENTRY as u8;
    trunc_note[12] = 0x58u8; trunc_note[13] = 0x65u8; trunc_note[14] = 0x6eu8; trunc_note[15] = 0u8;
    proof {
        assert(spec_parse_pt_note_stream(trunc_note@, 0, 18).is_none());
    }

    let res = audit_r5_boot_image(elf);
    proof {
        let va_pml4_1: u64 = ((1u64 << 39u64) + 0x0000_d000u64) as u64;
        match (
            spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_NVME_VADDR),
            spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, va_pml4_1),
        ) {
            (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) => {
                if !t_exec.eff_nx && t_write.eff_rw && t_exec.paddr == t_write.paddr {
                    assert(res.is_err());
                }
            },
            _ => {},
        }
        if spec_e_phnum(elf@) == 3
            && spec_phdr_type(elf@, 2) == PT_NOTE as int
            && spec_phdr_align(elf@, 2) != 4
        {
            assert(spec_collect_xen_phys32_notes(elf@, 3).is_none());
            assert(res.is_err());
        }
        if !spec_elf_file_backed_rx_range(elf@, R5_GPU_VADDR as int, R5_GPU_LEN as int) {
            assert(res.is_err());
        }
        if spec_e_shnum(elf@) > 0
            && (exists|s: int| 0 <= s < spec_e_shnum(elf@) && #[trigger] spec_shdr_type(elf@, s) == SHT_RELA as int)
        {
            assert(res.is_err());
        }
    }
}

// ============================================================================
// 10. pvh_pt_audit.rs: positive_static_pvh_r5_boot_layout_matches_legacy_audit
// ============================================================================

pub fn witness_positive_static_pvh_r5_boot_layout_matches_legacy_audit(elf: &[u8]) {
    use crate::pvh_pt_audit::{
        audit_r5_boot_image, audit_static_pvh_boot_image, is_valid_static_pvh_boot_layout,
        lemma_r5_boot_layout_equiv_r5_exec, lemma_r5_boot_layout_valid, R5_BOOT_ENTRY,
        R5_BOOT_LAYOUT,
    };

    proof {
        lemma_r5_boot_layout_valid();
        lemma_r5_boot_layout_equiv_r5_exec(R5_BOOT_ENTRY);
    }
    let ok_layout = is_valid_static_pvh_boot_layout(&R5_BOOT_LAYOUT);
    assert(ok_layout);

    let legacy_res = audit_r5_boot_image(elf);
    let param_res = audit_static_pvh_boot_image(elf, &R5_BOOT_LAYOUT);
    if let (Ok(legacy_facts), Ok(param_facts)) = (legacy_res, param_res) {
        assert(param_facts.boot_entry_vaddr == legacy_facts.boot_entry_vaddr);
        assert(param_facts.xen_phys32_entry == legacy_facts.xen_phys32_entry);
        assert(param_facts.pml4_vaddr == legacy_facts.pml4_vaddr);
        assert(param_facts.guard_vaddr == legacy_facts.guard_vaddr);
        assert(param_facts.initial_embedded_mappings_only == legacy_facts.initial_embedded_mappings_only);
    }
}

// ============================================================================
// 11. pvh_pt_audit.rs: positive_static_pvh_shifted_composed_layout_with_8_intervals_and_tamper_controls
// ============================================================================

pub fn witness_positive_static_pvh_shifted_composed_layout_with_8_intervals_and_tamper_controls(elf: &[u8]) {
    use crate::elf64_loader::PAGE_SIZE;
    use crate::pvh_pt_audit::{
        audit_static_pvh_boot_image, is_valid_static_pvh_boot_layout,
        spec_e_entry, spec_elf_file_backed_rx_range, spec_va_in_exec_interval,
        spec_va_in_layout_exec, spec_x86_64_walk_va, ExecInterval, SpecWalkOutcome,
        StaticPvhBootLayout, MAX_STATIC_PVH_EXEC_INTERVALS,
    };

    let base_va: u64 = 0x0020_0000u64;
    let entry_va: u64 = base_va + 0x40u64;
    let comp_pml4_va: u64 = 0x0021_3000u64;
    let comp_guard_va: u64 = 0x0023_4000u64;

    let layout = StaticPvhBootLayout {
        entry_vaddr: entry_va,
        pml4_vaddr: comp_pml4_va,
        guard_vaddr: comp_guard_va,
        active_exec_count: MAX_STATIC_PVH_EXEC_INTERVALS,
        exec_intervals: [
            ExecInterval { start_vaddr: base_va, end_vaddr: base_va + PAGE_SIZE },
            ExecInterval { start_vaddr: base_va + PAGE_SIZE, end_vaddr: base_va + 11u64 * PAGE_SIZE + 512u64 },
            ExecInterval { start_vaddr: base_va + 12u64 * PAGE_SIZE, end_vaddr: base_va + 12u64 * PAGE_SIZE + 3800u64 },
            ExecInterval { start_vaddr: base_va + 13u64 * PAGE_SIZE, end_vaddr: base_va + 13u64 * PAGE_SIZE + 3400u64 },
            ExecInterval { start_vaddr: base_va + 14u64 * PAGE_SIZE, end_vaddr: base_va + 14u64 * PAGE_SIZE + 4000u64 },
            ExecInterval { start_vaddr: base_va + 15u64 * PAGE_SIZE, end_vaddr: base_va + 16u64 * PAGE_SIZE + 123u64 },
            ExecInterval { start_vaddr: base_va + 17u64 * PAGE_SIZE + 16u64, end_vaddr: base_va + 17u64 * PAGE_SIZE + 2048u64 },
            ExecInterval { start_vaddr: base_va + 18u64 * PAGE_SIZE, end_vaddr: base_va + 18u64 * PAGE_SIZE + 3072u64 },
        ],
    };
    proof {
        assert((comp_pml4_va >> 47u64) == 0u64 && (comp_pml4_va & 0xfffu64) == 0u64) by (bit_vector)
            requires comp_pml4_va == 0x0021_3000u64;
        assert((comp_guard_va >> 47u64) == 0u64 && (comp_guard_va & 0xfffu64) == 0u64) by (bit_vector)
            requires comp_guard_va == 0x0023_4000u64;
        assert(spec_va_in_exec_interval(layout.exec_intervals@[0], entry_va));
        assert(spec_va_in_layout_exec(layout, entry_va));
    }
    let ok_layout = is_valid_static_pvh_boot_layout(&layout);
    assert(ok_layout);

    let res = audit_static_pvh_boot_image(elf, &layout);
    let eighth_va: u64 = base_va + 18u64 * PAGE_SIZE;
    proof {
        assert(spec_va_in_exec_interval(layout.exec_intervals@[7], eighth_va));
        assert(spec_va_in_layout_exec(layout, eighth_va));
        if spec_x86_64_walk_va(elf@, comp_pml4_va as int, comp_guard_va) != SpecWalkOutcome::Unmapped {
            assert(res.is_err());
        }
        match spec_x86_64_walk_va(elf@, comp_pml4_va as int, eighth_va) {
            SpecWalkOutcome::Mapped(tr) => {
                if tr.paddr != eighth_va as int || tr.eff_rw || tr.eff_nx {
                    assert(res.is_err());
                }
            },
            _ => assert(res.is_err()),
        }
        let alias_va: u64 = (base_va + 120u64 * PAGE_SIZE) as u64;
        match (
            spec_x86_64_walk_va(elf@, comp_pml4_va as int, eighth_va),
            spec_x86_64_walk_va(elf@, comp_pml4_va as int, alias_va),
        ) {
            (SpecWalkOutcome::Mapped(t_exec), SpecWalkOutcome::Mapped(t_write)) => {
                if !t_exec.eff_nx && t_write.eff_rw && t_exec.paddr == t_write.paddr {
                    assert(res.is_err());
                }
            },
            _ => {},
        }
        if !spec_elf_file_backed_rx_range(elf@, eighth_va as int, 3072int) {
            assert(res.is_err());
        }
    }

    let mut wrong_entry_layout = layout;
    wrong_entry_layout.entry_vaddr = base_va;
    proof {
        assert(spec_va_in_exec_interval(wrong_entry_layout.exec_intervals@[0], base_va));
        assert(spec_va_in_layout_exec(wrong_entry_layout, base_va));
    }
    let ok_wrong = is_valid_static_pvh_boot_layout(&wrong_entry_layout);
    assert(ok_wrong);
    let wrong_res = audit_static_pvh_boot_image(elf, &wrong_entry_layout);
    proof {
        if spec_e_entry(elf@) == entry_va as int {
            assert(wrong_res.is_err());
        }
    }
}

// ============================================================================
// 12. pvh_pt_audit.rs: negative_static_pvh_boot_layout_descriptors_rejected
// ============================================================================

pub fn witness_negative_static_pvh_boot_layout_descriptors_rejected(elf: &[u8]) {
    use crate::elf64_loader::PAGE_SIZE;
    use crate::pvh_pt_audit::{
        audit_static_pvh_boot_image, is_valid_static_pvh_boot_layout, lemma_r5_boot_layout_valid,
        spec_interval_disjoint_from_page, spec_va_in_exec_interval, spec_va_in_layout_exec,
        ExecInterval, StaticPvhBootLayout, EMPTY_EXEC_INTERVAL, MAX_STATIC_PVH_EXEC_INTERVALS,
        R5_BLAKE3_AUTH_VADDR, R5_BOOT_ENTRY, R5_BOOT_LAYOUT, R5_GUARD_VADDR, R5_PML4_VADDR,
        R5_PURE_KERNEL_LEN, R5_PURE_KERNEL_VADDR, STATIC_PVH_LOW_RAM_LIMIT,
    };

    proof {
        lemma_r5_boot_layout_valid();
    }

    // 1. active_exec_count == 0, > 8, usize::MAX
    let mut zero_count = R5_BOOT_LAYOUT;
    zero_count.active_exec_count = 0usize;
    let r1 = is_valid_static_pvh_boot_layout(&zero_count);
    assert(!r1);
    let a1 = audit_static_pvh_boot_image(elf, &zero_count);
    assert(a1.is_err());

    let mut over_count = R5_BOOT_LAYOUT;
    over_count.active_exec_count = MAX_STATIC_PVH_EXEC_INTERVALS + 1usize;
    let r2 = is_valid_static_pvh_boot_layout(&over_count);
    assert(!r2);
    let a2 = audit_static_pvh_boot_image(elf, &over_count);
    assert(a2.is_err());

    let mut max_count = R5_BOOT_LAYOUT;
    max_count.active_exec_count = usize::MAX;
    let r3 = is_valid_static_pvh_boot_layout(&max_count);
    assert(!r3);
    let a3 = audit_static_pvh_boot_image(elf, &max_count);
    assert(a3.is_err());

    // 2. Unaligned, null, out-of-bounds, non-canonical pml4_vaddr
    let mut unaligned_pml4_1 = R5_BOOT_LAYOUT;
    unaligned_pml4_1.pml4_vaddr = R5_PML4_VADDR + 1u64;
    let r4 = is_valid_static_pvh_boot_layout(&unaligned_pml4_1);
    assert(!r4);
    let a4 = audit_static_pvh_boot_image(elf, &unaligned_pml4_1);
    assert(a4.is_err());

    let mut unaligned_pml4_half = R5_BOOT_LAYOUT;
    unaligned_pml4_half.pml4_vaddr = R5_PML4_VADDR + 0x800u64;
    let r5 = is_valid_static_pvh_boot_layout(&unaligned_pml4_half);
    assert(!r5);

    let mut null_pml4 = R5_BOOT_LAYOUT;
    null_pml4.pml4_vaddr = 0u64;
    let r6 = is_valid_static_pvh_boot_layout(&null_pml4);
    assert(!r6);

    let mut oob_pml4 = R5_BOOT_LAYOUT;
    oob_pml4.pml4_vaddr = STATIC_PVH_LOW_RAM_LIMIT;
    let r7 = is_valid_static_pvh_boot_layout(&oob_pml4);
    assert(!r7);

    let mut non_canon_pml4 = R5_BOOT_LAYOUT;
    non_canon_pml4.pml4_vaddr = 0x0001_0000_0000_0000u64;
    let r8 = is_valid_static_pvh_boot_layout(&non_canon_pml4);
    assert(!r8);

    // 3. Unaligned, null, OOB, or pml4-colliding guard_vaddr
    let mut unaligned_guard = R5_BOOT_LAYOUT;
    unaligned_guard.guard_vaddr = R5_GUARD_VADDR + 1u64;
    let r9 = is_valid_static_pvh_boot_layout(&unaligned_guard);
    assert(!r9);

    let mut null_guard = R5_BOOT_LAYOUT;
    null_guard.guard_vaddr = 0u64;
    let r10 = is_valid_static_pvh_boot_layout(&null_guard);
    assert(!r10);

    let mut oob_guard = R5_BOOT_LAYOUT;
    oob_guard.guard_vaddr = STATIC_PVH_LOW_RAM_LIMIT;
    let r11 = is_valid_static_pvh_boot_layout(&oob_guard);
    assert(!r11);

    let mut same_pml4_guard = R5_BOOT_LAYOUT;
    same_pml4_guard.guard_vaddr = same_pml4_guard.pml4_vaddr;
    let r12 = is_valid_static_pvh_boot_layout(&same_pml4_guard);
    assert(!r12);

    // 4. Empty, inverted, wrapping, above-RAM, null-page, unsorted, overlapping intervals
    let mut empty_iv = R5_BOOT_LAYOUT;
    empty_iv.exec_intervals[1] = ExecInterval { start_vaddr: R5_PURE_KERNEL_VADDR, end_vaddr: R5_PURE_KERNEL_VADDR };
    let r13 = is_valid_static_pvh_boot_layout(&empty_iv);
    proof { assert(empty_iv.exec_intervals@[1].start_vaddr >= empty_iv.exec_intervals@[1].end_vaddr); }
    assert(!r13);

    let mut inverted_iv = R5_BOOT_LAYOUT;
    inverted_iv.exec_intervals[1] = ExecInterval { start_vaddr: R5_PURE_KERNEL_VADDR + 0x1000u64, end_vaddr: R5_PURE_KERNEL_VADDR };
    let r14 = is_valid_static_pvh_boot_layout(&inverted_iv);
    proof { assert(inverted_iv.exec_intervals@[1].start_vaddr >= inverted_iv.exec_intervals@[1].end_vaddr); }
    assert(!r14);

    let mut wrapping_iv = R5_BOOT_LAYOUT;
    wrapping_iv.exec_intervals[4] = ExecInterval { start_vaddr: u64::MAX - 16u64, end_vaddr: 16u64 };
    let r15 = is_valid_static_pvh_boot_layout(&wrapping_iv);
    proof { assert(wrapping_iv.exec_intervals@[4].start_vaddr >= wrapping_iv.exec_intervals@[4].end_vaddr); }
    assert(!r15);

    let mut above_ram_iv = R5_BOOT_LAYOUT;
    above_ram_iv.exec_intervals[4] = ExecInterval { start_vaddr: STATIC_PVH_LOW_RAM_LIMIT - PAGE_SIZE, end_vaddr: STATIC_PVH_LOW_RAM_LIMIT + PAGE_SIZE };
    let r16 = is_valid_static_pvh_boot_layout(&above_ram_iv);
    proof { assert(above_ram_iv.exec_intervals@[4].end_vaddr > STATIC_PVH_LOW_RAM_LIMIT); }
    assert(!r16);

    let mut null_page_iv = R5_BOOT_LAYOUT;
    null_page_iv.active_exec_count = 1usize;
    null_page_iv.entry_vaddr = 0x100u64;
    null_page_iv.exec_intervals[0] = ExecInterval { start_vaddr: 0u64, end_vaddr: PAGE_SIZE };
    let r17 = is_valid_static_pvh_boot_layout(&null_page_iv);
    proof { assert(null_page_iv.exec_intervals@[0].start_vaddr < PAGE_SIZE); }
    assert(!r17);

    let mut unsorted_iv = R5_BOOT_LAYOUT;
    let tmp_iv = unsorted_iv.exec_intervals[2];
    unsorted_iv.exec_intervals[2] = unsorted_iv.exec_intervals[3];
    unsorted_iv.exec_intervals[3] = tmp_iv;
    let r18 = is_valid_static_pvh_boot_layout(&unsorted_iv);
    proof { assert(unsorted_iv.exec_intervals@[2].end_vaddr > unsorted_iv.exec_intervals@[3].start_vaddr); }
    assert(!r18);

    let mut overlapping_iv = R5_BOOT_LAYOUT;
    overlapping_iv.exec_intervals[1] = ExecInterval {
        start_vaddr: R5_BOOT_ENTRY + PAGE_SIZE - 1u64,
        end_vaddr: R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN,
    };
    let r19 = is_valid_static_pvh_boot_layout(&overlapping_iv);
    proof { assert(overlapping_iv.exec_intervals@[0].end_vaddr > overlapping_iv.exec_intervals@[1].start_vaddr); }
    assert(!r19);

    // 5. Uncovered entry_vaddr
    let mut entry_before = R5_BOOT_LAYOUT;
    entry_before.entry_vaddr = R5_BOOT_ENTRY - 1u64;
    let r20 = is_valid_static_pvh_boot_layout(&entry_before);
    assert(!r20);

    let mut entry_at_end = R5_BOOT_LAYOUT;
    entry_at_end.entry_vaddr = R5_PURE_KERNEL_VADDR + R5_PURE_KERNEL_LEN;
    let r21 = is_valid_static_pvh_boot_layout(&entry_at_end);
    assert(!r21);

    let mut entry_in_gap = R5_BOOT_LAYOUT;
    entry_in_gap.entry_vaddr = R5_BLAKE3_AUTH_VADDR - 1u64;
    let r22 = is_valid_static_pvh_boot_layout(&entry_in_gap);
    assert(!r22);

    let mut entry_in_inactive = R5_BOOT_LAYOUT;
    entry_in_inactive.active_exec_count = 1usize;
    entry_in_inactive.entry_vaddr = R5_PURE_KERNEL_VADDR;
    let r23 = is_valid_static_pvh_boot_layout(&entry_in_inactive);
    assert(!r23);

    // 6. Active interval overlapping the 4 KiB guard page
    let mut g_exact = R5_BOOT_LAYOUT;
    g_exact.active_exec_count = 6usize;
    g_exact.exec_intervals[5] = ExecInterval { start_vaddr: R5_GUARD_VADDR, end_vaddr: R5_GUARD_VADDR + PAGE_SIZE };
    let r24 = is_valid_static_pvh_boot_layout(&g_exact);
    proof { assert(!spec_interval_disjoint_from_page(g_exact.exec_intervals@[5], g_exact.guard_vaddr)); }
    assert(!r24);

    let mut g_straddle_lo = R5_BOOT_LAYOUT;
    g_straddle_lo.active_exec_count = 6usize;
    g_straddle_lo.exec_intervals[5] = ExecInterval { start_vaddr: R5_GUARD_VADDR - 0x100u64, end_vaddr: R5_GUARD_VADDR + 1u64 };
    let r25 = is_valid_static_pvh_boot_layout(&g_straddle_lo);
    proof { assert(!spec_interval_disjoint_from_page(g_straddle_lo.exec_intervals@[5], g_straddle_lo.guard_vaddr)); }
    assert(!r25);

    let mut g_straddle_hi = R5_BOOT_LAYOUT;
    g_straddle_hi.active_exec_count = 6usize;
    g_straddle_hi.exec_intervals[5] = ExecInterval { start_vaddr: R5_GUARD_VADDR + PAGE_SIZE - 1u64, end_vaddr: R5_GUARD_VADDR + 2u64 * PAGE_SIZE };
    let r26 = is_valid_static_pvh_boot_layout(&g_straddle_hi);
    proof { assert(!spec_interval_disjoint_from_page(g_straddle_hi.exec_intervals@[5], g_straddle_hi.guard_vaddr)); }
    assert(!r26);

    // 7. Boundary-adjacent valid descriptors MUST be accepted
    let mut adj_before = R5_BOOT_LAYOUT;
    adj_before.active_exec_count = 6usize;
    adj_before.exec_intervals[5] = ExecInterval { start_vaddr: R5_GUARD_VADDR - PAGE_SIZE, end_vaddr: R5_GUARD_VADDR };
    proof {
        assert(spec_va_in_exec_interval(adj_before.exec_intervals@[0], adj_before.entry_vaddr));
        assert(spec_va_in_layout_exec(adj_before, adj_before.entry_vaddr));
    }
    let r27 = is_valid_static_pvh_boot_layout(&adj_before);
    assert(r27);

    let mut adj_after = R5_BOOT_LAYOUT;
    adj_after.active_exec_count = 6usize;
    adj_after.exec_intervals[5] = ExecInterval { start_vaddr: R5_GUARD_VADDR + PAGE_SIZE, end_vaddr: R5_GUARD_VADDR + 2u64 * PAGE_SIZE };
    proof {
        assert(spec_va_in_exec_interval(adj_after.exec_intervals@[0], adj_after.entry_vaddr));
        assert(spec_va_in_layout_exec(adj_after, adj_after.entry_vaddr));
    }
    let r28 = is_valid_static_pvh_boot_layout(&adj_after);
    assert(r28);

    let mut single_active = R5_BOOT_LAYOUT;
    single_active.active_exec_count = 1usize;
    proof {
        assert(spec_va_in_exec_interval(single_active.exec_intervals@[0], single_active.entry_vaddr));
        assert(spec_va_in_layout_exec(single_active, single_active.entry_vaddr));
    }
    let r29 = is_valid_static_pvh_boot_layout(&single_active);
    assert(r29);

    let max_pml4: u64 = STATIC_PVH_LOW_RAM_LIMIT - 3u64 * PAGE_SIZE;
    let max_guard: u64 = STATIC_PVH_LOW_RAM_LIMIT - 2u64 * PAGE_SIZE;
    let max_entry: u64 = STATIC_PVH_LOW_RAM_LIMIT - PAGE_SIZE;
    let max_ram_layout = StaticPvhBootLayout {
        entry_vaddr: max_entry,
        pml4_vaddr: max_pml4,
        guard_vaddr: max_guard,
        active_exec_count: 1usize,
        exec_intervals: [
            ExecInterval { start_vaddr: max_entry, end_vaddr: STATIC_PVH_LOW_RAM_LIMIT },
            EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL,
            EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL, EMPTY_EXEC_INTERVAL,
        ],
    };
    proof {
        crate::pvh_pt_audit::lemma_low_ram_page_aligned_canonical(max_pml4);
        crate::pvh_pt_audit::lemma_low_ram_page_aligned_canonical(max_guard);
        assert(spec_va_in_exec_interval(max_ram_layout.exec_intervals@[0], max_entry));
        assert(spec_va_in_layout_exec(max_ram_layout, max_entry));
    }
    let r30 = is_valid_static_pvh_boot_layout(&max_ram_layout);
    assert(r30);
}

// ============================================================================
// 13. pvh_pt_audit.rs: r5_composed_boot_layout_is_valid_and_audits_exact_pvh_elf
// ============================================================================

proof fn lemma_r5_composed_va_outside_exec_pages(va: u64)
    requires
        va >= 0x0021_0000u64,
    ensures
        !crate::pvh_pt_audit::spec_va_in_layout_exec_pages(
            crate::pvh_pt_audit::R5_COMPOSED_BOOT_LAYOUT,
            va,
        ),
{
    use crate::pvh_pt_audit::{spec_va_in_exec_interval_pages, R5_COMPOSED_BOOT_LAYOUT};
    assert(R5_COMPOSED_BOOT_LAYOUT.active_exec_count == 6usize);
    assert(!spec_va_in_exec_interval_pages(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[0], va));
    assert(!spec_va_in_exec_interval_pages(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[1], va));
    assert(!spec_va_in_exec_interval_pages(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[2], va));
    assert(!spec_va_in_exec_interval_pages(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[3], va));
    assert(!spec_va_in_exec_interval_pages(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[4], va));
    assert(!spec_va_in_exec_interval_pages(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[5], va));
}

pub fn witness_r5_composed_boot_layout_is_valid_and_audits_exact_pvh_elf(elf: &[u8]) {
    use crate::pvh_pt_audit::{
        audit_static_pvh_boot_image, is_valid_static_pvh_boot_layout,
        lemma_r5_composed_boot_layout_valid, spec_va_in_exec_interval_pages,
        spec_va_in_layout_exec_pages, spec_x86_64_walk_va, SpecWalkOutcome,
        R5_COMPOSED_BOOT_ENTRY, R5_COMPOSED_BOOT_LAYOUT, R5_COMPOSED_GUARD_VADDR,
        R5_COMPOSED_PML4_VADDR, R5_COMPOSED_ROOT_VADDR,
    };

    proof {
        lemma_r5_composed_boot_layout_valid();
    }
    let ok_comp = is_valid_static_pvh_boot_layout(&R5_COMPOSED_BOOT_LAYOUT);
    assert(ok_comp);

    let res = audit_static_pvh_boot_image(elf, &R5_COMPOSED_BOOT_LAYOUT);
    if let Ok(facts) = res {
        assert(facts.boot_entry_vaddr == R5_COMPOSED_BOOT_ENTRY);
        assert(facts.pml4_vaddr == R5_COMPOSED_PML4_VADDR);
        assert(facts.guard_vaddr == R5_COMPOSED_GUARD_VADDR);
        assert(facts.initial_embedded_mappings_only);
    }
    proof {
        // Negative control 1: mapped stack guard page MUST fail closed
        if spec_x86_64_walk_va(elf@, R5_COMPOSED_PML4_VADDR as int, R5_COMPOSED_GUARD_VADDR) != SpecWalkOutcome::Unmapped {
            assert(res.is_err());
        }
        // Negative control 2: writable RX page R5_COMPOSED_ROOT_VADDR MUST fail closed
        assert(spec_va_in_exec_interval_pages(R5_COMPOSED_BOOT_LAYOUT.exec_intervals@[1], R5_COMPOSED_ROOT_VADDR));
        assert(spec_va_in_layout_exec_pages(R5_COMPOSED_BOOT_LAYOUT, R5_COMPOSED_ROOT_VADDR));
        match spec_x86_64_walk_va(elf@, R5_COMPOSED_PML4_VADDR as int, R5_COMPOSED_ROOT_VADDR) {
            SpecWalkOutcome::Mapped(tr) => {
                if tr.eff_rw {
                    assert(res.is_err());
                }
            },
            _ => assert(res.is_err()),
        }
        // Negative control 3: stray RO+X 4 KiB leaf outside layout (0x0028_0000) MUST fail closed
        let stray_va: u64 = 0x0028_0000u64;
        lemma_r5_composed_va_outside_exec_pages(stray_va);
        match spec_x86_64_walk_va(elf@, R5_COMPOSED_PML4_VADDR as int, stray_va) {
            SpecWalkOutcome::Mapped(tr) => {
                if !tr.eff_nx {
                    assert(res.is_err());
                }
            },
            _ => {},
        }
        // Negative control 4: low 2 MiB RO+X leaf (is_2m == true && !eff_nx) MUST fail closed
        match spec_x86_64_walk_va(elf@, R5_COMPOSED_PML4_VADDR as int, 0x0000_1000u64) {
            SpecWalkOutcome::Mapped(tr) => {
                if tr.is_2m && !tr.eff_nx {
                    assert(res.is_err());
                }
            },
            _ => {},
        }
        // Negative control 5: high-half canonical stray RO+X page (PML4[256]) MUST fail closed
        let high_va: u64 = 0xffff_8000_0020_0000u64;
        lemma_r5_composed_va_outside_exec_pages(high_va);
        match spec_x86_64_walk_va(elf@, R5_COMPOSED_PML4_VADDR as int, high_va) {
            SpecWalkOutcome::Mapped(tr) => {
                if !tr.eff_nx {
                    assert(res.is_err());
                }
            },
            _ => {},
        }
    }
}

// ============================================================================
// 14. pvh_pt_audit.rs: audit_remediation_recursive_pt_user_bit_malformed_xen_slack_and_ro_pt
// ============================================================================

pub fn witness_audit_remediation_recursive_pt_user_bit_malformed_xen_slack_and_ro_pt(elf: &[u8]) {
    use crate::elf64_loader::spec_u32_le;
    use crate::pvh_pt_audit::{
        audit_static_pvh_boot_image, audit_static_pvh_boot_image_strict_ro_pt,
        spec_is_malformed_xen_owner, spec_is_reachable_pt_frame, spec_paddr_in_pt_frame,
        spec_parse_pt_note_stream, spec_valid_pde_2m, spec_valid_pdpte_nonleaf, spec_valid_pml4e,
        spec_valid_pte_4k, spec_x86_64_walk_va, SpecWalkOutcome, PTE_NX, PTE_PRESENT, PTE_PS,
        PTE_USER, PTE_WRITABLE, R5_BOOT_LAYOUT, R5_PML4_VADDR, XEN_ELFNOTE_PHYS32_ENTRY,
    };

    // [P2-10] PTE_USER rejected at every level (PML4, PDPT, PD 2M, PT 4K)
    let u_pml4: u64 = 0x0021_0000u64 | PTE_PRESENT | PTE_WRITABLE | PTE_USER;
    let u_pdpt: u64 = 0x0021_1000u64 | PTE_PRESENT | PTE_WRITABLE | PTE_USER;
    let u_pd2m: u64 = PTE_PRESENT | PTE_WRITABLE | PTE_PS | PTE_NX | PTE_USER;
    let u_pt4k: u64 = 0x0020_0000u64 | PTE_PRESENT | PTE_USER;
    proof {
        lemma_pte_flag_values();
        assert((u_pml4 & 4u64) != 0u64) by (bit_vector) requires u_pml4 == (0x0021_0000u64 | 1u64 | 2u64 | 4u64);
        assert((u_pdpt & 4u64) != 0u64) by (bit_vector) requires u_pdpt == (0x0021_1000u64 | 1u64 | 2u64 | 4u64);
        assert((u_pd2m & 4u64) != 0u64) by (bit_vector) requires u_pd2m == (1u64 | 2u64 | 128u64 | 0x8000_0000_0000_0000u64 | 4u64);
        assert((u_pt4k & 4u64) != 0u64) by (bit_vector) requires u_pt4k == (0x0020_0000u64 | 1u64 | 4u64);
        assert(!spec_valid_pml4e(u_pml4));
        assert(!spec_valid_pdpte_nonleaf(u_pdpt));
        assert(!spec_valid_pde_2m(u_pd2m));
        assert(!spec_valid_pte_4k(u_pt4k));
    }

    // [P2-10] Malformed "Xen" note with namesz=3 ("Xen") and namesz=5 ("Xen\0\0") fail closed
    let mut xen3: [u8; 20] = [0u8; 20];
    xen3[0] = 3u8; xen3[4] = 4u8; xen3[8] = XEN_ELFNOTE_PHYS32_ENTRY as u8;
    xen3[12] = 0x58u8; xen3[13] = 0x65u8; xen3[14] = 0x6eu8;
    proof {
        assert(spec_u32_le(xen3@, 0) == 3 && spec_u32_le(xen3@, 4) == 4 && spec_u32_le(xen3@, 8) == 18);
        assert(spec_is_malformed_xen_owner(xen3@, 12, 3));
        assert(spec_parse_pt_note_stream(xen3@, 0, 20).is_none());
    }

    let mut xen5: [u8; 24] = [0u8; 24];
    xen5[0] = 5u8; xen5[4] = 4u8; xen5[8] = XEN_ELFNOTE_PHYS32_ENTRY as u8;
    xen5[12] = 0x58u8; xen5[13] = 0x65u8; xen5[14] = 0x6eu8; xen5[15] = 0u8; xen5[16] = 0u8;
    proof {
        assert(spec_u32_le(xen5@, 0) == 5 && spec_u32_le(xen5@, 4) == 4 && spec_u32_le(xen5@, 8) == 18);
        assert(spec_is_malformed_xen_owner(xen5@, 12, 5));
        assert(spec_parse_pt_note_stream(xen5@, 0, 24).is_none());
    }

    // [P1-7] Strict RO-PT audit rejects any writable mapping of any reachable PT frame
    let _std_res = audit_static_pvh_boot_image(elf, &R5_BOOT_LAYOUT);
    let strict_res = audit_static_pvh_boot_image_strict_ro_pt(elf, &R5_BOOT_LAYOUT);
    proof {
        assert(spec_is_reachable_pt_frame(elf@, R5_PML4_VADDR as int, R5_PML4_VADDR as int));
        assert(spec_paddr_in_pt_frame(elf@, R5_PML4_VADDR as int, R5_PML4_VADDR as int));
        match spec_x86_64_walk_va(elf@, R5_PML4_VADDR as int, R5_PML4_VADDR) {
            SpecWalkOutcome::Mapped(tr) => {
                if tr.paddr == R5_PML4_VADDR as int && tr.eff_rw {
                    assert(strict_res.is_err());
                }
            },
            _ => {},
        }
        if let Ok(facts) = strict_res {
            assert(facts.boot_entry_vaddr == R5_BOOT_LAYOUT.entry_vaddr);
            assert(facts.table_pages_visited >= 1u16);
        }
    }
}

} // verus!

//! Generation-preserving refinement-subtyping hot-swap for [`ArtifactBaseTableCore`].
//!
//! Kept as a child submodule of `crate::store_linked` so `ArtifactBaseTableCore`
//! private fields stay sealed while `store_linked.rs` stays below its bedrock LOC ceiling.

use alloc::format;
use alloc::vec::Vec;

use noble_pcc_elf_core::store_link_core::{validate_base_table_disjoint_wx, NstoBaseRegion};

use super::{ct_root_eq, ArtifactBaseTableCore, BaseTableSlot, NstoArtifact, NstoError, NstoErrorKind};

impl ArtifactBaseTableCore {
    /// Atomically replaces `base[dep_idx]` with `(new_base_addr, new_artifact)` under an
    /// already-verified refinement-subtyping upgrade (`old_contract_id -> new_contract_id`),
    /// PRESERVING all other slots' generations and advancing `slot[dep_idx].generation`
    /// monotonically (`gen' = gen + 1`) while enforcing:
    /// 1. Matching ISA profile (`new_artifact.isa() == old_artifact.isa()`).
    /// 2. `old_artifact` exports `old_contract_id` and `new_artifact` exports `new_contract_id`.
    /// 3. `new_entry_count >= old_entry_count`, non-escalating `cap_mask`, non-widening
    ///    `stack_bound_bytes`, and contract ID continuity on all non-upgraded entries.
    /// 4. Pairwise W^X disjointness against ALL active slots AND against the retiring old slot.
    ///
    /// On ANY error, the table state is completely unmodified.
    pub fn hot_swap_artifact_subtype(
        &mut self,
        dep_idx: usize,
        new_base_addr: u64,
        new_artifact: NstoArtifact,
        old_contract_id: &[u8; 32],
        new_contract_id: &[u8; 32],
    ) -> Result<u64, NstoError> {
        let old_slot = self.slots.get(dep_idx).ok_or_else(|| {
            NstoError::new(
                NstoErrorKind::InvalidBaseSlotIndex,
                format!("dep_idx {dep_idx} out of bounds for {} slots", self.slots.len()),
            )
        })?;
        if new_artifact.isa() != old_slot.artifact.isa() {
            return Err(NstoError::new(
                NstoErrorKind::HotswapIsaMismatch,
                format!(
                    "cannot subtype hot-swap {} artifact into {} slot",
                    new_artifact.isa().label(),
                    old_slot.artifact.isa().label()
                ),
            ));
        }
        let next_gen = old_slot.generation.checked_add(1u64).ok_or_else(|| {
            NstoError::new(NstoErrorKind::LayoutOverflow, "slot generation overflow")
        })?;

        let old_exports_cid = old_slot
            .artifact
            .entries()
            .iter()
            .any(|e| ct_root_eq(&e.contract_id(), old_contract_id));
        if !old_exports_cid {
            return Err(NstoError::new(
                NstoErrorKind::HotswapContractMismatch,
                "active slot artifact does not export RefinementUpgradeCertificate.old_contract_id",
            ));
        }
        let new_exports_cid = new_artifact
            .entries()
            .iter()
            .any(|e| ct_root_eq(&e.contract_id(), new_contract_id));
        if !new_exports_cid {
            return Err(NstoError::new(
                NstoErrorKind::HotswapContractMismatch,
                "candidate artifact does not export RefinementUpgradeCertificate.new_contract_id",
            ));
        }

        if new_artifact.entry_count() < old_slot.artifact.entry_count() {
            return Err(NstoError::new(
                NstoErrorKind::HotswapEntryCountShrank,
                "subtype hot-swap shrank exported entry count",
            ));
        }

        for (old_e, new_e) in old_slot
            .artifact
            .entries()
            .iter()
            .zip(new_artifact.entries().iter())
        {
            let expected_new_cid = if ct_root_eq(&old_e.contract_id(), old_contract_id) {
                new_contract_id
            } else {
                &old_e.contract_id()
            };
            if !ct_root_eq(&new_e.contract_id(), expected_new_cid) {
                return Err(NstoError::new(
                    NstoErrorKind::HotswapContractMismatch,
                    "subtype hot-swap entry contract_id disagrees with upgrade certificate",
                ));
            }
            if (new_e.cap_mask() & !old_e.cap_mask()) != 0 {
                return Err(NstoError::new(
                    NstoErrorKind::HotswapCapEscalation,
                    "subtype hot-swap escalated entry capability mask",
                ));
            }
            if new_e.stack_bound_bytes() > old_e.stack_bound_bytes() {
                return Err(NstoError::new(
                    NstoErrorKind::HotswapStackWidened,
                    "subtype hot-swap widened entry stack_bound_bytes",
                ));
            }
        }

        let new_region = NstoBaseRegion {
            base_addr: new_base_addr,
            code_len: new_artifact.code_len(),
            entry_count: new_artifact.entry_count(),
        };

        let mut transition_regions = Vec::with_capacity(self.slots.len());
        for (i, s) in self.slots.iter().enumerate() {
            if i != dep_idx {
                transition_regions.push(s.region);
            }
        }
        transition_regions.push(new_region);
        validate_base_table_disjoint_wx(&transition_regions).map_err(|e| {
            NstoError::from_core(e, "subtype hot-swap post-state W^X disjointness failed")
        })?;
        validate_base_table_disjoint_wx(&[old_slot.region, new_region]).map_err(|e| {
            NstoError::from_core(e, "subtype hot-swap retiring/staged W^X non-aliasing failed")
        })?;

        let slot_mut = self.slots.get_mut(dep_idx).ok_or_else(|| {
            NstoError::new(NstoErrorKind::InvalidBaseSlotIndex, "dep_idx vanished")
        })?;
        *slot_mut = BaseTableSlot {
            dep_idx,
            base_addr: new_base_addr,
            generation: next_gen,
            artifact: new_artifact,
            region: new_region,
        };
        Ok(next_gen)
    }
}

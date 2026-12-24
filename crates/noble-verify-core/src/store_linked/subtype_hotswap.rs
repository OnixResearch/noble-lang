//! Generation-preserving refinement-subtyping hot-swap for [`ArtifactBaseTableCore`].

use alloc::format;

use super::{ct_root_eq, ArtifactBaseTableCore, StoreCasNode, StoreDagError, StoreDagErrorKind};

impl ArtifactBaseTableCore {
    pub fn hot_swap_node_subtype(
        &mut self,
        dep_idx: usize,
        new_base_addr: u64,
        new_node: StoreCasNode,
        old_contract_id: &[u8; 32],
        new_contract_id: &[u8; 32],
    ) -> Result<u64, StoreDagError> {
        let old_slot = self.slots.get(dep_idx).ok_or_else(|| {
            StoreDagError::new(StoreDagErrorKind::InvalidBaseSlotIndex, format!("dep_idx {dep_idx} out of bounds for {} slots", self.slots.len()))
        })?;
        if new_node.isa() != old_slot.node.isa() {
            return Err(StoreDagError::new(
                StoreDagErrorKind::HotswapIsaMismatch,
                format!("cannot subtype hot-swap {} CAS node into {} slot", new_node.isa().as_str(), old_slot.node.isa().as_str()),
            ));
        }
        if !old_slot.node.entries().iter().any(|e| ct_root_eq(&e.contract_id(), old_contract_id)) {
            return Err(StoreDagError::new(StoreDagErrorKind::HotswapContractMismatch, "active slot node does not export RefinementUpgradeCertificate.old_contract_id"));
        }
        if !new_node.entries().iter().any(|e| ct_root_eq(&e.contract_id(), new_contract_id)) {
            return Err(StoreDagError::new(StoreDagErrorKind::HotswapContractMismatch, "candidate node does not export RefinementUpgradeCertificate.new_contract_id"));
        }
        if new_node.entry_count() < old_slot.node.entry_count() {
            return Err(StoreDagError::new(StoreDagErrorKind::HotswapEntryCountShrank, "subtype hot-swap shrank exported entry count"));
        }
        for (old_e, new_e) in old_slot.node.entries().iter().zip(new_node.entries().iter()) {
            let expected_cid = if ct_root_eq(&old_e.contract_id(), old_contract_id) { new_contract_id } else { &old_e.contract_id() };
            if !ct_root_eq(&new_e.contract_id(), expected_cid) {
                return Err(StoreDagError::new(StoreDagErrorKind::HotswapContractMismatch, "subtype hot-swap entry contract_id disagrees with upgrade certificate"));
            }
            if (new_e.cap_mask() & !old_e.cap_mask()) != 0 {
                return Err(StoreDagError::new(StoreDagErrorKind::HotswapCapEscalation, "subtype hot-swap escalated entry capability mask"));
            }
            if new_e.stack_bound_bytes() > old_e.stack_bound_bytes() {
                return Err(StoreDagError::new(StoreDagErrorKind::HotswapStackWidened, "subtype hot-swap widened entry stack_bound_bytes"));
            }
        }
        self.commit_hot_swap(dep_idx, new_base_addr, new_node, "subtype hot-swap")
    }
}

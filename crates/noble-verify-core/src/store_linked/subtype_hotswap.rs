//! Generation-preserving refinement-subtyping hot-swap for [`ArtifactBaseTableCore`].
use alloc::format;
use crate::recipe::ensure;
use super::{ct_root_eq, ArtifactBaseTableCore, StoreCasNode, StoreDagError, StoreDagErrorKind as K};

impl ArtifactBaseTableCore {
    pub fn hot_swap_node_subtype(&mut self, dep_idx: usize, new_base_addr: u64, new_node: StoreCasNode, old_contract_id: &[u8; 32], new_contract_id: &[u8; 32]) -> Result<u64, StoreDagError> {
        let old = self.slots.get(dep_idx).ok_or_else(|| StoreDagError::new(K::InvalidBaseSlotIndex, format!("dep_idx {dep_idx} OOB ({})", self.slots.len())))?;
        ensure!(new_node.isa() == old.node.isa(), StoreDagError::new(K::HotswapIsaMismatch, format!("cannot subtype hot-swap {} into {}", new_node.isa().as_str(), old.node.isa().as_str())));
        ensure!(old.node.entries().iter().any(|e| ct_root_eq(&e.contract_id(), old_contract_id)), StoreDagError::new(K::HotswapContractMismatch, "active slot missing old_contract_id"));
        ensure!(new_node.entries().iter().any(|e| ct_root_eq(&e.contract_id(), new_contract_id)), StoreDagError::new(K::HotswapContractMismatch, "candidate missing new_contract_id"));
        ensure!(new_node.entry_count() >= old.node.entry_count(), StoreDagError::new(K::HotswapEntryCountShrank, "subtype hot-swap shrank entry count"));
        for (oe, ne) in old.node.entries().iter().zip(new_node.entries().iter()) {
            let exp = if ct_root_eq(&oe.contract_id(), old_contract_id) { new_contract_id } else { &oe.contract_id() };
            ensure!(ct_root_eq(&ne.contract_id(), exp), StoreDagError::new(K::HotswapContractMismatch, "subtype entry contract_id disagrees with upgrade"));
            ensure!((ne.cap_mask() & !oe.cap_mask()) == 0, StoreDagError::new(K::HotswapCapEscalation, "subtype hot-swap escalated cap_mask"));
            ensure!(ne.stack_bound_bytes() <= oe.stack_bound_bytes(), StoreDagError::new(K::HotswapStackWidened, "subtype hot-swap widened stack_bound_bytes"));
        }
        self.commit_hot_swap(dep_idx, new_base_addr, new_node, "subtype hot-swap")
    }
}

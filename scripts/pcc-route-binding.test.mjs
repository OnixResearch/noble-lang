import { test, expect } from "bun:test";
import { requireRouteBinding } from "./pcc-route-binding.mjs";

test("another lowering, symbol, or allocation cannot fill a linked coverage slot", () => {
  const compiled = { fn_name: "parse", ssa_blake3: "a".repeat(64), caller_len: 16,
    linked_text_len: 20, raw_linked_text_blake3: "b".repeat(64) };
  const receipt = {
    schema: "noble-pcc-store-world-regalloc-verify/v1", verification_scope: "component_elf_so_regalloc_linked",
    semantic_depth: "source_refinement", entry_pre_inhabited: true, entry_pre_inhabited_verified: true,
    source_equivalence_verified: true, access_safety_verified: true, release_eligible: false,
    status: "verified", verified: true, trust_model: "unpinned-dev", fn_name: "parse", elf_symbol: "parse",
    ssa_blake3: compiled.ssa_blake3, alloc_map_blake3: "c".repeat(64), stmt_blake3: "d".repeat(64),
    semantics_blake3: "e".repeat(64), raw_text_blake3: compiled.raw_linked_text_blake3,
    elf_text_len: 20, whole_linked_text_len: 20, caller_text_len: 16, axioms: [],
  };
  const bind = (change) => requireRouteBinding("regalloc_linked", compiled, { ...receipt, ...change }, receipt.alloc_map_blake3);
  bind({});
  for (const [field, value] of Object.entries({ verification_scope: "component_elf_so_regalloc_leaf", elf_symbol: "gate",
    ssa_blake3: "f".repeat(64), raw_text_blake3: "e".repeat(64), alloc_map_blake3: "d".repeat(64),
    semantic_depth: "lowered_program_execution", entry_pre_inhabited_verified: false,
    source_equivalence_verified: false, access_safety_verified: false, release_eligible: true,
    elf_text_len: 16, caller_text_len: 20, whole_linked_text_len: 16 })) {
    expect(() => bind({ [field]: value })).toThrow(`mismatched ${field}`);
  }
  expect(() => bind({ axioms: undefined })).toThrow("incomplete");
  const leaf = { ...receipt, verification_scope: "component_elf_so_regalloc_leaf", caller_text_len: 20,
    semantic_depth: "lowered_program_execution", entry_pre_inhabited_verified: false,
    source_equivalence_verified: false, access_safety_verified: false };
  const artifact = { ...compiled, raw_text_blake3: receipt.raw_text_blake3, regalloc_text_len: 20 };
  requireRouteBinding("regalloc_leaf", artifact, leaf, receipt.alloc_map_blake3);
  expect(() => requireRouteBinding("regalloc_leaf", artifact, { ...leaf, source_equivalence_verified: true },
    receipt.alloc_map_blake3)).toThrow("mismatched source_equivalence_verified");
});

// A successful diagnostic receipt covers one lowering and one exported symbol only.
export function requireRouteBinding(route, compiled, verified, mapDigest) {
  const linked = route === "regalloc_linked";
  if (!linked && route !== "regalloc_leaf") throw new Error(`unknown route ${route}`);
  const raw = linked ? compiled.raw_linked_text_blake3 : compiled.raw_text_blake3;
  const length = linked ? compiled.linked_text_len : compiled.regalloc_text_len;
  const expected = {
    schema: "noble-pcc-store-world-regalloc-verify/v1",
    verification_scope: `component_elf_so_${route}`,
    status: "verified", verified: true, trust_model: "unpinned-dev",
    semantic_depth: linked ? "source_refinement" : "lowered_program_execution",
    source_equivalence_verified: linked, access_safety_verified: linked,
    entry_pre_inhabited: true, entry_pre_inhabited_verified: linked, release_eligible: false,
    fn_name: compiled.fn_name, elf_symbol: compiled.fn_name,
    ssa_blake3: compiled.ssa_blake3, alloc_map_blake3: mapDigest,
    raw_text_blake3: raw, elf_text_len: length, whole_linked_text_len: length,
    caller_text_len: linked ? compiled.caller_len : length,
  };
  if (!compiled.fn_name || !Number.isSafeInteger(length) || length <= 0 ||
      !Number.isSafeInteger(expected.caller_text_len) || expected.caller_text_len <= 0 ||
      expected.caller_text_len > length || !Array.isArray(verified.axioms) ||
      ![raw, compiled.ssa_blake3, mapDigest, verified.stmt_blake3, verified.semantics_blake3]
        .every((d) => typeof d === "string" && /^[a-f0-9]{64}$/.test(d))) {
    throw new Error(`incomplete ${route} diagnostic evidence`);
  }
  for (const [field, value] of Object.entries(expected)) {
    if (value === undefined || verified[field] !== value) throw new Error(`${route} ${compiled.fn_name}: mismatched ${field}`);
  }
}

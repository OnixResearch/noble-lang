## Architecture & Trust Boundaries

1. **Pure Mathematical Reference Specs:** Each entry in `NobleStandardsSpecLib.lean` is written directly from the published RFC/FIPS/SP-800 mathematical specification (minimal, human-auditable Lean definitions with zero compiler/x86/regalloc details) and checked against official CAVP/ACVP/RFC test vectors inside Lean (`rfl` / pure kernel reduction, `0` native axioms).
2. **Dossier Proof Binding:** `crates/noble-spec-dossier/` requires `standard_spec_theorem` + `standard_spec_export_blake3` on release-tier crypto/parser dossiers and verifies the correspondence theorem through the pinned Lean 4.35 + `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid` pipeline.
3. **Immutable `spec_id` Discipline:** Consistent with `AGENTS.md §1`, implementation agents remain strictly forbidden (`E_SPEC_WRITE_FORBIDDEN`) from modifying frozen dossiers or `NobleStandardsSpecLib.lean`.

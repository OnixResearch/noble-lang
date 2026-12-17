## Architecture & Trust Boundaries

1. **Untrusted Discovery, Trusted Proof Gate:** `vein --find-semantic-drift` uses `bv_decide` strictly as an untrusted counterexample/discovery probe outside Noble's canonical proof set; every emitted consolidation or Rust ↔ Nickel equivalence certificate (`EquivCerts.lean`, `RustNickelEquivCerts.lean`) MUST use pure-kernel Lean 4 (`0 sorryAx`, `0` native axioms) and pass Noble's triple-kernel policy before admission.
2. **Kiln & Bedrock Safety:** Every `vein` scan/consolidation invocation in `workflows/noble-vein-audit.ncl` passes `--respect-kiln-claims` and respects `docs/tcb-rule-ledger.json` bedrock LOC ceilings (`check-tcb-hygiene` `14/14` + `check-tcb-rule-ledger` `0` errors after any `--apply`).
3. **Mneme Lifecycle Continuity:** `--emit-mneme --mneme-prev-state` emits v2 resolved tombstones when duplicated validators are consolidated into `noble-pcc-elf-core`, keeping Noble's Mneme engineering memory automatically up to date.

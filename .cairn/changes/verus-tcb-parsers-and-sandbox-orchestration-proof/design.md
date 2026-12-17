## Architecture & Trust Boundaries

1. **Verus-Verified TCB Parsers:** Move every security-critical byte/text parser (`strict_json`, `ExportDag`, `witness_envelope`, `.nssa` lexer/parser) into Verus-verified `#![no_std]` cores proving injectivity, canonical formatting, duplicate-key rejection, bounded recursion, and panic-freedom.
2. **Verus-Verified Sandbox & Staging Decisions:** `crates/noble-pcc/src/release/{base_olean_stage,option_b_sandbox,check}.rs` become thin I/O adapters delegating all cache-key derivation, `LEAN_PATH` ordering, cBPF instruction array construction, and triple-kernel verdict aggregation to Verus-verified pure cores.
3. **Downward Unverified-LOC Ratchet:** Moving logic into Verus-verified cores strictly shrinks unverified Rust LOC in `crates/noble-pcc/src/` and `crates/noble-verify-core/src/`, tracked in `docs/tcb.lock` (`verus_verified: true`) and `docs/tcb-rule-ledger.json`.

# Multi-module `.nsto` DAG linker and live zero-downtime W^X hot-swap

## ADDED Requirements

### Requirement: NLINK-DAG-01
r[NLINK-DAG-01]

The `.nsto` DAG linker MUST resolve arbitrary acyclic multi-module `.nssa` dependency graphs by 4-layer BLAKE3 identity (`spec_id`, `contract_id`, `abi_id`), populate `ArtifactBaseTable` slots, and verify transitive inclusive stack and instruction bounds via `store_link_core`.

#### Scenario: NLINK-CASE-01 4-module diamond DAG links and executes end-to-end

- GIVEN a 4-module diamond `.nssa` DAG (`top -> {left, right} -> leaf`) compiled to `.nsto` artifacts
- WHEN linked and admitted through `noble-store-core` / `noble-witness-check`
- THEN all 4 modules resolve into disjoint `ArtifactBaseTable` slots with verified transitive stack/instruction bounds and bit-exact execution

### Requirement: NLINK-HOTSWAP-01
r[NLINK-HOTSWAP-01]

`tools/noble-execd` and `noble-embed` (PVH) MUST perform live generational hot-swap strictly through Verus-verified `wx_hotswap_core` transitions (`RwNx -> RxUnflushed -> RxReady -> Active`, revoking the old slot) with zero downtime and atomic rollback on any verification or crash failure.

#### Scenario: NLINK-CASE-02 live callee hot-swap upgrades running service with zero dropped requests

- GIVEN a running multi-module service in `noble-execd` (and PVH) handling continuous traffic
- WHEN a tighter verified callee `C'` is hot-swapped live
- THEN zero requests fail, callers remain valid without re-proof, old slot transitions to `Revoked`, and an injected bad `C''` rolls back cleanly leaving `C'` active

### Requirement: NLINK-SUBTYPE-01
r[NLINK-SUBTYPE-01]

`.nsto` and `noble-iroh-store` MUST store content-addressed **refinement subtyping certificate edges** (`refine_type_id_A <: refine_type_id_B`, verified by `vc_cert_checker_core` / `NLD1`) and permit zero-reproof live callee upgrades `C -> C'` whenever `C'` has contravariantly wider input refinements (`in_C <: in_C'`), covariantly narrower output refinements (`out_C' <: out_C`), and tighter resource bounds (`stack'/insn' <= stack/insn`), rejecting inverted or weakened variance fail-closed (`E_NSTO_SUBTYPE_VARIANCE_VIOLATION`).

#### Scenario: NLINK-CASE-02B tighter-output / wider-input callee hot-swaps zero-reproof via stored subtyping edge

- GIVEN a live caller expecting callee `C : (u64 where self <= 1024) -> (u64 where self <= 4096)` and a candidate upgrade `C' : (u64 where self <= 4096) -> (u64 where self <= 1024)` paired with verified subtyping edges in `.nsto`
- WHEN `C'` is submitted for live hot-swap (vs a weakened `C''` returning `u64 where self <= 8192`)
- THEN `C'` commits atomically into `ArtifactBaseTable` with zero caller reproof while `C''` fails closed with `E_NSTO_SUBTYPE_VARIANCE_VIOLATION`

### Requirement: NLINK-SAFETY-01
r[NLINK-SAFETY-01]

Live `.nsto` linking and hot-swap MUST fail closed on dependency cycles, self-evicting live callees (`HotswapDepEvicted`), loosened callee stack/instruction bounds, or un-flushed TLB execution attempts.

#### Scenario: NLINK-CASE-03 cyclic graph and loosened-bound hot-swap rejected fail-closed

- GIVEN a cyclic `.nsto` graph (`A -> B -> A`) and a hot-swap callee whose `max_stack_bytes` exceeds the caller's contract
- WHEN submitted to the linker and hot-swap controller
- THEN both are rejected fail-closed with zero mutation to active slots or page permissions

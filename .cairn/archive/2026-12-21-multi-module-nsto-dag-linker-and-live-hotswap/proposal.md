## Why

Verus-verified primitives (`store_link_core`, `wx_hotswap_core`, `execd_slot_core`, `ArtifactBaseTable`) already prove cycle-freedom, non-self-eviction, and W^X generational state transitions for individual `.nsto` units, and `StoreLinkedBaseSem.lean` / `NobleCompanionLinkSoundSem.lean` prove linked-call soundness. However, Noble does not yet have an **end-to-end multi-module `.nsto` DAG linker and live zero-downtime hot-swap runtime** resolving arbitrary multi-module `.nssa` dependency graphs and performing atomic generational upgrades + rollback inside `tools/noble-execd` and bare-metal PVH unikernels.

## What Changes

- Build a multi-module `.nsto` DAG linker (`crates/noble-store-core/` + `crates/noble-lower/`) that resolves arbitrary acyclic `.nssa` module graphs by 4-layer content-addressed `abi_id`/`contract_id`, binds `ArtifactBaseTable` trampoline slots, and certifies transitive resource/stack bounds (`caller_to_callee_inclusive_contract`). r[NLINK-DAG-01]
- Wire live zero-downtime generational hot-swap (`wx_begin_stage` -> `wx_seal_rx_after_verify` -> `wx_mark_tlb_flushed` -> `wx_commit_hotswap`) with atomic rollback and non-eviction guards (`check_hotswap_dep_not_evicted`) into both `tools/noble-execd` and the bare-metal PVH unikernel (`noble-embed`). r[NLINK-HOTSWAP-01]
- Store first-class content-addressed **refinement subtyping certificate edges** (`refine_type_id_A <: refine_type_id_B`, checked in `< 1 ms` via `vc_cert_checker_core` / lifted to `NLD1`) inside `.nsto` / `noble-iroh-store`, enabling contravariant-input / covariant-output zero-reproof live hot-swap (`C -> C'`) across callers without recompiling or re-proving dependent callers. r[NLINK-SUBTYPE-01]
- Enforce fail-closed cycle rejection, ABI/stack-bound regression rejection, inverted-variance subtyping rejection, and zero-rebuild caller preservation (`caller_admitted_under_tighter_callee`) during live hot-swap upgrades, backed by a deterministic multi-module chaos/crash-recovery test suite. r[NLINK-SAFETY-01]

## Impact

Unlocks full modular verified software composition: multi-module Noble applications can link arbitrary verified libraries and upgrade individual callees live in production with zero downtime, zero caller reproof when contracts tighten, and zero W^X or use-after-revoke windows.

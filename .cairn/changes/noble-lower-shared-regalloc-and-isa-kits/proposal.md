## Why

Today, `crates/noble-lower/` couples register allocation, liveness, spill-frame planning, parallel-copy resolution, and `locations/v2` report generation directly to x86-64 (`store_world_regalloc.rs`), while AArch64 has only hand-selected crypto/parser emitters and RISC-V 64 has no Rust backend yet. Duplicating liveness, interval allocation, spilling, and `locations/v2` emission across every ISA multiplies maintenance cost and slows down multi-ISA parity. Borrowing the cleanest engineering pattern from target-independent linear-scan IRs (while keeping `noble-lower` 100% untrusted and `.nssa` minimal and GC-free) lets one shared allocator drive compact per-ISA backend kits across x86-64, AArch64, and RISC-V 64.

## What Changes

- Extract a target-independent, deterministic **hole-aware linear-scan register allocator, liveness/spill/frame planner, cycle-safe parallel-copy resolver, and `locations/v2` report generator** in `crates/noble-lower/src/shared_ra/` (`#![forbid(unsafe_code)]`, zero `#[allow]`, deterministic `BTreeMap`/`BTreeSet` iteration). r[LOWRA-CORE-01]
- Propagate **value-pinned refinement/range/non-null/borrow facts** from `.nssa` (`nssa-first-order-refinement-types`) through `noble-lower`'s internal virtual-register MIR (enforcing that no fact may float above the guard justifying it) to enable dead-branch elimination and bounds-check elision while keeping all optimizations 100% untrusted and verified downstream by consumer-owned PCC (`NobleNativeRefine` / `Aarch64NativeRefine` / `Riscv64LowerRefinement`). r[LOWRA-FACTS-01]
- Define a compact `TargetBackendKit` trait in `crates/noble-lower/src/shared_ra/kit.rs` encapsulating ISA register files, calling-convention callee-saved masks, instruction selection strictly over constructor-audited typed enums (`X86Inst`, `A64Inst`, `Rv64Inst`), prologue/epilogue templates, and target peepholes — migrating x86-64 `store_world_regalloc` onto `shared_ra` with zero performance/code-size regression and unblocking general AArch64 and RISC-V 64 lowering. r[LOWRA-KITS-01]

## Impact

Eliminates duplicated register-allocation and `locations/v2` machinery across targets, turns AArch64 and RISC-V 64 general lowering into compact backend kits over one shared deterministic allocator, and leverages `.nssa` refinement facts for tighter native machine code with zero TCB expansion.

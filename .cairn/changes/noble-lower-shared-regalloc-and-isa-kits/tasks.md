## Phase 1: Target-Independent `shared_ra` Core & `TargetBackendKit` Trait

- [ ] [serial] Implement `crates/noble-lower/src/shared_ra/` (`#![forbid(unsafe_code)]`, zero `#[allow]`): dense vreg MIR, liveness & lifetime-hole analysis, hole-aware linear-scan register allocator, exact spill-frame planner, cycle-safe parallel-copy resolver, and `locations/v2` report builder. r[LOWRA-CORE-01]
- [ ] [serial] Define `TargetBackendKit` trait (`shared_ra/kit.rs`) separating ISA register classes, fixed-reg constraints, ABI callee-saved masks, typed instruction selection, and prologue/epilogue emission. r[LOWRA-KITS-01]

## Phase 2: Value-Pinned Refinement Fact Propagation

- [ ] [serial] Propagate `.nssa` refinement/range/alignment/borrow facts through `shared_ra` MIR (enforcing guard-dominance pinning) for redundant bounds-check and dead-branch elision, verified by downstream `NobleNativeRefine` positive + tampered-fact negative tests. r[LOWRA-FACTS-01]

## Phase 3: x86-64 Kit Cutover & Multi-ISA Parity

- [ ] [serial] Implement `kits/x86_64.rs` over `shared_ra`, verify zero regression across the 79-kernel corpus + `>= 5,000` live AMD Zen 5 `PROT_NONE` poisoned-stack runs, and wire `kits/{aarch64,riscv64}.rs` hooks for `aarch64-general-regalloc-and-silicon-gate` and `riscv64-lower-backend-and-npkg-slice`, passing `lap-constructor-audit` (`0` violations) and `check-tcb-hygiene` (`14/14`). r[LOWRA-CORE-01] r[LOWRA-KITS-01]

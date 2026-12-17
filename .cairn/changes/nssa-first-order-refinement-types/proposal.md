## Why

Today, every `.nssa` function must repeat arithmetic bounds, alignment, non-null, and range preconditions manually in `@pre`/`@post` annotations across every helper and `call_sw` boundary. When AI agents generate multi-function `.nssa` modules, repeatedly restating invariants leads to dropped conjuncts, multi-round proof failures, redundant defensive runtime checks, and verbose specs that are harder for humans and spec-auditors to inspect.

## What Changes

- Add strictly first-order **inline refinement types, refinement type aliases, and POD struct field invariants** to `.nssa` (`@type Port = u64 where 1 <= self && self <= 65535`, `@type PageAddr = u64 where self != 0 && (self & 4095) == 0`, parameter/return inline refinements, and POD struct field predicates) in `crates/noble-ssa-ast` + `crates/noble-verify-core/src/vcgen_refine_pipeline/`. r[NREF-SYNTAX-01]
- Desugar all refinement aliases and POD field invariants deterministically into existing `NobleNssaVcGen` `@pre`/`@post` obligations (capture-avoiding alpha-renaming, cycle-freedom rejection `E_REFINE_ALIAS_CYCLE`, strict first-order arithmetic/bitwise predicate whitelist — zero closures, zero `dyn`, zero new waist runtime semantics, zero runtime overhead). r[NREF-DESUGAR-01]
- Enforce fail-closed field-invariant preservation across POD constructors, updaters, and `call_sw` boundaries (refusing raw unvalidated casts or forged struct writes `E_REFINE_INVARIANT_FORGERY`), and prove desugaring soundness in `NobleNssaVcGen.lean` under triple-kernel Lean 4.35 (`nanoda_bin` 8 MiB, `con-ron`, `leanchecker-paranoid`, `0` native axioms). r[NREF-SOUND-01]

## Impact

Brings "make invalid states unrepresentable" directly into `.nssa` with zero TCB/waist bloat: invariants are declared once at the type boundary, propagate automatically across AI-generated call graphs, eliminate redundant runtime bounds branches, and shrink `@pre`/`@post` proof boilerplate dramatically.

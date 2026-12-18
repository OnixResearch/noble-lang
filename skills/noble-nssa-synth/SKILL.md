---
name: noble-nssa-synth
description: Synthesize, check, compose, compile, and silicon-fuzz AI-authored Noble SSA (.nssa) hot-path kernels using noble-synth-check (1-2 ms counterexample loop), SwImportId BLAKE3 hash-addressed call_sw composition, StoreWorld regalloc/superopt, and AMD Zen 5 PROT_NONE fuzzing.
---

# Noble SSA (`.nssa`) AI Synthesis & Compilation Workflow

Use this skill when synthesizing, optimizing, or composing hot-path kernels in `OnixResearch/noble-lang`.

> **AI-Only Waist Rule:** Humans review specs and frozen dossiers; **AI agents author `.nssa` directly**. Surface `.ncore` / `Noble Core` frontends are retired and deprecated — NEVER add `.ncore` frontends or re-introduce high-level surface syntax.

---

## 1. Fast `1–2 ms` Synthesis & Counterexample Loop (`noble-synth-check`)

Before spending Lean 4.35 triple-kernel verification time, converge your candidate `.nssa` kernel against the frozen dossier using the `1–2 ms` counterexample oracle (`crates/noble-lower/src/bin/noble_synth_check.rs`):

```bash
# Fast dossier-driven counterexample loop (JSON diagnostics for automated repair):
./scripts/noble synth-check \
  --dossier tools/noble-spec-dossier/dossiers/<name>.v1.json \
  --ssa kernels/<domain>/<kernel>.nssa \
  --json

# Scale up randomized + boundary case coverage (default or custom case count):
./scripts/noble synth-check \
  --dossier tools/noble-spec-dossier/dossiers/<name>.v1.json \
  --ssa kernels/<domain>/<kernel>.nssa \
  --cases 10000 \
  --json
```

**Loop Discipline:**
1. Parse structured JSON counterexamples (`expected` vs `actual`, failing input vector, mutated byte offset).
2. Repair the `.nssa` kernel — **NEVER** edit the frozen dossier (`E_SPEC_WRITE_FORBIDDEN`).
3. Repeat until `noble-synth-check` passes 100% of boundary, wraparound, and randomized vectors with zero mismatches and zero error-path memory mutations.

---

## 2. Noble SSA Waist Invariants (Must Hold by Construction)

`Noble SSA` (`crates/noble-ssa`) is a minimal, first-order verification waist designed to make formal refinement cheap and compositional:

- **POD-Only Index/Handle Arenas:** Store only plain-old-data integers/handles inside arenas — **zero raw pointers stored in memory**. Derive sub-arena pointers statically via `.ptrPlusConst` (`i64.add %world, <const>`).
- **Pre-Wrap Mathematical Bounds Checks:** Declare buffer extents with `@pre writable_const <arg_idx> <bytes>` and check index/length bounds before any arithmetic that could wrap.
- **Strict Definite Assignment (`CheckedDefInit`):** Every variable read must be definitely initialized along all paths (branch `if`/`else` intersection, 0-trip `for` loop restore, max nesting depth `64`). Both Rust (`SwParser`) and Lean (`checkSWProgDefInit`) reject uninitialized reads fail-closed.
- **Explicit Volatile / DMA Typestate:** Follow **copy-out -> validate -> use** with zero double-fetch on shared/device memory (e.g., `lfence` after reading completion descriptors, `sfence` before advancing doorbell/available indices).
- **Explicit Linear `World` State:** Thread linear OS/arena state explicitly as parameters (`buf.u8 %world`, `buf.u8 %io`) — zero hidden globals, zero tracing GC, zero `async`/`await`, zero shared-memory multithreading, zero closures/stack polymorphism/unbounded recursion.
- **Whole-Input & Terminal `ret` Hygiene:** No trailing tokens after closing `}` (`E_CALL_TRAILING_SOURCE`), no dead statements after `ret` (`E_CALL_UNREACHABLE_AFTER_RET`), buffers-first ABI (`E_ABI_INTERLEAVED_PARAMS`).

---

## 3. Content-Addressed Composition (`SwImportId` & `call_sw`)

Noble eliminates filename and symbol-name coupling via alpha-normalized BLAKE3 Merkle hashing (`crates/noble-ssa/src/nssa_merkle.rs`, `crates/noble-ssa/src/sw_merkle_bridge.rs`):

```bash
# Compute alpha-normalized canonical ssa_blake3 / merkle_blake3 for any .nssa file:
./scripts/noble lower merkle-hash kernels/os/os_cap_arena.nssa
```

- Function names, local variable names, comments, and file paths are **excluded** from `merkle_blake3` (`ExportAliasSideTable` keeps diagnostic labels strictly outside the hash).
- Compositional calls bind targets by their 64-hex canonical BLAKE3 digest (`SwImportId`):

```text
%rc = call_sw @os_cap_arena_exec#5415765cbef831462e7d3838cf6491b97d1e65db219ab9689ade11c188ef336c(%world, %p_sio, %c1, %c0)
```

- Changing only `@label` leaves the Merkle hash unchanged; changing the target hash changes the caller's Merkle identity and requires re-binding the callee in the verified store (`E_SW_CALLEE_UNKNOWN_HASH` on unknown digest).

---

## 4. Compilation, Register Allocation & Superoptimization (`noble-lower`)

`noble-lower` is **untrusted** — it compiles `.nssa` directly to standalone x86-64 machine code (zero C11, zero Clang, zero `ld.lld`) and emits data-only witnesses (never Lean proof scripts or `independent_kernel_verified: true`).

```bash
# Canonical StoreWorld x86-64 lowering (zero Clang):
./scripts/noble lower compile-store-world \
  --ssa kernels/<domain>/<kernel>.nssa \
  [--callee-store <STORE.json>] \
  --out-elf <OUT.so> \
  --out-bin <RAW.bin> \
  --out-witness <WITNESS.json> \
  --out-json <RECEIPT.json>

# Register-allocating + superoptimized StoreWorld lowering (~2.92x smaller, ~1.77-2.17x faster):
./scripts/noble lower compile-store-world-regalloc \
  --ssa kernels/<domain>/<kernel>.nssa \
  [--canonical-linked-pcc] \
  --out-elf <OUT.so> \
  --out-bin <RAW.bin> \
  --out-alloc-map <MAP.json> \
  --out-json <RECEIPT.json>
```

**Superopt / Regalloc Safety Checks:**
- Checked displacement & span arithmetic (`E_SUPEROPT_DISP_OVERFLOW` guards `i32` overflow in `Copy32`).
- Rejects non-leaf inputs where leaf-only regalloc applies (`E_REGALLOC_NON_LEAF`).
- Emits `RegallocAllocationMap` (`slot_locations`, `callee_saved_pushed`, `frame_bytes`) aligned with `X86_64RegAllocSem.lean` / `X86_64RegAllocSuperoptSem.lean`.

---

## 5. Mandatory AMD Zen 5 `PROT_NONE` Live Silicon Fuzzing Gate

Every new x86-64 / AVX2 / AVX-512 codegen path MUST pass **`>= 5,000` live hardware executions** on AMD Zen 5 silicon before formal proof certification:

- **Guard Pages:** Map `PROT_NONE` guard pages immediately before and after every buffer (catching any 1-byte OOB read/write via hardware `SIGSEGV`).
- **Poisoned Stack Frames:** Fill `2 KiB` of stack frame with `0xA5A5A5A5DEADBEEF` before every call (catching uninitialized stack-slot reads).
- **Callee-Saved Clobber Checks:** Assert `rbx`, `rbp`, `r12`–`r15`, and `rsp` are bit-identical across every invocation (`0` mismatches, `0` SIGSEGV, `0` clobbers).
- **Fail-Closed Negative Controls:** Include deliberate 1-byte tamper / out-of-bounds / invalid-op negative controls.

```bash
# Run the CNSA 2.0 PQC Zen 5 PROT_NONE silicon parity suite:
./scripts/noble pqc-silicon
```

**Nix Compiler Pitfalls (When Building Native Harnesses):**
- Set `NIX_ENFORCE_NO_NATIVE=0` when compiling `-march=native` benchmarks or parity harnesses.
- Set `NIX_HARDENING_ENABLE=""` and `-fno-stack-protector` for freestanding `-nostdlib` C objects.

Once silicon fuzzing passes cleanly, proceed to the **`noble-proof-scaling`** skill for pure Lean 4.35 triple-kernel verification and `certify_option_b` admission.

---

## 6. Twin-Spec Authoring, Checked Emitters & Non-Admittable Dev Diagnostics

For non-trivial, SIMD, or superoptimized kernels, follow the full playbook in [`references/twin-spec-and-checked-emitter.md`](references/twin-spec-and-checked-emitter.md):

1. **Twin-Spec Workflow Under a Frozen `spec_id` + `contract_id`:**
   - Author the **plain, readable `.nssa` reference twin** first (`1:1` with the pure spec) to establish lemmas and an executable differential oracle.
   - Freeze `spec_id` + `contract_id` via a 100%-mutation-kill Dual-Spec Dossier (`E_SPEC_MUTANT_SURVIVED`, `spec-breaker.mjs`, LMS approval). Never alter a frozen dossier (`E_SPEC_WRITE_FORBIDDEN`).
   - Author fast / SIMD / superopt `.nssa` variants second and prove refinement against the **exact same** frozen `spec_id` + `contract_id`.
2. **Unproved Heuristic Behind a Narrow Fail-Closed `.nssa` Emitter:**
   - Keep complex search, matching, or scheduling heuristics **outside** the formal proof boundary.
   - Route heuristic proposals through a narrow, fail-closed `.nssa` emitter that NEVER trusts heuristic indices/lengths, enforces **pre-wrap mathematical bounds checks** (`off <= len && width <= len - off`), validates semantic preconditions, and deterministically falls back or returns an error with zero partial writes on rejection.
3. **Incremental `--only` Dev Checks Are Strictly `DevDiagnostic`s:**
   - Any filtered/incremental check (`--only <prefix>`, single-kernel `noble-synth-check`, or static hygiene scan) is strictly a non-admittable **`DevDiagnostic`** (`admitted: false`) — NEVER `ReleaseEvidence`, NEVER `ReleaseReceipt`, and NEVER release authority (Noble TCB Invariants #1, #15, #16).
   - Release admission always requires full, unfiltered, consumer-owned Option B replay (`certify_option_b` + triple-kernel Lean 4.35 `nanoda_bin` 8 MiB + `con-ron` + `leanchecker-paranoid --fresh`).

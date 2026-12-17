# Design: `stage0-posix` 357-Byte `hex0`-Rooted Independent `NLD1` + `.npkg` Verifier

## 1. Architectural Principle: Bootstrap Only the Checker, Never the Producer

```text
  Untrusted Producers (may use stock rustc / LLVM / Lean 4.35 / Verus / Z3):
    .nssa -> noble-lower -> .npkg / .nsto + Lean 4.35 proof -> compact NLD1 delta
                                                                     │
  357-byte human-auditable `hex0` binary seed (oriansj/stage0-posix) │
    -> hex1 -> hex2 -> M0 -> cc_* -> M2-Planet (pure source, ~2s)    │
    -> compiles `tools/noble-stage0-checker/` (`stage0-nld1-check`)  │
                                                                     ▼
  Independent 5th Proof Kernel (`stage0-nld1-check`):
    • ZERO rustc, ZERO gcc, ZERO LLVM, ZERO glibc/musl binary seeds
    • Verifies BLAKE3-256 + .npkg/.nsto container geometry & v2 pins
    • Verifies NLD1 binary Merkle-delta + OPTB_BASE_DECL_DIGEST_DOMAIN pins
    • Typechecks Lean 4.35 export CIC judgment per LeanExportCicSpec.lean
    • Cross-checked 1-to-1 against nanoda_bin + con-ron + leanchecker-paranoid + NoStdLeanKernel
```

## 2. Constraints & `M2-Planet` C Discipline

`M2-Planet` supports a clean, minimal subset of C (no preprocessor macros with complex variadics, explicit structs/pointers/32/64-bit arithmetic, simple control flow). Keeping `tools/noble-stage0-checker/` strictly within `M2-Planet` C enforces radical simplicity:

1. **Bounded Static Arena Memory (Zero `malloc` / Zero Recursion):**
   - Fixed statically-sized `KExpr` / `KLevel` / `KDecl` tables and explicit worklist stacks (identical budget discipline to `NoStdLeanKernel`), failing closed on any capacity or fuel exhaustion (`E_STAGE0_FUEL_EXHAUSTED`, `E_STAGE0_ARENA_FULL`).
2. **Modular 4-File Layout (`<= 4,000` LOC total):**
   - `stage0_blake3.c`: Pure `M2-Planet` BLAKE3-256 compression + Merkle tree hashing (verified against official BLAKE3 test vectors).
   - `stage0_container.c`: `.npkg` v1/v2 & `.nsto` v1 geometry, W^X segment non-overlap, `unverified_text_bytes == 0`, and keyless `noble-pinned-spec-manifest/v2` exact-code pin checks.
   - `stage0_nld1.c`: `NLD1` binary wire parser, `SEG_STR` `#<digits>` disjointness, `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle pinning (`propext`, `Classical.choice`, `Quot.sound`, `Nat`, `String`, `PINNED_LEAN435_NESTED_INDUCTIVE_DECLS`), and non-shadowing/acyclicity checks.
   - `stage0_cic.c`: Bidirectional CIC `infer_type`, `whnf` (β/ζ/δ/ι/K/η/`Quot`/`Proj`/`Nat`), `is_def_eq` (`Sort 0`-only proof irrelevance), universe level algebra (`Zero`/`Succ`/`Max`/`IMax`/`Param`), and mutual-SCC `Ind.all` strict positivity.
3. **Host-Tool Parity & Cross-ISA Bootstrap:**
   - Must compile BOTH via `stage0-posix`'s `M2-Planet` (from the 357-byte `hex0` seed with zero external compiler) AND via `clang -ffreestanding -Werror` (for fast differential fuzzing and ASan/UBSan testing during development).
   - Target architectures: `x86_64-linux` first, followed by `aarch64-linux` and `riscv64-linux` using `stage0-posix`'s native multi-arch seeds.

## 3. Diverse Double-Checking Gate (`workflows/noble-stage0-checker.ncl`)

1. **Node 1 (`bootstrap_stage0_seed`):** Verify exact BLAKE3-256 hash of the pinned 357-byte `hex0` seed and `stage0-posix` source tree; bootstrap `M2-Planet` + `blood-elf` + `hex2` inside an empty-`PATH` sandbox.
2. **Node 2 (`build_stage0_checker`):** Compile `tools/noble-stage0-checker/*.c` strictly using the freshly bootstrapped `M2-Planet` pipeline (zero `gcc`/`clang`/`rustc` on `PATH`), emitting `stage0-nld1-check` and its deterministic BLAKE3 digest.
3. **Node 3 (`conformance_and_exploit_parity`):** Run `stage0-nld1-check` against:
   - All `46` `.npkg` conformance vectors (`tests/npkg-conformance-v1/`),
   - All `40` `.nsto` conformance vectors (`tests/nsto-conformance-v1/`),
   - All CIC negative exploit fixtures (non-mutual `"ind"` negative occurrence, empty `Eq.ctors`, parametric `Prop` spoof, forged `num_nested != 0`, unpinned `Nat`/`String`, forged axiom digest, `NLD1` shadowing),
   - Genuine `NLD1` exports (`binary_delta_bench`, `NobleMemFillComplete`, and release bundle symbols).
4. **Node 4 (`ddc_verdict_compare`):** Require 100% bit-exact accept/reject agreement between `stage0-nld1-check` (357-byte `hex0` seed), `NoStdLeanKernel` (`rustc`), `nanoda_bin` (`rustc`), `con-ron`, and `leanchecker-paranoid` (`Lean`/C++).
5. **Hygiene Compliance:** Keep `tools/noble-stage0-checker/` strictly outside root Rust workspace, zero `.sh`/`.py` automation scripts (orchestrated via `workflows/noble-stage0-checker.ncl` and `xtask`), and update `ResidualAssumption` in `ClaimRegistry` with an explicit `Stage0Hex0VerifiedChecker` provenance flag when verified by `stage0-nld1-check`.

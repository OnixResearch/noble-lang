# `noble-stage0-check` — Minimal `M2-Planet`-Compatible ISO C89 Independent Verifier

`tools/noble-stage0-check/` implements Noble's zero-dependency, zero-dynamic-allocation, zero-recursion, strict ISO C89 (`-std=c89 -Wall -Wextra -Werror -pedantic`) independent verifier for `.npkg` v1/v2/v3 containers (`NFAT` incl. `riscv64` + `NPTB` embedded `NLD1` proofs), SP 800-208 LMS/HSS signatures (with `DEV_CI_LMS_PUBKEY_BLAKE3` firewall), and `NLD1` binary Merkle-delta proof exports.

## 1. `stage0-posix` 357-Byte `hex0` -> `M2-Planet` Bootstrap Chain

Under Proof-Carrying Code (PCC), untrusted producers (`noble-lower`, `Lean 4.35`, `Verus`, `Z3`) sit outside the soundness TCB. The remaining Ken Thompson "Trusting Trust" attack surface is a backdoored binary compiler (`rustc`, `LLVM`, `gcc`) compiling the proof checkers themselves.

To enable full-source bootstrap without a 50-stage `rustc`/`LLVM` rebuild, `noble-stage0-check` is authored in a minimal, freestanding C89 subset compatible with the `oriansj/stage0-posix` bootstrap chain:

```text
357-byte human-auditable hex0 binary seed (oriansj/stage0-posix)
  -> hex1 -> hex2 -> M0 -> cc_* -> M2-Planet (pure-source C subset)
  -> compiles nld1_stage0_check.c (zero malloc, zero recursion, zero libc core)
```

Key C89 / `M2-Planet` structural discipline enforced in `nld1_stage0_check.h` and `nld1_stage0_check.c`:
- **Zero external dependencies and zero libc in freestanding core mode** (`-ffreestanding -nostdlib -fno-builtin -DSTAGE0_FREESTANDING` produces `0` undefined external symbols).
- **Zero dynamic memory allocation** (`0` calls to `malloc`, `calloc`, `realloc`, or `free`; all buffers and `NLD1` tables live in fixed bounded static arenas).
- **Zero recursion** (strictly bounded iterative loops and explicit static worklists for name rendering and 3-color declaration cycle detection).
- **Explicit 32-bit-safe `s0_u64` (`{lo, hi}`)** arithmetic avoiding `<stdint.h>`, `<stdbool.h>`, `long long`, VLAs, C99 comments, and designated initializers.

## 2. Implemented Verification Primitives

| Component | Reference Parity Target | Guarantees |
|---|---|---|
| **BLAKE3-256** | `crates/noble-pcc-elf-core/src/blake3_core.rs` | 7-round compression, CV chaining, 54-slot Merkle tree stack, domain-framed hashing; exact match on Lean & official KATs (`0 B`, `1 B`, `64 B`, multichunk compress, `2048 B`, `3073 B` streaming). |
| **FIPS 202 + SP 800-208 LMS/HSS** | `crates/noble-pcc-elf-core/src/pqc_lms_core.rs`, `crates/noble-verify-core/src/npkg_v3_core.rs` | 24-round `Keccak-f[1600]`, `SHA3-384`, `SHA3-512`, `SHAKE256`, `LMOTS_SHAKE_N32_W8`, `LMS_SHAKE_M32_H5`/`H10`, 2-level HSS (`L = 2, nsp = 1`), constant-time 256-bit root comparison (`s0_ct_eq_32`), and compiled-in `DEV_CI_LMS_PUBKEY_BLAKE3` rejection fail-closed unless `--allow-dev-ci-key` is passed. |
| **`.npkg` v1/v2/v3 + `NFAT` + `NPTB` + Hardened ELF64** | `crates/noble-pcc-elf-core/src/npkg_header_core/`, `crates/noble-verify-core/src/npkg_v3_core.rs` | Strict 512 B (v1/v2) and 576 B (v3) header magic/version/flags/reserved/ext-header checks, 4 KiB page alignment, pairwise section non-overlap, zero-padding gap checks, all section BLAKE3 digests, flat symtab bounds & uniqueness (4 B alignment for `riscv64`), `NFAT` multi-ISA directory (`x86_64`, `aarch64`, `wasm32`, `riscv64` `isa_id=6` / `EM_RISCV=243`), `.npkg` v3 `NPTB` 1-to-1 bijection + unconditional embedded `NLD1` replay, hardened ELF64 (`PT_LOAD` W^X, mandatory NX `PT_GNU_STACK`, forbidden `PT_INTERP`/`PT_TLS`/`DT_TEXTREL`/`DF_TEXTREL`, `ET_EXEC` `p_paddr == p_vaddr`, pairwise physical non-overlap), default fail-closed CLI (requiring pins/LMS/HSS/v3 proofs or explicit `--insecure-structural-only`), and LMS/HSS v1/v2/v3 signing messages. Achieves `24/24` exact parity with `noble-verify-core` on `tests/npkg-conformance-v1/conformance_vectors.json`. |
| **`NLD1` Binary Merkle-Delta** | `crates/noble-pcc-elf-core/src/nld1_nfat_core.rs`, `crates/noble-verify-core/src/binary_delta_export.rs` | Fixed 96-byte header, domain-separated `noble-lean-delta-export/v1` BLAKE3 check prior to table decoding, pinned `base_closure_blake3` & `base_decl_count`, canonical LEB128 varints, strict RFC 3629 UTF-8, `SEG_STR`/`SEG_NUM` `#<digits>` disjointness, canonical decimal `NatLit`, strict topological DAG acyclicity (`parent < i`, `child < i`), depth cap, iterative 3-color `Def`/`Thm`/`Opaque` dependency cycle check keyed by canonical dotted-name BLAKE3 hash (blocking `name_table` alias cycles), duplicate-declaration collision defense, unpinned `num_nested != 0` rejection, exact trailing-byte rejection, and exact Lean 4.35 axiom type-shape pinning (`propext`, `Classical.choice`, `Quot.sound` — rejecting forged axioms such as `axiom propext : False`, `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`). |

## 3. Explicit Scope & Honest Boundary

`nld1_stage0_check` is a **structural, cryptographic, container-geometry, pinned-base-digest, DAG-acyclicity, and axiom-policy verifier**:
- **What it proves:** Binary integrity (`BLAKE3-256`, `SHAKE256`, `LMS`/`HSS`), `.npkg` v1/v2 + `NFAT` + ELF64 W^X structural invariants, `NLD1` wire integrity, pinned `base_closure_blake3` match, strict wire DAG & declaration acyclicity, and strict permitted-axiom compliance (`⊆ [propext, Classical.choice, Quot.sound]`).
- **What it does NOT prove:** It does **not** perform full Dependent Type Theory (CIC) `whnf` β/ζ/δ/ι/K/η/`Quot`/`Proj` reduction, universe level algebra, mutual-SCC strict positivity, or definitional equality (`is_def_eq`). Full CIC typechecking remains the responsibility of Noble's quadruple-kernel replay (`nanoda_bin` under strict 8 MiB stack, `con-ron --verified --jobs=1`, `leanchecker-paranoid --fresh`, and `NoStdLeanKernel`), until the `stage0_cic.c` phase in `.cairn/changes/stage0-posix-hex0-nld1-verifier/` lands.

## 4. Building & Running Verification

Compile the freestanding zero-libc core object (`0` undefined symbols):

```sh
NIX_HARDENING_ENABLE="" clang -ffreestanding -nostdlib -fno-stack-protector -fno-builtin \
  -c -std=c89 -Wall -Wextra -Werror -pedantic -DSTAGE0_FREESTANDING \
  tools/noble-stage0-check/nld1_stage0_check.c -o nld1_stage0_core.o
```

Compile the standalone CLI verifier:

```sh
clang -std=c89 -Wall -Wextra -Werror -pedantic -O2 \
  tools/noble-stage0-check/nld1_stage0_check.c -o nld1_stage0_check
```

Compile and execute the full parity & negative-control harness (BLAKE3 KATs, FIPS 202 KATs, SP 800-208 LMS/HSS, `24/24` `.npkg` conformance vectors, ELF64 W^X, and `22` `NLD1` negative controls):

```sh
clang -std=c89 -Wall -Wextra -Werror -pedantic -O2 -DSTAGE0_NO_MAIN \
  tools/noble-stage0-check/nld1_stage0_check.c \
  tools/noble-stage0-check/test_stage0_parity.c -o test_stage0_parity
./test_stage0_parity tests/npkg-conformance-v1
```

Or run the complete typed Lattice DAG pipeline (`workflows/noble-stage0-verify.ncl`). Delete compiled binaries after local runs; never commit binaries into the repository.

# `noble-stage0-check` — Minimal `M2-Planet`-Compatible ISO C89 Independent Verifier & Full CIC Kernel

`tools/noble-stage0-check/` implements Noble's zero-dependency, zero-dynamic-allocation, zero-recursion, strict ISO C89 (`-std=c89 -Wall -Wextra -Werror -pedantic`) independent verifier for `.npkg` v1/v2/v3 containers (`NFAT` incl. `riscv64` + `NPTB` embedded `NLD1` proofs), SP 800-208 LMS/HSS signatures (with `DEV_CI_LMS_PUBKEY_BLAKE3` firewall), `NLD1` binary Merkle-delta wire exports, and a **full Dependent Type Theory (CIC) typechecker (`stage0_cic.h` / `stage0_cic.c`)** over decoded `NLD1` tables.

## 1. `stage0-posix` 357-Byte `hex0` -> `M2-Planet` Bootstrap Chain

Under Proof-Carrying Code (PCC), untrusted producers (`noble-lower`, `Lean 4.35`, `Verus`, `Z3`) sit outside the soundness TCB. The remaining Ken Thompson "Trusting Trust" attack surface is a backdoored binary compiler (`rustc`, `LLVM`, `gcc`) compiling the proof checkers themselves.

To enable full-source bootstrap without a 50-stage `rustc`/`LLVM` rebuild, `noble-stage0-check` and `stage0_cic` are authored in a minimal, freestanding C89 subset compatible with the `oriansj/stage0-posix` bootstrap chain:

```text
357-byte human-auditable hex0 binary seed (oriansj/stage0-posix)
  -> hex1 -> hex2 -> M0 -> cc_* -> M2-Planet (pure-source C subset)
  -> compiles nld1_stage0_check.c + stage0_cic.c (zero malloc, zero recursion, zero libc)
```

Key C89 / `M2-Planet` structural discipline enforced across `nld1_stage0_check.{h,c}` and `stage0_cic.{h,c}`:
- **Zero external dependencies and zero libc in freestanding core mode** (`-ffreestanding -nostdlib -fno-stack-protector -fno-builtin -DSTAGE0_FREESTANDING` produces `0` undefined external symbols on BOTH `stage0_cic.o` and `nld1_stage0_check.o`).
- **Zero dynamic memory allocation** (`0` calls to `malloc`, `calloc`, `realloc`, or `free`; all buffers, hash-consed level/expression tables, local contexts, and explicit call-frame stacks live in fixed bounded static arenas).
- **Zero recursion** (zero direct or mutual recursive C function calls; universe algebra, DAG-shared de Bruijn substitution/lifting/abstraction, and the unified CIC `whnf`/`is_def_eq`/`infer_type`/strict-positivity evaluator all execute on explicit bounded iterative stacks).
- **Explicit 32-bit-safe `s0_u64` (`{lo, hi}`)** arithmetic avoiding `<stdint.h>`, `<stdbool.h>`, `long long`, VLAs, C99 `//` comments, and designated initializers.

## 2. Implemented Verification Primitives

| Component | Reference Parity Target | Guarantees |
|---|---|---|
| **BLAKE3-256** | `crates/noble-pcc-elf-core/src/blake3_core.rs` | 7-round compression, CV chaining, 54-slot Merkle tree stack, domain-framed hashing; exact match on Lean & official KATs (`0 B`, `1 B`, `64 B`, multichunk compress, `2048 B`, `3073 B` streaming). |
| **FIPS 202 + SP 800-208 LMS/HSS** | `crates/noble-pcc-elf-core/src/pqc_lms_core.rs`, `crates/noble-verify-core/src/npkg_v3_core.rs` | 24-round `Keccak-f[1600]`, `SHA3-384`, `SHA3-512`, `SHAKE256`, `LMOTS_SHAKE_N32_W8`, `LMS_SHAKE_M32_H5`/`H10`, 2-level HSS (`L = 2, nsp = 1`), constant-time 256-bit root comparison (`s0_ct_eq_32`), and compiled-in `DEV_CI_LMS_PUBKEY_BLAKE3` rejection fail-closed unless `--allow-dev-ci-key` is passed. |
| **`.npkg` v1/v2/v3 + `NFAT` + `NPTB` + Hardened ELF64** | `crates/noble-pcc-elf-core/src/npkg_header_core/`, `crates/noble-verify-core/src/npkg_v3_core.rs` | Strict 512 B (v1/v2) and 576 B (v3) header checks, 4 KiB page alignment, pairwise section non-overlap, zero-padding gap checks, all section BLAKE3 digests, flat symtab bounds & uniqueness (4 B alignment for `riscv64`), `NFAT` multi-ISA directory (`x86_64`, `aarch64`, `wasm32`, `riscv64` `isa_id=6` / `EM_RISCV=243`), `.npkg` v3 `NPTB` 1-to-1 bijection + unconditional embedded `NLD1` CIC replay, hardened ELF64 (`PT_LOAD` W^X, mandatory NX `PT_GNU_STACK`, forbidden `PT_INTERP`/`PT_TLS`/`DT_TEXTREL`/`DF_TEXTREL`, `ET_EXEC` `p_paddr == p_vaddr`, pairwise physical non-overlap), and default fail-closed CLI. Achieves `24/24` exact parity with `noble-verify-core` on `tests/npkg-conformance-v1/conformance_vectors.json`. |
| **`NLD1` Binary Merkle-Delta Wire Parser** | `crates/noble-pcc-elf-core/src/nld1_nfat_core.rs`, `crates/noble-verify-core/src/binary_delta_export.rs` | Fixed 96-byte header, domain-separated `noble-lean-delta-export/v1` BLAKE3 check prior to table decoding, pinned `base_closure_blake3` & `base_decl_count`, canonical LEB128 varints, strict RFC 3629 UTF-8, `SEG_STR`/`SEG_NUM` `#<digits>` disjointness, canonical decimal `NatLit`, strict topological DAG acyclicity (`parent < i`, `child < i`), depth cap, iterative 3-color `Def`/`Thm`/`Opaque` dependency cycle check keyed by canonical dotted-name BLAKE3 hash, duplicate-declaration defense, unpinned `num_nested != 0` rejection, exact trailing-byte rejection, and exact Lean 4.35 axiom type-shape pinning (`propext`, `Classical.choice`, `Quot.sound`). |
| **`stage0_cic` Full Iterative CIC Typechecker (`stage0_cic.h` / `stage0_cic.c`)** | `crates/noble-verify-core/src/lean_kernel_nostd.rs`, `crates/noble-pcc-elf-core/src/lean_kernel_*_core.rs` | Full iterative Calculus of Inductive Constructions replay over decoded `NLD1` tables: universe level algebra (`Zero`/`Succ`/`Max`/`IMax`/`Param`, `level_leq` with `IMax` param case-splitting, `level_eq`, strict `Sort 0` Prop guard), hash-consed expression arena with bottom-up `loose_bvar_range`/`has_fvar`, DAG-shared iterative `instantiate_rev`/`lift`/`abstract_fvar`/`inst_expr_levels`, single explicit-frame iterative `whnf` (β batch, ζ `LetE`/`FVar`, δ with step fuel, ι-recursor + K-like subsingleton reduction + structure η expansion, `Quot.lift`/`Quot.ind` reduction, `Proj` structure projection, `NatLit` expansion, `MData` stripping), iterative `is_def_eq` (structural + WHNF + function η + structure η + strict `Sort 0` Prop proof irrelevance + lazy δ height ordering), iterative `infer_type` (`Sort`/`BVar`/`FVar`/`Const`/`App`/`Lam`/`ForallE`/`LetE`/`Lit`/`MData`/`Proj` with Prop-structure non-Prop field guard), and full declaration checking (`Axiom`, `Def`, `Thm` strict `Prop`, `Opaque`, `Quot`, mutual-SCC `Ind`, strict-positivity `Ctor`, and canonical synthesized `Rec` + rule RHS + `Prop -> Type` large-elim guard + strict alpha rule body). Verified 18/18 (0 divergences, exact error-code parity) against Rust `NoStdLeanKernel` on real Lean 4.35.0 `NLD1` exports (58 decls, 16 thms) and 16 adversarial forged CIC proofs. |

## 3. Explicit Scope & Honest Boundary

- **What `nld1_stage0_check` + `stage0_cic` proves:**
  - Full cryptographic & container integrity (`BLAKE3-256`, `SHAKE256`, `LMS`/`HSS`), `.npkg` v1/v2/v3 + `NFAT` + `NPTB` + ELF64 W^X invariants, `NLD1` wire integrity & pinned `base_closure_blake3`, and **full iterative CIC typechecking** (`whnf`, `is_def_eq`, `infer_type`, universe algebra, `Axiom`/`Def`/`Thm`/`Opaque`/`Quot`/`Ind`/`Ctor`/`Rec` rules, strict positivity, and `Prop -> Type` large-elim guards) on all declarations present in the verified `NLD1` payload (`s0_verify_nld1` invokes `s0_cic_verify_nld1` unconditionally).
- **Honest remaining boundaries:**
  - `stage0_cic` typechecks self-contained `NLD1` closures directly (any `Const` referenced in an `NLD1` payload must be declared in that payload; external multi-file base-checkpoint preloading is not yet wired into the C CLI, and unpinned `num_nested != 0` nested inductives are rejected fail-closed).
  - End-to-end compilation via the pinned `oriansj/stage0-posix` `hex0` -> `M2-Planet` offline sandbox pipeline (`.cairn/changes/stage0-posix-hex0-nld1-verifier/tasks.md` Phase 1/3) is tracked separately; current CI validates freestanding zero-libc strict C89 builds across both `clang` and `gcc` plus ASAN/UBSAN and 2-way differential parity against `NoStdLeanKernel`.

## 4. Building & Running Verification

Compile the freestanding zero-libc core objects (`0` undefined symbols on BOTH):

```sh
NIX_HARDENING_ENABLE="" clang -ffreestanding -nostdlib -fno-stack-protector -fno-builtin \
  -c -std=c89 -Wall -Wextra -Werror -pedantic -DSTAGE0_FREESTANDING \
  tools/noble-stage0-check/stage0_cic.c -o stage0_cic.o

NIX_HARDENING_ENABLE="" clang -ffreestanding -nostdlib -fno-stack-protector -fno-builtin \
  -c -std=c89 -Wall -Wextra -Werror -pedantic -DSTAGE0_FREESTANDING \
  tools/noble-stage0-check/nld1_stage0_check.c -o nld1_stage0_core.o

nm -u stage0_cic.o nld1_stage0_core.o
size stage0_cic.o nld1_stage0_core.o
```

Compile the standalone CLI verifier (single-TU default includes `stage0_cic.c`; pass `-DSTAGE0_CIC_SEPARATE_TU` when linking `stage0_cic.c` as a separate translation unit):

```sh
clang -std=c89 -Wall -Wextra -Werror -pedantic -O2 \
  tools/noble-stage0-check/nld1_stage0_check.c -o nld1_stage0_check
```

Compile and execute the full parity & negative-control harness under ASAN + UBSAN (BLAKE3 KATs, FIPS 202 KATs, SP 800-208 LMS/HSS, `24/24` `.npkg` conformance vectors, `.npkg` v3 + `riscv64` + hardened ELF64 W^X, `26` `NLD1` wire negative controls, real Lean 4.35.0 58-decl CIC replay, and `16` adversarial forged CIC proofs):

```sh
clang -std=c89 -Wall -Wextra -Werror -pedantic -O2 -fsanitize=address,undefined \
  -fno-omit-frame-pointer -DSTAGE0_NO_MAIN \
  tools/noble-stage0-check/nld1_stage0_check.c \
  tools/noble-stage0-check/test_stage0_parity.c -o test_stage0_parity
./test_stage0_parity tests/npkg-conformance-v1
```

Or run the complete typed Lattice DAG pipeline (`workflows/noble-stage0-verify.ncl`). Delete compiled binaries after local runs; never commit `.o` or executables into the repository.

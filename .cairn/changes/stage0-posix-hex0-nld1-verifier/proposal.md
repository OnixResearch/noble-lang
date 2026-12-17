## Why

Under Noble's Proof-Carrying Code (PCC) architecture, untrusted producers (`noble-lower`, `Lean 4.35`, `Verus`, `Z3`, and `rustc` compiling producers) sit outside the soundness TCB because a backdoored compiler or proof producer can only emit bad machine code or an invalid proof, which an independent proof checker rejects.

The **only** remaining Ken Thompson "Trusting Trust" attack vector against Noble's software verification chain is a backdoor hidden inside the **precompiled binary toolchain (`rustc`, `LLVM`, `gcc`) used to compile the proof checkers themselves** (`nanoda_bin`, `con-ron`, `leanchecker-paranoid`, and `NoStdLeanKernel` / `noble-witness-check`).

Bootstrapping `rustc 1.96 + LLVM 21 + Lean 4.35 + Verus + Z3` from source via a 50-stage `live-bootstrap` tower is poor ROI and unnecessary under PCC. Instead, the **highest-leverage Trusting-Trust elimination** is to use **`oriansj/stage0-posix`** (`hex0` ~357-byte human-auditable binary seed -> `hex1` -> `hex2` -> `M0` -> `cc_*` -> `M2-Planet` C subset, compiling from scratch in seconds with zero `gcc`, zero `LLVM`, and zero `rustc`) to build a **tiny, independent, standalone `M2-Planet` C verifier (`stage0-nld1-check`)** implementing:

1. Pure BLAKE3-256 + `.npkg` v1/v2 & `.nsto` v1 container geometry + keyless exact-code pin authentication,
2. Pure `NLD1` binary Merkle-delta wire decoding + `BaseEnvCheckpoint` pinning (`OPTB_BASE_DECL_DIGEST_DOMAIN`, `propext`/`Classical.choice`/`Quot.sound`, `Nat`/`String` inductive pins), and
3. The minimal Lean 4.35 export CIC typechecker matching `LeanExportCicSpec.lean` (explicit fuel, zero recursion overflow, zero external libraries).

Running `stage0-nld1-check` alongside `nanoda_bin`, `con-ron`, `leanchecker-paranoid`, and `NoStdLeanKernel` provides genuine **Diverse Double-Checking rooted in a 357-byte auditable `hex0` seed**, neutralizing even a simultaneous Trusting-Trust compromise of `rustc`, `LLVM`, `gcc`, and `Lean`.

## What Changes

- Vendor/pin an immutable `stage0-posix` source snapshot (357-byte `hex0` seed + `hex1`/`hex2`/`M0`/`cc_*`/`M2-Planet` + `mescc-tools`) verified by exact BLAKE3-256 digests and build it offline inside a pure Nix/Lattice sandbox with zero precompiled `gcc`/`LLVM`/`rustc` binaries in the build closure. r[STG0-BOOT-01]
- Implement `tools/noble-stage0-checker/` in strict `M2-Planet`-compatible C (`<= 4,000` LOC, zero external libc/POSIX dependencies beyond raw `read`/`write`/`exit`, bounded fixed memory, explicit fuel, zero unbounded recursion) implementing: (a) BLAKE3-256 + `.npkg`/`.nsto` container/pin verification, and (b) the minimal `NLD1` Lean 4.35 export CIC kernel aligned 1-to-1 with `LeanExportCicSpec.lean`. r[STG0-CHECK-01]
- Orchestrate a deterministic Lattice Nickel DAG (`workflows/noble-stage0-checker.ncl`) that bootstraps `stage0-nld1-check` from the 357-byte `hex0` seed and verifies **100% verdict parity** against `NoStdLeanKernel` + hosted triple-kernel replay across all `46` `.npkg` conformance vectors, all `40` `.nsto` conformance vectors, all CIC exploit fixtures, and genuine `NLD1` proofs (`NobleMemFillComplete`, `binary_delta_bench`, release crypto/parser bundles). r[STG0-DDC-01]

## Impact

Eliminates opaque precompiled compiler binaries (`rustc`, `LLVM`, `gcc`, `Lean`) from the consumer proof-checking trust root in a fast (~seconds), auditable, multi-architecture (`x86_64`, `aarch64`, `riscv64`) full-source bootstrap rooted in 357 bytes of `hex0`.

# `noble-smp-spsc-bench` — Live Dual-Core AMD Zen 5 Silicon Stress Harness

Executes the **exact verbatim Lean-proved 1,002-byte x86-64 machine code**
(`NobleSmpTsoSpscE2E.smpSpscChunks`, compiled from `smp_tso_spsc_handoff.nssa`)
across **2 distinct physical AMD Zen 5 CPU cores** with zero locks and zero `mfence`:

- **Comment-aware byte extractor (`extract_bytes.mjs`)**: strips Lean block (`/- ... -/`) and line (`-- ...`) comments before extracting `smpSpscChunks` verbatim from `verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean`.
- **W^X-clean executable mapping**: `mmap(PROT_NONE)` -> `mprotect(PROT_READ|PROT_WRITE)` -> `memcpy` -> `mprotect(PROT_READ|PROT_EXEC)`.
- **Hardware memory safety boundaries**: `PROT_NONE` guard pages below and above both the 2,176-byte cache-line-separated SPSC ring (`head` @ 0, `tail` @ 64, `slots[0..256]` @ 128..2176) and each core's private 8-byte output buffer.
- **Stack poisoning & SysV ABI verification**: poisons stack frames with `0xA5A5A5A5DEADBEEF` and verifies all 6 System V AMD64 callee-saved registers (`rbx`, `rbp`, `r12`, `r13`, `r14`, `r15`) via inline-assembly canaries on every call.
- **Fail-closed negative controls**: verifies empty pop (`-11`), full push (`-11`), invalid opcodes (`-22`), zero memory mutation on all rejections, and 10,000 sequential wrap-around transfers.
- **Dual-core stress**: pins Producer and Consumer onto 2 distinct physical cores (`pthread_setaffinity_np`, default CPU 0 -> CPU 2) and hammers `>= 1,000,000` live cross-core transfers in both poisoned-stack and peak-throughput phases.

## Usage
```bash
./tools/noble-smp-spsc-bench/run.sh [transfers=2000000] [prod_cpu=0] [cons_cpu=2]
```

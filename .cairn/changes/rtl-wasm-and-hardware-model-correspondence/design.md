# Design: Formal RTL Equivalence, WASM Module Refinement, Symbolic LAP & Residual TCB Typing

## 1. Grounded Baseline (`2f4e2dbd`, 2026-12-16)

- **RTL (`tools/noble-rtl/`, Vault #50):** 4 synthesizable `II=1` Lattice ECP5 `LFE5U-25F` kernels (`noble_fnv1a_hash_u8`, `noble_rfc1071_cksum_u8`, `noble_k1_axi_stream`, `noble_chacha20_qr_rtl`), verified by `FpgaRtlPipelineSem.lean` / `NobleRtlRecurrenceEquivSem.lean` (abstract clocked Lean models) + `iverilog 13.0` + Yosys/`nextpnr-ecp5` + `256/256` live JTAG silicon parity (`observed_run: true`, `execution_admitted: false`).
- **WASM (`tools/noble-wasm-unikernel/`):** Standalone JS `.nssa -> .wasm` compiler (`nssa-to-wasm.mjs`) + `NobleCoreWasmT2Sem.lean` (function-body bytes & import policy only; checked via `WebAssembly.validate` and Bun tests).
- **LAP (`crates/noble-isa-lap/`, `crates/noble-lower/src/aarch64_typed.rs`):** Zero raw encoding sites; tested via `5,359` roundtrips + `3,287` live `Aarch64EncodingDiff` checks + `X86_64EncodingDiff` + `llvm-mc 21.1.8` disassembly.
- **Spec Dossiers (`crates/noble-spec-dossier/`):** 4-layer BLAKE3 identity + SP 800-208 human approval + dual-spec differential testing + 100% mutation kill rate (`E_SPEC_MUTANT_SURVIVED`).
- **External/Physical Residual Assumptions (`docs/SCOPE_CARD.md §4.6`):** Physical CPU silicon, microarchitectural side channels, Linux kernel (`bwrap`/`seccomp`/`mmap`), VMMs, and pinned external verifier binaries (`lean 4.35`, `leanexport`, `nanoda_bin`, `con-ron`, `leanchecker-paranoid`, `rustc`, `verus`, `z3`).

## 2. Four Correspondence & Boundary Bridges

### 2.1 Formal RTL-to-Lean & Post-Synthesis Equivalence (`T1_RTL_HARDWARE`)
1. **Lean-Derived Golden Netlist Extraction (`NobleRtlNetlistExtract.lean`):**
   - Represent clocked `.nssa` hardware pipelines in Lean 4.35 as an explicit finite-state bitvector transition netlist (`RtlNetlist`) and prove `evalRtlNetlist_eq_clocked_spec` against `FpgaRtlPipelineSem` / `NobleRtlRecurrenceEquivSem` under triple-kernel replay (`0` native axioms).
2. **Formal Pre- and Post-Synthesis Equivalence Checking (`workflows/noble-rtl-equiv.ncl`):**
   - Emit the Lean-proved golden netlist as reference RTL alongside the `tools/noble-rtl/` emitted Verilog and the Yosys post-synthesis ECP5 gate netlist (`synth_ecp5`).
   - Run formal SMT/SAT sequential equivalence (`yosys` `equiv_make` -> `equiv_induct` / `SymbiYosys` unbounded induction + BMC) proving bit-for-bit cycle-exact equivalence across reset, valid, stall, and data paths (`0` unproved miter cells), gating bitstream generation fail-closed.
3. **Open-Hardware RISC-V Softcore Bridge:**
   - Wire a minimal open-source in-order RISC-V softcore RTL subset to `Riscv64InOrderSem.lean` via formal instruction-retirement equivalence, establishing a concrete path to retire closed-source x86 microcode assumptions on FPGA/ASIC targets.

### 2.2 Rust `.nssa -> .wasm` Lowerer & Module-Level `NobleCoreWasmT2Sem`
1. **Rust PCC Integration:** Port `.nssa -> .wasm` lowering into `crates/noble-lower` (`wasm_emit.rs`, `#![forbid(unsafe_code)]`, `0` raw encoding sites) so WASM artifacts pass through the same consumer-owned BLAKE3 identity and Option B certification flow as x86-64/AArch64.
2. **Module-Level Lean Semantics (`NobleCoreWasmModuleSem.lean`):**
   - Extend `NobleCoreWasmT2Sem.lean` to model complete `.wasm` module binary encoding (magic/version, type/import/function/memory/export/code sections, exact 5th-byte ULEB128 `<= 0x0f`, linear-memory bounds, and 64-to-32 index-wrap guards) and prove module-level semantic refinement for emitted `.wasm` binaries.
   - Explicitly stamp `verification_tier = T2_PORTABLE_BYTECODE` and `ResidualAssumption::HostWasmJitOutsideLeanTcb` on every WASM receipt.

### 2.3 Symbolic LAP Encode/Decode Proof Closure
1. Extend `X86_64EncodingDiff.lean` and `Aarch64EncodingDiff.lean` from finite test-vector evaluation to **universal symbolic roundtrip theorems** (`∀ inst, ValidInst inst → decode (encode inst) = some inst`) over 100% of active `X86Inst` and `A64Inst` constructors (including RIP-relative `rel32`, `sext32`, ModRM/SIB, VEX2, 7-byte EVEX, and AArch64 `B`/`BL`/`ADR`/`ADRP`/`LDRB`).
2. Add a Rust-to-Lean constructor inventory check in `noble-ci-gates` ensuring every constructor in `crates/noble-isa-lap` and `aarch64_typed.rs` maps 1-to-1 to a symbolically proved Lean constructor (retaining `llvm-mc 21.1.8` disassembly as an external ISA-manual sanity check).

### 2.4 Mechanized Spec Dossier Grounding & Typed Non-Dischargeable Residual TCB
1. **Mechanized Spec Binding (`noble-spec-dossier`):**
   - Add an optional-then-required `mechanized_spec_theorem` binding (`module`, `theorem`, `OPTB_BASE_DECL_DIGEST_DOMAIN` Merkle pin, triple-kernel receipt) to `SpecDossier` linking `spec_id` to a frozen pure Lean RFC/math specification (e.g., `NobleRfc8439Sem`, `NobleMlKem1024E2E`, `NobleMlDsa87E2E`, `NobleByteLevenshtein`), demoting dual-spec mutation kill rate (`100%`) to a mandatory pre-proof sanity check rather than sole spec adequacy evidence.
2. **Closed Typed `ResidualAssumption` Taxonomy:**
   - Require every `ClaimRegistry` entry and `ReleaseReceipt` to carry an explicit non-empty `BTreeSet<ResidualAssumption>` drawn from a closed enum (`PhysicalCpuSilicon`, `MicroarchitecturalSideChannels`, `HostLinuxKernelAndSandbox`, `PinnedExternalVerifierBinaries`, `HostWasmJitOutsideLeanTcb`, `FpgaPlaceRouteBitstreamTooling`, `PvhLoaderAndMmuHardware`) so no external/physical trust assumption can be silently omitted or overstated.

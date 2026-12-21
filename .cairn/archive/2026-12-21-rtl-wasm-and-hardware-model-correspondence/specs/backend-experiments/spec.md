# Formal RTL equivalence and WASM module-level refinement

## ADDED Requirements

### Requirement: HWCORR-RTL-01
r[HWCORR-RTL-01]

Hardware kernels claiming `T1_RTL_HARDWARE` MUST pass formal sequential equivalence checking (`equiv_make`/`equiv_induct` or `SymbiYosys` unbounded induction) relating a Lean-proved golden netlist (`NobleRtlNetlistExtract.lean`) to both the emitted synthesizable Verilog and the post-synthesis FPGA gate netlist (`synth_ecp5`); structural Verilog checks, `iverilog` simulation, and JTAG parity runs MUST be recorded strictly as secondary `ObservedRun` diagnostics and MUST NOT discharge `T1_RTL_HARDWARE` equivalence.

#### Scenario: HWCORR-CASE-01 mutated Verilog netlist caught by formal RTL equivalence check

- GIVEN the 4 Lattice ECP5 RTL kernels (`noble_fnv1a_hash_u8`, `noble_rfc1071_cksum_u8`, `noble_k1_axi_stream`, `noble_chacha20_qr_rtl`) and a mutant Verilog pipeline with a 1-bit constant or stall-enable defect
- WHEN evaluated by `workflows/noble-rtl-equiv.ncl`
- THEN all 4 genuine kernels pass formal pre- and post-synthesis equivalence (`0` unproved miters) while the mutated pipeline fails closed with a concrete counterexample trace

### Requirement: HWCORR-WASM-01
r[HWCORR-WASM-01]

WASM targets claiming `T2_PORTABLE_BYTECODE` MUST be lowered by the Rust pipeline (`crates/noble-lower`) and proved at the full `.wasm` module level in `NobleCoreWasmModuleSem.lean` (sections, imports, 5th-byte ULEB128 exactness, linear-memory bounds, and 64-to-32 index-wrap guards), while explicitly recording `ResidualAssumption::HostWasmJitOutsideLeanTcb` on every receipt.

#### Scenario: HWCORR-CASE-02 full WASM module refinement rejects invalid import or wrap bypass

- GIVEN a `.wasm` module emitted from `.nssa` and a mutated module adding an undeclared import or an unguarded `i32.wrap_i64` index truncation
- WHEN verified against `NobleCoreWasmModuleSem.lean` and `WebAssembly.validate`
- THEN the genuine module passes triple-kernel Lean replay with `T2_PORTABLE_BYTECODE` + `HostWasmJitOutsideLeanTcb` recorded, and both mutated modules fail closed

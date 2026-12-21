## Architecture & Trust Boundaries

1. **Untrusted P&R + Bitstream Tools, Formal Equivalence Gate:** `yosys`, `nextpnr-ecp5`, and `ecppack` remain untrusted compilers; formal equivalence runs independently after each stage (`Lean golden == pre-synth == synth_ecp5 == post-nextpnr == ecpunpack(bitstream)`).
2. **Lattice-First Orchestration:** All multi-stage equivalence checks run as typed stages in `workflows/noble-rtl-equiv.ncl` with pinned toolchain digests from `pins/fpga-toolchain.json` and fail-closed `Condition`/`Merge` gates.
3. **Mutant Negative Controls:** Every CI run verifies that flipping 1 LUT bit in the `.bit` bitstream or swapping 1 routing wire in `post_pnr.json` is caught fail-closed by the equivalence miter (`E_FPGA_BITSTREAM_EQUIV_FAILED`).

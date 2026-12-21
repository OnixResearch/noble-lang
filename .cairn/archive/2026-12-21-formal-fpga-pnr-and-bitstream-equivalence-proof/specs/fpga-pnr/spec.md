# Formal post-P&R (`nextpnr-ecp5`) and bitstream (`ecpunpack`) equivalence for `T1_RTL_HARDWARE`

## ADDED Requirements

### Requirement: FPGAPNR-PNR-01
r[FPGAPNR-PNR-01]

`workflows/noble-rtl-equiv.ncl` MUST run formal Yosys `equiv_make`/`equiv_induct` equivalence between Lean-extracted golden netlists (`NobleRtlNetlistExtract.lean`) and `nextpnr-ecp5` post-place-and-route JSON netlists for all 4 ECP5 kernels, failing closed on any unproved miter cell.

#### Scenario: FPGAPNR-CASE-01 all 4 post-P&R ECP5 netlists prove equivalent to Lean golden netlists

- GIVEN the 4 ECP5 kernels routed by pinned `nextpnr-ecp5`
- WHEN `workflows/noble-rtl-equiv.ncl` runs post-P&R `equiv_induct`
- THEN 4/4 kernels prove 100% miter equivalence (`0` unproved cells) and a mutated post-P&R netlist fails closed

### Requirement: FPGAPNR-BIT-01
r[FPGAPNR-BIT-01]

The FPGA equivalence pipeline MUST unpack the final `.bit` bitstream (`ecpunpack` -> Trellis netlist reconstruction) and formally prove equivalence against the post-P&R and Lean golden netlists, rejecting a 1-bit LUT flip in the `.bit` file fail-closed.

#### Scenario: FPGAPNR-CASE-02 1-bit LUT flip in flashed ECP5 bitstream caught by decompilation equivalence

- GIVEN a valid `.bit` bitstream and a copy with 1 LUT configuration bit flipped
- WHEN processed by the `ecpunpack` -> Yosys `equiv_induct` gate
- THEN the valid bitstream proves equivalent while the 1-bit flipped bitstream fails closed with `E_FPGA_BITSTREAM_EQUIV_FAILED`

### Requirement: FPGAPNR-TIMING-01
r[FPGAPNR-TIMING-01]

`T1_RTL_HARDWARE` receipts MUST bind `(lean_netlist_blake3, post_pnr_blake3, bitstream_blake3, routed_fmax_mhz >= target_fmax_mhz)` and mandate `ResidualAssumption::FpgaSilicon`.

#### Scenario: FPGAPNR-CASE-03 timing violation or missing FpgaSilicon residual assumption rejected

- GIVEN a routed design failing target clock frequency or omitting `FpgaSilicon`
- WHEN validated for `T1_RTL_HARDWARE` receipt admission
- THEN admission fails closed before bitstream release

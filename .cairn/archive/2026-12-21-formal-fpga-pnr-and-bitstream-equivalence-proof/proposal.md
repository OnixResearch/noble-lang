## Why

Wave 1 proved formal RTL extraction (`NobleRtlNetlistExtract.lean`) and live Yosys 0.62 `equiv_make`/`equiv_induct` equivalence (`4/4` pre-synth + `4/4` post-`synth_ecp5` + `2/2` 1-bit mutant rejections). However, everything downstream of `synth_ecp5` — **`nextpnr-ecp5` place-and-route, `ecppack` bitstream encoding, and static timing closure** — is still checked only by simulation (`iverilog`), P&R tool logs, and physical board smoke tests, leaving a silent miscompilation window between synthesized gate netlists and the flashed `.bit` bitstream.

## What Changes

- Extend Lattice DAG `workflows/noble-rtl-equiv.ncl` with formal **post-place-and-route equivalence** (`nextpnr-ecp5 --write post_pnr.json` -> Yosys `equiv_make`/`equiv_induct` against the Lean-extracted golden netlist from `NobleRtlNetlistExtract.lean`) for all 4 ECP5 kernels, failing closed on any unproved cell. r[FPGAPNR-PNR-01]
- Add **bitstream-to-netlist decompilation equivalence** (`ecpunpack` -> Trellis LUT/routing netlist reconstruction -> Yosys `equiv_induct` against post-P&R and Lean golden netlists) closing the `ecppack` bitstream-encoding gap, with a 1-bit `.bit` LUT-flip negative control that MUST fail equivalence! r[FPGAPNR-BIT-01]
- Add a mechanized static timing & clock-period margin check (`FPGAPNR-TIMING-01`) parsing `nextpnr-ecp5` routed timing reports and binding `(lean_netlist_blake3, post_pnr_blake3, bitstream_blake3, fmax_mhz)` into `T1_RTL_HARDWARE` receipts (while keeping physical silicon fabrication/power/EM honestly disclosed via `ResidualAssumption::FpgaSilicon`). r[FPGAPNR-TIMING-01]

## Impact

Extends formal FPGA verification all the way from Lean clocked semantics through `synth_ecp5`, `nextpnr-ecp5`, and the actual flashed `.bit` bitstream — closing the entire open-source FPGA synthesis/P&R/packing toolchain gap.

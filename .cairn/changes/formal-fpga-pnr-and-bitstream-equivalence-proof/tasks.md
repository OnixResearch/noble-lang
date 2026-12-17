## Phase 1: Post-P&R (`nextpnr-ecp5`) Formal Equivalence

- [x] [serial] Extend `workflows/noble-rtl-equiv.ncl` to export `nextpnr-ecp5 --write post_pnr.json` and prove Yosys `equiv_make`/`equiv_induct` equivalence against `NobleRtlNetlistExtract.lean` golden netlists for all 4 ECP5 kernels + 1-wire mutant rejection. r[FPGAPNR-PNR-01]

## Phase 2: Bitstream Decompilation (`ecpunpack`) Equivalence

- [x] [serial] Add `ecpunpack` -> Trellis LUT/routing netlist reconstruction -> Yosys `equiv_induct` equivalence stage to `workflows/noble-rtl-equiv.ncl`, plus a 1-bit `.bit` LUT-flip negative control (`E_FPGA_BITSTREAM_EQUIV_FAILED`). r[FPGAPNR-BIT-01]

## Phase 3: `T1_RTL_HARDWARE` Receipt Binding & Timing Gate

- [x] [serial] Bind post-P&R/bitstream digests and routed `fmax >= target_fmax` checks into `T1_RTL_HARDWARE` receipts (`ResidualAssumption::FpgaSilicon`), verifying `check-tcb-hygiene` and `pins/fpga-toolchain.json` reproducibility. r[FPGAPNR-TIMING-01]

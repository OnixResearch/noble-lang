// ============================================================================
// Noble `T1_RTL_HARDWARE` Lattice ECP5 Post-P&R & Bitstream-Decompiled Cell
// Simulation / Formal-Equivalence Library (`ecp5_post_pnr_cells.v`)
//
// Models the exact 4 Lattice ECP5 (`LFE5U`) hardware primitives emitted by
// `nextpnr-ecp5 --write post_pnr.json` and reconstructed from `ecpunpack`
// Trellis bitstreams (`workflows/noble-rtl-equiv.ncl`, `r[FPGAPNR-PNR-01]`,
// `r[FPGAPNR-BIT-01]`):
//   1. `DCCA`         — Global clock buffer (`CLKO = CLKI`)
//   2. `TRELLIS_IO`   — Pad IO buffer (`INPUT` / `OUTPUT` / `BIDIR`)
//   3. `TRELLIS_COMB` — PLC2 slice LUT4 + CCU2 carry chain + PFUMX/L6MUX21
//                       (fixes Yosys `common_sim.vh` local-wire `FCO` shadowing
//                        and models exact ECP5 `CCU2_INJECT1` / `IS_Z1`)
//   4. `TRELLIS_FF`   — PLC2 slice flip-flop with exact `SD` (`DI` vs `M`),
//                       `CEMUX`, `CLKMUX`, `LSRMUX`, `SRMODE`, `REGSET`,
//                       and `LSRMODE` semantics
// ============================================================================

module DCCA (
    input  CLKI,
    input  CE,
    output CLKO
);
    assign CLKO = CLKI;
endmodule

module TRELLIS_IO (
    inout  B,
    input  I,
    input  T,
    input  IOLDO,
    input  IOLTO,
    output O
);
    parameter DIR = "INPUT";
    parameter DATAMUX_ODDR = "PADDO";
    parameter DATAMUX_MDDR = "PADDO";

    generate
        if (DIR == "INPUT") begin : gen_in
            assign O = B;
        end else if (DIR == "OUTPUT") begin : gen_out
            assign B = I;
            assign O = 1'b0;
        end else begin : gen_bidir
            assign B = I;
            assign O = B;
        end
    endgenerate
endmodule

module TRELLIS_COMB (
    input  A,
    input  B,
    input  C,
    input  D,
    input  M,
    input  FCI,
    input  F1,
    input  FXA,
    input  FXB,
    input  DI0,
    input  DI1,
    input  WD,
    input  WAD0,
    input  WAD1,
    input  WAD2,
    input  WAD3,
    input  WRE,
    input  WCK,
    output F,
    output FCO,
    output OFX
);
    parameter MODE = "LOGIC";
    parameter [15:0] INITVAL = 16'h0000;
    parameter CCU2_INJECT1 = "NO";
    parameter WREMUX = "WRE";
    parameter IS_Z1 = 1'b0;

    wire [7:0] s3 = D ? INITVAL[15:8] : INITVAL[7:0];
    wire [3:0] s2 = C ? s3[7:4] : s3[3:0];
    wire [1:0] s1 = B ? s2[3:2] : s2[1:0];
    wire       l4o = A ? s1[1] : s1[0];

    wire [1:0] c1 = B ? INITVAL[3:2] : INITVAL[1:0];
    wire       l2o = A ? c1[1] : c1[0];

    generate
        if (MODE == "LOGIC") begin : gen_logic
            assign F = l4o;
            assign FCO = 1'b0;
        end else if (MODE == "CCU2") begin : gen_ccu2
            wire gated_cin = (CCU2_INJECT1 == "YES") ? 1'b0 : FCI;
            wire gated_l2o = (CCU2_INJECT1 == "YES") ? 1'b0 : l2o;
            assign F = l4o ^ gated_cin;
            assign FCO = (~l4o & gated_l2o) | (l4o & FCI);
        end else begin : gen_unsupported
            assign F = 1'bx;
            assign FCO = 1'bx;
        end

        if (IS_Z1) begin : gen_l6mux
            assign OFX = M ? FXB : FXA;
        end else begin : gen_pfumx
            assign OFX = M ? F1 : F;
        end
    endgenerate
endmodule

module TRELLIS_FF (
    input      CLK,
    input      LSR,
    input      CE,
    input      DI,
    input      M,
    output reg Q
);
    parameter GSR = "ENABLED";
    parameter CEMUX = "1";
    parameter CLKMUX = "CLK";
    parameter LSRMUX = "LSR";
    parameter SRMODE = "LSR_OVER_CE";
    parameter REGSET = "RESET";
    parameter LSRMODE = "LSR";
    parameter SD = "1";

    wire muxce;
    generate
        if (CEMUX == "1") begin : gen_ce1
            assign muxce = 1'b1;
        end else if (CEMUX == "0") begin : gen_ce0
            assign muxce = 1'b0;
        end else if (CEMUX == "INV") begin : gen_ceinv
            assign muxce = ~CE;
        end else begin : gen_ce
            assign muxce = CE;
        end
    endgenerate

    wire muxlsr = (LSRMUX == "INV") ? ~LSR : LSR;
    wire muxclk = (CLKMUX == "INV") ? ~CLK : CLK;
    wire d_in   = (SD == "0") ? M : DI;
    wire srval  = (LSRMODE == "PRLD") ? M : ((REGSET == "SET") ? 1'b1 : 1'b0);

    initial Q = srval;

    generate
        if (SRMODE == "ASYNC") begin : gen_async
            always @(posedge muxclk or posedge muxlsr) begin
                if (muxlsr)
                    Q <= srval;
                else if (muxce)
                    Q <= d_in;
            end
        end else begin : gen_sync
            always @(posedge muxclk) begin
                if (muxlsr)
                    Q <= srval;
                else if (muxce)
                    Q <= d_in;
            end
        end
    endgenerate
endmodule

// ============================================================================
// Noble Wave 53 v3 `T1_RTL_HARDWARE` Full-Die Spatial Crypto & PQC RTL Fabric
// Target: Synthesizable IEEE 1364-2005 Verilog for Lattice ECP5 `LFE5U-25F`
//
// Upgrades over Wave 52 v2:
//   1. Crystal-Locked `EHXPLLL` (`noble_ecp5_ehxplll`) driven by ULX3S 25 MHz
//      crystal oscillator on pin `G2` (±50 ppm precision) with `DCCA` global
//      clock buffer and hardware `LOCK` output.
//   2. `noble_ecp5_mul18_reg` + `noble_mlkem_ntt_bf_dsp_v3` +
//      `noble_mlkem_ntt_bf_9lane_dsp_v3`:
//      9-stage II = 1 NIST FIPS 203 ML-KEM-1024 Montgomery NTT DSP butterfly
//      using ECP5 `MULT18X18D` hard input+output pipeline registers
//      (`REG_INPUTA_CLK="CLK0"`, `REG_INPUTB_CLK="CLK0"`, `REG_OUTPUT_CLK="CLK0"`)
//      isolating the 3.93 ns multiplier core from fabric routing for 140-170+ MHz
//      Fmax across 9 parallel lanes = 27/28 MULT18X18D DSPs (96.43% die DSPs,
//      36 B/cyc).
//   3. `noble_chacha20_qr_16lane_v3`:
//      16 parallel II = 1 RFC 8439 §2.1 ChaCha20 QR pipelines (256 B/cyc).
//   4. `noble_blake3_g_8lane_v3`:
//      8 parallel II = 1 BLAKE3 §2.2 G-function CSA pipelines (128 B/cyc).
// ============================================================================

// ----------------------------------------------------------------------------
// Crystal-Locked Lattice ECP5 `EHXPLLL` + `DCCA` Global Clock Generator
// Driven by ULX3S 25 MHz crystal oscillator (pin G2).
// ----------------------------------------------------------------------------
module noble_ecp5_ehxplll #(
    parameter integer CLKI_DIV       = 1,
    parameter integer CLKFB_DIV      = 5,
    parameter integer CLKOP_DIV      = 5,
    parameter integer CLKOP_CPHASE   = 2,
    parameter         FREQ_CLKI_STR  = "25",
    parameter         FREQ_CLKOP_STR = "125"
) (
    input  wire clk_in_25mhz,
    output wire clk_out,
    output wire locked
);
`ifdef SIMULATION
    assign clk_out = clk_in_25mhz;
    assign locked  = 1'b1;
`else
    wire clkop_raw;
    wire lock_raw;

    (* FREQUENCY_PIN_CLKI = FREQ_CLKI_STR *)
    (* FREQUENCY_PIN_CLKOP = FREQ_CLKOP_STR *)
    (* ICP_CURRENT = "12" *)
    (* LPF_RESISTOR = "8" *)
    (* MFG_ENABLE_FILTEROPAMP = "1" *)
    (* MFG_GMCREF_SEL = "2" *)
    EHXPLLL #(
        .PLLRST_ENA       ("DISABLED"),
        .INTFB_WAKE       ("DISABLED"),
        .STDBY_ENABLE     ("DISABLED"),
        .DPHASE_SOURCE    ("DISABLED"),
        .OUTDIVIDER_MUXA  ("DIVA"),
        .OUTDIVIDER_MUXB  ("DIVB"),
        .OUTDIVIDER_MUXC  ("DIVC"),
        .OUTDIVIDER_MUXD  ("DIVD"),
        .CLKI_DIV         (CLKI_DIV),
        .CLKOP_ENABLE     ("ENABLED"),
        .CLKOP_DIV        (CLKOP_DIV),
        .CLKOP_CPHASE     (CLKOP_CPHASE),
        .CLKOP_FPHASE     (0),
        .FEEDBK_PATH      ("CLKOP"),
        .CLKFB_DIV        (CLKFB_DIV)
    ) u_ehxplll (
        .RST          (1'b0),
        .STDBY        (1'b0),
        .CLKI         (clk_in_25mhz),
        .CLKOP        (clkop_raw),
        .CLKFB        (clkop_raw),
        .CLKINTFB     (),
        .PHASESEL0    (1'b0),
        .PHASESEL1    (1'b0),
        .PHASEDIR     (1'b1),
        .PHASESTEP    (1'b1),
        .PHASELOADREG (1'b1),
        .PLLWAKESYNC  (1'b0),
        .ENCLKOP      (1'b0),
        .LOCK         (lock_raw)
    );

    DCCA u_pll_clk_buf (
        .CLKI (clkop_raw),
        .CE   (1'b1),
        .CLKO (clk_out)
    );

    assign locked = lock_raw;
`endif
endmodule

// ----------------------------------------------------------------------------
// 2-Cycle Hard-Pipelined Unsigned 18x18 -> 36-Bit Multiplier (`MULT18X18D`)
//   Cycle +1: captures `a` and `b` in internal DSP input registers
//   Cycle +2: captures `a_r * b_r` in internal DSP output register
// Under `-DECP5_HARD_DSP` instantiates `MULT18X18D` with internal CLK0 regs;
// in simulation and Yosys `equiv_induct` uses the exact 2-cycle behavioral model.
// ----------------------------------------------------------------------------
module noble_ecp5_mul18_reg (
    input  wire        clk,
    input  wire [17:0] a,
    input  wire [17:0] b,
    output wire [35:0] p
);
`ifdef ECP5_HARD_DSP
    MULT18X18D #(
        .REG_INPUTA_CLK   ("CLK0"),
        .REG_INPUTA_CE    ("CE0"),
        .REG_INPUTA_RST   ("RST0"),
        .REG_INPUTB_CLK   ("CLK0"),
        .REG_INPUTB_CE    ("CE0"),
        .REG_INPUTB_RST   ("RST0"),
        .REG_INPUTC_CLK   ("NONE"),
        .REG_PIPELINE_CLK ("NONE"),
        .REG_OUTPUT_CLK   ("CLK0"),
        .REG_OUTPUT_CE    ("CE0"),
        .REG_OUTPUT_RST   ("RST0"),
        .CLK0_DIV         ("ENABLED"),
        .GSR              ("DISABLED"),
        .RESETMODE        ("SYNC")
    ) u_mult18x18d (
        .A0(a[0]),   .A1(a[1]),   .A2(a[2]),   .A3(a[3]),   .A4(a[4]),   .A5(a[5]),
        .A6(a[6]),   .A7(a[7]),   .A8(a[8]),   .A9(a[9]),   .A10(a[10]), .A11(a[11]),
        .A12(a[12]), .A13(a[13]), .A14(a[14]), .A15(a[15]), .A16(a[16]), .A17(a[17]),
        .B0(b[0]),   .B1(b[1]),   .B2(b[2]),   .B3(b[3]),   .B4(b[4]),   .B5(b[5]),
        .B6(b[6]),   .B7(b[7]),   .B8(b[8]),   .B9(b[9]),   .B10(b[10]), .B11(b[11]),
        .B12(b[12]), .B13(b[13]), .B14(b[14]), .B15(b[15]), .B16(b[16]), .B17(b[17]),
        .C0(1'b0),   .C1(1'b0),   .C2(1'b0),   .C3(1'b0),   .C4(1'b0),   .C5(1'b0),
        .C6(1'b0),   .C7(1'b0),   .C8(1'b0),   .C9(1'b0),   .C10(1'b0),  .C11(1'b0),
        .C12(1'b0),  .C13(1'b0),  .C14(1'b0),  .C15(1'b0),  .C16(1'b0),  .C17(1'b0),
        .SIGNEDA(1'b0), .SIGNEDB(1'b0), .SOURCEA(1'b0), .SOURCEB(1'b0),
        .CLK0(clk),  .CLK1(1'b0), .CLK2(1'b0), .CLK3(1'b0),
        .CE0(1'b1),  .CE1(1'b0),  .CE2(1'b0),  .CE3(1'b0),
        .RST0(1'b0), .RST1(1'b0), .RST2(1'b0), .RST3(1'b0),
        .P0(p[0]),   .P1(p[1]),   .P2(p[2]),   .P3(p[3]),   .P4(p[4]),   .P5(p[5]),
        .P6(p[6]),   .P7(p[7]),   .P8(p[8]),   .P9(p[9]),   .P10(p[10]), .P11(p[11]),
        .P12(p[12]), .P13(p[13]), .P14(p[14]), .P15(p[15]), .P16(p[16]), .P17(p[17]),
        .P18(p[18]), .P19(p[19]), .P20(p[20]), .P21(p[21]), .P22(p[22]), .P23(p[23]),
        .P24(p[24]), .P25(p[25]), .P26(p[26]), .P27(p[27]), .P28(p[28]), .P29(p[29]),
        .P30(p[30]), .P31(p[31]), .P32(p[32]), .P33(p[33]), .P34(p[34]), .P35(p[35])
    );
`else
    reg [17:0] a_r;
    reg [17:0] b_r;
    reg [35:0] p_r;
    always @(posedge clk) begin
        a_r <= a;
        b_r <= b;
        p_r <= {18'd0, a_r} * {18'd0, b_r};
    end
    assign p = p_r;
`endif
endmodule

// ----------------------------------------------------------------------------
// Engine v3-1: `noble_mlkem_ntt_bf_dsp_v3`
// NIST FIPS 203 ML-KEM-1024 Cooley-Tukey Montgomery NTT Butterfly
//   q = 3329 (12'd3329), R = 2^16, R^{-1} mod q = 169
//   q_inv_neg = (-q^{-1}) mod 2^16 = 3327 (16'd3327)
//
// High-Fmax 9-Stage II = 1 Hard-DSP Pipeline (u, v, zeta in [0, 3328]):
//   Stages 1-2 (DSP #1): s2_prod = v * zeta                   (12x12 -> 24b)
//   Stages 3-4 (DSP #2): s4_m    = (s2_prod[15:0] * 3327)[15:0]
//   Stages 5-6 (DSP #3): s6_mq   = s4_m * 3329                (16x12 -> 28b)
//   Stage 7    (Add29):  s7_traw = (s6_prod + s6_mq) >> 16    (13b)
//   Stage 8    (Sub13):  s8_t    = (s7_traw >= 3329) ? (s7_traw - 3329) : s7_traw
//   Stage 9    (BF):     out_u   = (s8_u + s8_t) mod 3329
//                        out_v   = (s8_u - s8_t) mod 3329
// ----------------------------------------------------------------------------
module noble_mlkem_ntt_bf_dsp_v3 (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        in_valid,
    input  wire        in_last,
    input  wire [11:0] in_u,
    input  wire [11:0] in_v,
    input  wire [11:0] in_zeta,
    output reg         out_valid,
    output reg         out_last,
    output reg  [11:0] out_u,
    output reg  [11:0] out_v
);
    localparam [12:0] Q_MOD13 = 13'd3329;

    // Stages 1-2: DSP #1 (v * zeta)
    wire [35:0] dsp1_p;
    noble_ecp5_mul18_reg u_dsp_prod (
        .clk (clk),
        .a   ({6'd0, in_v}),
        .b   ({6'd0, in_zeta}),
        .p   (dsp1_p)
    );
    wire [23:0] s2_prod_w = dsp1_p[23:0];

    // Stages 3-4: DSP #2 (s2_prod[15:0] * 3327)
    wire [35:0] dsp2_p;
    noble_ecp5_mul18_reg u_dsp_m (
        .clk (clk),
        .a   ({2'd0, s2_prod_w[15:0]}),
        .b   (18'd3327),
        .p   (dsp2_p)
    );
    wire [15:0] s4_m_w = dsp2_p[15:0];

    // Stages 5-6: DSP #3 (s4_m * 3329)
    wire [35:0] dsp3_p;
    noble_ecp5_mul18_reg u_dsp_mq (
        .clk (clk),
        .a   ({2'd0, s4_m_w}),
        .b   (18'd3329),
        .p   (dsp3_p)
    );
    wire [27:0] s6_mq_w = dsp3_p[27:0];

    // Pipeline alignment shift registers for u (8 stages) and prod (4 stages from s2->s6)
    reg [11:0] s1_u, s2_u, s3_u, s4_u, s5_u, s6_u, s7_u, s8_u;
    reg [23:0] s3_prod, s4_prod, s5_prod, s6_prod;

    // Stage 7: Pure 29-bit carry-chain add (s6_prod + s6_mq) >> 16
    wire [28:0] s7_sum_w  = {5'd0, s6_prod} + {1'b0, s6_mq_w};
    wire [12:0] s7_traw_w = s7_sum_w[28:16];
    reg  [12:0] s7_traw;

    // Stage 8: Conditional subtract into canonical [0, 3328]
    wire [12:0] s8_t_sub_w = s7_traw - Q_MOD13;
    wire [11:0] s8_t_w     = (s7_traw >= Q_MOD13) ? s8_t_sub_w[11:0] : s7_traw[11:0];
    reg  [11:0] s8_t;

    // Stage 9: Cooley-Tukey modular butterfly add/sub in Z_3329
    wire [12:0] s9_add_raw_w  = {1'b0, s8_u} + {1'b0, s8_t};
    wire [12:0] s9_add_sub_w  = s9_add_raw_w - Q_MOD13;
    wire [11:0] s9_out_u_w    = (s9_add_raw_w >= Q_MOD13) ? s9_add_sub_w[11:0] : s9_add_raw_w[11:0];

    wire [12:0] s9_u_plus_q_w = {1'b0, s8_u} + Q_MOD13;
    wire [12:0] s9_sub_wrap_w = s9_u_plus_q_w - {1'b0, s8_t};
    wire [11:0] s9_out_v_w    = (s8_u >= s8_t) ? (s8_u - s8_t) : s9_sub_wrap_w[11:0];

    // 9-stage valid/last control pipeline
    reg s1_valid, s2_valid, s3_valid, s4_valid, s5_valid, s6_valid, s7_valid, s8_valid;
    reg s1_last,  s2_last,  s3_last,  s4_last,  s5_last,  s6_last,  s7_last,  s8_last;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s1_valid  <= 1'b0; s1_last  <= 1'b0;
            s2_valid  <= 1'b0; s2_last  <= 1'b0;
            s3_valid  <= 1'b0; s3_last  <= 1'b0;
            s4_valid  <= 1'b0; s4_last  <= 1'b0;
            s5_valid  <= 1'b0; s5_last  <= 1'b0;
            s6_valid  <= 1'b0; s6_last  <= 1'b0;
            s7_valid  <= 1'b0; s7_last  <= 1'b0;
            s8_valid  <= 1'b0; s8_last  <= 1'b0;
            out_valid <= 1'b0; out_last <= 1'b0;
        end else begin
            s1_valid  <= in_valid;  s1_last  <= in_valid && in_last;
            s2_valid  <= s1_valid;  s2_last  <= s1_valid && s1_last;
            s3_valid  <= s2_valid;  s3_last  <= s2_valid && s2_last;
            s4_valid  <= s3_valid;  s4_last  <= s3_valid && s3_last;
            s5_valid  <= s4_valid;  s5_last  <= s4_valid && s4_last;
            s6_valid  <= s5_valid;  s6_last  <= s5_valid && s5_last;
            s7_valid  <= s6_valid;  s7_last  <= s6_valid && s6_last;
            s8_valid  <= s7_valid;  s8_last  <= s7_valid && s7_last;
            out_valid <= s8_valid;  out_last <= s8_valid && s8_last;
        end
    end

    always @(posedge clk) begin
        s1_u <= in_u;
        s2_u <= s1_u;
        s3_u <= s2_u;
        s4_u <= s3_u;
        s5_u <= s4_u;
        s6_u <= s5_u;
        s7_u <= s6_u;
        s8_u <= s7_u;

        s3_prod <= s2_prod_w;
        s4_prod <= s3_prod;
        s5_prod <= s4_prod;
        s6_prod <= s5_prod;

        s7_traw <= s7_traw_w;
        s8_t    <= s8_t_w;

        out_u   <= s9_out_u_w;
        out_v   <= s9_out_v_w;
    end
endmodule

// ----------------------------------------------------------------------------
// Engine v3-1b: `noble_mlkem_ntt_bf_9lane_dsp_v3`
// 9 parallel II = 1 DSP butterflies = 27/28 MULT18X18D DSPs (96.43% die DSPs!)
//   in_lanes[36*k +: 36]  = {u[11:0], v[11:0], zeta[11:0]}
//   out_lanes[24*k +: 24] = {out_u[11:0], out_v[11:0]}
// ----------------------------------------------------------------------------
module noble_mlkem_ntt_bf_9lane_dsp_v3 (
    input  wire         clk,
    input  wire         rst_n,
    input  wire [8:0]   in_valid_mask,
    input  wire         in_last,
    input  wire [323:0] in_lanes,
    output wire [8:0]   out_valid_mask,
    output wire         out_last,
    output wire [215:0] out_lanes
);
    wire [8:0] lane_last;

    genvar k;
    generate
        for (k = 0; k < 9; k = k + 1) begin : g_ntt9_lane
            noble_mlkem_ntt_bf_dsp_v3 u_bf (
                .clk       (clk),
                .rst_n     (rst_n),
                .in_valid  (in_valid_mask[k]),
                .in_last   (in_last),
                .in_u      (in_lanes[36*k + 24 +: 12]),
                .in_v      (in_lanes[36*k + 12 +: 12]),
                .in_zeta   (in_lanes[36*k +  0 +: 12]),
                .out_valid (out_valid_mask[k]),
                .out_last  (lane_last[k]),
                .out_u     (out_lanes[24*k + 12 +: 12]),
                .out_v     (out_lanes[24*k +  0 +: 12])
            );
        end
    endgenerate

    assign out_last = |lane_last;
endmodule

// ----------------------------------------------------------------------------
// Engine v3-2: `noble_chacha20_qr_16lane_v3` (16 parallel II = 1 lanes = 256 B/cyc)
// Packed bus layout: lane k occupies bits [128*k +: 128] = {a, b, c, d}
// ----------------------------------------------------------------------------
module noble_chacha20_qr_16lane_v3 #(
    parameter integer LANES = 16
) (
    input  wire                 clk,
    input  wire                 rst_n,
    input  wire [LANES-1:0]     in_valid_mask,
    input  wire                 in_last,
    input  wire [128*LANES-1:0] in_lanes,
    output wire [LANES-1:0]     out_valid_mask,
    output wire                 out_last,
    output wire [128*LANES-1:0] out_lanes
);
    wire [LANES-1:0] lane_last;

    genvar k;
    generate
        for (k = 0; k < LANES; k = k + 1) begin : g_cc16_lane
            noble_chacha20_qr_lane u_lane (
                .clk       (clk),
                .rst_n     (rst_n),
                .in_valid  (in_valid_mask[k]),
                .in_last   (in_last),
                .in_a      (in_lanes[128*k + 96 +: 32]),
                .in_b      (in_lanes[128*k + 64 +: 32]),
                .in_c      (in_lanes[128*k + 32 +: 32]),
                .in_d      (in_lanes[128*k +  0 +: 32]),
                .out_valid (out_valid_mask[k]),
                .out_last  (lane_last[k]),
                .out_a     (out_lanes[128*k + 96 +: 32]),
                .out_b     (out_lanes[128*k + 64 +: 32]),
                .out_c     (out_lanes[128*k + 32 +: 32]),
                .out_d     (out_lanes[128*k +  0 +: 32])
            );
        end
    endgenerate

    assign out_last = |lane_last;
endmodule

// ----------------------------------------------------------------------------
// Engine v3-3: `noble_blake3_g_8lane_v3` (8 parallel II = 1 CSA lanes = 128 B/cyc)
// Packed bus layout:
//   in_lanes[192*k +: 192]  = {a, b, c, d, mx, my}
//   out_lanes[128*k +: 128] = {out_a, out_b, out_c, out_d}
// ----------------------------------------------------------------------------
module noble_blake3_g_8lane_v3 #(
    parameter integer LANES = 8
) (
    input  wire                 clk,
    input  wire                 rst_n,
    input  wire [LANES-1:0]     in_valid_mask,
    input  wire                 in_last,
    input  wire [192*LANES-1:0] in_lanes,
    output wire [LANES-1:0]     out_valid_mask,
    output wire                 out_last,
    output wire [128*LANES-1:0] out_lanes
);
    wire [LANES-1:0] lane_last;

    genvar k;
    generate
        for (k = 0; k < LANES; k = k + 1) begin : g_b38_lane
            noble_blake3_g_lane u_lane (
                .clk       (clk),
                .rst_n     (rst_n),
                .in_valid  (in_valid_mask[k]),
                .in_last   (in_last),
                .in_a      (in_lanes[192*k + 160 +: 32]),
                .in_b      (in_lanes[192*k + 128 +: 32]),
                .in_c      (in_lanes[192*k +  96 +: 32]),
                .in_d      (in_lanes[192*k +  64 +: 32]),
                .in_mx     (in_lanes[192*k +  32 +: 32]),
                .in_my     (in_lanes[192*k +   0 +: 32]),
                .out_valid (out_valid_mask[k]),
                .out_last  (lane_last[k]),
                .out_a     (out_lanes[128*k + 96 +: 32]),
                .out_b     (out_lanes[128*k + 64 +: 32]),
                .out_c     (out_lanes[128*k + 32 +: 32]),
                .out_d     (out_lanes[128*k +  0 +: 32])
            );
        end
    endgenerate

    assign out_last = |lane_last;
endmodule

// ============================================================================
// Noble Wave 51 `T1_RTL_HARDWARE` Spatial Crypto & PQC RTL Fabric
// Target: Synthesizable IEEE 1364-2005 Verilog for Lattice ECP5 `LFE5U-25F`
//
// Spatial II = 1 Hardware Engines:
//   1. `noble_chacha20_qr_8lane`      — 8 parallel II=1 RFC 8439 §2.1 ChaCha20
//                                       quarter-round 4-stage ARX pipelines
//                                       (128 bytes/cycle, L = 4 stages)
//   2. `noble_mlkem_ntt_bf_dsp`       — NIST FIPS 203 ML-KEM-1024 Cooley-Tukey
//      `noble_mlkem_ntt_bf_4lane_dsp`   Montgomery NTT butterfly (q = 3329,
//                                       R = 2^16, q_inv_neg = 3327, II = 1,
//                                       L = 5 stages), targeting ECP5
//                                       `MULT18X18D` DSP slices (4 lanes =
//                                       4 butterflies/cycle = 16 bytes/cycle)
//   3. `noble_blake3_g_4lane`         — 4 parallel II=1 BLAKE3 G-function
//                                       4-stage ARX pipelines with 1-carry-chain
//                                       CSA 3-input adders (64 bytes/cycle,
//                                       L = 4 stages)
// ============================================================================

// ----------------------------------------------------------------------------
// Engine 1a: Single `noble_chacha20_qr_lane` (RFC 8439 §2.1, II = 1, L = 4)
//   Stage 1: a += b; d ^= a; d <<<= 16
//   Stage 2: c += d; b ^= c; b <<<= 12
//   Stage 3: a += b; d ^= a; d <<<= 8
//   Stage 4: c += d; b ^= c; b <<<= 7
// RFC 8439 §2.1.1 KAT:
//   (0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567)
//   -> (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb)
// ----------------------------------------------------------------------------
module noble_chacha20_qr_lane (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        in_valid,
    input  wire        in_last,
    input  wire [31:0] in_a,
    input  wire [31:0] in_b,
    input  wire [31:0] in_c,
    input  wire [31:0] in_d,
    output reg         out_valid,
    output reg         out_last,
    output reg  [31:0] out_a,
    output reg  [31:0] out_b,
    output reg  [31:0] out_c,
    output reg  [31:0] out_d
);
    // Stage 1 combinational ARX (rotl 16)
    wire [31:0] s1_a_w  = in_a + in_b;
    wire [31:0] s1_dx_w = in_d ^ s1_a_w;
    wire [31:0] s1_d_w  = {s1_dx_w[15:0], s1_dx_w[31:16]};

    reg        s1_valid, s1_last;
    reg [31:0] s1_a, s1_b, s1_c, s1_d;

    // Stage 2 combinational ARX (rotl 12)
    wire [31:0] s2_c_w  = s1_c + s1_d;
    wire [31:0] s2_bx_w = s1_b ^ s2_c_w;
    wire [31:0] s2_b_w  = {s2_bx_w[19:0], s2_bx_w[31:20]};

    reg        s2_valid, s2_last;
    reg [31:0] s2_a, s2_b, s2_c, s2_d;

    // Stage 3 combinational ARX (rotl 8)
    wire [31:0] s3_a_w  = s2_a + s2_b;
    wire [31:0] s3_dx_w = s2_d ^ s3_a_w;
    wire [31:0] s3_d_w  = {s3_dx_w[23:0], s3_dx_w[31:24]};

    reg        s3_valid, s3_last;
    reg [31:0] s3_a, s3_b, s3_c, s3_d;

    // Stage 4 combinational ARX (rotl 7)
    wire [31:0] s4_c_w  = s3_c + s3_d;
    wire [31:0] s4_bx_w = s3_b ^ s4_c_w;
    wire [31:0] s4_b_w  = {s4_bx_w[24:0], s4_bx_w[31:25]};

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s1_valid  <= 1'b0; s1_last  <= 1'b0;
            s2_valid  <= 1'b0; s2_last  <= 1'b0;
            s3_valid  <= 1'b0; s3_last  <= 1'b0;
            out_valid <= 1'b0; out_last <= 1'b0;
        end else begin
            s1_valid  <= in_valid;
            s1_last   <= in_valid && in_last;
            s2_valid  <= s1_valid;
            s2_last   <= s1_valid && s1_last;
            s3_valid  <= s2_valid;
            s3_last   <= s2_valid && s2_last;
            out_valid <= s3_valid;
            out_last  <= s3_valid && s3_last;
        end
    end

    always @(posedge clk) begin
        // Stage 1
        s1_a <= s1_a_w;
        s1_b <= in_b;
        s1_c <= in_c;
        s1_d <= s1_d_w;

        // Stage 2
        s2_a <= s1_a;
        s2_b <= s2_b_w;
        s2_c <= s2_c_w;
        s2_d <= s1_d;

        // Stage 3
        s3_a <= s3_a_w;
        s3_b <= s2_b;
        s3_c <= s2_c;
        s3_d <= s3_d_w;

        // Stage 4 (Output)
        out_a <= s3_a;
        out_b <= s4_b_w;
        out_c <= s4_c_w;
        out_d <= s3_d;
    end
endmodule

// ----------------------------------------------------------------------------
// Engine 1b: `noble_chacha20_qr_8lane` (8 parallel II=1 lanes = 128 B/cycle)
// Packed bus layout: lane k occupies bits [128*k +: 128] = {a, b, c, d}
// ----------------------------------------------------------------------------
module noble_chacha20_qr_8lane (
    input  wire          clk,
    input  wire          rst_n,
    input  wire [7:0]    in_valid_mask,
    input  wire          in_last,
    input  wire [1023:0] in_lanes,
    output wire [7:0]    out_valid_mask,
    output wire          out_last,
    output wire [1023:0] out_lanes
);
    wire [7:0] lane_last;

    genvar k;
    generate
        for (k = 0; k < 8; k = k + 1) begin : g_cc_lane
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
// Engine 2a: `noble_mlkem_ntt_bf_dsp`
// NIST FIPS 203 ML-KEM-1024 Cooley-Tukey Montgomery NTT Butterfly
//   q = 3329 (12'd3329), R = 2^16, R^{-1} mod q = 169
//   q_inv_neg = (-q^{-1}) mod 2^16 = 3327 (16'd3327)
//   3329 * 3327 = 11,075,583 = 169 * 65536 - 1 == -1 (mod 2^16)
//
// Exact 5-Stage II = 1 Pipeline (u, v, zeta in [0, 3328]):
//   Stage 1 (DSP): prod = v * zeta                   (12x12 -> 24b, MULT18X18D)
//   Stage 2:       m    = (prod[15:0] * 3327)[15:0]  (low 16 bits)
//   Stage 3:       t_raw = (prod + m * 3329) >> 16   (13b, exact <= 3496 < 2q)
//   Stage 4:       t     = (t_raw >= 3329) ? (t_raw - 3329) : t_raw
//   Stage 5:       out_u = (u + t) mod 3329
//                  out_v = (u - t) mod 3329
// ----------------------------------------------------------------------------
module noble_mlkem_ntt_bf_dsp (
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
    localparam [12:0] Q_MOD13    = 13'd3329;
    localparam [15:0] Q_INV_NEG  = 16'd3327;

    // Stage 1: DSP 12x12 -> 24-bit unsigned multiply (targets ECP5 MULT18X18D)
    (* use_dsp = "yes" *)
    wire [23:0] s1_prod_w = {12'd0, in_v} * {12'd0, in_zeta};

    reg        s1_valid, s1_last;
    reg [11:0] s1_u;
    reg [23:0] s1_prod;

    // Stage 2: Montgomery quotient m = (prod[15:0] * 3327) mod 2^16
    wire [15:0] s2_m_w = s1_prod[15:0] * Q_INV_NEG;

    reg        s2_valid, s2_last;
    reg [11:0] s2_u;
    reg [23:0] s2_prod;
    reg [15:0] s2_m;

    // Stage 3: t_raw = (prod + m * 3329) >> 16
    // Exact upper bound: prod <= 3328^2 = 11,075,584; m*q <= 65535*3329 = 218,166,015
    // Total <= 229,241,599 < 2^28, so (prod + m*q) >> 16 <= 3497 < 2*3329.
    wire [27:0] s3_mq_w    = {12'd0, s2_m} * 28'd3329;
    wire [28:0] s3_sum_w   = {5'd0, s2_prod} + {1'b0, s3_mq_w};
    wire [12:0] s3_traw_w  = s3_sum_w[28:16];

    reg        s3_valid, s3_last;
    reg [11:0] s3_u;
    reg [12:0] s3_traw;

    // Stage 4: Single conditional subtract into canonical [0, 3328]
    wire [12:0] s4_t_sub_w = s3_traw - Q_MOD13;
    wire [11:0] s4_t_w     = (s3_traw >= Q_MOD13) ? s4_t_sub_w[11:0] : s3_traw[11:0];

    reg        s4_valid, s4_last;
    reg [11:0] s4_u;
    reg [11:0] s4_t;

    // Stage 5: Cooley-Tukey modular butterfly add/sub in Z_3329
    wire [12:0] s5_add_raw_w = {1'b0, s4_u} + {1'b0, s4_t};
    wire [12:0] s5_add_sub_w = s5_add_raw_w - Q_MOD13;
    wire [11:0] s5_out_u_w   = (s5_add_raw_w >= Q_MOD13) ? s5_add_sub_w[11:0] : s5_add_raw_w[11:0];

    wire [12:0] s5_u_plus_q_w = {1'b0, s4_u} + Q_MOD13;
    wire [12:0] s5_sub_wrap_w = s5_u_plus_q_w - {1'b0, s4_t};
    wire [11:0] s5_out_v_w    = (s4_u >= s4_t) ? (s4_u - s4_t) : s5_sub_wrap_w[11:0];

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s1_valid  <= 1'b0; s1_last  <= 1'b0;
            s2_valid  <= 1'b0; s2_last  <= 1'b0;
            s3_valid  <= 1'b0; s3_last  <= 1'b0;
            s4_valid  <= 1'b0; s4_last  <= 1'b0;
            out_valid <= 1'b0; out_last <= 1'b0;
        end else begin
            s1_valid  <= in_valid;
            s1_last   <= in_valid && in_last;
            s2_valid  <= s1_valid;
            s2_last   <= s1_valid && s1_last;
            s3_valid  <= s2_valid;
            s3_last   <= s2_valid && s2_last;
            s4_valid  <= s3_valid;
            s4_last   <= s3_valid && s3_last;
            out_valid <= s4_valid;
            out_last  <= s4_valid && s4_last;
        end
    end

    always @(posedge clk) begin
        // Stage 1
        s1_u    <= in_u;
        s1_prod <= s1_prod_w;

        // Stage 2
        s2_u    <= s1_u;
        s2_prod <= s1_prod;
        s2_m    <= s2_m_w;

        // Stage 3
        s3_u    <= s2_u;
        s3_traw <= s3_traw_w;

        // Stage 4
        s4_u <= s3_u;
        s4_t <= s4_t_w;

        // Stage 5 (Output)
        out_u <= s5_out_u_w;
        out_v <= s5_out_v_w;
    end
endmodule

// ----------------------------------------------------------------------------
// Engine 2b: `noble_mlkem_ntt_bf_4lane_dsp` (4 parallel II=1 DSP butterflies)
// Packed bus layout:
//   in_lanes[36*k +: 36]  = {u[11:0], v[11:0], zeta[11:0]}
//   out_lanes[24*k +: 24] = {out_u[11:0], out_v[11:0]}
// ----------------------------------------------------------------------------
module noble_mlkem_ntt_bf_4lane_dsp (
    input  wire         clk,
    input  wire         rst_n,
    input  wire [3:0]   in_valid_mask,
    input  wire         in_last,
    input  wire [143:0] in_lanes,
    output wire [3:0]   out_valid_mask,
    output wire         out_last,
    output wire [95:0]  out_lanes
);
    wire [3:0] lane_last;

    genvar k;
    generate
        for (k = 0; k < 4; k = k + 1) begin : g_ntt_lane
            noble_mlkem_ntt_bf_dsp u_bf (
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
// Engine 3a: `noble_blake3_g_lane` (BLAKE3 Spec §2.2 G-function, II = 1, L = 4)
//   Stage 1: a = a + b + mx (CSA + 1 carry chain); d = rotr32(d ^ a, 16)
//   Stage 2: c = c + d;                            b = rotr32(b ^ c, 12)
//   Stage 3: a = a + b + my (CSA + 1 carry chain); d = rotr32(d ^ a,  8)
//   Stage 4: c = c + d;                            b = rotr32(b ^ c,  7)
// ----------------------------------------------------------------------------
module noble_blake3_g_lane (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        in_valid,
    input  wire        in_last,
    input  wire [31:0] in_a,
    input  wire [31:0] in_b,
    input  wire [31:0] in_c,
    input  wire [31:0] in_d,
    input  wire [31:0] in_mx,
    input  wire [31:0] in_my,
    output reg         out_valid,
    output reg         out_last,
    output reg  [31:0] out_a,
    output reg  [31:0] out_b,
    output reg  [31:0] out_c,
    output reg  [31:0] out_d
);
    // Stage 1: 3-input CSA (a + b + mx) -> single 32-bit carry chain, then rotr 16
    wire [31:0] s1_csa_sum_w = in_a ^ in_b ^ in_mx;
    wire [31:0] s1_csa_cry_w = {
        (in_a[30:0] & in_b[30:0]) | (in_a[30:0] & in_mx[30:0]) | (in_b[30:0] & in_mx[30:0]),
        1'b0
    };
    wire [31:0] s1_a_w  = s1_csa_sum_w + s1_csa_cry_w;
    wire [31:0] s1_dx_w = in_d ^ s1_a_w;
    wire [31:0] s1_d_w  = {s1_dx_w[15:0], s1_dx_w[31:16]};

    reg        s1_valid, s1_last;
    reg [31:0] s1_a, s1_b, s1_c, s1_d, s1_my;

    // Stage 2: c += d; b = rotr32(b ^ c, 12)
    wire [31:0] s2_c_w  = s1_c + s1_d;
    wire [31:0] s2_bx_w = s1_b ^ s2_c_w;
    wire [31:0] s2_b_w  = {s2_bx_w[11:0], s2_bx_w[31:12]};

    reg        s2_valid, s2_last;
    reg [31:0] s2_a, s2_b, s2_c, s2_d, s2_my;

    // Stage 3: 3-input CSA (a + b + my) -> single 32-bit carry chain, then rotr 8
    wire [31:0] s3_csa_sum_w = s2_a ^ s2_b ^ s2_my;
    wire [31:0] s3_csa_cry_w = {
        (s2_a[30:0] & s2_b[30:0]) | (s2_a[30:0] & s2_my[30:0]) | (s2_b[30:0] & s2_my[30:0]),
        1'b0
    };
    wire [31:0] s3_a_w  = s3_csa_sum_w + s3_csa_cry_w;
    wire [31:0] s3_dx_w = s2_d ^ s3_a_w;
    wire [31:0] s3_d_w  = {s3_dx_w[7:0], s3_dx_w[31:8]};

    reg        s3_valid, s3_last;
    reg [31:0] s3_a, s3_b, s3_c, s3_d;

    // Stage 4: c += d; b = rotr32(b ^ c, 7)
    wire [31:0] s4_c_w  = s3_c + s3_d;
    wire [31:0] s4_bx_w = s3_b ^ s4_c_w;
    wire [31:0] s4_b_w  = {s4_bx_w[6:0], s4_bx_w[31:7]};

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s1_valid  <= 1'b0; s1_last  <= 1'b0;
            s2_valid  <= 1'b0; s2_last  <= 1'b0;
            s3_valid  <= 1'b0; s3_last  <= 1'b0;
            out_valid <= 1'b0; out_last <= 1'b0;
        end else begin
            s1_valid  <= in_valid;
            s1_last   <= in_valid && in_last;
            s2_valid  <= s1_valid;
            s2_last   <= s1_valid && s1_last;
            s3_valid  <= s2_valid;
            s3_last   <= s2_valid && s2_last;
            out_valid <= s3_valid;
            out_last  <= s3_valid && s3_last;
        end
    end

    always @(posedge clk) begin
        // Stage 1
        s1_a  <= s1_a_w;
        s1_b  <= in_b;
        s1_c  <= in_c;
        s1_d  <= s1_d_w;
        s1_my <= in_my;

        // Stage 2
        s2_a  <= s1_a;
        s2_b  <= s2_b_w;
        s2_c  <= s2_c_w;
        s2_d  <= s1_d;
        s2_my <= s1_my;

        // Stage 3
        s3_a <= s3_a_w;
        s3_b <= s2_b;
        s3_c <= s2_c;
        s3_d <= s3_d_w;

        // Stage 4 (Output)
        out_a <= s3_a;
        out_b <= s4_b_w;
        out_c <= s4_c_w;
        out_d <= s3_d;
    end
endmodule

// ----------------------------------------------------------------------------
// Engine 3b: `noble_blake3_g_4lane` (4 parallel II=1 lanes = 64 B/cycle)
// Packed bus layout:
//   in_lanes[192*k +: 192]  = {a, b, c, d, mx, my}
//   out_lanes[128*k +: 128] = {out_a, out_b, out_c, out_d}
// ----------------------------------------------------------------------------
module noble_blake3_g_4lane (
    input  wire         clk,
    input  wire         rst_n,
    input  wire [3:0]   in_valid_mask,
    input  wire         in_last,
    input  wire [767:0] in_lanes,
    output wire [3:0]   out_valid_mask,
    output wire         out_last,
    output wire [511:0] out_lanes
);
    wire [3:0] lane_last;

    genvar k;
    generate
        for (k = 0; k < 4; k = k + 1) begin : g_b3_lane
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

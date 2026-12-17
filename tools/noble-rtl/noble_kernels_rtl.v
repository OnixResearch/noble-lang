// ============================================================================
// Noble `T1_RTL_HARDWARE` Verified Streaming & Cryptographic RTL Kernel Suite
// Target: Synthesizable IEEE 1364-2005 Verilog (Zero DSPs, Zero BRAMs, II = 1)
//
// Kernels:
//   1. `noble_fnv1a_hash_u8`    — 64-bit FNV-1a byte-stream hash (1 B/cyc, II=1,
//                                 exact shift-add prime recurrence from
//                                 `NobleRtlRecurrenceEquivSem.lean`)
//   2. `noble_rfc1071_cksum_u8` — 16-bit RFC 1071 Internet checksum (2 B/cyc, II=1,
//                                 exact 3-step carry-fold epilogue from
//                                 `NobleRtlRecurrenceEquivSem.lean`)
//   3. `noble_k1_axi_stream`    — RESP wire-control byte-class scanner (1 B/cyc,
//                                 II=1, mask 0x0400_2C10_0000_2400 from
//                                 `FpgaRtlPipelineSem.lean`)
//   4. `noble_chacha20_qr_rtl`  — RFC 8439 §2.1 ChaCha20 quarter-round 4x32-bit
//                                 ARX 4-stage pipeline (16 B/cyc, II=1, L=4)
// ============================================================================

// ----------------------------------------------------------------------------
// Kernel 1: `noble_fnv1a_hash_u8` (II = 1, 1 byte/cycle, zero-DSP shift-add)
// ----------------------------------------------------------------------------
module noble_fnv1a_hash_u8 (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        in_valid,
    input  wire [7:0]  in_byte,
    input  wire        in_last,
    input  wire        in_stall,
    output reg         out_valid,
    output reg  [63:0] out_val,
    output reg         out_last,
    output wire [63:0] meta_spec_id_lo,
    output wire [63:0] meta_ssa_blake3_lo,
    output wire [31:0] meta_latency_cycles,
    output wire [31:0] meta_ii_cycles
);
    localparam [63:0] FNV1A_OFFSET_BASIS = 64'hCBF2_9CE4_8422_2325;
    localparam [63:0] FNV1A_PRIME        = 64'h0000_0100_0000_01B3;
    localparam [63:0] SPEC_ID_LO         = 64'h33B0_4FC5_4622_DFB6;
    localparam [63:0] SSA_BLAKE3_LO      = 64'h8BE8_23FA_FBEC_A8E6;
    localparam [31:0] LATENCY_CYCLES     = 32'd2;
    localparam [31:0] II_CYCLES          = 32'd1;

    assign meta_spec_id_lo     = SPEC_ID_LO;
    assign meta_ssa_blake3_lo  = SSA_BLAKE3_LO;
    assign meta_latency_cycles = LATENCY_CYCLES;
    assign meta_ii_cycles      = II_CYCLES;

    // Stage 1: Input capture register (matches NobleRtlRecurrenceEquivSem.Fnv1aRtlState)
    reg        s1_valid;
    reg [7:0]  s1_byte;
    reg        s1_last;

    // Stage 2: 64-bit FNV-1a hash accumulator register
    reg [63:0] hash_acc;

    // Exact zero-DSP shift-add network proved equivalent to `* 0x100000001b3` mod 2^64
    wire [63:0] xored_w;
    wire [63:0] next_hash_w;
    assign xored_w     = hash_acc ^ {56'd0, s1_byte};
    assign next_hash_w = (xored_w << 40) + (xored_w << 8) + (xored_w << 7)
                       + (xored_w << 5)  + (xored_w << 4) + (xored_w << 1)
                       + xored_w;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s1_valid  <= 1'b0;
            s1_byte   <= 8'd0;
            s1_last   <= 1'b0;
            hash_acc  <= FNV1A_OFFSET_BASIS;
            out_valid <= 1'b0;
            out_val   <= 64'd0;
            out_last  <= 1'b0;
        end else if (!in_stall) begin
            s1_valid <= in_valid;
            s1_byte  <= in_valid ? in_byte : 8'd0;
            s1_last  <= in_valid ? in_last : 1'b0;

            if (s1_valid) begin
                if (s1_last) begin
                    hash_acc  <= FNV1A_OFFSET_BASIS;
                    out_valid <= 1'b1;
                    out_val   <= next_hash_w;
                    out_last  <= 1'b1;
                end else begin
                    hash_acc  <= next_hash_w;
                    out_valid <= 1'b0;
                    out_last  <= 1'b0;
                end
            end else begin
                out_valid <= 1'b0;
                out_last  <= 1'b0;
            end
        end
    end
endmodule

// ----------------------------------------------------------------------------
// Kernel 2: `noble_rfc1071_cksum_u8` (II = 1, 2 bytes/cycle, 3-step carry fold)
// ----------------------------------------------------------------------------
module noble_rfc1071_cksum_u8 (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        in_valid,
    input  wire        in_first,
    input  wire        in_last,
    input  wire        in_odd_tail,
    input  wire        in_empty,
    input  wire [7:0]  in_byte_hi,
    input  wire [7:0]  in_byte_lo,
    input  wire [63:0] in_init_sum,
    output reg         out_valid,
    output reg  [63:0] out_val,
    output reg         out_last,
    output wire [63:0] meta_spec_id_lo,
    output wire [63:0] meta_ssa_blake3_lo,
    output wire [31:0] meta_latency_cycles,
    output wire [31:0] meta_ii_cycles
);
    localparam [63:0] FOLD_MASK          = 64'h0000_0000_0000_FFFF;
    localparam [63:0] SPEC_ID_LO         = 64'h4E65_3B8C_912E_66C4;
    localparam [63:0] SSA_BLAKE3_LO      = 64'hDEB7_546C_B4BC_7D84;
    localparam [31:0] LATENCY_CYCLES     = 32'd2;
    localparam [31:0] II_CYCLES          = 32'd1;

    assign meta_spec_id_lo     = SPEC_ID_LO;
    assign meta_ssa_blake3_lo  = SSA_BLAKE3_LO;
    assign meta_latency_cycles = LATENCY_CYCLES;
    assign meta_ii_cycles      = II_CYCLES;

    // Stage 1: 2-byte/cycle big-endian 16-bit word accumulation
    reg [63:0] acc_r;
    reg        s1_valid;
    reg [63:0] s1_raw_sum;
    reg        s1_last;

    wire [63:0] beat_word_w;
    wire [63:0] base_acc_w;
    wire [63:0] next_acc_w;

    assign beat_word_w = in_empty ? 64'd0 :
                         (in_odd_tail ? {48'd0, in_byte_hi, 8'd0}
                                      : {48'd0, in_byte_hi, in_byte_lo});
    assign base_acc_w  = in_first ? in_init_sum : acc_r;
    assign next_acc_w  = base_acc_w + beat_word_w;

    // Stage 2: 3-step 16-bit carry-fold & one's-complement invert
    wire [63:0] fold1_w;
    wire [63:0] fold2_w;
    wire [63:0] fold3_w;
    wire [63:0] cksum_w;

    assign fold1_w = (s1_raw_sum & FOLD_MASK) + (s1_raw_sum >> 16);
    assign fold2_w = (fold1_w & FOLD_MASK) + (fold1_w >> 16);
    assign fold3_w = (fold2_w & FOLD_MASK) + (fold2_w >> 16);
    assign cksum_w = (fold3_w ^ FOLD_MASK) & FOLD_MASK;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            acc_r      <= 64'd0;
            s1_valid   <= 1'b0;
            s1_raw_sum <= 64'd0;
            s1_last    <= 1'b0;
            out_valid  <= 1'b0;
            out_val    <= 64'd0;
            out_last   <= 1'b0;
        end else begin
            if (in_valid) begin
                if (in_last) begin
                    acc_r      <= 64'd0;
                    s1_valid   <= 1'b1;
                    s1_raw_sum <= next_acc_w;
                    s1_last    <= 1'b1;
                end else begin
                    acc_r      <= next_acc_w;
                    s1_valid   <= 1'b0;
                    s1_last    <= 1'b0;
                end
            end else begin
                s1_valid <= 1'b0;
                s1_last  <= 1'b0;
            end

            out_valid <= s1_valid;
            out_last  <= s1_valid ? s1_last : 1'b0;
            if (s1_valid) begin
                out_val <= cksum_w;
            end
        end
    end
endmodule

// ----------------------------------------------------------------------------
// Kernel 3: `noble_k1_axi_stream` (byte_class_scanner, II = 1, 1 byte/cycle)
// Matches `FpgaRtlPipelineSem.stepK1` with `K1_MASK64 = 0x0400_2C10_0000_2400`
// ----------------------------------------------------------------------------
module noble_k1_axi_stream #(
    parameter [63:0] K1_MASK64 = 64'h0400_2C10_0000_2400
) (
    input  wire        clk,
    input  wire        rst_n,
    input  wire        s_axis_tvalid,
    output wire        s_axis_tready,
    input  wire [7:0]  s_axis_tdata,
    input  wire        s_axis_tlast,
    output wire        m_axis_tvalid,
    input  wire        m_axis_tready,
    output wire [63:0] m_axis_tdata,
    output wire        m_axis_tlast
);
    wire ce;
    assign s_axis_tready = m_axis_tready;
    assign ce            = m_axis_tready;

    reg        s1_valid;
    reg        s1_match;
    reg        s1_last;
    reg [63:0] acc;
    reg        s2_valid;
    reg [63:0] s2_count;
    reg        s2_last;
    reg        out_valid;
    reg [63:0] out_data;
    reg        out_last;

    wire        lut6_hit;
    wire [63:0] next_acc_val;

    assign lut6_hit     = (s_axis_tdata[7:6] == 2'b00) && K1_MASK64[s_axis_tdata[5:0]];
    assign next_acc_val = s1_match ? (acc + 64'd1) : acc;

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s1_valid  <= 1'b0;
            s1_match  <= 1'b0;
            s1_last   <= 1'b0;
            acc       <= 64'd0;
            s2_valid  <= 1'b0;
            s2_count  <= 64'd0;
            s2_last   <= 1'b0;
            out_valid <= 1'b0;
            out_data  <= 64'd0;
            out_last  <= 1'b0;
        end else if (ce) begin
            s1_valid <= s_axis_tvalid;
            s1_match <= s_axis_tvalid && lut6_hit;
            s1_last  <= s_axis_tvalid && s_axis_tlast;

            if (s1_valid) begin
                if (s1_last) begin
                    acc      <= 64'd0;
                    s2_valid <= 1'b1;
                    s2_count <= next_acc_val;
                    s2_last  <= 1'b1;
                end else begin
                    acc      <= next_acc_val;
                    s2_valid <= 1'b0;
                    s2_last  <= 1'b0;
                end
            end else begin
                s2_valid <= 1'b0;
                s2_last  <= 1'b0;
            end

            out_valid <= s2_valid;
            if (s2_valid) begin
                out_data <= s2_count;
            end
            out_last  <= s2_valid && s2_last;
        end
    end

    assign m_axis_tvalid = out_valid;
    assign m_axis_tdata  = out_data;
    assign m_axis_tlast  = out_last;
endmodule

// ----------------------------------------------------------------------------
// Kernel 4: `noble_chacha20_qr_rtl` (RFC 8439 §2.1 ChaCha20 Quarter-Round)
// 4-Stage Pipelined 4x32-bit ARX Unit (II = 1, 16 bytes/cycle, 4 stages)
//   Stage 1: a += b; d ^= a; d <<<= 16
//   Stage 2: c += d; b ^= c; b <<<= 12
//   Stage 3: a += b; d ^= a; d <<<= 8
//   Stage 4: c += d; b ^= c; b <<<= 7
// RFC 8439 §2.1.1 KAT:
//   (0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567)
//   -> (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb)
// ----------------------------------------------------------------------------
module noble_chacha20_qr_rtl (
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
    wire [31:0] s1_a_w = in_a + in_b;
    wire [31:0] s1_dx_w = in_d ^ s1_a_w;
    wire [31:0] s1_d_w = {s1_dx_w[15:0], s1_dx_w[31:16]};

    reg        s1_valid, s1_last;
    reg [31:0] s1_a, s1_b, s1_c, s1_d;

    // Stage 2 combinational ARX (rotl 12)
    wire [31:0] s2_c_w = s1_c + s1_d;
    wire [31:0] s2_bx_w = s1_b ^ s2_c_w;
    wire [31:0] s2_b_w = {s2_bx_w[19:0], s2_bx_w[31:20]};

    reg        s2_valid, s2_last;
    reg [31:0] s2_a, s2_b, s2_c, s2_d;

    // Stage 3 combinational ARX (rotl 8)
    wire [31:0] s3_a_w = s2_a + s2_b;
    wire [31:0] s3_dx_w = s2_d ^ s3_a_w;
    wire [31:0] s3_d_w = {s3_dx_w[23:0], s3_dx_w[31:24]};

    reg        s3_valid, s3_last;
    reg [31:0] s3_a, s3_b, s3_c, s3_d;

    // Stage 4 combinational ARX (rotl 7)
    wire [31:0] s4_c_w = s3_c + s3_d;
    wire [31:0] s4_bx_w = s3_b ^ s4_c_w;
    wire [31:0] s4_b_w = {s4_bx_w[24:0], s4_bx_w[31:25]};

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s1_valid  <= 1'b0; s1_last <= 1'b0;
            s1_a <= 32'd0; s1_b <= 32'd0; s1_c <= 32'd0; s1_d <= 32'd0;
            s2_valid  <= 1'b0; s2_last <= 1'b0;
            s2_a <= 32'd0; s2_b <= 32'd0; s2_c <= 32'd0; s2_d <= 32'd0;
            s3_valid  <= 1'b0; s3_last <= 1'b0;
            s3_a <= 32'd0; s3_b <= 32'd0; s3_c <= 32'd0; s3_d <= 32'd0;
            out_valid <= 1'b0; out_last <= 1'b0;
            out_a <= 32'd0; out_b <= 32'd0; out_c <= 32'd0; out_d <= 32'd0;
        end else begin
            // Stage 1
            s1_valid <= in_valid;
            s1_last  <= in_valid && in_last;
            if (in_valid) begin
                s1_a <= s1_a_w;
                s1_b <= in_b;
                s1_c <= in_c;
                s1_d <= s1_d_w;
            end

            // Stage 2
            s2_valid <= s1_valid;
            s2_last  <= s1_valid && s1_last;
            if (s1_valid) begin
                s2_a <= s1_a;
                s2_b <= s2_b_w;
                s2_c <= s2_c_w;
                s2_d <= s1_d;
            end

            // Stage 3
            s3_valid <= s2_valid;
            s3_last  <= s2_valid && s2_last;
            if (s2_valid) begin
                s3_a <= s3_a_w;
                s3_b <= s2_b;
                s3_c <= s2_c;
                s3_d <= s3_d_w;
            end

            // Stage 4 (Output)
            out_valid <= s3_valid;
            out_last  <= s3_valid && s3_last;
            if (s3_valid) begin
                out_a <= s3_a;
                out_b <= s4_b_w;
                out_c <= s4_c_w;
                out_d <= s3_d;
            end
        end
    end
endmodule

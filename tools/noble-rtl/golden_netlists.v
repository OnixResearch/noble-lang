// ============================================================================
// Noble `T1_RTL_HARDWARE` Lean-Extracted Golden Clocked Reference Netlists
// Derived 1-to-1 from `verification/gpu-lower/proofs/NobleRtlNetlistExtract.lean`
// (`fnv1aNetlist`, `rfc1071Netlist`, `k1AxiStreamNetlist`, `chacha20QrNetlist`,
//  and the fail-closed 1-bit mutant `fnv1aNetlistMutant1Bit`).
//
// Consumed by `workflows/noble-rtl-equiv.ncl` for formal Yosys 0.62 sequential
// equivalence checking (`equiv_make` + `equiv_induct` + `equiv_status -assert`)
// against both `tools/noble-rtl/noble_kernels_rtl.v` and post-`synth_ecp5`
// Lattice ECP5 gate-level netlists.
// ============================================================================

// ----------------------------------------------------------------------------
// Golden Kernel 1: `golden_noble_fnv1a_hash_u8` (from `fnv1aNetlist`)
// ----------------------------------------------------------------------------
module golden_noble_fnv1a_hash_u8 (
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
    localparam [63:0] SPEC_ID_LO         = 64'h33B0_4FC5_4622_DFB6;
    localparam [63:0] SSA_BLAKE3_LO      = 64'h8BE8_23FA_FBEC_A8E6;
    localparam [31:0] LATENCY_CYCLES     = 32'd2;
    localparam [31:0] II_CYCLES          = 32'd1;

    assign meta_spec_id_lo     = SPEC_ID_LO;
    assign meta_ssa_blake3_lo  = SSA_BLAKE3_LO;
    assign meta_latency_cycles = LATENCY_CYCLES;
    assign meta_ii_cycles      = II_CYCLES;

    reg        s1_valid;
    reg [7:0]  s1_byte;
    reg        s1_last;
    reg [63:0] hash_acc;

    // Matches `NobleRtlRecurrenceEquivSem.fnv1aRtlInit` and ECP5 `TRELLIS_FF`
    // power-on `REGSET` state (`hash_acc = FNV1A_OFFSET_BASIS`).
    initial begin
        s1_valid  = 1'b0;
        s1_byte   = 8'd0;
        s1_last   = 1'b0;
        hash_acc  = FNV1A_OFFSET_BASIS;
        out_valid = 1'b0;
        out_val   = 64'd0;
        out_last  = 1'b0;
    end

    // Exact algebraic prime multiplication (proved equal to zero-DSP shift-add
    // tree in `NobleRtlRecurrenceEquivSem.fnv1aShiftAddBv_eq_mul` and
    // `NobleRtlNetlistExtract.eval_fnv1aNextHashExpr`).
    wire [63:0] xored_w     = hash_acc ^ {56'd0, s1_byte};
    wire [63:0] next_hash_w = ((((((xored_w << 40) + (xored_w << 8)) + (xored_w << 7))
                              + (xored_w << 5)) + (xored_w << 4)) + (xored_w << 1))
                              + xored_w;

    wire        d_s1_valid  = in_stall ? s1_valid : in_valid;
    wire [7:0]  d_s1_byte   = in_stall ? s1_byte  : (in_valid ? in_byte : 8'd0);
    wire        d_s1_last   = in_stall ? s1_last  : (in_valid ? in_last : 1'b0);
    wire [63:0] d_hash_acc  = in_stall ? hash_acc : (s1_valid ? (s1_last ? FNV1A_OFFSET_BASIS : next_hash_w) : hash_acc);
    wire        d_out_valid = in_stall ? out_valid : (s1_valid ? s1_last : 1'b0);
    wire [63:0] d_out_val   = in_stall ? out_val   : (s1_valid ? (s1_last ? next_hash_w : out_val) : out_val);
    wire        d_out_last  = in_stall ? out_last  : (s1_valid ? s1_last : 1'b0);

    always @(posedge clk or negedge rst_n) begin
        if (!rst_n) begin
            s1_valid  <= 1'b0;
            s1_byte   <= 8'd0;
            s1_last   <= 1'b0;
            hash_acc  <= FNV1A_OFFSET_BASIS;
            out_valid <= 1'b0;
            out_val   <= 64'd0;
            out_last  <= 1'b0;
        end else begin
            s1_valid  <= d_s1_valid;
            s1_byte   <= d_s1_byte;
            s1_last   <= d_s1_last;
            hash_acc  <= d_hash_acc;
            out_valid <= d_out_valid;
            out_val   <= d_out_val;
            out_last  <= d_out_last;
        end
    end
endmodule

// ----------------------------------------------------------------------------
// Golden Kernel 2: `golden_noble_rfc1071_cksum_u8` (from `rfc1071Netlist`)
// ----------------------------------------------------------------------------
module golden_noble_rfc1071_cksum_u8 (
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
    localparam [63:0] FOLD_MASK      = 64'h0000_0000_0000_FFFF;
    localparam [63:0] SPEC_ID_LO     = 64'h4E65_3B8C_912E_66C4;
    localparam [63:0] SSA_BLAKE3_LO  = 64'hDEB7_546C_B4BC_7D84;
    localparam [31:0] LATENCY_CYCLES = 32'd2;
    localparam [31:0] II_CYCLES      = 32'd1;

    assign meta_spec_id_lo     = SPEC_ID_LO;
    assign meta_ssa_blake3_lo  = SSA_BLAKE3_LO;
    assign meta_latency_cycles = LATENCY_CYCLES;
    assign meta_ii_cycles      = II_CYCLES;

    reg [63:0] acc_r;
    reg        s1_valid;
    reg [63:0] s1_raw_sum;
    reg        s1_last;

    wire [63:0] beat_word_w = in_empty ? 64'd0 :
                              (in_odd_tail ? ({56'd0, in_byte_hi} << 8)
                                           : (({56'd0, in_byte_hi} << 8) | {56'd0, in_byte_lo}));
    wire [63:0] base_acc_w  = in_first ? in_init_sum : acc_r;
    wire [63:0] next_acc_w  = base_acc_w + beat_word_w;

    wire [63:0] fold1_w = (s1_raw_sum & FOLD_MASK) + (s1_raw_sum >> 16);
    wire [63:0] fold2_w = (fold1_w & FOLD_MASK) + (fold1_w >> 16);
    wire [63:0] fold3_w = (fold2_w & FOLD_MASK) + (fold2_w >> 16);
    wire [63:0] cksum_w = (fold3_w ^ FOLD_MASK) & FOLD_MASK;

    wire [63:0] d_acc_r      = in_valid ? (in_last ? 64'd0 : next_acc_w) : acc_r;
    wire        d_s1_valid   = in_valid ? in_last : 1'b0;
    wire [63:0] d_s1_raw_sum = in_valid ? (in_last ? next_acc_w : s1_raw_sum) : s1_raw_sum;
    wire        d_s1_last    = in_valid ? in_last : 1'b0;
    wire        d_out_valid  = s1_valid;
    wire [63:0] d_out_val    = s1_valid ? cksum_w : out_val;
    wire        d_out_last   = s1_valid ? s1_last : 1'b0;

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
            acc_r      <= d_acc_r;
            s1_valid   <= d_s1_valid;
            s1_raw_sum <= d_s1_raw_sum;
            s1_last    <= d_s1_last;
            out_valid  <= d_out_valid;
            out_val    <= d_out_val;
            out_last   <= d_out_last;
        end
    end
endmodule

// ----------------------------------------------------------------------------
// Golden Kernel 3: `golden_noble_k1_axi_stream` (from `k1AxiStreamNetlist`)
// ----------------------------------------------------------------------------
module golden_noble_k1_axi_stream #(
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
    wire ce = m_axis_tready;
    assign s_axis_tready = m_axis_tready;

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

    wire [63:0] mask_shifted = K1_MASK64 >> s_axis_tdata[5:0];
    wire        lut6_hit     = ((s_axis_tdata >> 6) == 8'd0) && mask_shifted[0];
    wire [63:0] next_acc_val = s1_match ? (acc + 64'd1) : acc;

    wire        d_s1_valid  = ce ? s_axis_tvalid : s1_valid;
    wire        d_s1_match  = ce ? (s_axis_tvalid ? lut6_hit : 1'b0) : s1_match;
    wire        d_s1_last   = ce ? (s_axis_tvalid ? s_axis_tlast : 1'b0) : s1_last;
    wire [63:0] d_acc       = ce ? (s1_valid ? (s1_last ? 64'd0 : next_acc_val) : acc) : acc;
    wire        d_s2_valid  = ce ? (s1_valid ? s1_last : 1'b0) : s2_valid;
    wire [63:0] d_s2_count  = ce ? (s1_valid ? (s1_last ? next_acc_val : s2_count) : s2_count) : s2_count;
    wire        d_s2_last   = ce ? (s1_valid ? s1_last : 1'b0) : s2_last;
    wire        d_out_valid = ce ? s2_valid : out_valid;
    wire [63:0] d_out_data  = ce ? (s2_valid ? s2_count : out_data) : out_data;
    wire        d_out_last  = ce ? (s2_valid ? s2_last : 1'b0) : out_last;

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
        end else begin
            s1_valid  <= d_s1_valid;
            s1_match  <= d_s1_match;
            s1_last   <= d_s1_last;
            acc       <= d_acc;
            s2_valid  <= d_s2_valid;
            s2_count  <= d_s2_count;
            s2_last   <= d_s2_last;
            out_valid <= d_out_valid;
            out_data  <= d_out_data;
            out_last  <= d_out_last;
        end
    end

    assign m_axis_tvalid = out_valid;
    assign m_axis_tdata  = out_data;
    assign m_axis_tlast  = out_last;
endmodule

// ----------------------------------------------------------------------------
// Golden Kernel 4: `golden_noble_chacha20_qr_rtl` (from `chacha20QrNetlist`)
// ----------------------------------------------------------------------------
module golden_noble_chacha20_qr_rtl (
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
    reg        s1_valid, s1_last;
    reg [31:0] s1_a, s1_b, s1_c, s1_d;
    reg        s2_valid, s2_last;
    reg [31:0] s2_a, s2_b, s2_c, s2_d;
    reg        s3_valid, s3_last;
    reg [31:0] s3_a, s3_b, s3_c, s3_d;

    wire [31:0] s1_a_w  = in_a + in_b;
    wire [31:0] s1_dx_w = in_d ^ s1_a_w;
    wire [31:0] s1_d_w  = (s1_dx_w << 16) | (s1_dx_w >> 16);

    wire [31:0] s2_c_w  = s1_c + s1_d;
    wire [31:0] s2_bx_w = s1_b ^ s2_c_w;
    wire [31:0] s2_b_w  = (s2_bx_w << 12) | (s2_bx_w >> 20);

    wire [31:0] s3_a_w  = s2_a + s2_b;
    wire [31:0] s3_dx_w = s2_d ^ s3_a_w;
    wire [31:0] s3_d_w  = (s3_dx_w << 8) | (s3_dx_w >> 24);

    wire [31:0] s4_c_w  = s3_c + s3_d;
    wire [31:0] s4_bx_w = s3_b ^ s4_c_w;
    wire [31:0] s4_b_w  = (s4_bx_w << 7) | (s4_bx_w >> 25);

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
            s1_valid  <= in_valid;
            s1_last   <= in_valid ? in_last : 1'b0;
            s1_a      <= in_valid ? s1_a_w : s1_a;
            s1_b      <= in_valid ? in_b   : s1_b;
            s1_c      <= in_valid ? in_c   : s1_c;
            s1_d      <= in_valid ? s1_d_w : s1_d;

            s2_valid  <= s1_valid;
            s2_last   <= s1_valid ? s1_last : 1'b0;
            s2_a      <= s1_valid ? s1_a    : s2_a;
            s2_b      <= s1_valid ? s2_b_w  : s2_b;
            s2_c      <= s1_valid ? s2_c_w  : s2_c;
            s2_d      <= s1_valid ? s1_d    : s2_d;

            s3_valid  <= s2_valid;
            s3_last   <= s2_valid ? s2_last : 1'b0;
            s3_a      <= s2_valid ? s3_a_w  : s3_a;
            s3_b      <= s2_valid ? s2_b    : s3_b;
            s3_c      <= s2_valid ? s2_c    : s3_c;
            s3_d      <= s2_valid ? s3_d_w  : s3_d;

            out_valid <= s3_valid;
            out_last  <= s3_valid ? s3_last : 1'b0;
            out_a     <= s3_valid ? s3_a    : out_a;
            out_b     <= s3_valid ? s4_b_w  : out_b;
            out_c     <= s3_valid ? s4_c_w  : out_c;
            out_d     <= s3_valid ? s3_d    : out_d;
        end
    end
endmodule

// ----------------------------------------------------------------------------
// Fail-Closed Negative Control: 1-Bit Mutant (`fnv1aNetlistMutant1Bit`)
// Flips LSB bit 0 of `out_val` on completion — MUST fail Yosys `equiv_status -assert`!
// ----------------------------------------------------------------------------
module mutant_noble_fnv1a_hash_u8_1bit (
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
    localparam [63:0] SPEC_ID_LO         = 64'h33B0_4FC5_4622_DFB6;
    localparam [63:0] SSA_BLAKE3_LO      = 64'h8BE8_23FA_FBEC_A8E6;
    localparam [31:0] LATENCY_CYCLES     = 32'd2;
    localparam [31:0] II_CYCLES          = 32'd1;

    assign meta_spec_id_lo     = SPEC_ID_LO;
    assign meta_ssa_blake3_lo  = SSA_BLAKE3_LO;
    assign meta_latency_cycles = LATENCY_CYCLES;
    assign meta_ii_cycles      = II_CYCLES;

    reg        s1_valid;
    reg [7:0]  s1_byte;
    reg        s1_last;
    reg [63:0] hash_acc;

    // Matches `NobleRtlRecurrenceEquivSem.fnv1aRtlInit` and ECP5 `TRELLIS_FF`
    // power-on `REGSET` state (`hash_acc = FNV1A_OFFSET_BASIS`).
    initial begin
        s1_valid  = 1'b0;
        s1_byte   = 8'd0;
        s1_last   = 1'b0;
        hash_acc  = FNV1A_OFFSET_BASIS;
        out_valid = 1'b0;
        out_val   = 64'd0;
        out_last  = 1'b0;
    end

    wire [63:0] xored_w     = hash_acc ^ {56'd0, s1_byte};
    wire [63:0] next_hash_w = ((((((xored_w << 40) + (xored_w << 8)) + (xored_w << 7))
                              + (xored_w << 5)) + (xored_w << 4)) + (xored_w << 1))
                              + xored_w;
    wire [63:0] mutated_out = next_hash_w ^ 64'd1;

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
                    out_val   <= mutated_out;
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

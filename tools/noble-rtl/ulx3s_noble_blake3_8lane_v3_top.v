// ============================================================================
// ULX3S Lattice ECP5 LFE5U-25F Wave 53 v3 Split Bitstream 3
// (`ulx3s_noble_blake3_8lane_v3_top`)
//
// Full-Die 8-Lane BLAKE3 §2.2 G-Function II = 1 CSA Spatial Fabric:
//   - Crystal-Locked `EHXPLLL` driven by ULX3S 25 MHz crystal (pin G2, ±50 ppm)
//     with synchronized `LOCK` reset gating (`kernel_rst_n`)
//   - `noble_blake3_g_8lane_v3` (8 parallel II=1 CSA lanes = 128 B/cyc, cycles = N + 5)
//   - 4x replicated cluster PRNGs + systolic SV hop chain + unified 2-stage XOR tree
//   - Real `DP16KD` EBR BRAM Host-Streaming Engine (`ebr_in_mem` 512x32b +
//     `ebr_out_mem` 512x32b = 2x DP16KD) streaming host payload words at II = 1
//     through Lane 0 with bit-identical JTAG ER2 Bank 7 readback (cycles = N + 6)
//   - SRAM-volatile deployment only (`openFPGALoader -b ulx3s`, NEVER `-f`)
// ============================================================================

`ifdef SIMULATION
module JTAGG (
    input  wire TCK,
    input  wire TMS,
    input  wire TDI,
    input  wire JTDO2,
    input  wire JTDO1,
    output wire TDO,
    output wire JTDI,
    output wire JTCK,
    output wire JRTI2,
    output wire JRTI1,
    output wire JSHIFT,
    output wire JUPDATE,
    output wire JRSTN,
    output wire JCE2,
    output wire JCE1
);
    reg  sim_jtdi    = 1'b0;
    reg  sim_jtck    = 1'b0;
    reg  sim_jshift  = 1'b0;
    reg  sim_jupdate = 1'b0;
    reg  sim_jrstn   = 1'b1;
    reg  sim_jce1    = 1'b0;
    reg  sim_jce2    = 1'b0;

    assign JTDI    = sim_jtdi;
    assign JTCK    = sim_jtck;
    assign JSHIFT  = sim_jshift;
    assign JUPDATE = sim_jupdate;
    assign JRSTN   = sim_jrstn;
    assign JCE1    = sim_jce1;
    assign JCE2    = sim_jce2;
    assign JRTI1   = 1'b0;
    assign JRTI2   = 1'b0;
    assign TDO     = sim_jce2 ? JTDO2 : JTDO1;
endmodule
`endif

module ulx3s_noble_blake3_8lane_v3_top #(
    parameter integer PLL_CLKI_DIV     = 1,
    parameter integer PLL_CLKFB_DIV    = 2,
    parameter integer PLL_CLKOP_DIV    = 6,
    parameter integer PLL_CLKOP_CPHASE = 2,
    parameter         PLL_FREQ_CLKI    = "50",
    parameter         PLL_FREQ_STR     = "100",
    parameter integer PLL_MHZ_X10      = 1000
) (
    input  wire       clk_25mhz,
    input  wire       ftdi_txd,
    output wire       ftdi_rxd,
    output wire       wifi_gpio0,
    output wire [7:0] led
);
    localparam [63:0] PING_MAGIC_W53    = 64'h3335_5745_4C42_4F4E; // "NOBLEW53" LE
    localparam [31:0] DEFAULT_PRNG_SEED = 32'hA5A5_1337;
    localparam [63:0] FABRIC_INFO_WORD  = {16'd0, 16'd0, 16'd8, PLL_MHZ_X10[15:0]};

    localparam [31:0] LANE_C0 = 32'h0000_0000;
    localparam [31:0] LANE_C1 = 32'h9E37_79B9;
    localparam [31:0] LANE_C2 = 32'h3C6E_F372;
    localparam [31:0] LANE_C3 = 32'hDAA6_6D2B;
    localparam [31:0] LANE_C4 = 32'h78DD_E6E4;
    localparam [31:0] LANE_C5 = 32'h1715_609D;
    localparam [31:0] LANE_C6 = 32'hB54C_DA56;
    localparam [31:0] LANE_C7 = 32'h5384_540F;

    localparam [1:0] B_IDLE  = 2'd0;
    localparam [1:0] B_FEED  = 2'd1;
    localparam [1:0] B_DRAIN = 2'd2;

    localparam [1:0] E_IDLE  = 2'd0;
    localparam [1:0] E_FEED  = 2'd1;
    localparam [1:0] E_DRAIN = 2'd2;

    assign wifi_gpio0 = 1'b1;
    assign ftdi_rxd   = ftdi_txd;

    // ------------------------------------------------------------------------
    // Lattice ECP5 `JTAGG` + `DCCA`
    // ------------------------------------------------------------------------
    wire jtdi, jtck, jshift, jupdate, jrstn, jce1, jce2, jtdo1, jtdo2;

    JTAGG u_jtagg (
        .JTDO1   (jtdo1),
        .JTDO2   (jtdo2),
        .JTDI    (jtdi),
        .JTCK    (jtck),
        .JSHIFT  (jshift),
        .JUPDATE (jupdate),
        .JRSTN   (jrstn),
        .JCE1    (jce1),
        .JCE2    (jce2)
    );

    wire jtck_g;
`ifdef SIMULATION
    assign jtck_g = jtck;
`else
    DCCA u_jtck_buf (
        .CLKI (jtck),
        .CE   (1'b1),
        .CLKO (jtck_g)
    );
`endif

    // ------------------------------------------------------------------------
    // Crystal-Locked `EHXPLLL` (`clk_25mhz` pin G2 -> `sys_clk`, `pll_lock`)
    // ------------------------------------------------------------------------
    wire sys_clk;
    wire pll_lock;

    noble_ecp5_ehxplll #(
        .CLKI_DIV       (PLL_CLKI_DIV),
        .CLKFB_DIV      (PLL_CLKFB_DIV),
        .CLKOP_DIV      (PLL_CLKOP_DIV),
        .CLKOP_CPHASE   (PLL_CLKOP_CPHASE),
        .FREQ_CLKI_STR  (PLL_FREQ_CLKI),
        .FREQ_CLKOP_STR (PLL_FREQ_STR)
    ) u_pll (
        .clk_in_25mhz (clk_25mhz),
        .clk_out      (sys_clk),
        .locked       (pll_lock)
    );

    // ------------------------------------------------------------------------
    // JTAGG `jtck_g` Domain
    // ------------------------------------------------------------------------
    reg [31:0] er1_sr       = 32'd0;
    reg [63:0] er2_sr       = 64'd0;
    reg        er1_sel_r    = 1'b0;
    reg        jupd_prev    = 1'b0;
    reg [31:0] cmd_latched  = 32'd0;
    reg        cmd_tog_jtag = 1'b0;

    reg [63:0] er2_capture_data = PING_MAGIC_W53;

    assign jtdo1 = er1_sr[0];
    assign jtdo2 = er2_sr[0];

    wire jupd_rise = jupdate && !jupd_prev;

    always @(negedge jtck_g) begin
        jupd_prev <= jupdate;
        if (jce1) begin
            er1_sel_r <= 1'b1;
            if (jshift) begin
                er1_sr <= {jtdi, er1_sr[31:1]};
            end
        end else if (jce2) begin
            er1_sel_r <= 1'b0;
            if (!jshift) begin
                er2_sr <= er2_capture_data;
            end else begin
                er2_sr <= {1'b0, er2_sr[63:1]};
            end
        end

        if (jupd_rise && er1_sel_r) begin
            cmd_latched  <= er1_sr;
            cmd_tog_jtag <= ~cmd_tog_jtag;
        end
    end

    // ------------------------------------------------------------------------
    // `sys_clk` Domain: PLL-Lock-Gated Reset & 3-FF CDC
    // ------------------------------------------------------------------------
    reg [1:0] pll_lock_ff   = 2'b00;
    wire      pll_lock_sync = pll_lock_ff[1];

    reg [3:0] por_cnt      = 4'd0;
    reg [2:0] soft_rst_cnt = 3'd0;
    reg       kernel_rst_n = 1'b0;

    reg [2:0]   cmd_tog_sync = 3'd0;
    wire        cmd_strobe   = cmd_tog_sync[2] ^ cmd_tog_sync[1];
    wire [7:0]  cmd_byte     = cmd_latched[31:24];
    wire [23:0] cmd_arg      = cmd_latched[23:0];

    always @(posedge sys_clk) begin
        pll_lock_ff  <= {pll_lock_ff[0], pll_lock};
        cmd_tog_sync <= {cmd_tog_sync[1:0], cmd_tog_jtag};
        if (!pll_lock_sync) begin
            por_cnt <= 4'd0;
        end else if (!por_cnt[3]) begin
            por_cnt <= por_cnt + 4'd1;
        end
        if (cmd_strobe && cmd_byte == 8'h02) begin
            soft_rst_cnt <= 3'd4;
        end else if (soft_rst_cnt != 3'd0) begin
            soft_rst_cnt <= soft_rst_cnt - 3'd1;
        end
        kernel_rst_n <= pll_lock_sync && por_cnt[3] && (soft_rst_cnt == 3'd0);
    end

    // ------------------------------------------------------------------------
    // Pure Helper Functions
    // ------------------------------------------------------------------------
    function [31:0] xorshift32_next;
        input [31:0] s;
        reg [31:0] s1, s2, s3;
        begin
            s1 = s ^ (s << 13);
            s2 = s1 ^ (s1 >> 17);
            s3 = s2 ^ (s2 << 5);
            xorshift32_next = s3;
        end
    endfunction

    function [191:0] make_b3_lane_in;
        input [31:0] s;
        input [31:0] c_k;
        reg [31:0] la, lb, lc, ld, lmx, lmy;
        begin
            la  = s ^ c_k ^ 32'h6A09_E667;
            lb  = {s[23:0], s[31:24]} ^ c_k ^ 32'hBB67_AE85;
            lc  = {s[15:0], s[31:16]} ^ c_k ^ 32'h3C6E_F372;
            ld  = {s[7:0],  s[31:8]}  ^ c_k ^ 32'hA54F_F53A;
            lmx = {s[19:0], s[31:20]} ^ c_k ^ 32'h510E_527F;
            lmy = {s[11:0], s[31:12]} ^ c_k ^ 32'h9B05_688C;
            make_b3_lane_in = {la, lb, lc, ld, lmx, lmy};
        end
    endfunction

    function [63:0] rotl64_3;
        input [63:0] x;
        input [2:0]  amt;
        begin
            case (amt)
                3'd0: rotl64_3 = x;
                3'd1: rotl64_3 = {x[62:0], x[63]};
                3'd2: rotl64_3 = {x[61:0], x[63:62]};
                3'd3: rotl64_3 = {x[60:0], x[63:61]};
                3'd4: rotl64_3 = {x[59:0], x[63:60]};
                3'd5: rotl64_3 = {x[58:0], x[63:59]};
                3'd6: rotl64_3 = {x[57:0], x[63:58]};
                3'd7: rotl64_3 = {x[56:0], x[63:57]};
            endcase
        end
    endfunction

    function [63:0] rotr64_3;
        input [63:0] x;
        input [2:0]  amt;
        begin
            case (amt)
                3'd0: rotr64_3 = x;
                3'd1: rotr64_3 = {x[0],   x[63:1]};
                3'd2: rotr64_3 = {x[1:0], x[63:2]};
                3'd3: rotr64_3 = {x[2:0], x[63:3]};
                3'd4: rotr64_3 = {x[3:0], x[63:4]};
                3'd5: rotr64_3 = {x[4:0], x[63:5]};
                3'd6: rotr64_3 = {x[5:0], x[63:6]};
                3'd7: rotr64_3 = {x[6:0], x[63:7]};
            endcase
        end
    endfunction

    // ------------------------------------------------------------------------
    // Real `DP16KD` EBR BRAM Host-Streaming Buffers (512 x 32b in + 512 x 32b out = 2x DP16KD)
    // ------------------------------------------------------------------------
    (* no_rw_check, ram_style = "block" *) reg [31:0] ebr_in_mem  [0:511];
    (* no_rw_check, ram_style = "block" *) reg [31:0] ebr_out_mem [0:511];

    reg        ebr_in_we      = 1'b0;
    reg [8:0]  ebr_in_waddr   = 9'd0;
    reg [31:0] ebr_in_wdata   = 32'd0;
    reg [15:0] ebr_stage_lo16 = 16'd0;
    reg [8:0]  ebr_raddr      = 9'd0;
    reg [31:0] ebr_in_rdata;
    reg [31:0] ebr_in_rdata_r;

    reg        ebr_out_we     = 1'b0;
    reg [8:0]  ebr_out_waddr  = 9'd0;
    reg [31:0] ebr_out_wdata  = 32'd0;
    reg [8:0]  ebr_out_raddr  = 9'd0;
    reg [31:0] ebr_out_rdata;
    reg [31:0] ebr_out_rdata_r;
    reg        ebr_rd_req_d1  = 1'b0;
    reg        ebr_rd_req_d2  = 1'b0;
    reg        ebr_rd_req_d3  = 1'b0;

    always @(posedge sys_clk) begin
        if (ebr_in_we) begin
            ebr_in_mem[ebr_in_waddr] <= ebr_in_wdata;
        end
    end
    always @(posedge sys_clk) begin
        ebr_in_rdata   <= ebr_in_mem[ebr_raddr];
        ebr_in_rdata_r <= ebr_in_rdata;
    end

    always @(posedge sys_clk) begin
        if (ebr_out_we) begin
            ebr_out_mem[ebr_out_waddr] <= ebr_out_wdata;
        end
    end
    always @(posedge sys_clk) begin
        ebr_out_rdata   <= ebr_out_mem[ebr_out_raddr];
        ebr_out_rdata_r <= ebr_out_rdata;
    end

    reg [1:0]  ebr_state           = E_IDLE;
    reg [8:0]  ebr_rem             = 9'd0;
    reg [63:0] ebr_cyc             = 64'd0;
    reg        ebr_done            = 1'b0;
    reg        ebr_rd_valid        = 1'b0;
    reg        ebr_rd_last         = 1'b0;
    reg        ebr_rd_valid_r      = 1'b0;
    reg        ebr_rd_last_r       = 1'b0;
    reg [63:0] ebr_read_data_reg   = 64'd0;
    reg [63:0] ebr_cycle_count_reg = 64'd0;
    reg [63:0] ebr_digest_lo       = 64'd0;

    wire ebr_active = (ebr_state != E_IDLE);

    // ------------------------------------------------------------------------
    // Burst Controller, 4x Cluster PRNGs & Systolic SV Hop Chain (4 clusters)
    // ------------------------------------------------------------------------
    reg [1:0]  burst_state     = B_IDLE;
    reg [23:0] burst_rem       = 24'd0;
    reg [63:0] burst_cyc       = 64'd0;
    reg        burst_done      = 1'b0;
    reg [3:0]  last_kernel_id  = 4'd2;

    reg [31:0] seed_reg        = DEFAULT_PRNG_SEED;

    (* keep = "true" *) reg [31:0] prng_b30 = DEFAULT_PRNG_SEED;
    (* keep = "true" *) reg [31:0] prng_b31 = DEFAULT_PRNG_SEED;
    (* keep = "true" *) reg [31:0] prng_b32 = DEFAULT_PRNG_SEED;
    (* keep = "true" *) reg [31:0] prng_b33 = DEFAULT_PRNG_SEED;

    (* keep = "true" *) reg bf_b30 = 1'b0;
    (* keep = "true" *) reg bf_b31 = 1'b0;
    (* keep = "true" *) reg bf_b32 = 1'b0;
    (* keep = "true" *) reg bf_b33 = 1'b0;

    reg [63:0] result_lo_reg   = PING_MAGIC_W53;
    reg [63:0] result_hi_reg   = 64'd0;
    reg [63:0] cycle_count_reg = 64'd0;
    reg [63:0] burst_digest_lo = 64'd0;
    reg [63:0] burst_digest_hi = 64'd0;

    reg [4:0]  sv_b3_arm       = 5'd0;
    reg [2:0]  sv_b3_lane      = 3'd0;
    reg [31:0] sv_a            = 32'd0;
    reg [31:0] sv_b            = 32'd0;
    reg [31:0] sv_c            = 32'd0;
    reg [31:0] sv_d            = 32'd0;
    reg [31:0] sv_mx           = 32'd0;
    reg [31:0] sv_my           = 32'd0;

    (* keep = "true" *) reg [191:0] sv_b3_hop0 = 192'd0;
    (* keep = "true" *) reg [191:0] sv_b3_hop1 = 192'd0;
    (* keep = "true" *) reg [191:0] sv_b3_hop2 = 192'd0;
    (* keep = "true" *) reg [191:0] sv_b3_hop3 = 192'd0;

    wire sv_b3_fire    = sv_b3_arm[4];
    wire burst_active  = (burst_state != B_IDLE);
    wire burst_feed    = (burst_state == B_FEED);
    wire burst_is_last = burst_feed && (burst_rem == 24'd1);

    // ------------------------------------------------------------------------
    // Dedicated Engine: `noble_blake3_g_8lane_v3` (128 B/cyc)
    // ------------------------------------------------------------------------
    wire [7:0] b3_sv_mask = sv_b3_fire ? (8'h01 << sv_b3_lane) : 8'h00;
    wire [7:0] b3_in_valid_mask =
        burst_feed ? 8'hFF :
        ebr_rd_valid_r ? 8'h01 : b3_sv_mask;
    wire b3_in_last =
        burst_feed ? burst_is_last :
        ebr_rd_valid_r ? ebr_rd_last_r : sv_b3_fire;

    wire [191:0] lane0_nonburst_in = ebr_rd_valid_r ? make_b3_lane_in(ebr_in_rdata_r, LANE_C0) : sv_b3_hop0;

    wire [1535:0] b3_in_lanes = {
        bf_b33 ? make_b3_lane_in(prng_b33, LANE_C7) : sv_b3_hop3,
        bf_b33 ? make_b3_lane_in(prng_b33, LANE_C6) : sv_b3_hop3,
        bf_b32 ? make_b3_lane_in(prng_b32, LANE_C5) : sv_b3_hop2,
        bf_b32 ? make_b3_lane_in(prng_b32, LANE_C4) : sv_b3_hop2,
        bf_b31 ? make_b3_lane_in(prng_b31, LANE_C3) : sv_b3_hop1,
        bf_b31 ? make_b3_lane_in(prng_b31, LANE_C2) : sv_b3_hop1,
        bf_b30 ? make_b3_lane_in(prng_b30, LANE_C1) : sv_b3_hop0,
        bf_b30 ? make_b3_lane_in(prng_b30, LANE_C0) : lane0_nonburst_in
    };

    wire [7:0]    b3_out_valid_mask;
    wire          b3_out_last;
    wire [1023:0] b3_out_lanes;

    noble_blake3_g_8lane_v3 #(.LANES(8)) u_blake3_8lane (
        .clk            (sys_clk),
        .rst_n          (kernel_rst_n),
        .in_valid_mask  (b3_in_valid_mask),
        .in_last        (b3_in_last),
        .in_lanes       (b3_in_lanes),
        .out_valid_mask (b3_out_valid_mask),
        .out_last       (b3_out_last),
        .out_lanes      (b3_out_lanes)
    );

    // Unified Gated 2-Stage Registered 2-Half XOR Tree (serves BOTH Burst AND Single-Vector!)
    wire [63:0] ab0 = b3_out_valid_mask[0] ? b3_out_lanes[128*0 + 64 +: 64] : 64'd0;
    wire [63:0] cd0 = b3_out_valid_mask[0] ? b3_out_lanes[128*0 +  0 +: 64] : 64'd0;
    wire [63:0] ab1 = b3_out_valid_mask[1] ? b3_out_lanes[128*1 + 64 +: 64] : 64'd0;
    wire [63:0] cd1 = b3_out_valid_mask[1] ? b3_out_lanes[128*1 +  0 +: 64] : 64'd0;
    wire [63:0] ab2 = b3_out_valid_mask[2] ? b3_out_lanes[128*2 + 64 +: 64] : 64'd0;
    wire [63:0] cd2 = b3_out_valid_mask[2] ? b3_out_lanes[128*2 +  0 +: 64] : 64'd0;
    wire [63:0] ab3 = b3_out_valid_mask[3] ? b3_out_lanes[128*3 + 64 +: 64] : 64'd0;
    wire [63:0] cd3 = b3_out_valid_mask[3] ? b3_out_lanes[128*3 +  0 +: 64] : 64'd0;
    wire [63:0] ab4 = b3_out_valid_mask[4] ? b3_out_lanes[128*4 + 64 +: 64] : 64'd0;
    wire [63:0] cd4 = b3_out_valid_mask[4] ? b3_out_lanes[128*4 +  0 +: 64] : 64'd0;
    wire [63:0] ab5 = b3_out_valid_mask[5] ? b3_out_lanes[128*5 + 64 +: 64] : 64'd0;
    wire [63:0] cd5 = b3_out_valid_mask[5] ? b3_out_lanes[128*5 +  0 +: 64] : 64'd0;
    wire [63:0] ab6 = b3_out_valid_mask[6] ? b3_out_lanes[128*6 + 64 +: 64] : 64'd0;
    wire [63:0] cd6 = b3_out_valid_mask[6] ? b3_out_lanes[128*6 +  0 +: 64] : 64'd0;
    wire [63:0] ab7 = b3_out_valid_mask[7] ? b3_out_lanes[128*7 + 64 +: 64] : 64'd0;
    wire [63:0] cd7 = b3_out_valid_mask[7] ? b3_out_lanes[128*7 +  0 +: 64] : 64'd0;

    wire [63:0] b3_h0_lo_w = rotl64_3(ab0, 3'd0) ^ rotl64_3(ab1, 3'd1) ^ rotl64_3(ab2, 3'd2) ^ rotl64_3(ab3, 3'd3);
    wire [63:0] b3_h0_hi_w = rotl64_3(cd0, 3'd0) ^ rotl64_3(cd1, 3'd1) ^ rotl64_3(cd2, 3'd2) ^ rotl64_3(cd3, 3'd3);
    wire [63:0] b3_h1_lo_w = rotl64_3(ab4, 3'd4) ^ rotl64_3(ab5, 3'd5) ^ rotl64_3(ab6, 3'd6) ^ rotl64_3(ab7, 3'd7);
    wire [63:0] b3_h1_hi_w = rotl64_3(cd4, 3'd4) ^ rotl64_3(cd5, 3'd5) ^ rotl64_3(cd6, 3'd6) ^ rotl64_3(cd7, 3'd7);

    reg        fold_s1_valid = 1'b0;
    reg        fold_s1_last  = 1'b0;
    reg [63:0] fold_h0_lo    = 64'd0;
    reg [63:0] fold_h0_hi    = 64'd0;
    reg [63:0] fold_h1_lo    = 64'd0;
    reg [63:0] fold_h1_hi    = 64'd0;

    wire [63:0] b3_xor_lo_w  = fold_h0_lo ^ fold_h1_lo;
    wire [63:0] b3_xor_hi_w  = fold_h0_hi ^ fold_h1_hi;

    reg        fold_valid    = 1'b0;
    reg        fold_last     = 1'b0;
    reg [63:0] fold_lo       = 64'd0;
    reg [63:0] fold_hi       = 64'd0;

    wire [63:0] next_digest_lo = {burst_digest_lo[62:0], burst_digest_lo[63]} ^ fold_lo;
    wire [63:0] next_digest_hi = {burst_digest_hi[62:0], burst_digest_hi[63]} ^ fold_hi;

    wire [31:0] lane0_ebr_fold32 =
        b3_out_lanes[96 +: 32] ^ b3_out_lanes[64 +: 32] ^ b3_out_lanes[32 +: 32] ^ b3_out_lanes[0 +: 32];

    wire [63:0] status_word = {
        32'h4E42_5735,
        8'd0,
        8'd9,
        4'd0,
        last_kernel_id,
        pll_lock_sync,
        ebr_done,
        burst_active || ebr_active,
        burst_done
    };

    reg [63:0] free_cyc_cnt = 64'd0;
    reg [7:0]  led_reg      = 8'hB8;
    assign led = {led_reg[7:2], pll_lock_sync, led_reg[0] ^ free_cyc_cnt[25]};

    wire [31:0] init_seed_w = (seed_reg == 32'd0) ? DEFAULT_PRNG_SEED : seed_reg;

    // ------------------------------------------------------------------------
    // Main `sys_clk` Controller
    // ------------------------------------------------------------------------
    always @(posedge sys_clk) begin
        free_cyc_cnt <= free_cyc_cnt + 64'd1;

        if (!kernel_rst_n) begin
            burst_state         <= B_IDLE;
            burst_rem           <= 24'd0;
            burst_cyc           <= 64'd0;
            burst_done          <= 1'b0;
            burst_digest_lo     <= 64'd0;
            burst_digest_hi     <= 64'd0;
            fold_s1_valid       <= 1'b0;
            fold_s1_last        <= 1'b0;
            fold_valid          <= 1'b0;
            fold_last           <= 1'b0;
            sv_b3_arm           <= 5'd0;
            bf_b30              <= 1'b0;
            bf_b31              <= 1'b0;
            bf_b32              <= 1'b0;
            bf_b33              <= 1'b0;
            ebr_state           <= E_IDLE;
            ebr_rem             <= 9'd0;
            ebr_cyc             <= 64'd0;
            ebr_done            <= 1'b0;
            ebr_rd_valid        <= 1'b0;
            ebr_rd_last         <= 1'b0;
            ebr_rd_valid_r      <= 1'b0;
            ebr_rd_last_r       <= 1'b0;
            ebr_in_we           <= 1'b0;
            ebr_out_we          <= 1'b0;
            ebr_rd_req_d1       <= 1'b0;
            ebr_rd_req_d2       <= 1'b0;
            ebr_rd_req_d3       <= 1'b0;
            led_reg             <= 8'hB8;
        end else begin
            sv_b3_arm      <= {sv_b3_arm[3:0], 1'b0};
            sv_b3_hop0     <= {sv_a, sv_b, sv_c, sv_d, sv_mx, sv_my};
            sv_b3_hop1     <= sv_b3_hop0;
            sv_b3_hop2     <= sv_b3_hop1;
            sv_b3_hop3     <= sv_b3_hop2;

            if (ebr_in_we) begin
                ebr_in_waddr <= ebr_in_waddr + 9'd1;
            end
            ebr_in_we      <= 1'b0;
            ebr_out_we     <= 1'b0;
            ebr_rd_req_d1  <= 1'b0;
            ebr_rd_req_d2  <= ebr_rd_req_d1;
            ebr_rd_req_d3  <= ebr_rd_req_d2;
            ebr_rd_valid_r <= ebr_rd_valid;
            ebr_rd_last_r  <= ebr_rd_last;

            if (ebr_rd_req_d3) begin
                ebr_read_data_reg <= {32'd0, ebr_out_rdata_r};
            end

            fold_s1_valid <= (b3_out_valid_mask != 8'd0);
            fold_s1_last  <= (b3_out_valid_mask != 8'd0) && b3_out_last;
            fold_h0_lo    <= b3_h0_lo_w;
            fold_h0_hi    <= b3_h0_hi_w;
            fold_h1_lo    <= b3_h1_lo_w;
            fold_h1_hi    <= b3_h1_hi_w;

            if (burst_active) begin
                fold_valid <= fold_s1_valid;
                fold_last  <= fold_s1_last;
                fold_lo    <= b3_xor_lo_w;
                fold_hi    <= b3_xor_hi_w;

                if (fold_valid) begin
                    burst_digest_lo <= next_digest_lo;
                    burst_digest_hi <= next_digest_hi;
                end

                if (burst_state == B_FEED) begin
                    burst_cyc <= burst_cyc + 64'd1;
                    prng_b30  <= xorshift32_next(prng_b30);
                    prng_b31  <= xorshift32_next(prng_b31);
                    prng_b32  <= xorshift32_next(prng_b32);
                    prng_b33  <= xorshift32_next(prng_b33);
                    if (burst_rem == 24'd1) begin
                        burst_rem   <= 24'd0;
                        burst_state <= B_DRAIN;
                        bf_b30      <= 1'b0;
                        bf_b31      <= 1'b0;
                        bf_b32      <= 1'b0;
                        bf_b33      <= 1'b0;
                    end else begin
                        burst_rem   <= burst_rem - 24'd1;
                    end
                end else begin
                    if (fold_valid && fold_last) begin
                        result_lo_reg   <= next_digest_lo;
                        result_hi_reg   <= next_digest_hi;
                        cycle_count_reg <= burst_cyc;
                        burst_done      <= 1'b1;
                        burst_state     <= B_IDLE;
                        fold_valid      <= 1'b0;
                        fold_last       <= 1'b0;
                        led_reg         <= next_digest_lo[7:0];
                    end else begin
                        burst_cyc <= burst_cyc + 64'd1;
                    end
                end
            end else if (ebr_active) begin
                fold_valid <= 1'b0;
                fold_last  <= 1'b0;

                if (ebr_state == E_FEED) begin
                    ebr_rd_valid <= 1'b1;
                    ebr_rd_last  <= (ebr_rem == 9'd1);
                    ebr_raddr    <= ebr_raddr + 9'd1;
                    ebr_cyc      <= ebr_cyc + 64'd1;
                    if (ebr_rem == 9'd1) begin
                        ebr_rem   <= 9'd0;
                        ebr_state <= E_DRAIN;
                    end else begin
                        ebr_rem   <= ebr_rem - 9'd1;
                    end
                end else begin
                    ebr_rd_valid <= 1'b0;
                    ebr_rd_last  <= 1'b0;
                    if (!(b3_out_valid_mask[0] && b3_out_last)) begin
                        ebr_cyc <= ebr_cyc + 64'd1;
                    end
                end

                if (b3_out_valid_mask[0]) begin
                    ebr_out_we    <= 1'b1;
                    ebr_out_wdata <= lane0_ebr_fold32;
                    if (ebr_out_we) begin
                        ebr_out_waddr <= ebr_out_waddr + 9'd1;
                    end
                    ebr_digest_lo <= {ebr_digest_lo[62:0], ebr_digest_lo[63]} ^ {32'd0, lane0_ebr_fold32};
                    if (b3_out_last) begin
                        ebr_cycle_count_reg <= ebr_cyc;
                        ebr_done            <= 1'b1;
                        ebr_state           <= E_IDLE;
                        led_reg             <= lane0_ebr_fold32[7:0];
                    end
                end else if (ebr_out_we) begin
                    ebr_out_waddr <= ebr_out_waddr + 9'd1;
                end
            end else begin
                fold_valid      <= 1'b0;
                fold_last       <= 1'b0;
                burst_digest_lo <= 64'd0;
                burst_digest_hi <= 64'd0;
                burst_cyc       <= 64'd0;
                ebr_cyc         <= 64'd0;
                ebr_digest_lo   <= 64'd0;
                ebr_rd_valid    <= 1'b0;
                ebr_rd_last     <= 1'b0;

                if (fold_s1_valid) begin
                    result_lo_reg <= rotr64_3(b3_xor_lo_w, sv_b3_lane);
                    result_hi_reg <= rotr64_3(b3_xor_hi_w, sv_b3_lane);
                    led_reg       <= b3_xor_lo_w[7:0];
                end
            end

            if (cmd_strobe) begin
                case (cmd_byte)
                    8'h00: begin
                        result_lo_reg    <= PING_MAGIC_W53;
                        er2_capture_data <= PING_MAGIC_W53;
                        led_reg          <= 8'hA5;
                    end
                    8'h01: begin
                        case (cmd_arg[3:0])
                            4'd0:    er2_capture_data <= result_lo_reg;
                            4'd1:    er2_capture_data <= result_hi_reg;
                            4'd2:    er2_capture_data <= cycle_count_reg;
                            4'd3:    er2_capture_data <= status_word;
                            4'd4:    er2_capture_data <= PING_MAGIC_W53;
                            4'd5:    er2_capture_data <= free_cyc_cnt;
                            4'd6:    er2_capture_data <= FABRIC_INFO_WORD;
                            4'd7:    er2_capture_data <= ebr_read_data_reg;
                            4'd8:    er2_capture_data <= ebr_cycle_count_reg;
                            default: er2_capture_data <= PING_MAGIC_W53;
                        endcase
                    end
                    8'h02: begin end
                    8'h30: sv_a[15:0]   <= cmd_arg[15:0];
                    8'h31: sv_a[31:16]  <= cmd_arg[15:0];
                    8'h32: sv_b[15:0]   <= cmd_arg[15:0];
                    8'h33: sv_b[31:16]  <= cmd_arg[15:0];
                    8'h34: sv_c[15:0]   <= cmd_arg[15:0];
                    8'h35: sv_c[31:16]  <= cmd_arg[15:0];
                    8'h36: sv_d[15:0]   <= cmd_arg[15:0];
                    8'h37: sv_d[31:16]  <= cmd_arg[15:0];
                    8'h38: sv_mx[15:0]  <= cmd_arg[15:0];
                    8'h39: sv_mx[31:16] <= cmd_arg[15:0];
                    8'h3A: sv_my[15:0]  <= cmd_arg[15:0];
                    8'h3B: begin
                        sv_my[31:16]   <= cmd_arg[15:0];
                        sv_b3_lane     <= cmd_arg[18:16];
                        sv_b3_arm[0]   <= 1'b1;
                        last_kernel_id <= 4'd2;
                    end
                    8'h50: seed_reg[15:0]  <= cmd_arg[15:0];
                    8'h51: seed_reg[31:16] <= cmd_arg[15:0];
                    8'h62: begin
                        if (!burst_active && !ebr_active && cmd_arg != 24'd0) begin
                            burst_rem       <= cmd_arg;
                            burst_done      <= 1'b0;
                            burst_state     <= B_FEED;
                            prng_b30        <= init_seed_w;
                            prng_b31        <= init_seed_w;
                            prng_b32        <= init_seed_w;
                            prng_b33        <= init_seed_w;
                            bf_b30          <= 1'b1;
                            bf_b31          <= 1'b1;
                            bf_b32          <= 1'b1;
                            bf_b33          <= 1'b1;
                            last_kernel_id  <= 4'd2;
                        end
                    end
                    // DP16KD EBR Host-Streaming Commands (32-bit payload word per entry)
                    8'h70: ebr_in_waddr   <= cmd_arg[8:0];
                    8'h71: ebr_stage_lo16 <= cmd_arg[15:0];
                    8'h72: begin
                        if (!ebr_active && !burst_active) begin
                            ebr_in_wdata <= {cmd_arg[15:0], ebr_stage_lo16};
                            ebr_in_we    <= 1'b1;
                        end
                    end
                    8'h74: begin
                        if (!ebr_active) begin
                            ebr_out_raddr <= cmd_arg[8:0];
                            ebr_rd_req_d1 <= 1'b1;
                        end
                    end
                    8'h78: begin
                        if (!burst_active && !ebr_active && cmd_arg[8:0] != 9'd0) begin
                            ebr_rem        <= cmd_arg[8:0];
                            ebr_raddr      <= 9'd0;
                            ebr_out_waddr  <= 9'd0;
                            ebr_done       <= 1'b0;
                            ebr_state      <= E_FEED;
                            last_kernel_id <= 4'd2;
                        end
                    end
                    default: begin end
                endcase
            end
        end
    end
endmodule

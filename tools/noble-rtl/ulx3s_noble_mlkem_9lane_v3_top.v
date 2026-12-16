// ============================================================================
// ULX3S Lattice ECP5 LFE5U-25F Wave 53 v3 Split Bitstream 1
// (`ulx3s_noble_mlkem_9lane_v3_top`)
//
// Full-Die 9-Lane NIST FIPS 203 ML-KEM-1024 Montgomery NTT DSP Fabric:
//   - Crystal-Locked `EHXPLLL` driven by ULX3S 25 MHz crystal (pin G2, ±50 ppm)
//     with synchronized `LOCK` reset gating (`kernel_rst_n`)
//   - `noble_mlkem_ntt_bf_9lane_dsp_v3` (9 parallel 6-stage II=1 DSP butterflies,
//     27/28 MULT18X18D DSPs = 96.43% die DSP utilization, 36 B/cyc, cycles = N + 6)
//   - Real `DP16KD` EBR BRAM Host-Streaming Engine (`ebr_in_mem` 512x36b +
//     `ebr_out_mem` 512x24b = 2x DP16KD) streaming host vectors at II = 1
//     through Lane 0 with bit-identical JTAG ER2 Bank 7 readback (cycles = N + 7)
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

module ulx3s_noble_mlkem_9lane_v3_top #(
    parameter integer PLL_CLKI_DIV     = 2,
    parameter integer PLL_CLKFB_DIV    = 5,
    parameter integer PLL_CLKOP_DIV    = 5,
    parameter integer PLL_CLKOP_CPHASE = 2,
    parameter         PLL_FREQ_CLKI    = "50",
    parameter         PLL_FREQ_STR     = "125",
    parameter integer PLL_MHZ_X10      = 1250
) (
    input  wire       clk_25mhz,
    input  wire       ftdi_txd,
    output wire       ftdi_rxd,
    output wire       wifi_gpio0,
    output wire [7:0] led
);
    localparam [63:0] PING_MAGIC_W53    = 64'h3335_5745_4C42_4F4E; // "NOBLEW53" LE
    localparam [31:0] DEFAULT_PRNG_SEED = 32'hA5A5_1337;
    localparam [63:0] FABRIC_INFO_WORD  = {16'd0, 16'd9, 16'd0, PLL_MHZ_X10[15:0]};

    localparam [31:0] LANE_C0 = 32'h0000_0000;
    localparam [31:0] LANE_C1 = 32'h9E37_79B9;
    localparam [31:0] LANE_C2 = 32'h3C6E_F372;
    localparam [31:0] LANE_C3 = 32'hDAA6_6D2B;
    localparam [31:0] LANE_C4 = 32'h78DD_E6E4;
    localparam [31:0] LANE_C5 = 32'h1715_609D;
    localparam [31:0] LANE_C6 = 32'hB54C_DA56;
    localparam [31:0] LANE_C7 = 32'h5384_540F;
    localparam [31:0] LANE_C8 = 32'hF1BB_CDC8;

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
    // JTAGG `jtck_g` Domain: 32-bit ER1 Shift-In + 64-bit ER2 Shift-Out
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
    // `sys_clk` Domain: PLL-Lock-Gated Glitch-Free Reset & 3-FF CDC
    // ------------------------------------------------------------------------
    reg [1:0] pll_lock_ff  = 2'b00;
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

    function [11:0] clamp_q3329;
        input [11:0] x;
        begin
            clamp_q3329 = (x >= 12'd3329) ? (x - 12'd3329) : x;
        end
    endfunction

    function [35:0] make_ntt_lane_in;
        input [31:0] s;
        input [31:0] c_k;
        reg [31:0] sk;
        reg [11:0] lu, lv, lz;
        begin
            sk = s ^ c_k;
            lu = clamp_q3329(sk[11:0]);
            lv = clamp_q3329(sk[23:12]);
            lz = clamp_q3329({sk[3:0], sk[31:24]});
            make_ntt_lane_in = {lu, lv, lz};
        end
    endfunction

    // ------------------------------------------------------------------------
    // Real `DP16KD` EBR BRAM Host-Streaming Buffers (512 x 36b in, 512 x 24b out)
    // ------------------------------------------------------------------------
    (* no_rw_check, ram_style = "block" *) reg [35:0] ebr_in_mem  [0:511];
    (* no_rw_check, ram_style = "block" *) reg [23:0] ebr_out_mem [0:511];

    reg        ebr_in_we     = 1'b0;
    reg [8:0]  ebr_in_waddr  = 9'd0;
    reg [35:0] ebr_in_wdata  = 36'd0;
    reg [23:0] ebr_stage_uv  = 24'd0;

    reg [8:0]  ebr_raddr      = 9'd0;
    reg [35:0] ebr_in_rdata;
    reg [35:0] ebr_in_rdata_r;

    reg        ebr_out_we     = 1'b0;
    reg [8:0]  ebr_out_waddr  = 9'd0;
    reg [23:0] ebr_out_wdata  = 24'd0;

    reg [8:0]  ebr_out_raddr  = 9'd0;
    reg [23:0] ebr_out_rdata;
    reg [23:0] ebr_out_rdata_r;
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
    reg [63:0] ebr_digest_reg      = 64'd0;

    wire ebr_active = (ebr_state != E_IDLE);

    // ------------------------------------------------------------------------
    // Burst Controller & 3x Replicated Cluster PRNGs (3 lanes per cluster)
    // ------------------------------------------------------------------------
    reg [1:0]  burst_state     = B_IDLE;
    reg [23:0] burst_rem       = 24'd0;
    reg [63:0] burst_cyc       = 64'd0;
    reg        burst_done      = 1'b0;
    reg [3:0]  last_kernel_id  = 4'd1;

    reg [31:0] seed_reg        = DEFAULT_PRNG_SEED;

    (* keep = "true" *) reg [31:0] prng_ntt0 = DEFAULT_PRNG_SEED;
    (* keep = "true" *) reg [31:0] prng_ntt1 = DEFAULT_PRNG_SEED;
    (* keep = "true" *) reg [31:0] prng_ntt2 = DEFAULT_PRNG_SEED;

    (* keep = "true" *) reg bf_ntt0 = 1'b0;
    (* keep = "true" *) reg bf_ntt1 = 1'b0;
    (* keep = "true" *) reg bf_ntt2 = 1'b0;

    reg [63:0] result_lo_reg   = PING_MAGIC_W53;
    reg [63:0] result_hi_reg   = 64'd0;
    reg [63:0] cycle_count_reg = 64'd0;
    reg [63:0] burst_digest_lo = 64'd0;
    reg [63:0] burst_digest_hi = 64'd0;

    reg        sv_ntt_valid    = 1'b0;
    reg [3:0]  sv_ntt_lane     = 4'd0;
    reg [11:0] sv_ntt_u        = 12'd0;
    reg [11:0] sv_ntt_v        = 12'd0;
    reg [11:0] sv_ntt_zeta     = 12'd0;

    wire burst_active  = (burst_state != B_IDLE);
    wire burst_feed    = (burst_state == B_FEED);
    wire burst_is_last = burst_feed && (burst_rem == 24'd1);

    // ------------------------------------------------------------------------
    // Dedicated Engine: `noble_mlkem_ntt_bf_9lane_dsp_v3` (27/28 MULT18X18D DSPs)
    // Stage 0 input pipeline registers isolate clamp_q3329 + DP16KD + mux from MULT18X18D!
    // ------------------------------------------------------------------------
    wire [8:0] ntt_sv_mask = sv_ntt_valid ? (9'h001 << sv_ntt_lane) : 9'h000;
    wire [8:0] ntt_in_valid_mask_w =
        burst_feed ? 9'h1FF :
        ebr_rd_valid_r ? 9'h001 : ntt_sv_mask;
    wire ntt_in_last_w =
        burst_feed ? burst_is_last :
        ebr_rd_valid_r ? ebr_rd_last_r : sv_ntt_valid;

    wire [35:0] sv_ntt_vec = {sv_ntt_u, sv_ntt_v, sv_ntt_zeta};
    wire [35:0] lane0_nonburst_in = ebr_rd_valid_r ? ebr_in_rdata_r : sv_ntt_vec;

    wire [323:0] ntt_in_lanes_w = {
        bf_ntt2 ? make_ntt_lane_in(prng_ntt2, LANE_C8) : sv_ntt_vec,
        bf_ntt2 ? make_ntt_lane_in(prng_ntt2, LANE_C7) : sv_ntt_vec,
        bf_ntt2 ? make_ntt_lane_in(prng_ntt2, LANE_C6) : sv_ntt_vec,
        bf_ntt1 ? make_ntt_lane_in(prng_ntt1, LANE_C5) : sv_ntt_vec,
        bf_ntt1 ? make_ntt_lane_in(prng_ntt1, LANE_C4) : sv_ntt_vec,
        bf_ntt1 ? make_ntt_lane_in(prng_ntt1, LANE_C3) : sv_ntt_vec,
        bf_ntt0 ? make_ntt_lane_in(prng_ntt0, LANE_C2) : sv_ntt_vec,
        bf_ntt0 ? make_ntt_lane_in(prng_ntt0, LANE_C1) : sv_ntt_vec,
        bf_ntt0 ? make_ntt_lane_in(prng_ntt0, LANE_C0) : lane0_nonburst_in
    };

    reg [8:0]   ntt_in_valid_mask_r = 9'd0;
    reg         ntt_in_last_r       = 1'b0;
    reg [323:0] ntt_in_lanes_r      = 324'd0;

    always @(posedge sys_clk) begin
        if (!kernel_rst_n) begin
            ntt_in_valid_mask_r <= 9'd0;
            ntt_in_last_r       <= 1'b0;
        end else begin
            ntt_in_valid_mask_r <= ntt_in_valid_mask_w;
            ntt_in_last_r       <= ntt_in_last_w;
        end
        ntt_in_lanes_r <= ntt_in_lanes_w;
    end

    wire [8:0]   ntt_out_valid_mask;
    wire         ntt_out_last;
    wire [215:0] ntt_out_lanes;

    noble_mlkem_ntt_bf_9lane_dsp_v3 u_mlkem_ntt_9lane (
        .clk            (sys_clk),
        .rst_n          (kernel_rst_n),
        .in_valid_mask  (ntt_in_valid_mask_r),
        .in_last        (ntt_in_last_r),
        .in_lanes       (ntt_in_lanes_r),
        .out_valid_mask (ntt_out_valid_mask),
        .out_last       (ntt_out_last),
        .out_lanes      (ntt_out_lanes)
    );

    wire [23:0] ntt_uv0 = ntt_out_lanes[24*0 +: 24];
    wire [23:0] ntt_uv1 = ntt_out_lanes[24*1 +: 24];
    wire [23:0] ntt_uv2 = ntt_out_lanes[24*2 +: 24];
    wire [23:0] ntt_uv3 = ntt_out_lanes[24*3 +: 24];
    wire [23:0] ntt_uv4 = ntt_out_lanes[24*4 +: 24];
    wire [23:0] ntt_uv5 = ntt_out_lanes[24*5 +: 24];
    wire [23:0] ntt_uv6 = ntt_out_lanes[24*6 +: 24];
    wire [23:0] ntt_uv7 = ntt_out_lanes[24*7 +: 24];
    wire [23:0] ntt_uv8 = ntt_out_lanes[24*8 +: 24];

    wire [63:0] p0_w = {4'd0, ntt_uv0[23:12], 4'd0, ntt_uv0[11:0], 4'd0, ntt_uv1[23:12], 4'd0, ntt_uv1[11:0]};
    wire [63:0] p1_w = {4'd0, ntt_uv2[23:12], 4'd0, ntt_uv2[11:0], 4'd0, ntt_uv3[23:12], 4'd0, ntt_uv3[11:0]};
    wire [63:0] p2_w = {4'd0, ntt_uv4[23:12], 4'd0, ntt_uv4[11:0], 4'd0, ntt_uv5[23:12], 4'd0, ntt_uv5[11:0]};
    wire [63:0] p3_w = {4'd0, ntt_uv6[23:12], 4'd0, ntt_uv6[11:0], 4'd0, ntt_uv7[23:12], 4'd0, ntt_uv7[11:0]};
    wire [63:0] p4_w = {4'd0, ntt_uv8[23:12], 4'd0, ntt_uv8[11:0], 4'd0, ntt_uv8[23:12], 4'd0, ntt_uv8[11:0]};

    wire [63:0] ntt_pack_lo_w = p0_w ^ {p1_w[62:0], p1_w[63]} ^ {p4_w[60:0], p4_w[63:61]};
    wire [63:0] ntt_pack_hi_w = p2_w ^ {p3_w[61:0], p3_w[63:62]} ^ {p4_w[58:0], p4_w[63:59]};

    // Pipelined 9-lane SV OR-reduction (3 clusters -> final)
    wire [23:0] sv_c0_w =
        (ntt_out_valid_mask[0] ? ntt_uv0 : 24'd0)
      | (ntt_out_valid_mask[1] ? ntt_uv1 : 24'd0)
      | (ntt_out_valid_mask[2] ? ntt_uv2 : 24'd0);
    wire [23:0] sv_c1_w =
        (ntt_out_valid_mask[3] ? ntt_uv3 : 24'd0)
      | (ntt_out_valid_mask[4] ? ntt_uv4 : 24'd0)
      | (ntt_out_valid_mask[5] ? ntt_uv5 : 24'd0);
    wire [23:0] sv_c2_w =
        (ntt_out_valid_mask[6] ? ntt_uv6 : 24'd0)
      | (ntt_out_valid_mask[7] ? ntt_uv7 : 24'd0)
      | (ntt_out_valid_mask[8] ? ntt_uv8 : 24'd0);

    reg        sv_out_d1_valid = 1'b0;
    reg [23:0] sv_out_d1_c0    = 24'd0;
    reg [23:0] sv_out_d1_c1    = 24'd0;
    reg [23:0] sv_out_d1_c2    = 24'd0;
    wire [23:0] sv_out_comb    = sv_out_d1_c0 | sv_out_d1_c1 | sv_out_d1_c2;

    // ------------------------------------------------------------------------
    // Registered Burst Output Fold Stage
    // ------------------------------------------------------------------------
    reg        fold_valid = 1'b0;
    reg        fold_last  = 1'b0;
    reg [63:0] fold_lo    = 64'd0;
    reg [63:0] fold_hi    = 64'd0;

    wire [63:0] next_digest_lo = {burst_digest_lo[62:0], burst_digest_lo[63]} ^ fold_lo;
    wire [63:0] next_digest_hi = {burst_digest_hi[62:0], burst_digest_hi[63]} ^ fold_hi;

    wire [63:0] status_word = {
        32'h4E42_5735,
        8'd0,
        8'd9,              // ebr_depth_log2 = 9 (512 entries)
        4'd0,
        last_kernel_id,
        pll_lock_sync,     // bit 3: crystal-locked EHXPLLL LOCK
        ebr_done,          // bit 2: DP16KD EBR host-stream done
        burst_active || ebr_active, // bit 1: busy
        burst_done         // bit 0: burst done
    };

    reg [63:0] free_cyc_cnt = 64'd0;
    reg [7:0]  led_reg      = 8'hD9;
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
            fold_valid          <= 1'b0;
            fold_last           <= 1'b0;
            fold_lo             <= 64'd0;
            fold_hi             <= 64'd0;
            sv_ntt_valid        <= 1'b0;
            sv_out_d1_valid     <= 1'b0;
            bf_ntt0             <= 1'b0;
            bf_ntt1             <= 1'b0;
            bf_ntt2             <= 1'b0;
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
            led_reg             <= 8'hD9;
        end else begin
            sv_ntt_valid  <= 1'b0;
            if (ebr_in_we) begin
                ebr_in_waddr <= ebr_in_waddr + 9'd1;
            end
            ebr_in_we     <= 1'b0;
            ebr_out_we    <= 1'b0;
            ebr_rd_req_d1 <= 1'b0;
            ebr_rd_req_d2 <= ebr_rd_req_d1;
            ebr_rd_req_d3 <= ebr_rd_req_d2;
            ebr_rd_valid_r <= ebr_rd_valid;
            ebr_rd_last_r  <= ebr_rd_last;

            if (ebr_rd_req_d3) begin
                ebr_read_data_reg <= {32'd0, 4'd0, ebr_out_rdata_r[23:12], 4'd0, ebr_out_rdata_r[11:0]};
            end

            if (burst_active) begin
                sv_out_d1_valid <= 1'b0;
                fold_valid      <= ntt_out_valid_mask[0];
                fold_last       <= ntt_out_valid_mask[0] && ntt_out_last;
                fold_lo         <= ntt_pack_lo_w;
                fold_hi         <= ntt_pack_hi_w;

                if (fold_valid) begin
                    burst_digest_lo <= next_digest_lo;
                    burst_digest_hi <= next_digest_hi;
                end

                if (burst_state == B_FEED) begin
                    burst_cyc <= burst_cyc + 64'd1;
                    prng_ntt0 <= xorshift32_next(prng_ntt0);
                    prng_ntt1 <= xorshift32_next(prng_ntt1);
                    prng_ntt2 <= xorshift32_next(prng_ntt2);
                    if (burst_rem == 24'd1) begin
                        burst_rem   <= 24'd0;
                        burst_state <= B_DRAIN;
                        bf_ntt0     <= 1'b0;
                        bf_ntt1     <= 1'b0;
                        bf_ntt2     <= 1'b0;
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
                fold_valid      <= 1'b0;
                fold_last       <= 1'b0;
                sv_out_d1_valid <= 1'b0;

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
                    if (!(ntt_out_valid_mask[0] && ntt_out_last)) begin
                        ebr_cyc <= ebr_cyc + 64'd1;
                    end
                end

                if (ntt_out_valid_mask[0]) begin
                    ebr_out_we    <= 1'b1;
                    ebr_out_wdata <= ntt_uv0;
                    if (ebr_out_we) begin
                        ebr_out_waddr <= ebr_out_waddr + 9'd1;
                    end
                    ebr_digest_reg <= {ebr_digest_reg[62:0], ebr_digest_reg[63]} ^
                                      {32'd0, 4'd0, ntt_uv0[23:12], 4'd0, ntt_uv0[11:0]};
                    if (ntt_out_last) begin
                        ebr_cycle_count_reg <= ebr_cyc;
                        result_lo_reg       <= {ebr_digest_reg[62:0], ebr_digest_reg[63]} ^
                                               {32'd0, 4'd0, ntt_uv0[23:12], 4'd0, ntt_uv0[11:0]};
                        ebr_done            <= 1'b1;
                        ebr_state           <= E_IDLE;
                        led_reg             <= ntt_uv0[7:0];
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
                ebr_digest_reg  <= 64'd0;
                ebr_rd_valid    <= 1'b0;
                ebr_rd_last     <= 1'b0;

                sv_out_d1_valid <= (ntt_out_valid_mask != 9'd0);
                sv_out_d1_c0    <= sv_c0_w;
                sv_out_d1_c1    <= sv_c1_w;
                sv_out_d1_c2    <= sv_c2_w;

                if (sv_out_d1_valid) begin
                    result_lo_reg <= {32'd0, 4'd0, sv_out_comb[23:12], 4'd0, sv_out_comb[11:0]};
                    result_hi_reg <= 64'd0;
                    led_reg       <= sv_out_comb[7:0];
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
                    8'h20: begin
                        sv_ntt_u <= cmd_arg[11:0];
                        sv_ntt_v <= cmd_arg[23:12];
                    end
                    8'h21: begin
                        sv_ntt_zeta    <= cmd_arg[11:0];
                        sv_ntt_lane    <= cmd_arg[15:12];
                        sv_ntt_valid   <= 1'b1;
                        last_kernel_id <= 4'd1;
                    end
                    8'h50: seed_reg[15:0]  <= cmd_arg[15:0];
                    8'h51: seed_reg[31:16] <= cmd_arg[15:0];
                    8'h61: begin
                        if (!burst_active && !ebr_active && cmd_arg != 24'd0) begin
                            burst_rem       <= cmd_arg;
                            burst_done      <= 1'b0;
                            burst_state     <= B_FEED;
                            prng_ntt0       <= init_seed_w;
                            prng_ntt1       <= init_seed_w;
                            prng_ntt2       <= init_seed_w;
                            bf_ntt0         <= 1'b1;
                            bf_ntt1         <= 1'b1;
                            bf_ntt2         <= 1'b1;
                            last_kernel_id  <= 4'd1;
                        end
                    end
                    // DP16KD EBR Host-Streaming Commands
                    8'h70: begin
                        ebr_in_waddr <= cmd_arg[8:0];
                    end
                    8'h71: begin
                        ebr_stage_uv <= cmd_arg[23:0]; // {v[11:0], u[11:0]}
                    end
                    8'h72: begin
                        if (!ebr_active && !burst_active) begin
                            ebr_in_wdata <= {ebr_stage_uv[11:0], ebr_stage_uv[23:12], cmd_arg[11:0]};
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
                            last_kernel_id <= 4'd1;
                        end
                    end
                    default: begin end
                endcase
            end
        end
    end
endmodule

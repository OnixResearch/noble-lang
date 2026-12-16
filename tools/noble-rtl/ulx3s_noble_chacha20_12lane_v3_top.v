// ============================================================================
// ULX3S Lattice ECP5 LFE5U-25F Wave 53 v3 Split Bitstream 2
// (`ulx3s_noble_chacha20_12lane_v3_top`)
//
// Full-Die 12-Lane RFC 8439 §2.1 ChaCha20 QR II = 1 Spatial Fabric:
//   - Crystal-Locked `EHXPLLL` driven by ULX3S 25 MHz crystal (pin G2, ±50 ppm)
//     with synchronized `LOCK` reset gating (`kernel_rst_n`)
//   - `noble_chacha20_qr_16lane_v3 #(.LANES(12))` (12 parallel II=1 lanes =
//     192 B/cyc, cycles = N + 5; highest lane count closing cleanly with
//     positive slack under `timeout 180` on LFE5U-25F `--router router1`)
//   - 3x replicated cluster PRNGs + systolic SV hop chain + unified 2-stage XOR tree
//   - Real `DP16KD` EBR BRAM Host-Streaming Engine (`ebr_in_mem` 512x32b +
//     `ebr_out_mem` 512x32b = 2x DP16KD) streaming host payload words at II = 1
//     through Lane 0 with bit-identical JTAG ER2 Bank 7 readback (cycles = N + 5)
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

module ulx3s_noble_chacha20_12lane_v3_top #(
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
    localparam [63:0] FABRIC_INFO_WORD  = {16'd12, 16'd0, 16'd0, PLL_MHZ_X10[15:0]};

    localparam [31:0] LANE_C0  = 32'h0000_0000;
    localparam [31:0] LANE_C1  = 32'h9E37_79B9;
    localparam [31:0] LANE_C2  = 32'h3C6E_F372;
    localparam [31:0] LANE_C3  = 32'hDAA6_6D2B;
    localparam [31:0] LANE_C4  = 32'h78DD_E6E4;
    localparam [31:0] LANE_C5  = 32'h1715_609D;
    localparam [31:0] LANE_C6  = 32'hB54C_DA56;
    localparam [31:0] LANE_C7  = 32'h5384_540F;
    localparam [31:0] LANE_C8  = 32'hF1BB_CDC8;
    localparam [31:0] LANE_C9  = 32'h8FF3_4781;
    localparam [31:0] LANE_C10 = 32'h2E2A_C13A;
    localparam [31:0] LANE_C11 = 32'hCC62_3AF3;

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
    reg         cmd_strobe   = 1'b0;
    reg [31:0]  cmd_word_s   = 32'd0;
    reg         cmd_arg_nz   = 1'b0;
    reg         cmd_arg9_nz  = 1'b0;
    wire [7:0]  cmd_byte     = cmd_word_s[31:24];
    wire [23:0] cmd_arg      = cmd_word_s[23:0];

    always @(posedge sys_clk) begin
        pll_lock_ff  <= {pll_lock_ff[0], pll_lock};
        cmd_tog_sync <= {cmd_tog_sync[1:0], cmd_tog_jtag};
        cmd_strobe   <= cmd_tog_sync[2] ^ cmd_tog_sync[1];
        if (cmd_tog_sync[2] ^ cmd_tog_sync[1]) begin
            cmd_word_s  <= cmd_latched;
            cmd_arg_nz  <= (cmd_latched[23:0] != 24'd0);
            cmd_arg9_nz <= (cmd_latched[8:0] != 9'd0);
        end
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

    function [127:0] make_cc_lane_in;
        input [31:0] s;
        input [31:0] c_k;
        reg [31:0] la, lb, lc, ld;
        begin
            la = s ^ c_k;
            lb = {s[23:0], s[31:24]} ^ c_k ^ 32'h6170_7865;
            lc = {s[15:0], s[31:16]} ^ c_k ^ 32'h3320_646E;
            ld = {s[7:0],  s[31:8]}  ^ c_k ^ 32'h7962_2D32;
            make_cc_lane_in = {la, lb, lc, ld};
        end
    endfunction

    function [63:0] rotl64_4;
        input [63:0] x;
        input [3:0]  amt;
        begin
            case (amt)
                4'd0:  rotl64_4 = x;
                4'd1:  rotl64_4 = {x[62:0], x[63]};
                4'd2:  rotl64_4 = {x[61:0], x[63:62]};
                4'd3:  rotl64_4 = {x[60:0], x[63:61]};
                4'd4:  rotl64_4 = {x[59:0], x[63:60]};
                4'd5:  rotl64_4 = {x[58:0], x[63:59]};
                4'd6:  rotl64_4 = {x[57:0], x[63:58]};
                4'd7:  rotl64_4 = {x[56:0], x[63:57]};
                4'd8:  rotl64_4 = {x[55:0], x[63:56]};
                4'd9:  rotl64_4 = {x[54:0], x[63:55]};
                4'd10: rotl64_4 = {x[53:0], x[63:54]};
                4'd11: rotl64_4 = {x[52:0], x[63:53]};
                default: rotl64_4 = x;
            endcase
        end
    endfunction

    function [63:0] rotr64_4;
        input [63:0] x;
        input [3:0]  amt;
        begin
            case (amt)
                4'd0:  rotr64_4 = x;
                4'd1:  rotr64_4 = {x[0],    x[63:1]};
                4'd2:  rotr64_4 = {x[1:0],  x[63:2]};
                4'd3:  rotr64_4 = {x[2:0],  x[63:3]};
                4'd4:  rotr64_4 = {x[3:0],  x[63:4]};
                4'd5:  rotr64_4 = {x[4:0],  x[63:5]};
                4'd6:  rotr64_4 = {x[5:0],  x[63:6]};
                4'd7:  rotr64_4 = {x[6:0],  x[63:7]};
                4'd8:  rotr64_4 = {x[7:0],  x[63:8]};
                4'd9:  rotr64_4 = {x[8:0],  x[63:9]};
                4'd10: rotr64_4 = {x[9:0],  x[63:10]};
                4'd11: rotr64_4 = {x[10:0], x[63:11]};
                default: rotr64_4 = x;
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

    wire ebr_active = (ebr_state != E_IDLE);

    // ------------------------------------------------------------------------
    // Burst Controller, 3x Cluster PRNGs & Systolic SV Hop Chain (3 clusters x 4 lanes)
    // ------------------------------------------------------------------------
    reg [1:0]  burst_state     = B_IDLE;
    reg [23:0] burst_rem       = 24'd0;
    reg [63:0] burst_cyc       = 64'd0;
    reg        burst_done      = 1'b0;
    reg [3:0]  last_kernel_id  = 4'd0;

    reg [31:0] seed_reg        = DEFAULT_PRNG_SEED;

    (* keep = "true" *) reg [31:0] prng_cc0 = DEFAULT_PRNG_SEED;
    (* keep = "true" *) reg [31:0] prng_cc1 = DEFAULT_PRNG_SEED;
    (* keep = "true" *) reg [31:0] prng_cc2 = DEFAULT_PRNG_SEED;

    (* keep = "true" *) reg bf_cc0 = 1'b0;
    (* keep = "true" *) reg bf_cc1 = 1'b0;
    (* keep = "true" *) reg bf_cc2 = 1'b0;

    reg [63:0] result_lo_reg   = PING_MAGIC_W53;
    reg [63:0] result_hi_reg   = 64'd0;
    reg [63:0] cycle_count_reg = 64'd0;
    reg [63:0] burst_digest_lo = 64'd0;
    reg [63:0] burst_digest_hi = 64'd0;

    reg [3:0]  sv_cc_arm       = 4'd0;
    reg [3:0]  sv_cc_lane      = 4'd0;
    reg [31:0] sv_a            = 32'd0;
    reg [31:0] sv_b            = 32'd0;
    reg [31:0] sv_c            = 32'd0;
    reg [31:0] sv_d            = 32'd0;

    (* keep = "true" *) reg [127:0] sv_cc_hop0 = 128'd0;
    (* keep = "true" *) reg [127:0] sv_cc_hop1 = 128'd0;
    (* keep = "true" *) reg [127:0] sv_cc_hop2 = 128'd0;

    wire sv_cc_fire    = sv_cc_arm[3];
    wire burst_active  = (burst_state != B_IDLE);
    wire burst_feed    = (burst_state == B_FEED);
    wire burst_is_last = burst_feed && (burst_rem == 24'd1);

    // ------------------------------------------------------------------------
    // Dedicated Engine: `noble_chacha20_qr_16lane_v3 #(.LANES(12))` (192 B/cyc)
    // ------------------------------------------------------------------------
    wire [11:0] cc_sv_mask = sv_cc_fire ? (12'h001 << sv_cc_lane) : 12'h000;
    wire [11:0] cc_in_valid_mask =
        burst_feed ? 12'hFFF :
        ebr_rd_valid_r ? 12'h001 : cc_sv_mask;
    wire cc_in_last =
        burst_feed ? burst_is_last :
        ebr_rd_valid_r ? ebr_rd_last_r : sv_cc_fire;

    wire [127:0] lane0_nonburst_in = ebr_rd_valid_r ? make_cc_lane_in(ebr_in_rdata_r, LANE_C0) : sv_cc_hop0;

    wire [1535:0] cc_in_lanes = {
        bf_cc2 ? make_cc_lane_in(prng_cc2, LANE_C11) : sv_cc_hop2,
        bf_cc2 ? make_cc_lane_in(prng_cc2, LANE_C10) : sv_cc_hop2,
        bf_cc2 ? make_cc_lane_in(prng_cc2, LANE_C9)  : sv_cc_hop2,
        bf_cc2 ? make_cc_lane_in(prng_cc2, LANE_C8)  : sv_cc_hop2,
        bf_cc1 ? make_cc_lane_in(prng_cc1, LANE_C7)  : sv_cc_hop1,
        bf_cc1 ? make_cc_lane_in(prng_cc1, LANE_C6)  : sv_cc_hop1,
        bf_cc1 ? make_cc_lane_in(prng_cc1, LANE_C5)  : sv_cc_hop1,
        bf_cc1 ? make_cc_lane_in(prng_cc1, LANE_C4)  : sv_cc_hop1,
        bf_cc0 ? make_cc_lane_in(prng_cc0, LANE_C3)  : sv_cc_hop0,
        bf_cc0 ? make_cc_lane_in(prng_cc0, LANE_C2)  : sv_cc_hop0,
        bf_cc0 ? make_cc_lane_in(prng_cc0, LANE_C1)  : sv_cc_hop0,
        bf_cc0 ? make_cc_lane_in(prng_cc0, LANE_C0)  : lane0_nonburst_in
    };

    wire [11:0]   cc_out_valid_mask;
    wire          cc_out_last;
    wire [1535:0] cc_out_lanes;

    noble_chacha20_qr_16lane_v3 #(.LANES(12)) u_chacha20_12lane (
        .clk            (sys_clk),
        .rst_n          (kernel_rst_n),
        .in_valid_mask  (cc_in_valid_mask),
        .in_last        (cc_in_last),
        .in_lanes       (cc_in_lanes),
        .out_valid_mask (cc_out_valid_mask),
        .out_last       (cc_out_last),
        .out_lanes      (cc_out_lanes)
    );

    // Unified Gated 2-Stage Registered 3-Cluster XOR Tree
    wire [63:0] ab0  = cc_out_valid_mask[0]  ? cc_out_lanes[128*0  + 64 +: 64] : 64'd0;
    wire [63:0] cd0  = cc_out_valid_mask[0]  ? cc_out_lanes[128*0  +  0 +: 64] : 64'd0;
    wire [63:0] ab1  = cc_out_valid_mask[1]  ? cc_out_lanes[128*1  + 64 +: 64] : 64'd0;
    wire [63:0] cd1  = cc_out_valid_mask[1]  ? cc_out_lanes[128*1  +  0 +: 64] : 64'd0;
    wire [63:0] ab2  = cc_out_valid_mask[2]  ? cc_out_lanes[128*2  + 64 +: 64] : 64'd0;
    wire [63:0] cd2  = cc_out_valid_mask[2]  ? cc_out_lanes[128*2  +  0 +: 64] : 64'd0;
    wire [63:0] ab3  = cc_out_valid_mask[3]  ? cc_out_lanes[128*3  + 64 +: 64] : 64'd0;
    wire [63:0] cd3  = cc_out_valid_mask[3]  ? cc_out_lanes[128*3  +  0 +: 64] : 64'd0;
    wire [63:0] ab4  = cc_out_valid_mask[4]  ? cc_out_lanes[128*4  + 64 +: 64] : 64'd0;
    wire [63:0] cd4  = cc_out_valid_mask[4]  ? cc_out_lanes[128*4  +  0 +: 64] : 64'd0;
    wire [63:0] ab5  = cc_out_valid_mask[5]  ? cc_out_lanes[128*5  + 64 +: 64] : 64'd0;
    wire [63:0] cd5  = cc_out_valid_mask[5]  ? cc_out_lanes[128*5  +  0 +: 64] : 64'd0;
    wire [63:0] ab6  = cc_out_valid_mask[6]  ? cc_out_lanes[128*6  + 64 +: 64] : 64'd0;
    wire [63:0] cd6  = cc_out_valid_mask[6]  ? cc_out_lanes[128*6  +  0 +: 64] : 64'd0;
    wire [63:0] ab7  = cc_out_valid_mask[7]  ? cc_out_lanes[128*7  + 64 +: 64] : 64'd0;
    wire [63:0] cd7  = cc_out_valid_mask[7]  ? cc_out_lanes[128*7  +  0 +: 64] : 64'd0;
    wire [63:0] ab8  = cc_out_valid_mask[8]  ? cc_out_lanes[128*8  + 64 +: 64] : 64'd0;
    wire [63:0] cd8  = cc_out_valid_mask[8]  ? cc_out_lanes[128*8  +  0 +: 64] : 64'd0;
    wire [63:0] ab9  = cc_out_valid_mask[9]  ? cc_out_lanes[128*9  + 64 +: 64] : 64'd0;
    wire [63:0] cd9  = cc_out_valid_mask[9]  ? cc_out_lanes[128*9  +  0 +: 64] : 64'd0;
    wire [63:0] ab10 = cc_out_valid_mask[10] ? cc_out_lanes[128*10 + 64 +: 64] : 64'd0;
    wire [63:0] cd10 = cc_out_valid_mask[10] ? cc_out_lanes[128*10 +  0 +: 64] : 64'd0;
    wire [63:0] ab11 = cc_out_valid_mask[11] ? cc_out_lanes[128*11 + 64 +: 64] : 64'd0;
    wire [63:0] cd11 = cc_out_valid_mask[11] ? cc_out_lanes[128*11 +  0 +: 64] : 64'd0;

    wire [63:0] cc_c0_lo_w = rotl64_4(ab0, 4'd0) ^ rotl64_4(ab1, 4'd1) ^ rotl64_4(ab2,  4'd2)  ^ rotl64_4(ab3,  4'd3);
    wire [63:0] cc_c0_hi_w = rotl64_4(cd0, 4'd0) ^ rotl64_4(cd1, 4'd1) ^ rotl64_4(cd2,  4'd2)  ^ rotl64_4(cd3,  4'd3);
    wire [63:0] cc_c1_lo_w = rotl64_4(ab4, 4'd4) ^ rotl64_4(ab5, 4'd5) ^ rotl64_4(ab6,  4'd6)  ^ rotl64_4(ab7,  4'd7);
    wire [63:0] cc_c1_hi_w = rotl64_4(cd4, 4'd4) ^ rotl64_4(cd5, 4'd5) ^ rotl64_4(cd6,  4'd6)  ^ rotl64_4(cd7,  4'd7);
    wire [63:0] cc_c2_lo_w = rotl64_4(ab8, 4'd8) ^ rotl64_4(ab9, 4'd9) ^ rotl64_4(ab10, 4'd10) ^ rotl64_4(ab11, 4'd11);
    wire [63:0] cc_c2_hi_w = rotl64_4(cd8, 4'd8) ^ rotl64_4(cd9, 4'd9) ^ rotl64_4(cd10, 4'd10) ^ rotl64_4(cd11, 4'd11);

    reg        fold_s1_valid = 1'b0;
    reg        fold_s1_last  = 1'b0;
    reg [63:0] fold_c0_lo    = 64'd0;
    reg [63:0] fold_c0_hi    = 64'd0;
    reg [63:0] fold_c1_lo    = 64'd0;
    reg [63:0] fold_c1_hi    = 64'd0;
    reg [63:0] fold_c2_lo    = 64'd0;
    reg [63:0] fold_c2_hi    = 64'd0;

    wire [63:0] cc_xor_lo_w  = fold_c0_lo ^ fold_c1_lo ^ fold_c2_lo;
    wire [63:0] cc_xor_hi_w  = fold_c0_hi ^ fold_c1_hi ^ fold_c2_hi;

    reg        fold_valid    = 1'b0;
    reg        fold_last     = 1'b0;
    reg [63:0] fold_lo       = 64'd0;
    reg [63:0] fold_hi       = 64'd0;

    wire [63:0] next_digest_lo = {burst_digest_lo[62:0], burst_digest_lo[63]} ^ fold_lo;
    wire [63:0] next_digest_hi = {burst_digest_hi[62:0], burst_digest_hi[63]} ^ fold_hi;

    wire [31:0] lane0_ebr_fold32 =
        cc_out_lanes[96 +: 32] ^ cc_out_lanes[64 +: 32] ^ cc_out_lanes[32 +: 32] ^ cc_out_lanes[0 +: 32];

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
    reg [7:0]  led_reg      = 8'hC2;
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
            sv_cc_arm           <= 4'd0;
            bf_cc0              <= 1'b0;
            bf_cc1              <= 1'b0;
            bf_cc2              <= 1'b0;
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
            led_reg             <= 8'hC2;
        end else begin
            sv_cc_arm      <= {sv_cc_arm[2:0], 1'b0};
            sv_cc_hop0     <= {sv_a, sv_b, sv_c, sv_d};
            sv_cc_hop1     <= sv_cc_hop0;
            sv_cc_hop2     <= sv_cc_hop1;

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

            fold_s1_valid <= (cc_out_valid_mask != 12'd0);
            fold_s1_last  <= (cc_out_valid_mask != 12'd0) && cc_out_last;
            fold_c0_lo    <= cc_c0_lo_w;
            fold_c0_hi    <= cc_c0_hi_w;
            fold_c1_lo    <= cc_c1_lo_w;
            fold_c1_hi    <= cc_c1_hi_w;
            fold_c2_lo    <= cc_c2_lo_w;
            fold_c2_hi    <= cc_c2_hi_w;

            if (burst_active) begin
                fold_valid <= fold_s1_valid;
                fold_last  <= fold_s1_last;
                fold_lo    <= cc_xor_lo_w;
                fold_hi    <= cc_xor_hi_w;

                if (fold_valid) begin
                    burst_digest_lo <= next_digest_lo;
                    burst_digest_hi <= next_digest_hi;
                end

                if (burst_state == B_FEED) begin
                    burst_cyc <= burst_cyc + 64'd1;
                    prng_cc0  <= xorshift32_next(prng_cc0);
                    prng_cc1  <= xorshift32_next(prng_cc1);
                    prng_cc2  <= xorshift32_next(prng_cc2);
                    if (burst_rem == 24'd1) begin
                        burst_rem   <= 24'd0;
                        burst_state <= B_DRAIN;
                        bf_cc0      <= 1'b0;
                        bf_cc1      <= 1'b0;
                        bf_cc2      <= 1'b0;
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
            end else begin
                fold_valid      <= 1'b0;
                fold_last       <= 1'b0;
                burst_digest_lo <= 64'd0;
                burst_digest_hi <= 64'd0;
                burst_cyc       <= 64'd0;
                if (!ebr_active && fold_s1_valid) begin
                    result_lo_reg <= rotr64_4(cc_xor_lo_w, sv_cc_lane);
                    result_hi_reg <= rotr64_4(cc_xor_hi_w, sv_cc_lane);
                    led_reg       <= cc_xor_lo_w[7:0];
                end
            end

            if (ebr_active) begin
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
                    if (!(cc_out_valid_mask[0] && cc_out_last)) begin
                        ebr_cyc <= ebr_cyc + 64'd1;
                    end
                end

                if (cc_out_valid_mask[0]) begin
                    ebr_out_we    <= 1'b1;
                    ebr_out_wdata <= lane0_ebr_fold32;
                    if (ebr_out_we) begin
                        ebr_out_waddr <= ebr_out_waddr + 9'd1;
                    end
                    if (cc_out_last) begin
                        ebr_cycle_count_reg <= ebr_cyc;
                        ebr_done            <= 1'b1;
                        ebr_state           <= E_IDLE;
                        led_reg             <= lane0_ebr_fold32[7:0];
                    end
                end else if (ebr_out_we) begin
                    ebr_out_waddr <= ebr_out_waddr + 9'd1;
                end
            end else begin
                ebr_cyc      <= 64'd0;
                ebr_rd_valid <= 1'b0;
                ebr_rd_last  <= 1'b0;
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
                    8'h10: sv_a[15:0]  <= cmd_arg[15:0];
                    8'h11: sv_a[31:16] <= cmd_arg[15:0];
                    8'h12: sv_b[15:0]  <= cmd_arg[15:0];
                    8'h13: sv_b[31:16] <= cmd_arg[15:0];
                    8'h14: sv_c[15:0]  <= cmd_arg[15:0];
                    8'h15: sv_c[31:16] <= cmd_arg[15:0];
                    8'h16: sv_d[15:0]  <= cmd_arg[15:0];
                    8'h17: begin
                        sv_d[31:16]    <= cmd_arg[15:0];
                        sv_cc_lane     <= cmd_arg[19:16];
                        sv_cc_arm[0]   <= 1'b1;
                        last_kernel_id <= 4'd0;
                    end
                    8'h50: seed_reg[15:0]  <= cmd_arg[15:0];
                    8'h51: seed_reg[31:16] <= cmd_arg[15:0];
                    8'h60: begin
                        if (!burst_active && !ebr_active && cmd_arg_nz) begin
                            burst_rem       <= cmd_arg;
                            burst_done      <= 1'b0;
                            burst_state     <= B_FEED;
                            prng_cc0        <= init_seed_w;
                            prng_cc1        <= init_seed_w;
                            prng_cc2        <= init_seed_w;
                            bf_cc0          <= 1'b1;
                            bf_cc1          <= 1'b1;
                            bf_cc2          <= 1'b1;
                            last_kernel_id  <= 4'd0;
                        end
                    end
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
                        if (!burst_active && !ebr_active && cmd_arg9_nz) begin
                            ebr_rem        <= cmd_arg[8:0];
                            ebr_raddr      <= 9'd0;
                            ebr_out_waddr  <= 9'd0;
                            ebr_done       <= 1'b0;
                            ebr_state      <= E_FEED;
                            last_kernel_id <= 4'd0;
                        end
                    end
                    default: begin end
                endcase
            end
        end
    end
endmodule

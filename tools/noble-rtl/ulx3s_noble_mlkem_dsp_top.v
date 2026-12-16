// ============================================================================
// ULX3S Lattice ECP5 LFE5U-25F Wave 52 Dedicated Per-Kernel Spatial Bitstream 2
// (`ulx3s_noble_mlkem_dsp_top`)
//
// Dedicated 4-Lane NIST FIPS 203 ML-KEM-1024 Montgomery NTT DSP Fabric:
//   - Hard silicon `OSCG #(.DIV(OSCG_DIV))` via `DCCA` (`sys_clk`)
//   - `noble_mlkem_ntt_bf_4lane_dsp` (4 parallel II=1 DSP butterflies,
//     12x MULT18X18D DSP slices, 16 B/cyc, cycles = N + 5)
//   - Identical JTAGG ER1 (32-bit) / ER2 (64-bit) protocol + 64-bit hardware cycle counter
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

module ulx3s_noble_mlkem_dsp_top #(
    parameter integer OSCG_DIV = 4
) (
    input  wire       clk_25mhz,
    input  wire       ftdi_txd,
    output wire       ftdi_rxd,
    output wire       wifi_gpio0,
    output wire [7:0] led
);
    localparam [63:0] PING_MAGIC_W51    = 64'h3135_5745_4C42_4F4E; // "NOBLEW51" LE
    localparam [31:0] DEFAULT_PRNG_SEED = 32'hA5A5_1337;
    localparam [63:0] FABRIC_INFO_WORD  = {16'd0, 16'd4, 16'd0, OSCG_DIV[15:0]};

    localparam [31:0] LANE_C0 = 32'h0000_0000;
    localparam [31:0] LANE_C1 = 32'h9E37_79B9;
    localparam [31:0] LANE_C2 = 32'h3C6E_F372;
    localparam [31:0] LANE_C3 = 32'hDAA6_6D2B;

    localparam [1:0] B_IDLE  = 2'd0;
    localparam [1:0] B_FEED  = 2'd1;
    localparam [1:0] B_DRAIN = 2'd2;

    assign wifi_gpio0 = 1'b1;
    assign ftdi_rxd   = ftdi_txd;

    // ------------------------------------------------------------------------
    // Lattice ECP5 Built-In `JTAGG` Primitive + Global Clock Buffer (`DCCA`)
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
    // High-Frequency System Clock Domain (`sys_clk`): OSCG #(.DIV(OSCG_DIV))
    // ------------------------------------------------------------------------
    wire sys_clk;
`ifdef SIMULATION
    assign sys_clk = clk_25mhz;
`else
    wire osc_raw;
    OSCG #(.DIV(OSCG_DIV)) u_oscg (
        .OSC (osc_raw)
    );
    DCCA u_sys_clk_buf (
        .CLKI (osc_raw),
        .CE   (1'b1),
        .CLKO (sys_clk)
    );
`endif

    reg ext_clk_hb = 1'b0;
    always @(posedge clk_25mhz) ext_clk_hb <= ~ext_clk_hb;

    // ------------------------------------------------------------------------
    // JTAGG `jtck_g` Domain: 32-bit ER1 Shift-In + 64-bit ER2 Shift-Out
    // ------------------------------------------------------------------------
    reg [31:0] er1_sr       = 32'd0;
    reg [63:0] er2_sr       = 64'd0;
    reg        er1_sel_r    = 1'b0;
    reg        jupd_prev    = 1'b0;
    reg [31:0] cmd_latched  = 32'd0;
    reg        cmd_tog_jtag = 1'b0;

    reg [63:0] er2_capture_data = PING_MAGIC_W51;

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
    // `sys_clk` Domain: Glitch-Free Reset & 3-FF Toggle-Handshake CDC
    // ------------------------------------------------------------------------
    reg [3:0] por_cnt      = 4'd0;
    reg [2:0] soft_rst_cnt = 3'd0;
    reg       kernel_rst_n = 1'b0;

    reg [2:0]   cmd_tog_sync = 3'd0;
    wire        cmd_strobe   = cmd_tog_sync[2] ^ cmd_tog_sync[1];
    wire [7:0]  cmd_byte     = cmd_latched[31:24];
    wire [23:0] cmd_arg      = cmd_latched[23:0];

    always @(posedge sys_clk) begin
        cmd_tog_sync <= {cmd_tog_sync[1:0], cmd_tog_jtag};
        if (!por_cnt[3]) begin
            por_cnt <= por_cnt + 4'd1;
        end
        if (cmd_strobe && cmd_byte == 8'h02) begin
            soft_rst_cnt <= 3'd4;
        end else if (soft_rst_cnt != 3'd0) begin
            soft_rst_cnt <= soft_rst_cnt - 3'd1;
        end
        kernel_rst_n <= por_cnt[3] && (soft_rst_cnt == 3'd0);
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
    // Burst Controller & PRNG / Single-Vector Registers
    // ------------------------------------------------------------------------
    reg [1:0]  burst_state     = B_IDLE;
    reg [23:0] burst_rem       = 24'd0;
    reg [63:0] burst_cyc       = 64'd0;
    reg        burst_done      = 1'b0;
    reg [3:0]  last_kernel_id  = 4'd1;

    reg [31:0] seed_reg        = DEFAULT_PRNG_SEED;

    (* keep = "true" *) reg [31:0] prng_ntt = DEFAULT_PRNG_SEED;
    (* keep = "true" *) reg        bf_ntt   = 1'b0;

    reg [63:0] result_lo_reg   = PING_MAGIC_W51;
    reg [63:0] result_hi_reg   = 64'd0;
    reg [63:0] cycle_count_reg = 64'd0;
    reg [63:0] burst_digest_lo = 64'd0;
    reg [63:0] burst_digest_hi = 64'd0;

    reg        sv_ntt_valid    = 1'b0;
    reg [1:0]  sv_ntt_lane     = 2'd0;
    reg [11:0] sv_ntt_u        = 12'd0;
    reg [11:0] sv_ntt_v        = 12'd0;
    reg [11:0] sv_ntt_zeta     = 12'd0;

    wire burst_active  = (burst_state != B_IDLE);
    wire burst_feed    = (burst_state == B_FEED);
    wire burst_is_last = burst_feed && (burst_rem == 24'd1);

    // ------------------------------------------------------------------------
    // Dedicated Engine: `noble_mlkem_ntt_bf_4lane_dsp` (12x MULT18X18D DSPs)
    // ------------------------------------------------------------------------
    wire [3:0] ntt_sv_mask = sv_ntt_valid ? (4'h1 << sv_ntt_lane) : 4'h0;
    wire [3:0] ntt_in_valid_mask = burst_feed ? 4'hF : ntt_sv_mask;
    wire       ntt_in_last = burst_feed ? burst_is_last : sv_ntt_valid;

    wire [35:0] sv_ntt_vec = {sv_ntt_u, sv_ntt_v, sv_ntt_zeta};
    wire [143:0] ntt_in_lanes = {
        bf_ntt ? make_ntt_lane_in(prng_ntt, LANE_C3) : sv_ntt_vec,
        bf_ntt ? make_ntt_lane_in(prng_ntt, LANE_C2) : sv_ntt_vec,
        bf_ntt ? make_ntt_lane_in(prng_ntt, LANE_C1) : sv_ntt_vec,
        bf_ntt ? make_ntt_lane_in(prng_ntt, LANE_C0) : sv_ntt_vec
    };

    wire [3:0]  ntt_out_valid_mask;
    wire        ntt_out_last;
    wire [95:0] ntt_out_lanes;

    noble_mlkem_ntt_bf_4lane_dsp u_mlkem_ntt_4lane (
        .clk            (sys_clk),
        .rst_n          (kernel_rst_n),
        .in_valid_mask  (ntt_in_valid_mask),
        .in_last        (ntt_in_last),
        .in_lanes       (ntt_in_lanes),
        .out_valid_mask (ntt_out_valid_mask),
        .out_last       (ntt_out_last),
        .out_lanes      (ntt_out_lanes)
    );

    wire [23:0] ntt_uv0 = ntt_out_lanes[24*0 +: 24];
    wire [23:0] ntt_uv1 = ntt_out_lanes[24*1 +: 24];
    wire [23:0] ntt_uv2 = ntt_out_lanes[24*2 +: 24];
    wire [23:0] ntt_uv3 = ntt_out_lanes[24*3 +: 24];

    wire [63:0] ntt_pack_lo_w = {
        4'd0, ntt_uv0[23:12], 4'd0, ntt_uv0[11:0],
        4'd0, ntt_uv1[23:12], 4'd0, ntt_uv1[11:0]
    };
    wire [63:0] ntt_pack_hi_w = {
        4'd0, ntt_uv2[23:12], 4'd0, ntt_uv2[11:0],
        4'd0, ntt_uv3[23:12], 4'd0, ntt_uv3[11:0]
    };

    wire [23:0] ntt_sv_uv_w =
        (ntt_out_valid_mask[0] ? ntt_uv0 : 24'd0)
      | (ntt_out_valid_mask[1] ? ntt_uv1 : 24'd0)
      | (ntt_out_valid_mask[2] ? ntt_uv2 : 24'd0)
      | (ntt_out_valid_mask[3] ? ntt_uv3 : 24'd0);
    wire [63:0] ntt_sv_out_lo_w = {32'd0, 4'd0, ntt_sv_uv_w[23:12], 4'd0, ntt_sv_uv_w[11:0]};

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
        16'd0,
        8'd0,
        last_kernel_id,
        2'b00,
        burst_active,
        burst_done
    };

    reg [63:0] free_cyc_cnt = 64'd0;
    reg [7:0]  led_reg      = 8'hD4;
    assign led = {led_reg[7:2], led_reg[1] ^ ext_clk_hb, led_reg[0] ^ free_cyc_cnt[24]};

    wire [31:0] init_seed_w = (seed_reg == 32'd0) ? DEFAULT_PRNG_SEED : seed_reg;

    // ------------------------------------------------------------------------
    // Main `sys_clk` Controller & Exact 64-Bit Hardware Cycle Counter
    // ------------------------------------------------------------------------
    always @(posedge sys_clk) begin
        free_cyc_cnt <= free_cyc_cnt + 64'd1;

        if (!kernel_rst_n) begin
            burst_state     <= B_IDLE;
            burst_rem       <= 24'd0;
            burst_cyc       <= 64'd0;
            burst_done      <= 1'b0;
            burst_digest_lo <= 64'd0;
            burst_digest_hi <= 64'd0;
            fold_valid      <= 1'b0;
            fold_last       <= 1'b0;
            fold_lo         <= 64'd0;
            fold_hi         <= 64'd0;
            sv_ntt_valid    <= 1'b0;
            bf_ntt          <= 1'b0;
            led_reg         <= 8'hD4;
        end else begin
            sv_ntt_valid <= 1'b0;

            if (burst_active) begin
                fold_valid <= ntt_out_valid_mask[0];
                fold_last  <= ntt_out_valid_mask[0] && ntt_out_last;
                fold_lo    <= ntt_pack_lo_w;
                fold_hi    <= ntt_pack_hi_w;

                if (fold_valid) begin
                    burst_digest_lo <= next_digest_lo;
                    burst_digest_hi <= next_digest_hi;
                end

                if (burst_state == B_FEED) begin
                    burst_cyc <= burst_cyc + 64'd1;
                    prng_ntt  <= xorshift32_next(prng_ntt);
                    if (burst_rem == 24'd1) begin
                        burst_rem   <= 24'd0;
                        burst_state <= B_DRAIN;
                        bf_ntt      <= 1'b0;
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
                fold_valid <= 1'b0;
                fold_last  <= 1'b0;

                if (ntt_out_valid_mask != 4'd0) begin
                    result_lo_reg <= ntt_sv_out_lo_w;
                    result_hi_reg <= 64'd0;
                    led_reg       <= ntt_sv_out_lo_w[7:0];
                end
            end

            if (cmd_strobe) begin
                case (cmd_byte)
                    8'h00: begin
                        result_lo_reg    <= PING_MAGIC_W51;
                        er2_capture_data <= PING_MAGIC_W51;
                        led_reg          <= 8'hA5;
                    end
                    8'h01: begin
                        case (cmd_arg[3:0])
                            4'd0:    er2_capture_data <= result_lo_reg;
                            4'd1:    er2_capture_data <= result_hi_reg;
                            4'd2:    er2_capture_data <= cycle_count_reg;
                            4'd3:    er2_capture_data <= status_word;
                            4'd4:    er2_capture_data <= PING_MAGIC_W51;
                            4'd5:    er2_capture_data <= free_cyc_cnt;
                            4'd6:    er2_capture_data <= FABRIC_INFO_WORD;
                            default: er2_capture_data <= PING_MAGIC_W51;
                        endcase
                    end
                    8'h02: begin end
                    8'h20: begin
                        sv_ntt_u <= cmd_arg[11:0];
                        sv_ntt_v <= cmd_arg[23:12];
                    end
                    8'h21: begin
                        sv_ntt_zeta    <= cmd_arg[11:0];
                        sv_ntt_lane    <= cmd_arg[13:12];
                        sv_ntt_valid   <= 1'b1;
                        last_kernel_id <= 4'd1;
                    end
                    8'h50: seed_reg[15:0]  <= cmd_arg[15:0];
                    8'h51: seed_reg[31:16] <= cmd_arg[15:0];
                    8'h61: begin
                        if (!burst_active && cmd_arg != 24'd0) begin
                            burst_rem       <= cmd_arg;
                            burst_cyc       <= 64'd0;
                            burst_done      <= 1'b0;
                            burst_state     <= B_FEED;
                            burst_digest_lo <= 64'd0;
                            burst_digest_hi <= 64'd0;
                            fold_valid      <= 1'b0;
                            fold_last       <= 1'b0;
                            prng_ntt        <= init_seed_w;
                            bf_ntt          <= 1'b1;
                            last_kernel_id  <= 4'd1;
                        end
                    end
                    default: begin end
                endcase
            end
        end
    end
endmodule

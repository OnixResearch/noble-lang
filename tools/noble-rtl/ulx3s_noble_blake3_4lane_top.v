// ============================================================================
// ULX3S Lattice ECP5 LFE5U-25F Wave 52 Dedicated Per-Kernel Spatial Bitstream 3
// (`ulx3s_noble_blake3_4lane_top`)
//
// Dedicated 4-Lane BLAKE3 §2.2 G-Function II = 1 Spatial Fabric:
//   - Hard silicon `OSCG #(.DIV(OSCG_DIV))` via `DCCA` (`sys_clk`)
//   - `noble_blake3_g_4lane` (4 parallel II=1 CSA-adder lanes = 64 B/cyc, cycles = N + 5)
//   - Per-cluster replicated PRNG & systolic SV pipeline + 2-half registered XOR tree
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

module ulx3s_noble_blake3_4lane_top #(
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
    localparam [63:0] FABRIC_INFO_WORD  = {16'd0, 16'd0, 16'd4, OSCG_DIV[15:0]};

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

    function [63:0] rotr64_small;
        input [63:0] x;
        input [2:0]  amt;
        begin
            case (amt)
                3'd0: rotr64_small = x;
                3'd1: rotr64_small = {x[0],   x[63:1]};
                3'd2: rotr64_small = {x[1:0], x[63:2]};
                3'd3: rotr64_small = {x[2:0], x[63:3]};
                3'd4: rotr64_small = {x[3:0], x[63:4]};
                3'd5: rotr64_small = {x[4:0], x[63:5]};
                3'd6: rotr64_small = {x[5:0], x[63:6]};
                3'd7: rotr64_small = {x[6:0], x[63:7]};
            endcase
        end
    endfunction

    // ------------------------------------------------------------------------
    // Burst Controller & Per-Cluster Replicated PRNG / Systolic SV Pipelines
    // ------------------------------------------------------------------------
    reg [1:0]  burst_state     = B_IDLE;
    reg [23:0] burst_rem       = 24'd0;
    reg [63:0] burst_cyc       = 64'd0;
    reg        burst_done      = 1'b0;
    reg [3:0]  last_kernel_id  = 4'd2;

    reg [31:0] seed_reg        = DEFAULT_PRNG_SEED;

    (* keep = "true" *) reg [31:0] prng_b30 = DEFAULT_PRNG_SEED;
    (* keep = "true" *) reg [31:0] prng_b31 = DEFAULT_PRNG_SEED;

    (* keep = "true" *) reg bf_b30 = 1'b0;
    (* keep = "true" *) reg bf_b31 = 1'b0;

    reg [63:0] result_lo_reg   = PING_MAGIC_W51;
    reg [63:0] result_hi_reg   = 64'd0;
    reg [63:0] cycle_count_reg = 64'd0;
    reg [63:0] burst_digest_lo = 64'd0;
    reg [63:0] burst_digest_hi = 64'd0;

    // 3-bit arm shift register guarantees sv_b3_hop0..1 BOTH hold the new vector
    // before sv_b3_fire asserts!
    reg [2:0]  sv_b3_arm       = 3'd0;
    reg [1:0]  sv_b3_lane      = 2'd0;
    reg [31:0] sv_b3_a         = 32'd0;
    reg [31:0] sv_b3_b         = 32'd0;
    reg [31:0] sv_b3_c         = 32'd0;
    reg [31:0] sv_b3_d         = 32'd0;
    reg [31:0] sv_b3_mx        = 32'd0;
    reg [31:0] sv_b3_my        = 32'd0;

    (* keep = "true" *) reg [191:0] sv_b3_hop0 = 192'd0;
    (* keep = "true" *) reg [191:0] sv_b3_hop1 = 192'd0;

    wire sv_b3_fire    = sv_b3_arm[2];
    wire burst_active  = (burst_state != B_IDLE);
    wire burst_feed    = (burst_state == B_FEED);
    wire burst_is_last = burst_feed && (burst_rem == 24'd1);

    // ------------------------------------------------------------------------
    // Dedicated Engine: `noble_blake3_g_4lane` (64 B/cycle, 4 parallel lanes)
    // ------------------------------------------------------------------------
    wire [3:0] b3_sv_mask = sv_b3_fire ? (4'h1 << sv_b3_lane) : 4'h0;
    wire [3:0] b3_in_valid_mask = burst_feed ? 4'hF : b3_sv_mask;
    wire       b3_in_last = burst_feed ? burst_is_last : sv_b3_fire;

    wire [767:0] b3_in_lanes = {
        bf_b31 ? make_b3_lane_in(prng_b31, LANE_C3) : sv_b3_hop1,
        bf_b31 ? make_b3_lane_in(prng_b31, LANE_C2) : sv_b3_hop1,
        bf_b30 ? make_b3_lane_in(prng_b30, LANE_C1) : sv_b3_hop0,
        bf_b30 ? make_b3_lane_in(prng_b30, LANE_C0) : sv_b3_hop0
    };

    wire [3:0]   b3_out_valid_mask;
    wire         b3_out_last;
    wire [511:0] b3_out_lanes;

    noble_blake3_g_4lane u_blake3_4lane (
        .clk            (sys_clk),
        .rst_n          (kernel_rst_n),
        .in_valid_mask  (b3_in_valid_mask),
        .in_last        (b3_in_last),
        .in_lanes       (b3_in_lanes),
        .out_valid_mask (b3_out_valid_mask),
        .out_last       (b3_out_last),
        .out_lanes      (b3_out_lanes)
    );

    wire [63:0] b3_ab0 = b3_out_valid_mask[0] ? b3_out_lanes[128*0 + 64 +: 64] : 64'd0;
    wire [63:0] b3_cd0 = b3_out_valid_mask[0] ? b3_out_lanes[128*0 +  0 +: 64] : 64'd0;
    wire [63:0] b3_ab1 = b3_out_valid_mask[1] ? b3_out_lanes[128*1 + 64 +: 64] : 64'd0;
    wire [63:0] b3_cd1 = b3_out_valid_mask[1] ? b3_out_lanes[128*1 +  0 +: 64] : 64'd0;
    wire [63:0] b3_ab2 = b3_out_valid_mask[2] ? b3_out_lanes[128*2 + 64 +: 64] : 64'd0;
    wire [63:0] b3_cd2 = b3_out_valid_mask[2] ? b3_out_lanes[128*2 +  0 +: 64] : 64'd0;
    wire [63:0] b3_ab3 = b3_out_valid_mask[3] ? b3_out_lanes[128*3 + 64 +: 64] : 64'd0;
    wire [63:0] b3_cd3 = b3_out_valid_mask[3] ? b3_out_lanes[128*3 +  0 +: 64] : 64'd0;

    wire [63:0] b3_h0_lo_w = b3_ab0 ^ {b3_ab1[62:0], b3_ab1[63]};
    wire [63:0] b3_h1_lo_w = {b3_ab2[61:0], b3_ab2[63:62]} ^ {b3_ab3[60:0], b3_ab3[63:61]};
    wire [63:0] b3_h0_hi_w = b3_cd0 ^ {b3_cd1[62:0], b3_cd1[63]};
    wire [63:0] b3_h1_hi_w = {b3_cd2[61:0], b3_cd2[63:62]} ^ {b3_cd3[60:0], b3_cd3[63:61]};

    reg        b3_h_valid = 1'b0;
    reg        b3_h_last  = 1'b0;
    reg [63:0] b3_h0_lo   = 64'd0;
    reg [63:0] b3_h1_lo   = 64'd0;
    reg [63:0] b3_h0_hi   = 64'd0;
    reg [63:0] b3_h1_hi   = 64'd0;

    wire [63:0] b3_xor_lo_w = b3_h0_lo ^ b3_h1_lo;
    wire [63:0] b3_xor_hi_w = b3_h0_hi ^ b3_h1_hi;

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
    reg [7:0]  led_reg      = 8'hB3;
    assign led = {led_reg[7:2], led_reg[1] ^ ext_clk_hb, led_reg[0] ^ free_cyc_cnt[24]};

    wire [31:0] init_seed_w = (seed_reg == 32'd0) ? DEFAULT_PRNG_SEED : seed_reg;

    // ------------------------------------------------------------------------
    // Systolic SV Hops & Half-Tree Pipeline Registers (Zero Reset Fanout!)
    // ------------------------------------------------------------------------
    always @(posedge sys_clk) begin
        sv_b3_hop0 <= {sv_b3_a, sv_b3_b, sv_b3_c, sv_b3_d, sv_b3_mx, sv_b3_my};
        sv_b3_hop1 <= sv_b3_hop0;

        b3_h0_lo <= b3_h0_lo_w;
        b3_h1_lo <= b3_h1_lo_w;
        b3_h0_hi <= b3_h0_hi_w;
        b3_h1_hi <= b3_h1_hi_w;
    end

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
            b3_h_valid      <= 1'b0;
            b3_h_last       <= 1'b0;
            fold_valid      <= 1'b0;
            fold_last       <= 1'b0;
            fold_lo         <= 64'd0;
            fold_hi         <= 64'd0;
            sv_b3_arm       <= 3'd0;
            bf_b30          <= 1'b0;
            bf_b31          <= 1'b0;
            led_reg         <= 8'hB3;
        end else begin
            sv_b3_arm  <= {sv_b3_arm[1:0], 1'b0};
            b3_h_valid <= (b3_out_valid_mask != 4'd0);
            b3_h_last  <= b3_out_valid_mask[0] && b3_out_last;

            if (burst_active) begin
                fold_valid <= b3_h_valid;
                fold_last  <= b3_h_valid && b3_h_last;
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
                    if (burst_rem == 24'd1) begin
                        burst_rem   <= 24'd0;
                        burst_state <= B_DRAIN;
                        bf_b30      <= 1'b0;
                        bf_b31      <= 1'b0;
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

                if (b3_h_valid) begin
                    result_lo_reg <= rotr64_small(b3_xor_lo_w, {1'b0, sv_b3_lane});
                    result_hi_reg <= rotr64_small(b3_xor_hi_w, {1'b0, sv_b3_lane});
                    led_reg       <= b3_xor_lo_w[7:0];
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
                    8'h30: sv_b3_a[15:0]   <= cmd_arg[15:0];
                    8'h31: sv_b3_a[31:16]  <= cmd_arg[15:0];
                    8'h32: sv_b3_b[15:0]   <= cmd_arg[15:0];
                    8'h33: sv_b3_b[31:16]  <= cmd_arg[15:0];
                    8'h34: sv_b3_c[15:0]   <= cmd_arg[15:0];
                    8'h35: sv_b3_c[31:16]  <= cmd_arg[15:0];
                    8'h36: sv_b3_d[15:0]   <= cmd_arg[15:0];
                    8'h37: sv_b3_d[31:16]  <= cmd_arg[15:0];
                    8'h38: sv_b3_mx[15:0]  <= cmd_arg[15:0];
                    8'h39: sv_b3_mx[31:16] <= cmd_arg[15:0];
                    8'h3A: sv_b3_my[15:0]  <= cmd_arg[15:0];
                    8'h3B: begin
                        sv_b3_my[31:16] <= cmd_arg[15:0];
                        sv_b3_lane      <= cmd_arg[17:16];
                        sv_b3_arm[0]    <= 1'b1;
                        last_kernel_id  <= 4'd2;
                    end
                    8'h50: seed_reg[15:0]  <= cmd_arg[15:0];
                    8'h51: seed_reg[31:16] <= cmd_arg[15:0];
                    8'h62: begin
                        if (!burst_active && cmd_arg != 24'd0) begin
                            burst_rem       <= cmd_arg;
                            burst_cyc       <= 64'd0;
                            burst_done      <= 1'b0;
                            burst_state     <= B_FEED;
                            burst_digest_lo <= 64'd0;
                            burst_digest_hi <= 64'd0;
                            b3_h_valid      <= 1'b0;
                            b3_h_last       <= 1'b0;
                            fold_valid      <= 1'b0;
                            fold_last       <= 1'b0;
                            prng_b30        <= init_seed_w;
                            prng_b31        <= init_seed_w;
                            bf_b30          <= 1'b1;
                            bf_b31          <= 1'b1;
                            last_kernel_id  <= 4'd2;
                        end
                    end
                    default: begin end
                endcase
            end
        end
    end
endmodule

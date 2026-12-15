// ============================================================================
// ULX3S Lattice ECP5 LFE5U-25F 100x Live Silicon Benchmark Top Wrapper
// (`ulx3s_noble_bench_top`)
//
// Instantiates ALL 4 verified Noble `T1_RTL_HARDWARE` pipelines in the live
// 25 MHz crystal clock domain (`clk_25mhz`) with an on-chip deterministic
// xorshift32 burst generator + exact 64-bit hardware cycle counter:
//   0. `noble_fnv1a_hash_u8`    (1 B/cyc,  II=1, cycles = N + 1)
//   1. `noble_rfc1071_cksum_u8` (2 B/cyc,  II=1, cycles = N/2 + 1)
//   2. `noble_k1_axi_stream`    (1 B/cyc,  II=1, cycles = N + 2)
//   3. `noble_chacha20_qr_rtl`  (16 B/cyc, II=1, cycles = N + 3, 4-stage ARX)
//
// Host <-> ECP5 Transport: Built-in Lattice ECP5 `JTAGG` (`ER1`/`ER2`) with
// glitch-free toggle-handshake CDC into `clk_25mhz`:
//   - IR = 0x32 (`ER1`, 32-bit Shift-DR: {cmd[7:0], arg[23:0]})
//   - IR = 0x38 (`ER2`, 64-bit Capture-DR / Shift-DR: frozen `er2_capture_data`)
//
// ER1 Command Map:
//   0x00 : Ping -> latch PING_MAGIC ("NOBLE100" = 64'h3030_3145_4C42_4F4E)
//   0x01 : Select ER2 readout bank (`arg[3:0]`):
//            0 = result_lo_reg (digest / ChaCha20 {a', b'})
//            1 = result_hi_reg (ChaCha20 {c', d'} / burst digest hi)
//            2 = cycle_count_reg (exact 64-bit clk_25mhz cycle count)
//            3 = status_reg ({32'h4E42_3130, 24'd0, last_kernel[3:0], 2'b0, busy, done})
//            4 = PING_MAGIC
//   0x02 : Soft-reset all 4 kernels and burst controller
//   0x10 : FNV-1a single-vector non-last byte (`arg[7:0]`)
//   0x11 : FNV-1a single-vector LAST byte (`arg[7:0]`)
//   0x12 : FNV-1a empty frame -> latch FNV1A_OFFSET_BASIS
//   0x20 : RFC 1071 reset byte-pair state
//   0x21 : RFC 1071 single-vector non-last byte (`arg[7:0]`)
//   0x22 : RFC 1071 single-vector LAST byte (`arg[7:0]`)
//   0x23 : RFC 1071 empty frame (`in_empty=1`)
//   0x30 : K1 byte-class scanner single-vector non-last byte (`arg[7:0]`)
//   0x31 : K1 byte-class scanner single-vector LAST byte (`arg[7:0]`)
//   0x32 : K1 byte-class scanner empty frame -> latch 64'd0
//   0x40..0x46 : Load ChaCha20 QR 16-bit half-words (a_lo, a_hi, b_lo, b_hi, c_lo, c_hi, d_lo)
//   0x47 : Load ChaCha20 QR d_hi (`arg[15:0]`) and fire 1 beat
//   0x50 : Set burst PRNG seed_reg[15:0]  <= arg[15:0]
//   0x51 : Set burst PRNG seed_reg[31:16] <= arg[15:0]
//   0x60 : Start 25 MHz hardware burst on Kernel 0 (FNV-1a),    beats = arg[23:0] (1 B/beat)
//   0x61 : Start 25 MHz hardware burst on Kernel 1 (RFC 1071),  beats = arg[23:0] (2 B/beat)
//   0x62 : Start 25 MHz hardware burst on Kernel 2 (K1 scan),   beats = arg[23:0] (1 B/beat)
//   0x63 : Start 25 MHz hardware burst on Kernel 3 (ChaCha QR), beats = arg[23:0] (16 B/beat)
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

module ulx3s_noble_bench_top (
    input  wire       clk_25mhz,
    input  wire       ftdi_txd,
    output wire       ftdi_rxd,
    output wire       wifi_gpio0,
    output wire [7:0] led
);
    localparam [63:0] FNV1A_OFFSET_BASIS = 64'hCBF2_9CE4_8422_2325;
    localparam [63:0] PING_MAGIC_100X    = 64'h3030_3145_4C42_4F4E; // "NOBLE100" LE
    localparam [31:0] DEFAULT_PRNG_SEED  = 32'hA5A5_1337;

    localparam [1:0] B_IDLE  = 2'd0;
    localparam [1:0] B_FEED  = 2'd1;
    localparam [1:0] B_DRAIN = 2'd2;

    // ULX3S board safety: keep ESP32 GPIO0 driven high so FPGA is never reset
    assign wifi_gpio0 = 1'b1;
    assign ftdi_rxd   = ftdi_txd;

    // ------------------------------------------------------------------------
    // Lattice ECP5 Built-In `JTAGG` Primitive + Global Clock Buffer (`DCCA`)
    // ------------------------------------------------------------------------
    wire jtdi;
    wire jtck;
    wire jshift;
    wire jupdate;
    wire jrstn;
    wire jce1;
    wire jce2;
    wire jtdo1;
    wire jtdo2;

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
    // System Clock Domain (`sys_clk`):
    //   - On live ECP5 silicon: built-in hard silicon `OSCG #(.DIV(12))` (~25.8 MHz)
    //     promoted onto the ECP5 global clock tree via `DCCA` (works regardless of
    //     external ULX3S oscillator jumper state; live MHz measured via bank 5).
    //   - In simulation: driven directly by testbench `clk_25mhz`.
    // ------------------------------------------------------------------------
    wire sys_clk;
`ifdef SIMULATION
    assign sys_clk = clk_25mhz;
`else
    wire osc_raw;
    OSCG #(.DIV(12)) u_oscg (
        .OSC (osc_raw)
    );
    DCCA u_sys_clk_buf (
        .CLKI (osc_raw),
        .CE   (1'b1),
        .CLKO (sys_clk)
    );
`endif

    // Keep external `clk_25mhz` port referenced cleanly for `ulx3s_v20.lpf`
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

    // Frozen 64-bit snapshot updated ONLY on clk_25mhz cmd_strobe_25m
    reg [63:0] er2_capture_data = PING_MAGIC_100X;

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

    reg [2:0] cmd_tog_sync = 3'd0;
    wire      cmd_strobe   = cmd_tog_sync[2] ^ cmd_tog_sync[1];
    wire [7:0]  cmd_byte   = cmd_latched[31:24];
    wire [23:0] cmd_arg    = cmd_latched[23:0];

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
    // Deterministic xorshift32 On-Chip Burst Generator
    // ------------------------------------------------------------------------
    function [31:0] xorshift32_next;
        input [31:0] s;
        reg [31:0] s1;
        reg [31:0] s2;
        reg [31:0] s3;
        begin
            s1 = s ^ (s << 13);
            s2 = s1 ^ (s1 >> 17);
            s3 = s2 ^ (s2 << 5);
            xorshift32_next = s3;
        end
    endfunction

    // ------------------------------------------------------------------------
    // Burst Controller & Single-Vector Multiplexing State (`clk_25mhz`)
    // ------------------------------------------------------------------------
    reg [1:0]  burst_state      = B_IDLE;
    reg [1:0]  burst_kernel     = 2'd0;
    reg [23:0] burst_rem        = 24'd0;
    reg        burst_first_beat = 1'b0;
    reg [63:0] burst_cyc        = 64'd0;
    reg        burst_done       = 1'b0;
    reg [3:0]  last_kernel_id   = 4'd0;

    reg [31:0] seed_reg         = DEFAULT_PRNG_SEED;
    reg [31:0] prng_state       = DEFAULT_PRNG_SEED;

    reg [63:0] result_lo_reg    = PING_MAGIC_100X;
    reg [63:0] result_hi_reg    = 64'd0;
    reg [63:0] cycle_count_reg  = 64'd0;
    reg [63:0] qr_digest_lo     = 64'd0;
    reg [63:0] qr_digest_hi     = 64'd0;

    // Single-vector host-driven command registers
    reg        sv_fnv_valid     = 1'b0;
    reg [7:0]  sv_fnv_byte      = 8'd0;
    reg        sv_fnv_last      = 1'b0;

    reg        sv_rfc_valid     = 1'b0;
    reg        sv_rfc_first     = 1'b0;
    reg        sv_rfc_last      = 1'b0;
    reg        sv_rfc_odd_tail  = 1'b0;
    reg        sv_rfc_empty     = 1'b0;
    reg [7:0]  sv_rfc_hi        = 8'd0;
    reg [7:0]  sv_rfc_lo        = 8'd0;
    reg        rfc_has_hi       = 1'b0;
    reg        rfc_is_first     = 1'b1;
    reg [7:0]  rfc_hi_buf       = 8'd0;

    reg        sv_k1_valid      = 1'b0;
    reg [7:0]  sv_k1_byte       = 8'd0;
    reg        sv_k1_last       = 1'b0;

    reg        sv_qr_valid      = 1'b0;
    reg [31:0] sv_qr_a          = 32'd0;
    reg [31:0] sv_qr_b          = 32'd0;
    reg [31:0] sv_qr_c          = 32'd0;
    reg [31:0] sv_qr_d          = 32'd0;

    // Combinational burst feed wires
    wire burst_active = (burst_state != B_IDLE);
    wire burst_feed   = (burst_state == B_FEED);
    wire burst_is_last = burst_feed && (burst_rem == 24'd1);

    // Kernel 0: FNV-1a inputs
    wire       fnv_in_valid = burst_feed ? (burst_kernel == 2'd0) : sv_fnv_valid;
    wire [7:0] fnv_in_byte  = burst_feed ? prng_state[7:0]        : sv_fnv_byte;
    wire       fnv_in_last  = burst_feed ? burst_is_last          : sv_fnv_last;

    // Kernel 1: RFC 1071 inputs (2 bytes/beat in burst mode)
    wire       rfc_in_valid    = burst_feed ? (burst_kernel == 2'd1) : sv_rfc_valid;
    wire       rfc_in_first    = burst_feed ? burst_first_beat       : sv_rfc_first;
    wire       rfc_in_last     = burst_feed ? burst_is_last          : sv_rfc_last;
    wire       rfc_in_odd_tail = burst_feed ? 1'b0                   : sv_rfc_odd_tail;
    wire       rfc_in_empty    = burst_feed ? 1'b0                   : sv_rfc_empty;
    wire [7:0] rfc_in_byte_hi  = burst_feed ? prng_state[15:8]       : sv_rfc_hi;
    wire [7:0] rfc_in_byte_lo  = burst_feed ? prng_state[7:0]        : sv_rfc_lo;

    // Kernel 2: K1 RESP byte-class scanner inputs
    wire       k1_in_valid = burst_feed ? (burst_kernel == 2'd2) : sv_k1_valid;
    wire [7:0] k1_in_byte  = burst_feed ? prng_state[7:0]        : sv_k1_byte;
    wire       k1_in_last  = burst_feed ? burst_is_last          : sv_k1_last;

    // Kernel 3: ChaCha20 QR inputs (16 bytes/beat in burst mode)
    wire        qr_in_valid = burst_feed ? (burst_kernel == 2'd3) : sv_qr_valid;
    wire        qr_in_last  = burst_feed ? burst_is_last          : sv_qr_valid;
    wire [31:0] qr_in_a     = burst_feed ? prng_state                                       : sv_qr_a;
    wire [31:0] qr_in_b     = burst_feed ? (prng_state ^ 32'h9E37_79B9)                     : sv_qr_b;
    wire [31:0] qr_in_c     = burst_feed ? ({prng_state[15:0], prng_state[31:16]} ^ 32'h6170_7865) : sv_qr_c;
    wire [31:0] qr_in_d     = burst_feed ? (prng_state + 32'h3320_646E)                     : sv_qr_d;

    // ------------------------------------------------------------------------
    // Instantiate ALL 4 Verified Hardware Kernels (`clk_25mhz` domain)
    // ------------------------------------------------------------------------
    wire        fnv_out_valid;
    wire [63:0] fnv_out_val;
    wire        fnv_out_last;
    wire [63:0] fnv_meta_spec_lo;
    wire [63:0] fnv_meta_ssa_lo;
    wire [31:0] fnv_meta_lat;
    wire [31:0] fnv_meta_ii;

    noble_fnv1a_hash_u8 u_fnv1a (
        .clk                 (sys_clk),
        .rst_n               (kernel_rst_n),
        .in_valid            (fnv_in_valid),
        .in_byte             (fnv_in_byte),
        .in_last             (fnv_in_last),
        .in_stall            (1'b0),
        .out_valid           (fnv_out_valid),
        .out_val             (fnv_out_val),
        .out_last            (fnv_out_last),
        .meta_spec_id_lo     (fnv_meta_spec_lo),
        .meta_ssa_blake3_lo  (fnv_meta_ssa_lo),
        .meta_latency_cycles (fnv_meta_lat),
        .meta_ii_cycles      (fnv_meta_ii)
    );

    wire        rfc_out_valid;
    wire [63:0] rfc_out_val;
    wire        rfc_out_last;
    wire [63:0] rfc_meta_spec_lo;
    wire [63:0] rfc_meta_ssa_lo;
    wire [31:0] rfc_meta_lat;
    wire [31:0] rfc_meta_ii;

    noble_rfc1071_cksum_u8 u_rfc1071 (
        .clk                 (sys_clk),
        .rst_n               (kernel_rst_n),
        .in_valid            (rfc_in_valid),
        .in_first            (rfc_in_first),
        .in_last             (rfc_in_last),
        .in_odd_tail         (rfc_in_odd_tail),
        .in_empty            (rfc_in_empty),
        .in_byte_hi          (rfc_in_byte_hi),
        .in_byte_lo          (rfc_in_byte_lo),
        .in_init_sum         (64'd0),
        .out_valid           (rfc_out_valid),
        .out_val             (rfc_out_val),
        .out_last            (rfc_out_last),
        .meta_spec_id_lo     (rfc_meta_spec_lo),
        .meta_ssa_blake3_lo  (rfc_meta_ssa_lo),
        .meta_latency_cycles (rfc_meta_lat),
        .meta_ii_cycles      (rfc_meta_ii)
    );

    wire        k1_s_tready;
    wire        k1_out_valid;
    wire [63:0] k1_out_val;
    wire        k1_out_last;

    noble_k1_axi_stream u_k1 (
        .clk           (sys_clk),
        .rst_n         (kernel_rst_n),
        .s_axis_tvalid (k1_in_valid),
        .s_axis_tready (k1_s_tready),
        .s_axis_tdata  (k1_in_byte),
        .s_axis_tlast  (k1_in_last),
        .m_axis_tvalid (k1_out_valid),
        .m_axis_tready (1'b1),
        .m_axis_tdata  (k1_out_val),
        .m_axis_tlast  (k1_out_last)
    );

    wire        qr_out_valid;
    wire        qr_out_last;
    wire [31:0] qr_out_a;
    wire [31:0] qr_out_b;
    wire [31:0] qr_out_c;
    wire [31:0] qr_out_d;

    noble_chacha20_qr_rtl u_chacha20_qr (
        .clk       (sys_clk),
        .rst_n     (kernel_rst_n),
        .in_valid  (qr_in_valid),
        .in_last   (qr_in_last),
        .in_a      (qr_in_a),
        .in_b      (qr_in_b),
        .in_c      (qr_in_c),
        .in_d      (qr_in_d),
        .out_valid (qr_out_valid),
        .out_last  (qr_out_last),
        .out_a     (qr_out_a),
        .out_b     (qr_out_b),
        .out_c     (qr_out_c),
        .out_d     (qr_out_d)
    );

    // Next folded 128-bit digest for ChaCha20 QR burst mode
    wire [63:0] qr_next_lo = {qr_digest_lo[62:0], qr_digest_lo[63]} ^ {qr_out_a, qr_out_b};
    wire [63:0] qr_next_hi = {qr_digest_hi[62:0], qr_digest_hi[63]} ^ {qr_out_c, qr_out_d};

    // Status word + free-running 64-bit cycle counter + LED heartbeat
    wire [63:0] status_word = {
        32'h4E42_3130,
        16'd0,
        8'd0,
        last_kernel_id,
        2'b00,
        burst_active,
        burst_done
    };

    reg [63:0] free_cyc_cnt = 64'd0;
    reg [7:0]  led_reg      = 8'h01;
    assign led = {led_reg[7:2], led_reg[1] ^ ext_clk_hb, led_reg[0] ^ free_cyc_cnt[23]};

    // ------------------------------------------------------------------------
    // Main `sys_clk` Controller & Exact 64-Bit Cycle Counter
    // ------------------------------------------------------------------------
    always @(posedge sys_clk) begin
        free_cyc_cnt <= free_cyc_cnt + 64'd1;

        if (!kernel_rst_n) begin
            burst_state      <= B_IDLE;
            burst_kernel     <= 2'd0;
            burst_rem        <= 24'd0;
            burst_first_beat <= 1'b0;
            burst_cyc        <= 64'd0;
            burst_done       <= 1'b0;
            qr_digest_lo     <= 64'd0;
            qr_digest_hi     <= 64'd0;
            sv_fnv_valid     <= 1'b0;
            sv_fnv_byte      <= 8'd0;
            sv_fnv_last      <= 1'b0;
            sv_rfc_valid     <= 1'b0;
            sv_rfc_first     <= 1'b0;
            sv_rfc_last      <= 1'b0;
            sv_rfc_odd_tail  <= 1'b0;
            sv_rfc_empty     <= 1'b0;
            sv_rfc_hi        <= 8'd0;
            sv_rfc_lo        <= 8'd0;
            rfc_has_hi       <= 1'b0;
            rfc_is_first     <= 1'b1;
            rfc_hi_buf       <= 8'd0;
            sv_k1_valid      <= 1'b0;
            sv_k1_byte       <= 8'd0;
            sv_k1_last       <= 1'b0;
            sv_qr_valid      <= 1'b0;
            led_reg          <= 8'h01;
        end else begin
            // Default single-cycle host strobes low
            sv_fnv_valid    <= 1'b0;
            sv_fnv_last     <= 1'b0;
            sv_rfc_valid    <= 1'b0;
            sv_rfc_first    <= 1'b0;
            sv_rfc_last     <= 1'b0;
            sv_rfc_odd_tail <= 1'b0;
            sv_rfc_empty    <= 1'b0;
            sv_k1_valid     <= 1'b0;
            sv_k1_last      <= 1'b0;
            sv_qr_valid     <= 1'b0;

            // ----------------------------------------------------------------
            // Burst Engine Stepping & Exact Cycle Counter
            // ----------------------------------------------------------------
            if (burst_active) begin
                // ChaCha20 QR streaming digest runs across BOTH B_FEED & B_DRAIN
                if (burst_kernel == 2'd3 && qr_out_valid) begin
                    qr_digest_lo <= qr_next_lo;
                    qr_digest_hi <= qr_next_hi;
                end

                if (burst_state == B_FEED) begin
                    burst_cyc        <= burst_cyc + 64'd1;
                    burst_first_beat <= 1'b0;
                    prng_state       <= xorshift32_next(prng_state);
                    if (burst_rem == 24'd1) begin
                        burst_rem   <= 24'd0;
                        burst_state <= B_DRAIN;
                    end else begin
                        burst_rem   <= burst_rem - 24'd1;
                    end
                end else begin
                    // B_DRAIN: watch active kernel's out_valid && out_last
                    case (burst_kernel)
                        2'd0: begin
                            if (fnv_out_valid && fnv_out_last) begin
                                result_lo_reg   <= fnv_out_val;
                                result_hi_reg   <= 64'd0;
                                cycle_count_reg <= burst_cyc;
                                burst_done      <= 1'b1;
                                burst_state     <= B_IDLE;
                                led_reg         <= fnv_out_val[7:0];
                            end else begin
                                burst_cyc <= burst_cyc + 64'd1;
                            end
                        end
                        2'd1: begin
                            if (rfc_out_valid && rfc_out_last) begin
                                result_lo_reg   <= {48'd0, rfc_out_val[15:0]};
                                result_hi_reg   <= 64'd0;
                                cycle_count_reg <= burst_cyc;
                                burst_done      <= 1'b1;
                                burst_state     <= B_IDLE;
                                led_reg         <= rfc_out_val[7:0];
                            end else begin
                                burst_cyc <= burst_cyc + 64'd1;
                            end
                        end
                        2'd2: begin
                            if (k1_out_valid && k1_out_last) begin
                                result_lo_reg   <= k1_out_val;
                                result_hi_reg   <= 64'd0;
                                cycle_count_reg <= burst_cyc;
                                burst_done      <= 1'b1;
                                burst_state     <= B_IDLE;
                                led_reg         <= k1_out_val[7:0];
                            end else begin
                                burst_cyc <= burst_cyc + 64'd1;
                            end
                        end
                        2'd3: begin
                            if (qr_out_valid && qr_out_last) begin
                                result_lo_reg   <= qr_next_lo;
                                result_hi_reg   <= qr_next_hi;
                                cycle_count_reg <= burst_cyc;
                                burst_done      <= 1'b1;
                                burst_state     <= B_IDLE;
                                led_reg         <= qr_next_lo[7:0];
                            end else begin
                                burst_cyc <= burst_cyc + 64'd1;
                            end
                        end
                    endcase
                end
            end else begin
                // Single-vector mode output capture
                if (fnv_out_valid) begin
                    result_lo_reg <= fnv_out_val;
                    result_hi_reg <= 64'd0;
                    led_reg       <= fnv_out_val[7:0];
                end else if (rfc_out_valid) begin
                    result_lo_reg <= {48'd0, rfc_out_val[15:0]};
                    result_hi_reg <= 64'd0;
                    led_reg       <= rfc_out_val[7:0];
                end else if (k1_out_valid) begin
                    result_lo_reg <= k1_out_val;
                    result_hi_reg <= 64'd0;
                    led_reg       <= k1_out_val[7:0];
                end else if (qr_out_valid) begin
                    result_lo_reg <= {qr_out_a, qr_out_b};
                    result_hi_reg <= {qr_out_c, qr_out_d};
                    led_reg       <= qr_out_a[7:0];
                end
            end

            // ----------------------------------------------------------------
            // Host ER1 Command Dispatch (Single-Cycle `cmd_strobe`)
            // ----------------------------------------------------------------
            if (cmd_strobe) begin
                case (cmd_byte)
                    8'h00: begin
                        result_lo_reg    <= PING_MAGIC_100X;
                        er2_capture_data <= PING_MAGIC_100X;
                        led_reg          <= 8'hA5;
                    end
                    8'h01: begin
                        case (cmd_arg[3:0])
                            4'd0:    er2_capture_data <= result_lo_reg;
                            4'd1:    er2_capture_data <= result_hi_reg;
                            4'd2:    er2_capture_data <= cycle_count_reg;
                            4'd3:    er2_capture_data <= status_word;
                            4'd5:    er2_capture_data <= free_cyc_cnt;
                            default: er2_capture_data <= PING_MAGIC_100X;
                        endcase
                    end
                    8'h02: begin
                        // Handled by soft_rst_cnt above
                    end
                    // --- Kernel 0: FNV-1a single-vector ---
                    8'h10: begin
                        sv_fnv_valid   <= 1'b1;
                        sv_fnv_byte    <= cmd_arg[7:0];
                        sv_fnv_last    <= 1'b0;
                        last_kernel_id <= 4'd0;
                    end
                    8'h11: begin
                        sv_fnv_valid   <= 1'b1;
                        sv_fnv_byte    <= cmd_arg[7:0];
                        sv_fnv_last    <= 1'b1;
                        last_kernel_id <= 4'd0;
                    end
                    8'h12: begin
                        result_lo_reg  <= FNV1A_OFFSET_BASIS;
                        result_hi_reg  <= 64'd0;
                        last_kernel_id <= 4'd0;
                    end
                    // --- Kernel 1: RFC 1071 single-vector ---
                    8'h20: begin
                        rfc_has_hi     <= 1'b0;
                        rfc_is_first   <= 1'b1;
                        last_kernel_id <= 4'd1;
                    end
                    8'h21: begin
                        if (!rfc_has_hi) begin
                            rfc_hi_buf <= cmd_arg[7:0];
                            rfc_has_hi <= 1'b1;
                        end else begin
                            sv_rfc_valid    <= 1'b1;
                            sv_rfc_first    <= rfc_is_first;
                            sv_rfc_last     <= 1'b0;
                            sv_rfc_odd_tail <= 1'b0;
                            sv_rfc_empty    <= 1'b0;
                            sv_rfc_hi       <= rfc_hi_buf;
                            sv_rfc_lo       <= cmd_arg[7:0];
                            rfc_has_hi      <= 1'b0;
                            rfc_is_first    <= 1'b0;
                        end
                        last_kernel_id <= 4'd1;
                    end
                    8'h22: begin
                        sv_rfc_valid <= 1'b1;
                        sv_rfc_first <= rfc_is_first;
                        sv_rfc_last  <= 1'b1;
                        sv_rfc_empty <= 1'b0;
                        if (!rfc_has_hi) begin
                            sv_rfc_hi       <= cmd_arg[7:0];
                            sv_rfc_lo       <= 8'd0;
                            sv_rfc_odd_tail <= 1'b1;
                        end else begin
                            sv_rfc_hi       <= rfc_hi_buf;
                            sv_rfc_lo       <= cmd_arg[7:0];
                            sv_rfc_odd_tail <= 1'b0;
                        end
                        rfc_has_hi     <= 1'b0;
                        rfc_is_first   <= 1'b1;
                        last_kernel_id <= 4'd1;
                    end
                    8'h23: begin
                        sv_rfc_valid    <= 1'b1;
                        sv_rfc_first    <= 1'b1;
                        sv_rfc_last     <= 1'b1;
                        sv_rfc_odd_tail <= 1'b0;
                        sv_rfc_empty    <= 1'b1;
                        sv_rfc_hi       <= 8'd0;
                        sv_rfc_lo       <= 8'd0;
                        rfc_has_hi      <= 1'b0;
                        rfc_is_first    <= 1'b1;
                        last_kernel_id  <= 4'd1;
                    end
                    // --- Kernel 2: K1 byte-class scanner single-vector ---
                    8'h30: begin
                        sv_k1_valid    <= 1'b1;
                        sv_k1_byte     <= cmd_arg[7:0];
                        sv_k1_last     <= 1'b0;
                        last_kernel_id <= 4'd2;
                    end
                    8'h31: begin
                        sv_k1_valid    <= 1'b1;
                        sv_k1_byte     <= cmd_arg[7:0];
                        sv_k1_last     <= 1'b1;
                        last_kernel_id <= 4'd2;
                    end
                    8'h32: begin
                        result_lo_reg  <= 64'd0;
                        result_hi_reg  <= 64'd0;
                        last_kernel_id <= 4'd2;
                    end
                    // --- Kernel 3: ChaCha20 QR single-vector (128-bit load + fire) ---
                    8'h40: sv_qr_a[15:0]  <= cmd_arg[15:0];
                    8'h41: sv_qr_a[31:16] <= cmd_arg[15:0];
                    8'h42: sv_qr_b[15:0]  <= cmd_arg[15:0];
                    8'h43: sv_qr_b[31:16] <= cmd_arg[15:0];
                    8'h44: sv_qr_c[15:0]  <= cmd_arg[15:0];
                    8'h45: sv_qr_c[31:16] <= cmd_arg[15:0];
                    8'h46: sv_qr_d[15:0]  <= cmd_arg[15:0];
                    8'h47: begin
                        sv_qr_d[31:16] <= cmd_arg[15:0];
                        sv_qr_valid    <= 1'b1;
                        last_kernel_id <= 4'd3;
                    end
                    // --- Burst PRNG Seed Configuration ---
                    8'h50: seed_reg[15:0]  <= cmd_arg[15:0];
                    8'h51: seed_reg[31:16] <= cmd_arg[15:0];
                    // --- Start 25 MHz Hardware Burst (0x60..0x63) ---
                    8'h60, 8'h61, 8'h62, 8'h63: begin
                        if (!burst_active && cmd_arg != 24'd0) begin
                            burst_kernel     <= cmd_byte[1:0];
                            burst_rem        <= cmd_arg;
                            burst_first_beat <= 1'b1;
                            burst_cyc        <= 64'd0;
                            burst_done       <= 1'b0;
                            burst_state      <= B_FEED;
                            qr_digest_lo     <= 64'd0;
                            qr_digest_hi     <= 64'd0;
                            prng_state       <= (seed_reg == 32'd0) ? DEFAULT_PRNG_SEED : seed_reg;
                            last_kernel_id   <= {2'b00, cmd_byte[1:0]};
                        end
                    end
                    default: begin end
                endcase
            end
        end
    end
endmodule

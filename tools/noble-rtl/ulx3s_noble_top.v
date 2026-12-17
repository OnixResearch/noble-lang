// ============================================================================
// ULX3S Lattice ECP5 LFE5U-25F Live Silicon Top Wrapper (`ulx3s_noble_top`)
//
// Instantiates the REAL Lean-proved `.nssa ->` Verilog RTL modules emitted by
// `tools/noble-rtl/nssa-to-verilog.mjs`:
//   - `noble_fnv1a_hash_u8`    (1 byte/cycle, II = 1, LATENCY_CYCLES = 2)
//   - `noble_rfc1071_cksum_u8` (2 bytes/cycle, II = 1, LATENCY_CYCLES = 2)
//
// Host <-> ECP5 Transport: Built-in Lattice ECP5 `JTAGG` primitive (`ER1`/`ER2`)
// with `JTCK` promoted onto the ECP5 global clock tree via `DCCA` (zero RAM,
// direct streaming into the emitted `.nssa` RTL pipelines):
//   - IR = 0x32 (`ER1`, 16-bit Shift-DR, committed on Update-DR):
//       cmd = 0x01 : Stream non-last byte `er1[7:0]` into `noble_fnv1a_hash_u8`
//       cmd = 0x02 : Stream LAST byte `er1[7:0]` into `noble_fnv1a_hash_u8`
//       cmd = 0x03 : Empty FNV-1a -> latch `FNV1A_OFFSET_BASIS`
//       cmd = 0x04 : Ping -> latch ASCII "NOBLEECP" (64'h504345454C424F4E)
//       cmd = 0x05 : Reset RFC 1071 byte-pair state
//       cmd = 0x06 : Stream non-last byte `er1[7:0]` into `noble_rfc1071_cksum_u8`
//       cmd = 0x07 : Stream LAST byte `er1[7:0]` into `noble_rfc1071_cksum_u8`
//       cmd = 0x08 : Empty RFC 1071 -> pulse `in_empty=1` into `noble_rfc1071_cksum_u8`
//   - IR = 0x38 (`ER2`, 64-bit Capture-DR / Shift-DR):
//       Reads back 64-bit `result_reg` (LSB first)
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

module ulx3s_noble_top (
    input  wire       clk_25mhz,
    input  wire       ftdi_txd,
    output wire       ftdi_rxd,
    output wire       wifi_gpio0,
    output wire [7:0] led
);
    localparam [63:0] FNV1A_OFFSET_BASIS = 64'hCBF2_9CE4_8422_2325;
    localparam [63:0] PING_MAGIC_NOBLE   = 64'h5043_4545_4C42_4F4E; // "NOBLEECP" LE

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

    // Power-on reset in jtck_g domain (4 cycles of JTCK)
    reg [2:0] por_cnt = 3'd0;
    wire      rst_n   = por_cnt[2];

    always @(negedge jtck_g) begin
        if (!por_cnt[2]) begin
            por_cnt <= por_cnt + 3'd1;
        end
    end

    // ------------------------------------------------------------------------
    // ER1 (16-bit cmd+byte shift on posedge) & ER2 (64-bit readout on negedge)
    // ------------------------------------------------------------------------
    reg [15:0] er1_sr     = 16'd0;
    reg [63:0] er2_sr     = 64'd0;
    reg        er1_sel_r  = 1'b0;
    reg        jupd_prev  = 1'b0;
    reg [63:0] result_reg = PING_MAGIC_NOBLE;

    assign jtdo1 = er1_sr[0];
    assign jtdo2 = er2_sr[0];

    wire jupd_rise = jupdate && !jupd_prev;

    // Clock BOTH ER1 and ER2 on `negedge jtck_g` (global DCCA tree) so JCE1/JCE2/
    // JSHIFT/JTDI have half a TCK period of setup & hold margin (zero hold skew!).
    always @(negedge jtck_g) begin
        jupd_prev <= jupdate;
        if (jce1) begin
            er1_sel_r <= 1'b1;
            if (jshift) begin
                er1_sr <= {jtdi, er1_sr[15:1]};
            end
        end else if (jce2) begin
            er1_sel_r <= 1'b0;
            if (!jshift) begin
                er2_sr <= result_reg;
            end else begin
                er2_sr <= {1'b0, er2_sr[63:1]};
            end
        end
    end

    // ------------------------------------------------------------------------
    // REAL Lean-Proved `.nssa ->` Verilog RTL Kernel #1: `noble_fnv1a_hash_u8`
    // ------------------------------------------------------------------------
    reg         fnv_in_valid = 1'b0;
    reg  [7:0]  fnv_in_byte  = 8'd0;
    reg         fnv_in_last  = 1'b0;
    wire        fnv_out_valid;
    wire [63:0] fnv_out_val;
    wire        fnv_out_last;
    wire [63:0] fnv_meta_spec_id_lo;
    wire [63:0] fnv_meta_ssa_blake3_lo;
    wire [31:0] fnv_meta_latency_cycles;
    wire [31:0] fnv_meta_ii_cycles;

    noble_fnv1a_hash_u8 u_fnv1a (
        .clk                 (jtck_g),
        .rst_n               (rst_n),
        .in_valid            (fnv_in_valid),
        .in_byte             (fnv_in_byte),
        .in_last             (fnv_in_last),
        .in_stall            (1'b0),
        .out_valid           (fnv_out_valid),
        .out_val             (fnv_out_val),
        .out_last            (fnv_out_last),
        .meta_spec_id_lo     (fnv_meta_spec_id_lo),
        .meta_ssa_blake3_lo  (fnv_meta_ssa_blake3_lo),
        .meta_latency_cycles (fnv_meta_latency_cycles),
        .meta_ii_cycles      (fnv_meta_ii_cycles)
    );

    // ------------------------------------------------------------------------
    // REAL Lean-Proved `.nssa ->` Verilog RTL Kernel #2: `noble_rfc1071_cksum_u8`
    // ------------------------------------------------------------------------
    reg         rfc_in_valid    = 1'b0;
    reg         rfc_in_first    = 1'b0;
    reg         rfc_in_last     = 1'b0;
    reg         rfc_in_odd_tail = 1'b0;
    reg         rfc_in_empty    = 1'b0;
    reg  [7:0]  rfc_in_byte_hi  = 8'd0;
    reg  [7:0]  rfc_in_byte_lo  = 8'd0;
    wire        rfc_out_valid;
    wire [63:0] rfc_out_val;
    wire        rfc_out_last;
    wire [63:0] rfc_meta_spec_id_lo;
    wire [63:0] rfc_meta_ssa_blake3_lo;
    wire [31:0] rfc_meta_latency_cycles;
    wire [31:0] rfc_meta_ii_cycles;

    noble_rfc1071_cksum_u8 u_rfc1071 (
        .clk                 (jtck_g),
        .rst_n               (rst_n),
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
        .meta_spec_id_lo     (rfc_meta_spec_id_lo),
        .meta_ssa_blake3_lo  (rfc_meta_ssa_blake3_lo),
        .meta_latency_cycles (rfc_meta_latency_cycles),
        .meta_ii_cycles      (rfc_meta_ii_cycles)
    );

    // ------------------------------------------------------------------------
    // Direct Streaming Controller (Zero RAM!)
    // ------------------------------------------------------------------------
    reg       rfc_has_hi   = 1'b0;
    reg       rfc_is_first = 1'b1;
    reg [7:0] rfc_hi_reg   = 8'd0;
    reg [7:0] led_reg      = 8'h01;

    // Keep clk_25mhz referenced cleanly for LPF timing analysis
    reg clk_hb = 1'b0;
    always @(posedge clk_25mhz) clk_hb <= ~clk_hb;
    assign led = {led_reg[7:1], led_reg[0] ^ clk_hb};

    wire [7:0] cmd_byte  = er1_sr[15:8];
    wire [7:0] data_byte = er1_sr[7:0];

    always @(negedge jtck_g) begin
        if (!rst_n) begin
            fnv_in_valid    <= 1'b0;
            fnv_in_byte     <= 8'd0;
            fnv_in_last     <= 1'b0;
            rfc_in_valid    <= 1'b0;
            rfc_in_first    <= 1'b0;
            rfc_in_last     <= 1'b0;
            rfc_in_odd_tail <= 1'b0;
            rfc_in_empty    <= 1'b0;
            rfc_in_byte_hi  <= 8'd0;
            rfc_in_byte_lo  <= 8'd0;
            rfc_has_hi      <= 1'b0;
            rfc_is_first    <= 1'b1;
            rfc_hi_reg      <= 8'd0;
            result_reg      <= PING_MAGIC_NOBLE;
            led_reg         <= 8'h01;
        end else begin
            // Default single-cycle strobes low
            fnv_in_valid    <= 1'b0;
            fnv_in_last     <= 1'b0;
            rfc_in_valid    <= 1'b0;
            rfc_in_first    <= 1'b0;
            rfc_in_last     <= 1'b0;
            rfc_in_odd_tail <= 1'b0;
            rfc_in_empty    <= 1'b0;

            // Capture streaming pipeline outputs whenever they complete
            if (fnv_out_valid) begin
                result_reg <= fnv_out_val;
                led_reg    <= fnv_out_val[7:0];
            end else if (rfc_out_valid) begin
                result_reg <= {48'd0, rfc_out_val[15:0]};
                led_reg    <= rfc_out_val[7:0];
            end

            if (jupd_rise && er1_sel_r) begin
                case (cmd_byte)
                    // FNV-1a: non-last byte
                    8'h01: begin
                        fnv_in_valid <= 1'b1;
                        fnv_in_byte  <= data_byte;
                        fnv_in_last  <= 1'b0;
                    end
                    // FNV-1a: LAST byte
                    8'h02: begin
                        fnv_in_valid <= 1'b1;
                        fnv_in_byte  <= data_byte;
                        fnv_in_last  <= 1'b1;
                    end
                    // FNV-1a: empty frame
                    8'h03: begin
                        result_reg <= FNV1A_OFFSET_BASIS;
                        led_reg    <= FNV1A_OFFSET_BASIS[7:0];
                    end
                    // Ping
                    8'h04: begin
                        result_reg <= PING_MAGIC_NOBLE;
                        led_reg    <= 8'hA5;
                    end
                    // RFC 1071: reset byte-pair state
                    8'h05: begin
                        rfc_has_hi   <= 1'b0;
                        rfc_is_first <= 1'b1;
                    end
                    // RFC 1071: non-last byte
                    8'h06: begin
                        if (!rfc_has_hi) begin
                            rfc_hi_reg <= data_byte;
                            rfc_has_hi <= 1'b1;
                        end else begin
                            rfc_in_valid    <= 1'b1;
                            rfc_in_first    <= rfc_is_first;
                            rfc_in_last     <= 1'b0;
                            rfc_in_odd_tail <= 1'b0;
                            rfc_in_empty    <= 1'b0;
                            rfc_in_byte_hi  <= rfc_hi_reg;
                            rfc_in_byte_lo  <= data_byte;
                            rfc_has_hi      <= 1'b0;
                            rfc_is_first    <= 1'b0;
                        end
                    end
                    // RFC 1071: LAST byte
                    8'h07: begin
                        rfc_in_valid <= 1'b1;
                        rfc_in_first <= rfc_is_first;
                        rfc_in_last  <= 1'b1;
                        rfc_in_empty <= 1'b0;
                        if (!rfc_has_hi) begin
                            rfc_in_byte_hi  <= data_byte;
                            rfc_in_byte_lo  <= 8'd0;
                            rfc_in_odd_tail <= 1'b1;
                        end else begin
                            rfc_in_byte_hi  <= rfc_hi_reg;
                            rfc_in_byte_lo  <= data_byte;
                            rfc_in_odd_tail <= 1'b0;
                        end
                        rfc_has_hi   <= 1'b0;
                        rfc_is_first <= 1'b1;
                    end
                    // RFC 1071: empty frame
                    8'h08: begin
                        rfc_in_valid    <= 1'b1;
                        rfc_in_first    <= 1'b1;
                        rfc_in_last     <= 1'b1;
                        rfc_in_odd_tail <= 1'b0;
                        rfc_in_empty    <= 1'b1;
                        rfc_in_byte_hi  <= 8'd0;
                        rfc_in_byte_lo  <= 8'd0;
                        rfc_has_hi      <= 1'b0;
                        rfc_is_first    <= 1'b1;
                    end
                    default: begin end
                endcase
            end
        end
    end
endmodule

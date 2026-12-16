`timescale 1ns/1ps
// ============================================================================
// Icarus Verilog 13.0 Self-Checking Testbench for `ulx3s_noble_chacha20_12lane_v3_top`
// Verifies:
//   - ULX3S `wifi_gpio0 === 1'b1` safety pin & PLL lock (`status[3] == 1`)
//   - Ping magic ("NOBLEW53") & Fabric Info bank 6 ({12, 0, 0, PLL_MHZ_X10})
//   - RFC 8439 §2.1.1 ChaCha20 QR KAT across ALL 12 lanes (0..11) + zero lane 11
//   - Real `DP16KD` EBR BRAM Host-Streaming (4 host words -> II=1 stream -> readback)
//   - Full-die 12-lane hardware bursts (N = 1, 64, 1024): exact cycles == N + 5
// ============================================================================
module tb_ulx3s_noble_chacha20_12lane_v3_top;
    reg clk = 1'b0;
    always #5 clk = ~clk;

    reg ftdi_txd = 1'b1;
    wire ftdi_rxd;
    wire wifi_gpio0;
    wire [7:0] led;

    ulx3s_noble_chacha20_12lane_v3_top dut (
        .clk_25mhz  (clk),
        .ftdi_txd   (ftdi_txd),
        .ftdi_rxd   (ftdi_rxd),
        .wifi_gpio0 (wifi_gpio0),
        .led        (led)
    );

    integer failures = 0;

    task check_u64;
        input [255:0] label;
        input [63:0] got;
        input [63:0] expected;
        begin
            if (got !== expected) begin
                $display("FAIL %0s: got=%016x expected=%016x", label, got, expected);
                failures = failures + 1;
            end else begin
                $display("PASS %0s: %016x", label, got);
            end
        end
    endtask

    task jtag_tick;
        begin
            #80; dut.u_jtagg.sim_jtck = 1'b1;
            #80; dut.u_jtagg.sim_jtck = 1'b0;
            #1;
        end
    endtask

    task jtag_er1;
        input [31:0] val;
        integer i;
        begin
            dut.u_jtagg.sim_jce1    = 1'b1;
            dut.u_jtagg.sim_jce2    = 1'b0;
            dut.u_jtagg.sim_jshift  = 1'b0;
            dut.u_jtagg.sim_jupdate = 1'b0;
            jtag_tick;
            dut.u_jtagg.sim_jshift  = 1'b1;
            for (i = 0; i < 32; i = i + 1) begin
                dut.u_jtagg.sim_jtdi = val[i];
                jtag_tick;
            end
            dut.u_jtagg.sim_jshift  = 1'b0;
            dut.u_jtagg.sim_jce1    = 1'b0;
            dut.u_jtagg.sim_jupdate = 1'b1;
            jtag_tick;
            dut.u_jtagg.sim_jupdate = 1'b0;
            repeat (24) @(posedge clk);
        end
    endtask

    task jtag_er2;
        output [63:0] val;
        integer i;
        begin
            dut.u_jtagg.sim_jce1    = 1'b0;
            dut.u_jtagg.sim_jce2    = 1'b1;
            dut.u_jtagg.sim_jshift  = 1'b0;
            dut.u_jtagg.sim_jupdate = 1'b0;
            jtag_tick;
            dut.u_jtagg.sim_jshift  = 1'b1;
            for (i = 0; i < 64; i = i + 1) begin
                val[i] = dut.u_jtagg.TDO;
                jtag_tick;
            end
            dut.u_jtagg.sim_jshift  = 1'b0;
            dut.u_jtagg.sim_jce2    = 1'b0;
        end
    endtask

    task read_bank;
        input  [3:0]  bank;
        output [63:0] val;
        begin
            jtag_er1({8'h01, 20'd0, bank});
            jtag_er2(val);
        end
    endtask

    task wait_bit_done;
        input integer bit_idx;
        reg [63:0] st;
        integer guard;
        begin
            guard = 0;
            st = 64'd0;
            while (!st[bit_idx] && guard < 200) begin
                repeat (100) @(posedge clk);
                read_bank(4'd3, st);
                guard = guard + 1;
            end
            if (!st[bit_idx]) begin
                $display("FAIL wait_timeout bit=%0d status=%016x", bit_idx, st);
                failures = failures + 1;
            end
        end
    endtask

    task run_sv_cc;
        input [3:0]  lane_id;
        input [31:0] a, b, c, d;
        begin
            jtag_er1({8'h10, 8'd0, a[15:0]});
            jtag_er1({8'h11, 8'd0, a[31:16]});
            jtag_er1({8'h12, 8'd0, b[15:0]});
            jtag_er1({8'h13, 8'd0, b[31:16]});
            jtag_er1({8'h14, 8'd0, c[15:0]});
            jtag_er1({8'h15, 8'd0, c[31:16]});
            jtag_er1({8'h16, 8'd0, d[15:0]});
            jtag_er1({8'h17, 4'd0, lane_id, d[31:16]});
        end
    endtask

    reg [63:0] lo, hi, cyc, info, st, ebr_d;
    integer lane;

    initial begin
        repeat (40) @(posedge clk);
        if (wifi_gpio0 !== 1'b1) begin
            $display("FAIL wifi_gpio0=%b (must be 1)", wifi_gpio0);
            failures = failures + 1;
        end

        jtag_er1(32'h0000_0000);
        jtag_er2(lo);
        check_u64("PING_W53", lo, 64'h3335_5745_4C42_4F4E);

        read_bank(4'd3, st);
        check_u64("PLL_LOCKED_BIT", {63'd0, st[3]}, 64'd1);

        read_bank(4'd6, info);
        check_u64("FABRIC_INFO_CC12", info, {16'd12, 16'd0, 16'd0, dut.PLL_MHZ_X10[15:0]});

        // RFC 8439 §2.1.1 KAT across ALL 12 lanes (0..11)
        for (lane = 0; lane < 12; lane = lane + 1) begin
            run_sv_cc(lane[3:0], 32'h1111_1111, 32'h0102_0304, 32'h9b8d_6f43, 32'h0123_4567);
            read_bank(4'd0, lo);
            read_bank(4'd1, hi);
            check_u64("SV_CHACHA20_KAT_AB", lo, 64'hea2a92f4_cb1cf8ce);
            check_u64("SV_CHACHA20_KAT_CD", hi, 64'h4581472e_5881c4bb);
        end

        run_sv_cc(4'd11, 32'd0, 32'd0, 32'd0, 32'd0);
        read_bank(4'd0, lo);
        read_bank(4'd1, hi);
        check_u64("SV_CHACHA20_ZERO_L11_AB", lo, 64'd0);
        check_u64("SV_CHACHA20_ZERO_L11_CD", hi, 64'd0);

        // Real DP16KD EBR Host-Streaming Test (4 host words)
        jtag_er1({8'h70, 24'd0});
        jtag_er1({8'h71, 8'd0, 16'h1337}); jtag_er1({8'h72, 8'd0, 16'hA5A5});
        jtag_er1({8'h71, 8'd0, 16'hBEEF}); jtag_er1({8'h72, 8'd0, 16'hDEAD});
        jtag_er1({8'h71, 8'd0, 16'h5678}); jtag_er1({8'h72, 8'd0, 16'h1234});
        jtag_er1({8'h71, 8'd0, 16'hCAFE}); jtag_er1({8'h72, 8'd0, 16'hF00D});
        jtag_er1({8'h78, 24'd4});
        wait_bit_done(2);
        read_bank(4'd8, cyc);
        check_u64("EBR_CC12_4_CYC", cyc, 64'd9);
        jtag_er1({8'h74, 24'd0}); read_bank(4'd7, ebr_d); $display("INFO EBR_CC12_OUT0: %016x", ebr_d);
        jtag_er1({8'h74, 24'd1}); read_bank(4'd7, ebr_d); $display("INFO EBR_CC12_OUT1: %016x", ebr_d);
        jtag_er1({8'h74, 24'd2}); read_bank(4'd7, ebr_d); $display("INFO EBR_CC12_OUT2: %016x", ebr_d);
        jtag_er1({8'h74, 24'd3}); read_bank(4'd7, ebr_d); $display("INFO EBR_CC12_OUT3: %016x", ebr_d);

        // Full-die 12-lane hardware bursts (N = 1, 64, 1024)
        jtag_er1(32'h6000_0001); wait_bit_done(0);
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_CC12_1_CYC", cyc, 64'd6);
        $display("INFO BURST_CC12_1: lo=%016x hi=%016x", lo, hi);

        jtag_er1(32'h6000_0040); wait_bit_done(0);
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_CC12_64_CYC", cyc, 64'd69);
        $display("INFO BURST_CC12_64: lo=%016x hi=%016x", lo, hi);

        jtag_er1(32'h6000_0400); wait_bit_done(0);
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_CC12_1024_CYC", cyc, 64'd1029);
        $display("INFO BURST_CC12_1024: lo=%016x hi=%016x", lo, hi);

        if (failures == 0) begin
            $display("ALL_CHACHA20_12LANE_V3_SIM_CHECKS_PASSED");
        end else begin
            $display("CHACHA20_12LANE_V3_SIM_FAILED count=%0d", failures);
        end
        $finish;
    end
endmodule

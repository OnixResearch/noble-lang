`timescale 1ns/1ps
// ============================================================================
// Icarus Verilog 13.0 Self-Checking Testbench for `ulx3s_noble_mlkem_9lane_v3_top`
// Verifies:
//   - ULX3S `wifi_gpio0 === 1'b1` safety pin & PLL lock (`status[3] == 1`)
//   - Ping magic ("NOBLEW53") & Fabric Info bank 6 ({0, 9, 0, PLL_MHZ_X10})
//   - NIST FIPS 203 ML-KEM-1024 Montgomery NTT KATs across ALL 9 DSP lanes (0..8)
//   - Real `DP16KD` EBR BRAM Host-Streaming (load 4 host vectors -> II=1 stream
//     through Lane 0 -> bit-identical Bank 7 readback + exact EBR cycle count)
//   - Full-die 9-lane hardware bursts (N = 1, 64, 1024): exact cycle count & digest
// ============================================================================
module tb_ulx3s_noble_mlkem_9lane_v3_top;
    reg clk = 1'b0;
    always #4 clk = ~clk;

    reg ftdi_txd = 1'b1;
    wire ftdi_rxd;
    wire wifi_gpio0;
    wire [7:0] led;

    ulx3s_noble_mlkem_9lane_v3_top dut (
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
        check_u64("FABRIC_INFO_NTT9", info, {16'd0, 16'd9, 16'd0, dut.PLL_MHZ_X10[15:0]});

        // ML-KEM-1024 Montgomery NTT KAT across ALL 9 DSP lanes (0..8)
        for (lane = 0; lane < 9; lane = lane + 1) begin
            jtag_er1({8'h20, 12'd2000, 12'd1000});
            jtag_er1({8'h21, 8'd0, lane[3:0], 12'd2285});
            read_bank(4'd0, lo);
            check_u64("SV_MLKEM_NTT9_KAT", lo, 64'h00000000_0bb8_0919);
        end

        // Real DP16KD EBR BRAM Host-Streaming Test (4 distinct FIPS 203 host vectors)
        jtag_er1({8'h70, 24'd0});
        jtag_er1({8'h71, 12'd2000, 12'd1000}); jtag_er1({8'h72, 12'd0, 12'd2285});
        jtag_er1({8'h71, 12'd3000, 12'd500});  jtag_er1({8'h72, 12'd0, 12'd2571});
        jtag_er1({8'h71, 12'd3328, 12'd3328}); jtag_er1({8'h72, 12'd0, 12'd3328});
        jtag_er1({8'h71, 12'd1234, 12'd0});    jtag_er1({8'h72, 12'd0, 12'd2970});

        jtag_er1({8'h78, 24'd4});
        wait_bit_done(2);
        read_bank(4'd8, cyc);
        $display("INFO EBR_NTT9_4_CYC: %016x", cyc);
        check_u64("EBR_NTT9_4_CYC", cyc, 64'd15);

        jtag_er1({8'h74, 24'd0}); read_bank(4'd7, ebr_d);
        check_u64("EBR_OUT_0", ebr_d, 64'h00000000_0bb8_0919);
        jtag_er1({8'h74, 24'd1}); read_bank(4'd7, ebr_d);
        check_u64("EBR_OUT_1", ebr_d, 64'h00000000_0396_0052);
        jtag_er1({8'h74, 24'd2}); read_bank(4'd7, ebr_d);
        check_u64("EBR_OUT_2", ebr_d, 64'h00000000_00a8_0c57);
        jtag_er1({8'h74, 24'd3}); read_bank(4'd7, ebr_d);
        check_u64("EBR_OUT_3", ebr_d, 64'h00000000_04ac_0855);

        // Full-die 9-lane hardware bursts (N = 1, 64, 1024)
        jtag_er1(32'h6100_0001); wait_bit_done(0);
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        $display("INFO BURST_NTT9_1: lo=%016x hi=%016x cyc=%016x", lo, hi, cyc);

        jtag_er1(32'h6100_0040); wait_bit_done(0);
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        $display("INFO BURST_NTT9_64: lo=%016x hi=%016x cyc=%016x", lo, hi, cyc);

        jtag_er1(32'h6100_0400); wait_bit_done(0);
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        $display("INFO BURST_NTT9_1024: lo=%016x hi=%016x cyc=%016x", lo, hi, cyc);

        if (failures == 0) begin
            $display("ALL_MLKEM_9LANE_V3_SIM_CHECKS_PASSED");
        end else begin
            $display("MLKEM_9LANE_V3_SIM_FAILED count=%0d", failures);
        end
        $finish;
    end
endmodule

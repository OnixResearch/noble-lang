`timescale 1ns/1ps
// ============================================================================
// Icarus Verilog 13.0 Self-Checking Testbench for `ulx3s_noble_mlkem_dsp_top`
// Verifies:
//   - ULX3S `wifi_gpio0 === 1'b1` safety pin
//   - JTAGG 32-bit ER1 / 64-bit ER2 toggle-handshake CDC
//   - Ping magic ("NOBLEW51") & Fabric Info bank 6 ({0, 4, 0, OSCG_DIV})
//   - NIST FIPS 203 ML-KEM-1024 Montgomery NTT KATs across ALL 4 DSP lanes (0..3)
//   - On-chip hardware bursts (N = 1, 64, 1024): exact 128-bit digest & cycles == N + 5
// ============================================================================
module tb_ulx3s_noble_mlkem_dsp_top;
    reg clk = 1'b0;
    always #6 clk = ~clk;

    reg ftdi_txd = 1'b1;
    wire ftdi_rxd;
    wire wifi_gpio0;
    wire [7:0] led;

    ulx3s_noble_mlkem_dsp_top dut (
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
            #100; dut.u_jtagg.sim_jtck = 1'b1;
            #100; dut.u_jtagg.sim_jtck = 1'b0;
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
            repeat (16) @(posedge clk);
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

    task wait_burst_done;
        reg [63:0] st;
        integer guard;
        begin
            guard = 0;
            st = 64'd0;
            while (!st[0] && guard < 200) begin
                repeat (100) @(posedge clk);
                read_bank(4'd3, st);
                guard = guard + 1;
            end
            if (!st[0]) begin
                $display("FAIL burst_timeout status=%016x", st);
                failures = failures + 1;
            end
        end
    endtask

    reg [63:0] lo, hi, cyc, info;

    initial begin
        repeat (32) @(posedge clk);
        if (wifi_gpio0 !== 1'b1) begin
            $display("FAIL wifi_gpio0=%b (must be 1)", wifi_gpio0);
            failures = failures + 1;
        end

        jtag_er1(32'h0000_0000);
        jtag_er2(lo);
        check_u64("PING_W51", lo, 64'h3135_5745_4C42_4F4E);

        read_bank(4'd6, info);
        check_u64("FABRIC_INFO_NTT4", info, {16'd0, 16'd4, 16'd0, dut.OSCG_DIV[15:0]});

        // ML-KEM-1024 Montgomery NTT Butterfly KATs across ALL 4 DSP lanes (0..3)
        jtag_er1({8'h20, 12'd2000, 12'd1000});
        jtag_er1({8'h21, 10'd0, 2'd0, 12'd2285});
        read_bank(4'd0, lo);
        check_u64("SV_MLKEM_NTT_L0", lo, 64'h00000000_0bb8_0919);

        jtag_er1({8'h20, 12'd3000, 12'd500});
        jtag_er1({8'h21, 10'd0, 2'd1, 12'd2571});
        read_bank(4'd0, lo);
        check_u64("SV_MLKEM_NTT_L1", lo, 64'h00000000_0396_0052);

        jtag_er1({8'h20, 12'd3328, 12'd3328});
        jtag_er1({8'h21, 10'd0, 2'd2, 12'd3328});
        read_bank(4'd0, lo);
        check_u64("SV_MLKEM_NTT_L2", lo, 64'h00000000_00a8_0c57);

        jtag_er1({8'h20, 12'd1234, 12'd0});
        jtag_er1({8'h21, 10'd0, 2'd3, 12'd2970});
        read_bank(4'd0, lo);
        check_u64("SV_MLKEM_NTT_L3", lo, 64'h00000000_04ac_0855);

        // On-chip hardware bursts: N = 1, 64, 1024 (cycles == N + 5)
        jtag_er1(32'h6100_0001); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_NTT4_1_LO",  lo,  64'h0147052706b50166);
        check_u64("BURST_NTT4_1_HI",  hi,  64'h0c0d017e016800ce);
        check_u64("BURST_NTT4_1_CYC", cyc, 64'd6);

        jtag_er1(32'h6100_0040); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_NTT4_64_LO",  lo,  64'he3ac73713a98af01);
        check_u64("BURST_NTT4_64_HI",  hi,  64'ha202048b37bb0b18);
        check_u64("BURST_NTT4_64_CYC", cyc, 64'd69);

        jtag_er1(32'h6100_0400); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_NTT4_1024_LO",  lo,  64'h11114661ec99e886);
        check_u64("BURST_NTT4_1024_HI",  hi,  64'h98d788d6b92735b1);
        check_u64("BURST_NTT4_1024_CYC", cyc, 64'd1029);

        if (failures == 0) begin
            $display("ALL_MLKEM_DSP_SIM_CHECKS_PASSED");
        end else begin
            $display("MLKEM_DSP_SIM_FAILED count=%0d", failures);
        end
        $finish;
    end
endmodule

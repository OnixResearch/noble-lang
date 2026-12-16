`timescale 1ns/1ps
// ============================================================================
// Icarus Verilog 13.0 Self-Checking Testbench for `ulx3s_noble_blake3_4lane_top`
// Verifies:
//   - ULX3S `wifi_gpio0 === 1'b1` safety pin
//   - JTAGG 32-bit ER1 / 64-bit ER2 toggle-handshake CDC
//   - Ping magic ("NOBLEW51") & Fabric Info bank 6 ({0, 0, 4, OSCG_DIV})
//   - BLAKE3 G-function KAT independently across ALL 4 lanes (0..3)
//   - Distinct back-to-back vector on lane 3 (verifies systolic SV hop alignment)
//   - On-chip hardware bursts (N = 1, 64, 1024): exact 128-bit digest & cycles == N + 5
// ============================================================================
module tb_ulx3s_noble_blake3_4lane_top;
    reg clk = 1'b0;
    always #6 clk = ~clk;

    reg ftdi_txd = 1'b1;
    wire ftdi_rxd;
    wire wifi_gpio0;
    wire [7:0] led;

    ulx3s_noble_blake3_4lane_top dut (
        .clk_25mhz  (clk),
        .ftdi_txd   (ftdi_txd),
        .ftdi_rxd   (ftdi_rxd),
        .wifi_gpio0 (wifi_gpio0),
        .led        (led)
    );

    integer failures = 0;
    integer lane;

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
        check_u64("FABRIC_INFO_B3", info, {16'd0, 16'd0, 16'd4, dut.OSCG_DIV[15:0]});

        // BLAKE3 G-function KAT across ALL 4 lanes (0..3)
        for (lane = 0; lane < 4; lane = lane + 1) begin
            jtag_er1(32'h3000_E667);
            jtag_er1(32'h3100_6A09);
            jtag_er1(32'h3200_AE85);
            jtag_er1(32'h3300_BB67);
            jtag_er1(32'h3400_F372);
            jtag_er1(32'h3500_3C6E);
            jtag_er1(32'h3600_F53A);
            jtag_er1(32'h3700_A54F);
            jtag_er1(32'h3800_5678);
            jtag_er1(32'h3900_1234);
            jtag_er1(32'h3A00_DEF0);
            jtag_er1({8'h3B, 6'd0, lane[1:0], 16'h9ABC});
            read_bank(4'd0, lo);
            read_bank(4'd1, hi);
            check_u64("SV_BLAKE3_KAT_AB", lo, 64'h6000e4f6e1f5abfc);
            check_u64("SV_BLAKE3_KAT_CD", hi, 64'h774be4d21c7e5e76);
        end

        // Distinct zero vector on lane 3 right after KAT to verify 2-hop alignment
        jtag_er1(32'h3000_0000);
        jtag_er1(32'h3100_0000);
        jtag_er1(32'h3200_0000);
        jtag_er1(32'h3300_0000);
        jtag_er1(32'h3400_0000);
        jtag_er1(32'h3500_0000);
        jtag_er1(32'h3600_0000);
        jtag_er1(32'h3700_0000);
        jtag_er1(32'h3800_0000);
        jtag_er1(32'h3900_0000);
        jtag_er1(32'h3A00_0000);
        jtag_er1({8'h3B, 6'd0, 2'd3, 16'h0000});
        read_bank(4'd0, lo);
        read_bank(4'd1, hi);
        check_u64("SV_BLAKE3_ZERO_L3_AB", lo, 64'h0000000000000000);
        check_u64("SV_BLAKE3_ZERO_L3_CD", hi, 64'h0000000000000000);

        // On-chip hardware bursts: N = 1, 64, 1024 (cycles == N + 5)
        jtag_er1(32'h6200_0001); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_B3_1_LO",  lo,  64'h118967589b1a2bac);
        check_u64("BURST_B3_1_HI",  hi,  64'h7fb8f0e3f21cddce);
        check_u64("BURST_B3_1_CYC", cyc, 64'd6);

        jtag_er1(32'h6200_0040); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_B3_64_LO",  lo,  64'h23af0a37ebee245c);
        check_u64("BURST_B3_64_HI",  hi,  64'ha9a7eb20eb683c7b);
        check_u64("BURST_B3_64_CYC", cyc, 64'd69);

        jtag_er1(32'h6200_0400); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_B3_1024_LO",  lo,  64'hd6376017f582a21c);
        check_u64("BURST_B3_1024_HI",  hi,  64'hf8329dc6a18ad981);
        check_u64("BURST_B3_1024_CYC", cyc, 64'd1029);

        if (failures == 0) begin
            $display("ALL_BLAKE3_4LANE_SIM_CHECKS_PASSED");
        end else begin
            $display("BLAKE3_4LANE_SIM_FAILED count=%0d", failures);
        end
        $finish;
    end
endmodule

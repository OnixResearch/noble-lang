`timescale 1ns/1ps
// ============================================================================
// Icarus Verilog 13.0 Self-Checking Testbench for `ulx3s_noble_chacha20_8lane_top`
// Verifies:
//   - ULX3S `wifi_gpio0 === 1'b1` safety pin
//   - JTAGG 32-bit ER1 / 64-bit ER2 toggle-handshake CDC
//   - Ping magic ("NOBLEW51") & Fabric Info bank 6 ({8, 0, 0, OSCG_DIV})
//   - RFC 8439 §2.1.1 KAT independently across ALL 8 ChaCha20 QR lanes (0..7)
//   - Distinct back-to-back vector on lane 7 (verifies systolic SV hop alignment)
//   - On-chip hardware bursts (N = 1, 64, 1024): exact 128-bit digest & cycles == N + 5
// ============================================================================
module tb_ulx3s_noble_chacha20_8lane_top;
    reg clk = 1'b0;
    always #6 clk = ~clk;

    reg ftdi_txd = 1'b1;
    wire ftdi_rxd;
    wire wifi_gpio0;
    wire [7:0] led;

    ulx3s_noble_chacha20_8lane_top dut (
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
        check_u64("FABRIC_INFO_CC8", info, {16'd8, 16'd0, 16'd0, dut.OSCG_DIV[15:0]});

        // RFC 8439 §2.1.1 KAT independently across ALL 8 lanes (0..7)
        for (lane = 0; lane < 8; lane = lane + 1) begin
            jtag_er1(32'h1000_1111);
            jtag_er1(32'h1100_1111);
            jtag_er1(32'h1200_0304);
            jtag_er1(32'h1300_0102);
            jtag_er1(32'h1400_6F43);
            jtag_er1(32'h1500_9B8D);
            jtag_er1(32'h1600_4567);
            jtag_er1({8'h17, 5'd0, lane[2:0], 16'h0123});
            read_bank(4'd0, lo);
            read_bank(4'd1, hi);
            check_u64("SV_CHACHA20_KAT_AB", lo, 64'hea2a92f4cb1cf8ce);
            check_u64("SV_CHACHA20_KAT_CD", hi, 64'h4581472e5881c4bb);
        end

        // Distinct non-KAT vector on lane 7 right after KAT to verify 4-hop alignment:
        // (0, 0, 0, 0) -> (0, 0, 0, 0)
        jtag_er1(32'h1000_0000);
        jtag_er1(32'h1100_0000);
        jtag_er1(32'h1200_0000);
        jtag_er1(32'h1300_0000);
        jtag_er1(32'h1400_0000);
        jtag_er1(32'h1500_0000);
        jtag_er1(32'h1600_0000);
        jtag_er1({8'h17, 5'd0, 3'd7, 16'h0000});
        read_bank(4'd0, lo);
        read_bank(4'd1, hi);
        check_u64("SV_CHACHA20_ZERO_L7_AB", lo, 64'h0000000000000000);
        check_u64("SV_CHACHA20_ZERO_L7_CD", hi, 64'h0000000000000000);

        // On-chip hardware bursts: N = 1, 64, 1024 (cycles == N + 5)
        jtag_er1(32'h6000_0001); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_CC8_1_LO",  lo,  64'h545641d12204e647);
        check_u64("BURST_CC8_1_HI",  hi,  64'h098c5e53c3d2f260);
        check_u64("BURST_CC8_1_CYC", cyc, 64'd6);

        jtag_er1(32'h6000_0040); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_CC8_64_LO",  lo,  64'h6bf041ba72da0be7);
        check_u64("BURST_CC8_64_HI",  hi,  64'h29deeb967c5a4dd5);
        check_u64("BURST_CC8_64_CYC", cyc, 64'd69);

        jtag_er1(32'h6000_0400); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_CC8_1024_LO",  lo,  64'hb7e6e8fb2445515e);
        check_u64("BURST_CC8_1024_HI",  hi,  64'he34c4f7850c70f7f);
        check_u64("BURST_CC8_1024_CYC", cyc, 64'd1029);

        if (failures == 0) begin
            $display("ALL_CHACHA20_8LANE_SIM_CHECKS_PASSED");
        end else begin
            $display("CHACHA20_8LANE_SIM_FAILED count=%0d", failures);
        end
        $finish;
    end
endmodule

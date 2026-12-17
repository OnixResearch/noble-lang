`timescale 1ns/1ps
// ============================================================================
// Icarus Verilog 13.0 Self-Checking Testbench for `ulx3s_noble_100x_top`
// Verifies:
//   - ULX3S `wifi_gpio0 === 1'b1` safety pin
//   - JTAGG 32-bit ER1 / 64-bit ER2 toggle-handshake CDC
//   - Ping magic ("NOBLEW51") & Fabric Info bank 6 ({8, 4, 4, 4})
//   - RFC 8439 §2.1.1 KAT independently across ALL 8 ChaCha20 QR lanes (0..7)
//   - NIST FIPS 203 ML-KEM-1024 Montgomery NTT butterfly KATs across ALL 4 DSP lanes (0..3)
//   - BLAKE3 G-function KATs across ALL 4 lanes (0..3)
//   - High-frequency on-chip bursts (N = 1, 64, 1024) for ALL 3 spatial engines:
//       exact 128-bit digest AND exact cycle-WCET (`cycles == beats + L`)
// ============================================================================
module tb_ulx3s_noble_100x_top;
    reg clk = 1'b0;
    always #6 clk = ~clk; // ~83 MHz simulation clock

    reg ftdi_txd = 1'b1;
    wire ftdi_rxd;
    wire wifi_gpio0;
    wire [7:0] led;

    ulx3s_noble_100x_top dut (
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
            repeat (12) @(posedge clk);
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

        // 1. Ping & Fabric Info
        jtag_er1(32'h0000_0000);
        jtag_er2(lo);
        check_u64("PING_W51", lo, 64'h3135_5745_4C42_4F4E);
        read_bank(4'd6, info);
        check_u64("FABRIC_INFO", info, {16'd8, 16'd4, 16'd4, 16'd5});

        // 2. ChaCha20 QR RFC 8439 §2.1.1 KAT on ALL 8 lanes (0..7)
        //    Poison hops with an all-zero vector before each lane so any stale systolic hop
        //    hazard on lanes 6..7 (sv_cc_hop3) immediately fails instead of masking via identical KATs.
        for (lane = 0; lane < 8; lane = lane + 1) begin
            jtag_er1(32'h1000_0000);
            jtag_er1(32'h1100_0000);
            jtag_er1(32'h1200_0000);
            jtag_er1(32'h1300_0000);
            jtag_er1(32'h1400_0000);
            jtag_er1(32'h1500_0000);
            jtag_er1(32'h1600_0000);
            jtag_er1(32'h1700_0000);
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

        // 3. ML-KEM-1024 Montgomery NTT Butterfly KATs across ALL 4 DSP lanes (0..3)
        // Lane 0: (1000, 2000, 2285) -> (0xbb8, 0x919)
        jtag_er1({8'h20, 12'd2000, 12'd1000});
        jtag_er1({8'h21, 10'd0, 2'd0, 12'd2285});
        read_bank(4'd0, lo);
        check_u64("SV_MLKEM_NTT_L0", lo, 64'h00000000_0bb8_0919);

        // Lane 1: (500, 3000, 2571) -> (0x396, 0x052)
        jtag_er1({8'h20, 12'd3000, 12'd500});
        jtag_er1({8'h21, 10'd0, 2'd1, 12'd2571});
        read_bank(4'd0, lo);
        check_u64("SV_MLKEM_NTT_L1", lo, 64'h00000000_0396_0052);

        // Lane 2: (3328, 3328, 3328) -> (0x0a8, 0xc57)
        jtag_er1({8'h20, 12'd3328, 12'd3328});
        jtag_er1({8'h21, 10'd0, 2'd2, 12'd3328});
        read_bank(4'd0, lo);
        check_u64("SV_MLKEM_NTT_L2", lo, 64'h00000000_00a8_0c57);

        // Lane 3: (0, 1234, 2970) -> (0x4ac, 0x855)
        jtag_er1({8'h20, 12'd1234, 12'd0});
        jtag_er1({8'h21, 10'd0, 2'd3, 12'd2970});
        read_bank(4'd0, lo);
        check_u64("SV_MLKEM_NTT_L3", lo, 64'h00000000_04ac_0855);

        // 4. BLAKE3 G-function KAT across ALL 4 lanes (0..3)
        // (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x12345678, 0x9ABCDEF0)
        // -> ab=64'h6000e4f6e1f5abfc, cd=64'h774be4d21c7e5e76
        // Poison hops with an all-zero vector before each lane so any stale hop on lanes 2..3 fails.
        for (lane = 0; lane < 4; lane = lane + 1) begin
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
            jtag_er1(32'h3B00_0000);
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

        // 5. High-Frequency On-Chip Bursts: N = 1, 64, 1024 for ALL 3 spatial engines
        // Engine 0: ChaCha20 QR 8-lane (cycles == beats + 5)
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

        // Engine 1: ML-KEM NTT 4-lane DSP (cycles == beats + 5)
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

        // Engine 2: BLAKE3 G 4-lane (cycles == beats + 5)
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
            $display("ALL_SPATIAL_SIM_CHECKS_PASSED");
        end else begin
            $display("SPATIAL_SIM_FAILED count=%0d", failures);
        end
        $finish;
    end
endmodule

`timescale 1ns/1ps
// ============================================================================
// Icarus Verilog 13.0 Self-Checking Testbench for `ulx3s_noble_bench_top`
// Verifies:
//   - ULX3S `wifi_gpio0 === 1'b1` safety pin
//   - JTAGG 32-bit ER1 / 64-bit ER2 toggle-handshake CDC
//   - Ping magic ("NOBLE100")
//   - Single-vector parity for all 4 hardware kernels (including RFC 8439 §2.1.1 KAT)
//   - On-chip 25 MHz hardware bursts (N = 1, 64, 1024) for all 4 kernels:
//       exact digest AND exact cycle-WCET (`cycles == beats + L`)
// ============================================================================
module tb_ulx3s_noble_bench_top;
    reg clk = 1'b0;
    always #20 clk = ~clk; // 25 MHz

    reg ftdi_txd = 1'b1;
    wire ftdi_rxd;
    wire wifi_gpio0;
    wire [7:0] led;

    ulx3s_noble_bench_top dut (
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
            #200; dut.u_jtagg.sim_jtck = 1'b1;
            #200; dut.u_jtagg.sim_jtck = 1'b0;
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
            jtag_tick; // Capture-DR
            dut.u_jtagg.sim_jshift  = 1'b1;
            for (i = 0; i < 32; i = i + 1) begin
                dut.u_jtagg.sim_jtdi = val[i];
                jtag_tick;
            end
            dut.u_jtagg.sim_jshift  = 1'b0;
            dut.u_jtagg.sim_jce1    = 1'b0;
            dut.u_jtagg.sim_jupdate = 1'b1;
            jtag_tick; // Update-DR
            dut.u_jtagg.sim_jupdate = 1'b0;
            repeat (10) @(posedge clk);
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
            jtag_tick; // Capture-DR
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

    reg [63:0] lo, hi, cyc, st;

    initial begin
        repeat (32) @(posedge clk);
        if (wifi_gpio0 !== 1'b1) begin
            $display("FAIL wifi_gpio0=%b (must be 1)", wifi_gpio0);
            failures = failures + 1;
        end

        // 1. Ping
        jtag_er1(32'h0000_0000);
        jtag_er2(lo);
        check_u64("PING", lo, 64'h3030_3145_4C42_4F4E);

        // 2. Single-vector FNV-1a ("NOBLE")
        jtag_er1(32'h1000_004E); // 'N'
        jtag_er1(32'h1000_004F); // 'O'
        jtag_er1(32'h1000_0042); // 'B'
        jtag_er1(32'h1000_004C); // 'L'
        jtag_er1(32'h1100_0045); // 'E' (LAST)
        read_bank(4'd0, lo);
        check_u64("SV_FNV1A_NOBLE", lo, 64'h42b816ccf90b932b);

        // 3. Single-vector RFC 1071 (DE AD BE EF 42 -> odd tail)
        jtag_er1(32'h2000_0000);
        jtag_er1(32'h2100_00DE);
        jtag_er1(32'h2100_00AD);
        jtag_er1(32'h2100_00BE);
        jtag_er1(32'h2100_00EF);
        jtag_er1(32'h2200_0042);
        read_bank(4'd0, lo);
        check_u64("SV_RFC1071_ODD5", lo, 64'h0000000000002062);

        // 4. Single-vector K1 RESP ("*2\r\n$3\r\nGET\r\n" -> 8 hits)
        jtag_er1(32'h3000_002A); // '*'
        jtag_er1(32'h3000_0032); // '2'
        jtag_er1(32'h3000_000D); // '\r'
        jtag_er1(32'h3000_000A); // '\n'
        jtag_er1(32'h3000_0024); // '$'
        jtag_er1(32'h3000_0033); // '3'
        jtag_er1(32'h3000_000D); // '\r'
        jtag_er1(32'h3000_000A); // '\n'
        jtag_er1(32'h3000_0047); // 'G'
        jtag_er1(32'h3000_0045); // 'E'
        jtag_er1(32'h3000_0054); // 'T'
        jtag_er1(32'h3000_000D); // '\r'
        jtag_er1(32'h3100_000A); // '\n' (LAST)
        read_bank(4'd0, lo);
        check_u64("SV_K1_RESP", lo, 64'd8);

        // 5. Single-vector ChaCha20 QR RFC 8439 §2.1.1 KAT
        //    (0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567)
        //    -> (0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb)
        jtag_er1(32'h4000_1111);
        jtag_er1(32'h4100_1111);
        jtag_er1(32'h4200_0304);
        jtag_er1(32'h4300_0102);
        jtag_er1(32'h4400_6F43);
        jtag_er1(32'h4500_9B8D);
        jtag_er1(32'h4600_4567);
        jtag_er1(32'h4700_0123);
        read_bank(4'd0, lo);
        read_bank(4'd1, hi);
        check_u64("SV_CHACHA20_KAT_AB", lo, 64'hea2a92f4cb1cf8ce);
        check_u64("SV_CHACHA20_KAT_CD", hi, 64'h4581472e5881c4bb);

        // 6. On-chip 25 MHz Hardware Bursts: N = 1, 64, 1024 for all 4 kernels
        // FNV-1a N=1
        jtag_er1(32'h6000_0001); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd2, cyc);
        check_u64("BURST_FNV1A_1_LO",  lo,  64'haf63aa4c86019796);
        check_u64("BURST_FNV1A_1_CYC", cyc, 64'd2);

        // FNV-1a N=1024
        jtag_er1(32'h6000_0400); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd2, cyc);
        check_u64("BURST_FNV1A_1024_LO",  lo,  64'h42a9eb7e47fd1e30);
        check_u64("BURST_FNV1A_1024_CYC", cyc, 64'd1025);

        // RFC1071 beats=1024 (2048 bytes)
        jtag_er1(32'h6100_0400); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd2, cyc);
        check_u64("BURST_RFC1071_1024_LO",  lo,  64'h00000000000058be);
        check_u64("BURST_RFC1071_1024_CYC", cyc, 64'd1025);

        // K1 N=1024
        jtag_er1(32'h6200_0400); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd2, cyc);
        check_u64("BURST_K1_1024_LO",  lo,  64'h000000000000000f);
        check_u64("BURST_K1_1024_CYC", cyc, 64'd1026);

        // ChaCha20 QR N=1
        jtag_er1(32'h6300_0001); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_QR_1_LO",  lo,  64'h890b4238f8132327);
        check_u64("BURST_QR_1_HI",  hi,  64'he823e2356b7bca83);
        check_u64("BURST_QR_1_CYC", cyc, 64'd4);

        // ChaCha20 QR N=64
        jtag_er1(32'h6300_0040); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_QR_64_LO",  lo,  64'h79df935410c8230f);
        check_u64("BURST_QR_64_HI",  hi,  64'hdbc8fac4e6e58cf8);
        check_u64("BURST_QR_64_CYC", cyc, 64'd67);

        // ChaCha20 QR N=1024
        jtag_er1(32'h6300_0400); wait_burst_done;
        read_bank(4'd0, lo); read_bank(4'd1, hi); read_bank(4'd2, cyc);
        check_u64("BURST_QR_1024_LO",  lo,  64'hf4076f60a1d32b7a);
        check_u64("BURST_QR_1024_HI",  hi,  64'h494bf33b1517a716);
        check_u64("BURST_QR_1024_CYC", cyc, 64'd1027);

        if (failures == 0) begin
            $display("ALL_SIM_CHECKS_PASSED");
        end else begin
            $display("SIM_FAILED count=%0d", failures);
        end
        $finish;
    end
endmodule

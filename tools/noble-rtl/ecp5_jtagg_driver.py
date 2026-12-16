#!/usr/bin/env python3
"""
ULX3S Lattice ECP5 LFE5U-25F JTAGG (ER1/ER2) Synchronous-Bitbang Host Driver.

Communicates exclusively with the ECP5 JTAGG USER1 (0x32, 32-bit) and
USER2 (0x38, 64-bit) registers over the ULX3S FTDI FT231X (0403:6015)
in BITMODE_SYNCBB (0x04). Strictly read/compute-only over JTAGG; NEVER
touches SPI flash or board configuration.
"""

import ctypes
import ctypes.util
import json
import os
import pathlib
import sys
import time


def resolve_default_libftdi() -> str:
    env_path = os.environ.get("NOBLE_LIBFTDI_PATH", "").strip()
    if env_path:
        return env_path
    pin_file = pathlib.Path(__file__).resolve().parents[2] / "pins" / "fpga-toolchain.json"
    if pin_file.is_file():
        try:
            pin_data = json.loads(pin_file.read_text(encoding="utf-8"))
            cand = pin_data.get("binaries", {}).get("libftdi1", {}).get("path", "")
            if cand and os.path.exists(cand):
                return cand
        except Exception:
            pass
    found = ctypes.util.find_library("ftdi1")
    return found if found else "libftdi1.so.2"


DEFAULT_LIBFTDI = resolve_default_libftdi()

# ULX3S FT231X bitbang JTAG pin mapping (verified against ECP5 IDCODE 0x41111043)
JTAG_TDI = 0x80  # RI#
JTAG_TDO = 0x08  # CTS#
JTAG_TCK = 0x20  # DSR#
JTAG_TMS = 0x40  # DCD#
JTAG_OUT_MASK = JTAG_TDI | JTAG_TCK | JTAG_TMS

IR_ER1 = 0x32
IR_ER2 = 0x38

KERNEL_CMD = {
    "fnv1a": 0x60,
    "rfc1071": 0x61,
    "k1": 0x62,
    "chacha20_qr": 0x63,
}


class Ulx3sJtaggDriver:
    def __init__(self, libftdi_path: str = DEFAULT_LIBFTDI, baudrate: int = 50000):
        self.lib = ctypes.CDLL(libftdi_path)
        self.lib.ftdi_new.argtypes = []
        self.lib.ftdi_new.restype = ctypes.c_void_p
        self.lib.ftdi_free.argtypes = [ctypes.c_void_p]
        self.lib.ftdi_free.restype = None
        self.lib.ftdi_usb_open.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int]
        self.lib.ftdi_usb_open.restype = ctypes.c_int
        self.lib.ftdi_usb_close.argtypes = [ctypes.c_void_p]
        self.lib.ftdi_usb_close.restype = ctypes.c_int
        self.lib.ftdi_set_baudrate.argtypes = [ctypes.c_void_p, ctypes.c_int]
        self.lib.ftdi_set_baudrate.restype = ctypes.c_int
        self.lib.ftdi_set_bitmode.argtypes = [ctypes.c_void_p, ctypes.c_uint8, ctypes.c_uint8]
        self.lib.ftdi_set_bitmode.restype = ctypes.c_int
        self.lib.ftdi_tcioflush.argtypes = [ctypes.c_void_p]
        self.lib.ftdi_tcioflush.restype = ctypes.c_int
        self.lib.ftdi_write_data.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int]
        self.lib.ftdi_write_data.restype = ctypes.c_int
        self.lib.ftdi_read_data.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int]
        self.lib.ftdi_read_data.restype = ctypes.c_int

        self.ctx = self.lib.ftdi_new()
        if not self.ctx:
            raise RuntimeError("ftdi_new failed")

        rc = self.lib.ftdi_usb_open(self.ctx, 0x0403, 0x6015)
        if rc != 0:
            self.lib.ftdi_free(self.ctx)
            self.ctx = None
            raise RuntimeError(f"ftdi_usb_open(0403:6015) failed: {rc}")

        if self.lib.ftdi_set_baudrate(self.ctx, baudrate) != 0:
            self.close()
            raise RuntimeError("ftdi_set_baudrate failed")
        if self.lib.ftdi_set_bitmode(self.ctx, JTAG_OUT_MASK, 0x04) != 0:
            self.close()
            raise RuntimeError("ftdi_set_bitmode(SYNCBB) failed")
        self.lib.ftdi_tcioflush(self.ctx)

    def close(self):
        if self.ctx:
            try:
                self.lib.ftdi_set_bitmode(self.ctx, 0, 0x00)
                self.lib.ftdi_usb_close(self.ctx)
            finally:
                self.lib.ftdi_free(self.ctx)
                self.ctx = None

    def _run_steps(self, steps):
        """Execute a list of (tms, tdi, sample) JTAG TCK cycles in 126-byte SYNCBB chunks."""
        n = len(steps)
        tx = bytearray(n * 3)
        sample_indices = []
        for i, (tms, tdi, sample) in enumerate(steps):
            base = (JTAG_TMS if tms else 0) | (JTAG_TDI if tdi else 0)
            off = i * 3
            tx[off] = base
            tx[off + 1] = base | JTAG_TCK
            tx[off + 2] = base
            if sample:
                sample_indices.append(off + 1)

        total = len(tx)
        rx = bytearray(total)
        chunk = 126  # exact multiple of 3 so a TCK pulse is never split
        tx_buf = (ctypes.c_uint8 * chunk)()
        rx_buf = (ctypes.c_uint8 * chunk)()

        for off in range(0, total, chunk):
            length = min(chunk, total - off)
            for k in range(length):
                tx_buf[k] = tx[off + k]
            written = self.lib.ftdi_write_data(self.ctx, ctypes.byref(tx_buf), length)
            if written != length:
                raise RuntimeError(f"ftdi_write_data short write: {written}/{length}")
            got = 0
            while got < length:
                dst = ctypes.addressof(rx_buf) + got
                r = self.lib.ftdi_read_data(self.ctx, ctypes.c_void_p(dst), length - got)
                if r < 0:
                    raise RuntimeError(f"ftdi_read_data error: {r}")
                got += r
            for k in range(length):
                rx[off + k] = rx_buf[k]

        val = 0
        for bit_idx, rx_pos in enumerate(sample_indices):
            if rx[rx_pos] & JTAG_TDO:
                val |= 1 << bit_idx
        return val

    @staticmethod
    def _push_reset_idle(steps):
        for _ in range(6):
            steps.append((1, 0, False))
        steps.append((0, 0, False))  # Run-Test/Idle

    @staticmethod
    def _push_shift_ir8(steps, ir_byte: int):
        # Run-Test/Idle -> Select-DR -> Select-IR -> Capture-IR -> Shift-IR
        steps.append((1, 0, False))
        steps.append((1, 0, False))
        steps.append((0, 0, False))
        steps.append((0, 0, False))
        for i in range(8):
            steps.append((1 if i == 7 else 0, (ir_byte >> i) & 1, False))
        # Exit1-IR -> Update-IR -> Run-Test/Idle
        steps.append((1, 0, False))
        steps.append((0, 0, False))

    @staticmethod
    def _push_shift_dr(steps, num_bits: int, val: int, capture_tdo: bool = False):
        # Run-Test/Idle -> Select-DR -> Capture-DR -> Shift-DR
        steps.append((1, 0, False))
        steps.append((0, 0, False))
        steps.append((0, 0, False))
        for i in range(num_bits):
            steps.append((1 if i == num_bits - 1 else 0, (val >> i) & 1, capture_tdo))
        # Exit1-DR -> Update-DR -> Run-Test/Idle + 2 idle clocks for 25 MHz CDC
        steps.append((1, 0, False))
        steps.append((0, 0, False))
        steps.append((0, 0, False))

    @classmethod
    def _push_er1_cmd(cls, steps, cmd_word32: int):
        # 32 data bits + 1 dummy exit bit because ER1 shifts on negedge JTCK
        cls._push_shift_dr(steps, 33, cmd_word32 & 0xFFFFFFFF, False)

    @classmethod
    def _push_read_bank(cls, steps, bank: int):
        cls._push_shift_ir8(steps, IR_ER1)
        cls._push_er1_cmd(steps, (0x01 << 24) | (bank & 0xF))
        cls._push_shift_ir8(steps, IR_ER2)
        cls._push_shift_dr(steps, 64, 0, True)

    def read_idcode(self) -> int:
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_dr(steps, 32, 0, True)
        return self._run_steps(steps)

    def ping(self) -> int:
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, 0x00000000)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        return self._run_steps(steps)

    def soft_reset(self):
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, 0x02000000)
        self._run_steps(steps)

    def read_bank(self, bank: int) -> int:
        steps = []
        self._push_reset_idle(steps)
        self._push_read_bank(steps, bank)
        return self._run_steps(steps)

    def measure_clock_mhz(self, duration_s: float = 0.25) -> float:
        c0 = self.read_bank(5)
        t0 = time.monotonic()
        time.sleep(duration_s)
        c1 = self.read_bank(5)
        t1 = time.monotonic()
        dt = t1 - t0
        dc = (c1 - c0) & 0xFFFFFFFFFFFFFFFF
        return round((dc / dt) / 1e6, 3)

    def run_fnv1a(self, payload: bytes) -> int:
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        if len(payload) == 0:
            self._push_er1_cmd(steps, 0x12000000)
        else:
            last_idx = len(payload) - 1
            for i, b in enumerate(payload):
                cmd = 0x11 if i == last_idx else 0x10
                self._push_er1_cmd(steps, (cmd << 24) | b)
        self._push_er1_cmd(steps, 0x01000000)  # select bank 0 (result_lo)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        return self._run_steps(steps)

    def run_rfc1071(self, payload: bytes) -> int:
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, 0x20000000)  # reset byte-pair state
        if len(payload) == 0:
            self._push_er1_cmd(steps, 0x23000000)
        else:
            last_idx = len(payload) - 1
            for i, b in enumerate(payload):
                cmd = 0x22 if i == last_idx else 0x21
                self._push_er1_cmd(steps, (cmd << 24) | b)
        self._push_er1_cmd(steps, 0x01000000)  # select bank 0 (result_lo)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        return self._run_steps(steps) & 0xFFFF

    def run_k1(self, payload: bytes) -> int:
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        if len(payload) == 0:
            self._push_er1_cmd(steps, 0x32000000)
        else:
            last_idx = len(payload) - 1
            for i, b in enumerate(payload):
                cmd = 0x31 if i == last_idx else 0x30
                self._push_er1_cmd(steps, (cmd << 24) | b)
        self._push_er1_cmd(steps, 0x01000000)  # select bank 0 (result_lo)
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        return self._run_steps(steps)

    def run_chacha20_qr(self, a: int, b: int, c: int, d: int):
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, (0x40 << 24) | (a & 0xFFFF))
        self._push_er1_cmd(steps, (0x41 << 24) | ((a >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x42 << 24) | (b & 0xFFFF))
        self._push_er1_cmd(steps, (0x43 << 24) | ((b >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x44 << 24) | (c & 0xFFFF))
        self._push_er1_cmd(steps, (0x45 << 24) | ((c >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (0x46 << 24) | (d & 0xFFFF))
        self._push_er1_cmd(steps, (0x47 << 24) | ((d >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, 0x01000000)  # bank 0 = {a', b'}
        self._push_shift_ir8(steps, IR_ER2)
        self._push_shift_dr(steps, 64, 0, True)
        ab = self._run_steps(steps)
        cd = self.read_bank(1)
        return [
            (ab >> 32) & 0xFFFFFFFF,
            ab & 0xFFFFFFFF,
            (cd >> 32) & 0xFFFFFFFF,
            cd & 0xFFFFFFFF,
        ]

    def run_burst(self, kernel: str, beats: int, seed: int = 0xA5A51337):
        if kernel not in KERNEL_CMD:
            raise ValueError(f"Unknown kernel: {kernel}")
        if beats <= 0 or beats > 0xFFFFFF:
            raise ValueError(f"Invalid beats: {beats}")

        cmd = KERNEL_CMD[kernel]
        steps = []
        self._push_reset_idle(steps)
        self._push_shift_ir8(steps, IR_ER1)
        self._push_er1_cmd(steps, (0x50 << 24) | (seed & 0xFFFF))
        self._push_er1_cmd(steps, (0x51 << 24) | ((seed >> 16) & 0xFFFF))
        self._push_er1_cmd(steps, (cmd << 24) | (beats & 0xFFFFFF))
        self._run_steps(steps)

        # Wait for 25 MHz hardware burst completion (65536 cycles @ 25 MHz = 2.62 ms)
        deadline = time.monotonic() + 5.0
        status = 0
        while True:
            status = self.read_bank(3)
            done = bool(status & 0x1)
            busy = bool(status & 0x2)
            if done and not busy:
                break
            if time.monotonic() > deadline:
                raise TimeoutError(f"ECP5 hardware burst timed out (kernel={kernel}, beats={beats}, status=0x{status:016x})")
            time.sleep(0.002)

        result_lo = self.read_bank(0)
        result_hi = self.read_bank(1)
        cycle_count = self.read_bank(2)
        return {
            "kernel": kernel,
            "beats": beats,
            "seed": seed,
            "result_lo": f"0x{result_lo:016x}",
            "result_hi": f"0x{result_hi:016x}",
            "cycle_count": cycle_count,
            "status": f"0x{status:016x}",
            "done": bool(status & 0x1),
            "busy": bool(status & 0x2),
        }


def main():
    req = json.load(sys.stdin)
    libftdi_path = req.get("libftdi_path", os.environ.get("NOBLE_LIBFTDI_PATH", DEFAULT_LIBFTDI))
    drv = Ulx3sJtaggDriver(libftdi_path=libftdi_path)
    try:
        t0 = time.monotonic()
        idcode = drv.read_idcode()
        drv.soft_reset()
        ping_val = drv.ping()
        measured_clock_mhz = drv.measure_clock_mhz(0.25)

        fnv_out = [f"0x{drv.run_fnv1a(bytes.fromhex(h)):016x}" for h in req.get("fnv1a_vectors", [])]
        rfc_out = [f"0x{drv.run_rfc1071(bytes.fromhex(h)):04x}" for h in req.get("rfc1071_vectors", [])]
        k1_out = [f"0x{drv.run_k1(bytes.fromhex(h)):016x}" for h in req.get("k1_vectors", [])]
        qr_out = [drv.run_chacha20_qr(v[0], v[1], v[2], v[3]) for v in req.get("chacha20_qr_vectors", [])]

        drv.soft_reset()
        burst_out = [
            drv.run_burst(b["kernel"], int(b["beats"]), int(b.get("seed", 0xA5A51337)))
            for b in req.get("bursts", [])
        ]
        elapsed_ms = round((time.monotonic() - t0) * 1000.0, 2)

        out = {
            "idcode": f"0x{idcode:08x}",
            "ping": f"0x{ping_val:016x}",
            "measured_clock_mhz": measured_clock_mhz,
            "fnv1a_results": fnv_out,
            "rfc1071_results": rfc_out,
            "k1_results": k1_out,
            "chacha20_qr_results": qr_out,
            "burst_results": burst_out,
            "jtagg_elapsed_ms": elapsed_ms,
        }
        json.dump(out, sys.stdout, indent=2)
        sys.stdout.write("\n")
    finally:
        drv.close()


if __name__ == "__main__":
    main()

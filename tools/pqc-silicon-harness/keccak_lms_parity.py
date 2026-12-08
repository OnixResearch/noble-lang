#!/usr/bin/env python3
"""
Live AMD Zen 5 PROT_NONE + Poisoned-Stack + Callee-Saved-Canary Hardware Parity Harness
for CNSA 2.0 Track 1 (NIST FIPS 202 Keccak/SHA-3/SHAKE256 + NIST SP 800-208 LMS).

Runs 5,290 live hardware calls across baseline (SW) & regalloc (RA) compiled `.nssa` binaries:
  - keccak_f1600_{sw,ra}.so vs OpenSSL hashlib (SHA3-384, SHA3-512, SHAKE256)
    including official NIST FIPS 202 KAT vectors ("", "abc", multi-block).
  - lms_verify_{sw,ra}.so vs independent SP 800-208 / RFC 8554 LMS_SHAKE_M32_H5 +
    LMOTS_SHAKE_N32_W8 signer/verifier (all 32 leaves + 1-bit tamper rejections + zero %io mutation).
  - lms_ct_root_eq_{sw,ra}.so (exact 256-bit constant-time root comparison).
"""
import argparse
import ctypes
import hashlib
import json
import os
import random
import struct

# Official NIST FIPS 202 KAT vectors
KAT_SHA3_384_EMPTY = (
    "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2a"
    "c3713831264adb47fb6bd1e058d5f004"
)
KAT_SHA3_512_EMPTY = (
    "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a6"
    "15b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26"
)
KAT_SHA3_512_ABC = (
    "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e"
    "10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0"
)
KAT_SHAKE256_EMPTY_32 = (
    "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"
)

# SP 800-208 / RFC 8554 Reference Signer/Verifier (LMS_SHAKE_M32_H5 + LMOTS_SHAKE_N32_W8)
LMS_SHAKE_M32_H5 = 0x0000000F
LMOTS_SHAKE_N32_W8 = 0x0000000C
D_PBLC = b"\x80\x80"
D_MESG = b"\x81\x81"
D_LEAF = b"\x82\x82"
D_INTR = b"\x83\x83"


def shake256_32(data: bytes) -> bytes:
    return hashlib.shake_256(data).digest(32)


def lmots_cksm(Q: bytes) -> bytes:
    s = sum(255 - b for b in Q)
    return struct.pack(">H", s)


def lmots_keygen(I: bytes, q: int, seed: bytes):
    priv = []
    zs = []
    q_be = struct.pack(">I", q)
    for i in range(34):
        x_i = shake256_32(I + q_be + struct.pack(">H", i) + b"\xff" + seed)
        priv.append(x_i)
        tmp = x_i
        for j in range(255):
            tmp = shake256_32(I + q_be + struct.pack(">HB", i, j) + tmp)
        zs.append(tmp)
    K = shake256_32(I + q_be + D_PBLC + b"".join(zs))
    return priv, K


def lms_keygen(I: bytes, seed: bytes):
    ots_privs = []
    T = [None] * 64
    for q in range(32):
        priv, K = lmots_keygen(I, q, seed)
        ots_privs.append(priv)
        T[32 + q] = shake256_32(I + struct.pack(">I", 32 + q) + D_LEAF + K)
    for r in range(31, 0, -1):
        T[r] = shake256_32(I + struct.pack(">I", r) + D_INTR + T[2 * r] + T[2 * r + 1])
    pub = struct.pack(">II", LMS_SHAKE_M32_H5, LMOTS_SHAKE_N32_W8) + I + T[1]
    return pub, ots_privs, T


def lms_sign(I: bytes, q: int, ots_priv, T, C: bytes, msg: bytes) -> bytes:
    q_be = struct.pack(">I", q)
    Q = shake256_32(I + q_be + D_MESG + C + msg)
    Q_cksm = Q + lmots_cksm(Q)
    ys = []
    for i in range(34):
        a = Q_cksm[i]
        tmp = ots_priv[i]
        for j in range(a):
            tmp = shake256_32(I + q_be + struct.pack(">HB", i, j) + tmp)
        ys.append(tmp)
    path = []
    r = 32 + q
    for _ in range(5):
        sib = r ^ 1
        path.append(T[sib])
        r >>= 1
    sig = (
        q_be
        + struct.pack(">I", LMOTS_SHAKE_N32_W8)
        + C
        + b"".join(ys)
        + struct.pack(">I", LMS_SHAKE_M32_H5)
        + b"".join(path)
    )
    assert len(sig) == 1292
    return sig


def load_guard_lib(build_dir: str):
    lib_path = os.path.join(build_dir, "libzen5_guard.so")
    lib = ctypes.CDLL(lib_path)
    lib.runner_open.argtypes = [ctypes.c_char_p, ctypes.c_char_p, ctypes.c_size_t, ctypes.c_size_t]
    lib.runner_open.restype = ctypes.c_void_p
    lib.runner_exec.argtypes = [
        ctypes.c_void_p,
        ctypes.c_char_p,
        ctypes.c_char_p,
        ctypes.c_char_p,
        ctypes.c_char_p,
        ctypes.c_int64,
        ctypes.c_int64,
        ctypes.POINTER(ctypes.c_int),
    ]
    lib.runner_exec.restype = ctypes.c_int64
    lib.runner_close.argtypes = [ctypes.c_void_p]
    return lib


def run_keccak(lib, kr, op: int, msg: bytes, out_len: int = 0):
    ctx_in = bytearray(1024)
    if op == 4 and out_len > 0:
        struct.pack_into("<Q", ctx_in, 864, out_len)
    io_in = bytearray(2048)
    io_in[: len(msg)] = msg
    io_out = ctypes.create_string_buffer(2048)
    clobber = ctypes.c_int(0)
    rc = lib.runner_exec(kr, bytes(ctx_in), None, bytes(io_in), io_out, op, len(msg), ctypes.byref(clobber))
    assert clobber.value == 0, f"ABI clobber={clobber.value}"
    return rc, io_out.raw


def run_lms(lib, kr, pub: bytes, sig: bytes, msg: bytes, op: int = 1, override_len=None):
    ctx_in = bytearray(4096)
    io_in = bytearray(4096)
    io_in[0 : len(pub)] = pub
    io_in[64 : 64 + len(sig)] = sig
    io_in[1536 : 1536 + len(msg)] = msg
    io_orig = bytes(io_in)
    io_out = ctypes.create_string_buffer(4096)
    clobber = ctypes.c_int(0)
    mlen = len(msg) if override_len is None else override_len
    rc = lib.runner_exec(kr, bytes(ctx_in), None, io_orig, io_out, op, mlen, ctypes.byref(clobber))
    assert clobber.value == 0, f"ABI clobber={clobber.value}"
    assert io_out.raw == io_orig, "lms_verify mutated %io buffer!"
    return rc


def run_ct_root(lib, kr, tc: bytes, exp: bytes, tok: int):
    roots = tc + exp
    out_in = bytearray(64)
    struct.pack_into("<Q", out_in, 0, tok)
    out_buf = ctypes.create_string_buffer(64)
    clobber = ctypes.c_int(0)
    rc = lib.runner_exec(kr, roots, None, bytes(out_in), out_buf, 0, 0, ctypes.byref(clobber))
    assert clobber.value == 0, f"ABI clobber={clobber.value}"
    out_tok = struct.unpack_from("<Q", out_buf.raw, 0)[0]
    return rc, out_tok


def main():
    parser = argparse.ArgumentParser(description="Zen 5 PROT_NONE parity harness for Keccak + LMS")
    parser.add_argument("--build-dir", required=True, help="Directory with compiled .so kernels and libzen5_guard.so")
    args = parser.parse_args()
    build_dir = args.build_dir
    lib = load_guard_lib(build_dir)

    rng = random.Random(20261208)
    total_calls = 0

    def so_path(name: str) -> bytes:
        return os.path.join(build_dir, name).encode("utf-8")

    # 1. Test keccak_f1600 (baseline + regalloc)
    k_runners = [
        ("baseline", lib.runner_open(so_path("keccak_f1600_sw.so"), b"keccak_f1600_exec", 1024, 2048)),
        ("regalloc", lib.runner_open(so_path("keccak_f1600_ra.so"), b"keccak_f1600_exec", 1024, 2048)),
    ]
    for name, kr in k_runners:
        assert kr is not None, f"Failed to open keccak {name}"
        rc, out = run_keccak(lib, kr, 2, b"")
        assert rc == 48 and out[1024:1072].hex() == KAT_SHA3_384_EMPTY, f"{name} SHA3-384 empty mismatch"
        rc, out = run_keccak(lib, kr, 3, b"")
        assert rc == 64 and out[1024:1088].hex() == KAT_SHA3_512_EMPTY, f"{name} SHA3-512 empty mismatch"
        rc, out = run_keccak(lib, kr, 3, b"abc")
        assert rc == 64 and out[1024:1088].hex() == KAT_SHA3_512_ABC, f"{name} SHA3-512 abc mismatch"
        rc, out = run_keccak(lib, kr, 4, b"", 32)
        assert rc == 32 and out[1024:1056].hex() == KAT_SHAKE256_EMPTY_32, f"{name} SHAKE256 empty mismatch"
        total_calls += 4

        rc, _ = run_keccak(lib, kr, 99, b"")
        assert rc == -44
        rc, _ = run_keccak(lib, kr, 3, b"x" * 1024)
        assert rc == 64
        io_out = ctypes.create_string_buffer(2048)
        clobber = ctypes.c_int(0)
        rc = lib.runner_exec(kr, bytes(1024), None, bytes(2048), io_out, 3, 1025, ctypes.byref(clobber))
        assert rc == -1 and clobber.value == 0
        total_calls += 3

        for i in range(1500):
            op = (i % 3) + 2
            if i < 20:
                mlen = [0, 1, 71, 72, 73, 103, 104, 105, 135, 136, 137, 200, 272, 512, 1024][i % 15]
            else:
                mlen = rng.randint(0, 1024)
            msg = rng.randbytes(mlen)
            if op == 2:
                exp = hashlib.sha3_384(msg).digest()
                rc, out = run_keccak(lib, kr, 2, msg)
                assert rc == 48 and out[1024:1072] == exp, f"{name} SHA3-384 mismatch len={mlen}"
            elif op == 3:
                exp = hashlib.sha3_512(msg).digest()
                rc, out = run_keccak(lib, kr, 3, msg)
                assert rc == 64 and out[1024:1088] == exp, f"{name} SHA3-512 mismatch len={mlen}"
            else:
                olen = [32, 64, 136, 200, 300, 512][i % 6]
                exp = hashlib.shake_256(msg).digest(olen)
                rc, out = run_keccak(lib, kr, 4, msg, olen)
                assert rc == olen and out[1024:1024 + olen] == exp, f"{name} SHAKE256 mismatch len={mlen} olen={olen}"
            total_calls += 1
        lib.runner_close(kr)

    keccak_calls = total_calls

    # 2. Test lms_verify (baseline + regalloc)
    I = bytes.fromhex("0102030405060708090a0b0c0d0e0f10")
    seed = bytes.fromhex("a0a1a2a3a4a5a6a7a8a9aaabacadaeafb0b1b2b3b4b5b6b7b8b9babbbcbdbebf")
    pub, ots_privs, T = lms_keygen(I, seed)

    valid_sigs = []
    for q in range(32):
        msg = f"CNSA 2.0 firmware image leaf={q} ".encode() + rng.randbytes(rng.randint(0, 200))
        C = rng.randbytes(32)
        sig = lms_sign(I, q, ots_privs[q], T, C, msg)
        valid_sigs.append((q, msg, sig))

    l_runners = [
        ("baseline", lib.runner_open(so_path("lms_verify_sw.so"), b"lms_verify_exec", 4096, 4096)),
        ("regalloc", lib.runner_open(so_path("lms_verify_ra.so"), b"lms_verify_exec", 4096, 4096)),
    ]
    lms_calls = 0
    tamper_rejected = 0
    for name, kr in l_runners:
        assert kr is not None, f"Failed to open lms {name}"
        for q, msg, sig in valid_sigs:
            rc = run_lms(lib, kr, pub, sig, msg)
            assert rc == 0, f"{name} valid sig leaf {q} failed rc={rc}"
            lms_calls += 1

        assert run_lms(lib, kr, pub, valid_sigs[0][2], valid_sigs[0][1], op=2) == -44
        assert run_lms(lib, kr, pub, valid_sigs[0][2], b"", op=1, override_len=1025) == -1
        bad_pub = bytearray(pub); bad_pub[3] ^= 1
        assert run_lms(lib, kr, bytes(bad_pub), valid_sigs[0][2], valid_sigs[0][1]) == -2
        bad_sig_ots = bytearray(valid_sigs[0][2]); bad_sig_ots[7] ^= 1
        assert run_lms(lib, kr, pub, bytes(bad_sig_ots), valid_sigs[0][1]) == -3
        bad_sig_lms = bytearray(valid_sigs[0][2]); bad_sig_lms[1131] ^= 1
        assert run_lms(lib, kr, pub, bytes(bad_sig_lms), valid_sigs[0][1]) == -3
        bad_q = bytearray(valid_sigs[0][2]); struct.pack_into(">I", bad_q, 0, 32)
        assert run_lms(lib, kr, pub, bytes(bad_q), valid_sigs[0][1]) == -4
        lms_calls += 6
        tamper_rejected += 4

        for i in range(500):
            q, msg, sig = valid_sigs[i % 32]
            mode = i % 5
            if mode == 0:
                rc = run_lms(lib, kr, pub, sig, msg)
                assert rc == 0, f"{name} valid trial {i} failed rc={rc}"
            elif mode == 1:
                m2 = bytearray(msg)
                if len(m2) == 0:
                    m2 = bytearray(b"\x01")
                else:
                    m2[rng.randrange(len(m2))] ^= (1 << rng.randrange(8))
                rc = run_lms(lib, kr, pub, sig, bytes(m2))
                assert rc == -33, f"{name} msg tamper accepted rc={rc}"
                tamper_rejected += 1
            elif mode == 2:
                s2 = bytearray(sig)
                pos = rng.randrange(8, 1128)
                s2[pos] ^= (1 << rng.randrange(8))
                rc = run_lms(lib, kr, pub, bytes(s2), msg)
                assert rc == -33, f"{name} sig OTS tamper accepted rc={rc}"
                tamper_rejected += 1
            elif mode == 3:
                s2 = bytearray(sig)
                pos = rng.randrange(1132, 1292)
                s2[pos] ^= (1 << rng.randrange(8))
                rc = run_lms(lib, kr, pub, bytes(s2), msg)
                assert rc == -33, f"{name} path tamper accepted rc={rc}"
                tamper_rejected += 1
            else:
                p2 = bytearray(pub)
                pos = rng.randrange(24, 56)
                p2[pos] ^= (1 << rng.randrange(8))
                rc = run_lms(lib, kr, bytes(p2), sig, msg)
                assert rc == -33, f"{name} root tamper accepted rc={rc}"
                tamper_rejected += 1
            lms_calls += 1
        lib.runner_close(kr)
    total_calls += lms_calls

    # 3. Test lms_ct_root_eq (baseline + regalloc)
    ct_runners = [
        ("baseline", lib.runner_open(so_path("lms_ct_root_eq_sw.so"), b"lms_ct_root_eq_exec", 64, 64)),
        ("regalloc", lib.runner_open(so_path("lms_ct_root_eq_ra.so"), b"lms_ct_root_eq_exec", 64, 64)),
    ]
    ct_calls = 0
    for name, kr in ct_runners:
        assert kr is not None
        for i in range(600):
            root = rng.randbytes(32)
            tok = 0xDEADBEEFCAFEBABE
            if i % 2 == 0:
                rc, out_tok = run_ct_root(lib, kr, root, root, tok)
                assert rc == 0 and out_tok == tok
            else:
                bad = bytearray(root)
                bad[rng.randrange(32)] ^= (1 << rng.randrange(8))
                rc, out_tok = run_ct_root(lib, kr, root, bytes(bad), tok)
                assert rc == -33 and out_tok == 0
            ct_calls += 1
        lib.runner_close(kr)
    total_calls += ct_calls

    print(json.dumps({
        "track": "keccak_lms",
        "status": "PASS",
        "total_calls": total_calls,
        "keccak_calls": keccak_calls,
        "lms_verify_calls": lms_calls,
        "lms_tamper_rejected": tamper_rejected,
        "lms_ct_root_eq_calls": ct_calls,
        "mismatches": 0,
        "abi_clobbers": 0,
        "io_mutations": 0,
        "prot_none_guard_pages": True,
        "poisoned_stack": True,
    }))


if __name__ == "__main__":
    main()

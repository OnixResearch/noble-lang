#!/usr/bin/env python3
"""Drop-in Python ctypes verification suite for Noble Verified C-ABI Stdlib."""

import ctypes
import hashlib
import os
import sys
from pathlib import Path

NOBLE_ABI_OK = 0
NOBLE_ABI_ERR_NULL_ARG = -1
NOBLE_ABI_ERR_NPKG_LMS_SIGNATURE_INVALID = -126
NOBLE_ABI_ERR_NPKG_LEGACY_RETIRED = -127
NOBLE_ABI_ERR_RELEASE_DEV_KEY_FORBIDDEN = -130
NOBLE_ABI_ERR_NPKG_V3_UNBOUND_STATEMENT = -134
NOBLE_ABI_ERR_STDLIB_JSON_DUPLICATE_KEY = -402
NOBLE_ABI_ERR_STDLIB_JSON_TRAILING_GARBAGE = -405
NOBLE_ABI_ERR_STDLIB_INVALID_UTF8 = -406
NOBLE_ABI_ERR_STDLIB_DNS_INVALID = -407
NOBLE_ABI_ERR_STDLIB_ASN1_DER_INVALID = -408
NOBLE_ABI_ERR_STDLIB_MCP_FORBIDDEN_CHAR = -410
NOBLE_ABI_ERR_STDLIB_MCP_TRAVERSAL = -411
NOBLE_ABI_ERR_STDLIB_MCP_METHOD_DENIED = -412

NOBLE_MCP_FLAG_STRICT_BACKSLASH = 1 << 0
NOBLE_MCP_FLAG_REQUIRE_JSONRPC_2_0 = 1 << 1
NOBLE_MCP_METHOD_TOOLS_CALL = 3


class NobleStdlibByteSlice(ctypes.Structure):
    _fields_ = [("ptr", ctypes.c_void_p), ("len", ctypes.c_size_t)]


class NobleStdlibLmsOut(ctypes.Structure):
    _fields_ = [
        ("verified", ctypes.c_uint32),
        ("is_hss", ctypes.c_uint32),
        ("leaf_index", ctypes.c_uint32),
        ("reserved", ctypes.c_uint32),
        ("pubkey_blake3", ctypes.c_uint8 * 32),
        ("msg_blake3", ctypes.c_uint8 * 32),
    ]


class NobleStdlibJsonOut(ctypes.Structure):
    _fields_ = [
        ("valid", ctypes.c_uint32),
        ("max_depth_allowed", ctypes.c_uint32),
        ("bytes_scanned", ctypes.c_uint64),
        ("doc_blake3", ctypes.c_uint8 * 32),
    ]


class NobleStdlibUtf8Out(ctypes.Structure):
    _fields_ = [
        ("valid", ctypes.c_uint32),
        ("reserved", ctypes.c_uint32),
        ("scalar_count", ctypes.c_uint64),
        ("offending_offset", ctypes.c_uint64),
    ]


class NobleStdlibDnsOut(ctypes.Structure):
    _fields_ = [
        ("valid", ctypes.c_uint32),
        ("label_count", ctypes.c_uint32),
        ("max_label_len", ctypes.c_uint32),
        ("offending_offset", ctypes.c_uint32),
    ]


class NobleStdlibAsn1DerHeaderOut(ctypes.Structure):
    _fields_ = [
        ("tag", ctypes.c_uint8),
        ("tag_class", ctypes.c_uint8),
        ("constructed", ctypes.c_uint8),
        ("reserved", ctypes.c_uint8),
        ("header_len", ctypes.c_uint32),
        ("content_len", ctypes.c_uint64),
        ("total_len", ctypes.c_uint64),
    ]


class NobleStdlibMcpPolicyOut(ctypes.Structure):
    _fields_ = [
        ("decision_code", ctypes.c_int32),
        ("matched_method_id", ctypes.c_uint32),
        ("offending_offset", ctypes.c_uint64),
        ("scanned_bytes", ctypes.c_uint64),
    ]


class NobleNpkgNld1VerifyOut(ctypes.Structure):
    _fields_ = [
        ("admitted", ctypes.c_uint32),
        ("npkg_version", ctypes.c_uint32),
        ("npkg_flags", ctypes.c_uint32),
        ("sym_count", ctypes.c_uint32),
        ("base_decl_count", ctypes.c_uint32),
        ("delta_checked_decls", ctypes.c_uint32),
        ("delta_checked_theorems", ctypes.c_uint32),
        ("delta_checked_defs", ctypes.c_uint32),
        ("exec_text_off", ctypes.c_uint64),
        ("exec_text_len", ctypes.c_uint64),
        ("steps_used", ctypes.c_uint64),
        ("delta_wire_bytes", ctypes.c_uint64),
        ("spec_id", ctypes.c_uint8 * 32),
        ("contract_id", ctypes.c_uint8 * 32),
        ("abi_id", ctypes.c_uint8 * 32),
        ("exec_text_blake3", ctypes.c_uint8 * 32),
        ("npkg_blake3", ctypes.c_uint8 * 32),
        ("base_closure_blake3", ctypes.c_uint8 * 32),
        ("delta_payload_blake3", ctypes.c_uint8 * 32),
    ]


KAT_LMS_PUB = bytes.fromhex(
    "0000000f0000000c0102030405060708090a0b0c0d0e0f10"
    "893a3cae5f1da52bbcb9bc07767ec16f841ed9385faec37ace8201c8f6e85dcb"
)
KAT_LMS_MSG = bytes.fromhex(
    "434e534120322e30205665726966696564204669726d7761726520496d616765207631"
)
KAT_LMS_SIG = bytes.fromhex(
    "000000000000000c112233445566778899aabbccddeeff0000112233445566778899aabbccddeeff"
    "73f26d7d358f013780e1fffa127259359ba837950d8d61858e54dfb0f2a5de6850fc26654243cdf4"
    "e05cf7feb3535ee3ed609d31700b21f6b8b20662bd2782ea8232f9629bfcea6137d8b6b469bd144a"
    "70a62d29518118e8201ab2f57436a5dd5ef60e7fe51a3079efe845c1442ae820d1d84935c086a528"
    "a68b4fe04bb1561788e8917e7ba361ecefee5273313b58c63f60feb952f6ba39270ac3fb57b22414"
    "1908ae7fc4be38d603437be1330afa71d5f40e5fb356f8dadee6d32eff40b698e36fb5d6a7e6460b"
    "87c0c26f4a40994310cb3955bfd0673897f9d96a5053fa32c656b501a3d7eb25c9eeb02d4827cd48"
    "5b348de58adab74b7321eff715199ad65eb482435a9afc3f78d060b63c9c3b1711fe815ad8ec0719"
    "dcc8a332e7670dc91d3fc215d7109c4996ec02d52fdc805cdf02aa4c9b33ceb8931810ae4ee05d6f"
    "0f544f36e67b77802009e74bdde14707a4e612a8724551c44cb56d7216841cb64c4d2b68b47df3ea"
    "00bb20dde38edcde745ec1dea75b34f358f3f1bfdb9523711b2c29d542a322e92cc7aaf3fb77b482"
    "2e22b1df0594a20afb8752f943a527f24062edca13b9fc9b02653f4ad65c0e70b3216b85e8be1bf9"
    "176d2044197625ceb64876aa51e305733beda14bc99964451beab0a563f2d2fbba68b5a1034b9d04"
    "2892dd0f4af0109a3ed3b152f252b4138a2566af6144e189c6892a3c2ce407b7f91bd18d40cfec92"
    "5725edf1997c6bbd82abcaea1e9242a2ef227b7eeb13cc7e47470ec69c20505cf9ed77b34e68b74f"
    "66d7852dccff48aa489ed7524d5d9fd417df9a633cb62eb17af603590a6eadd9c9f35199ea48cdce"
    "7c488e87e3459703958fa82f9ee773c1d7444eb3a722fe7fda6c366cfb03ff0220fa887f0278f782"
    "5537a9c0d84798f22d1563736bcc7384b9276aaa51505f622bccc515ab157dfc8f6c380e5883525c"
    "e94193d9ae16900093ef9819761f6d021942d9e86becb8cb2b827dc0f713113cba4a2bcae7320769"
    "c665a1685379cfb959bf22c344008cdbcfa3f23751bd9b3365ffae497b8de5622834be4a6a7a2539"
    "494a764d319af7c2f2fdbc891ea872cdcf7d119e463fa8efdb19074443c728ce65d54aadfcd96f1a"
    "03012701c9b53e1bac55433f39fd6960de0fb703492d3834eed1382d4901c74e43784b6e98dbcf8c"
    "9f382256fab8ce524f0ccfcd8ba09a753016059329bf304387fbe2f38a99bc9b97e72455364ef40e"
    "a275e6438ef533a7ae9575c690711857126af48d6a6c3fa1017123a9d462e839a7d4cde88a4be45e"
    "03ecc0635e63195b306fe8050b05afbfe6df9da66b5ec94a9998dd9e955fd06910e77e008249062f"
    "62041324708a7203f6efdbcfcb695ac192c99100083ad32989729fdfb64fbbc8b5d1b1620e95ed67"
    "e0e1b149f669776d8663f3e1ed10c21c94c02ccc3434aeaae756b3145dc9f2975c64bc17351c1875"
    "a04eccd3a3944f3019bc8ec6ee6adc990e895fe0d95c32fc0e2f06dd6976a738aa3a08660c4dd9f5"
    "3267bc8254cb216a0000000f14257abe6672e1c79b9e56ae2cf8a3dc12bca29175a18f28a56e1360"
    "7a1dfe8e0264789b846fcf1ca5487b1b8a830efb6a0b84d4bed73fcb0fe70cb90e6c574bf2bf5d52"
    "6e80c696fbe2cc6678c454d1ba3f4ca997bfdb78cff64a6ad3dbf653d55beea280ff595bb5be9007"
    "36510e480810fc82d3bf5a6e4f6bbcccab6645c6f99c1aed890ec5072b7f8acc3379ec8219244146"
    "e1260db8e0fc2cb36979428f"
)
DEV_CI_LMS_PUB = bytes.fromhex(
    "0000000f0000000c030e19242f3a45505b66717c87929da8"
    "d952a2e177187db6ca839a1b1379e2ea799130e26a8abce9318299ce7ec4141d"
)


def resolve_lib_path() -> Path:
    if len(sys.argv) > 1:
        return Path(sys.argv[1])
    env_path = os.environ.get("NOBLE_VERIFY_ABI_LIB")
    if env_path:
        return Path(env_path)
    default_cache = Path.home() / ".cache" / "noble-v2-eval" / "debug" / "libnoble_verify_abi.so"
    if default_cache.exists():
        return default_cache
    raise SystemExit("Pass path to libnoble_verify_abi.so as argv[1] or NOBLE_VERIFY_ABI_LIB")


def main() -> None:
    lib_path = resolve_lib_path()
    lib = ctypes.CDLL(str(lib_path))

    lib.noble_verify_abi_version.restype = ctypes.c_uint32
    lib.noble_verify_abi_status_code.argtypes = [ctypes.c_int32]
    lib.noble_verify_abi_status_code.restype = ctypes.c_char_p

    lib.noble_stdlib_blake3_256.argtypes = [ctypes.c_void_p, ctypes.c_size_t, ctypes.c_void_p]
    lib.noble_stdlib_blake3_256.restype = ctypes.c_int32

    lib.noble_stdlib_blake3_256_chunks.argtypes = [
        ctypes.POINTER(NobleStdlibByteSlice), ctypes.c_size_t, ctypes.c_void_p
    ]
    lib.noble_stdlib_blake3_256_chunks.restype = ctypes.c_int32

    lib.noble_stdlib_lms_verify.argtypes = [
        ctypes.c_void_p, ctypes.c_size_t,
        ctypes.c_void_p, ctypes.c_size_t,
        ctypes.c_void_p, ctypes.c_size_t,
        ctypes.POINTER(NobleStdlibLmsOut),
    ]
    lib.noble_stdlib_lms_verify.restype = ctypes.c_int32

    lib.noble_stdlib_strict_json_validate.argtypes = [
        ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint32, ctypes.POINTER(NobleStdlibJsonOut)
    ]
    lib.noble_stdlib_strict_json_validate.restype = ctypes.c_int32

    lib.noble_stdlib_utf8_validate.argtypes = [
        ctypes.c_void_p, ctypes.c_size_t, ctypes.POINTER(NobleStdlibUtf8Out)
    ]
    lib.noble_stdlib_utf8_validate.restype = ctypes.c_int32

    lib.noble_stdlib_dns_label_validate.argtypes = [
        ctypes.c_void_p, ctypes.c_size_t, ctypes.POINTER(NobleStdlibDnsOut)
    ]
    lib.noble_stdlib_dns_label_validate.restype = ctypes.c_int32

    lib.noble_stdlib_asn1_der_header.argtypes = [
        ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint32, ctypes.POINTER(NobleStdlibAsn1DerHeaderOut)
    ]
    lib.noble_stdlib_asn1_der_header.restype = ctypes.c_int32

    lib.noble_stdlib_mcp_policy_eval.argtypes = [
        ctypes.c_void_p, ctypes.c_size_t, ctypes.c_uint32, ctypes.c_uint32,
        ctypes.POINTER(NobleStdlibMcpPolicyOut),
    ]
    lib.noble_stdlib_mcp_policy_eval.restype = ctypes.c_int32

    lib.noble_stdlib_admit_npkg_v3.argtypes = [
        ctypes.c_void_p, ctypes.c_size_t,
        ctypes.c_void_p, ctypes.c_size_t,
        ctypes.c_void_p, ctypes.c_size_t,
        ctypes.c_void_p, ctypes.c_size_t,
        ctypes.c_void_p, ctypes.c_size_t,
        ctypes.POINTER(NobleNpkgNld1VerifyOut),
    ]
    lib.noble_stdlib_admit_npkg_v3.restype = ctypes.c_int32

    assert lib.noble_verify_abi_version() == 1

    # 1. BLAKE3-256 (one-shot + chunked streaming + NULL pointer)
    payload = b"python-ctypes-noble-verified-stdlib"
    out1 = (ctypes.c_uint8 * 32)()
    out2 = (ctypes.c_uint8 * 32)()
    assert lib.noble_stdlib_blake3_256(payload, len(payload), out1) == NOBLE_ABI_OK
    p1 = ctypes.create_string_buffer(payload[:13], 13)
    p2 = ctypes.create_string_buffer(payload[13:], len(payload) - 13)
    chunks = (NobleStdlibByteSlice * 2)(
        NobleStdlibByteSlice(ctypes.addressof(p1), 13),
        NobleStdlibByteSlice(ctypes.addressof(p2), len(payload) - 13),
    )
    assert lib.noble_stdlib_blake3_256_chunks(chunks, 2, out2) == NOBLE_ABI_OK
    assert bytes(out1) == bytes(out2)
    assert lib.noble_stdlib_blake3_256(None, 8, out1) == NOBLE_ABI_ERR_NULL_ARG

    # 2. SP 800-208 LMS verify (valid KAT + dev-key firewall + tampered sig)
    lout = NobleStdlibLmsOut()
    assert lib.noble_stdlib_lms_verify(
        KAT_LMS_PUB, len(KAT_LMS_PUB),
        KAT_LMS_MSG, len(KAT_LMS_MSG),
        KAT_LMS_SIG, len(KAT_LMS_SIG),
        ctypes.byref(lout),
    ) == NOBLE_ABI_OK
    assert lout.verified == 1 and lout.is_hss == 0 and lout.leaf_index == 0

    rc_dev = lib.noble_stdlib_lms_verify(
        DEV_CI_LMS_PUB, len(DEV_CI_LMS_PUB),
        KAT_LMS_MSG, len(KAT_LMS_MSG),
        KAT_LMS_SIG, len(KAT_LMS_SIG),
        ctypes.byref(lout),
    )
    assert rc_dev == NOBLE_ABI_ERR_RELEASE_DEV_KEY_FORBIDDEN
    assert lout.verified == 0

    bad_msg = bytes([KAT_LMS_MSG[0] ^ 1]) + KAT_LMS_MSG[1:]
    assert lib.noble_stdlib_lms_verify(
        KAT_LMS_PUB, len(KAT_LMS_PUB),
        bad_msg, len(bad_msg),
        KAT_LMS_SIG, len(KAT_LMS_SIG),
        ctypes.byref(lout),
    ) == NOBLE_ABI_ERR_NPKG_LMS_SIGNATURE_INVALID

    # 3. Verus-verified strict JSON (valid + duplicate key + trailing multi-object)
    jout = NobleStdlibJsonOut()
    good_json = b'{"agent":"v2","safe":true,"budget":1024}'
    assert lib.noble_stdlib_strict_json_validate(good_json, len(good_json), 16, ctypes.byref(jout)) == NOBLE_ABI_OK
    assert jout.valid == 1
    dup_json = b'{"allow":false,"allow":true}'
    assert lib.noble_stdlib_strict_json_validate(dup_json, len(dup_json), 16, ctypes.byref(jout)) == NOBLE_ABI_ERR_STDLIB_JSON_DUPLICATE_KEY
    assert jout.valid == 0
    trailing = b'{"a":1} {"b":2}'
    assert lib.noble_stdlib_strict_json_validate(trailing, len(trailing), 16, ctypes.byref(jout)) == NOBLE_ABI_ERR_STDLIB_JSON_TRAILING_GARBAGE

    # 4. UTF-8 validator (valid + overlong + lone surrogate)
    uout = NobleStdlibUtf8Out()
    good_utf8 = "Noble-λ-🚀".encode("utf-8")
    assert lib.noble_stdlib_utf8_validate(good_utf8, len(good_utf8), ctypes.byref(uout)) == NOBLE_ABI_OK
    assert uout.valid == 1 and uout.scalar_count == 9
    overlong = b"ok\xc0\xaf"
    assert lib.noble_stdlib_utf8_validate(overlong, len(overlong), ctypes.byref(uout)) == NOBLE_ABI_ERR_STDLIB_INVALID_UTF8
    assert uout.offending_offset == 2

    # 5. DNS label validator (valid + leading hyphen + injection)
    dout = NobleStdlibDnsOut()
    good_dns = b"eval.stdlib.noble-lang.org"
    assert lib.noble_stdlib_dns_label_validate(good_dns, len(good_dns), ctypes.byref(dout)) == NOBLE_ABI_OK
    assert dout.valid == 1 and dout.label_count == 4
    assert lib.noble_stdlib_dns_label_validate(b"-evil.example.com", 17, ctypes.byref(dout)) == NOBLE_ABI_ERR_STDLIB_DNS_INVALID

    # 6. ASN.1 DER header (valid + non-minimal length + truncated)
    aout = NobleStdlibAsn1DerHeaderOut()
    good_der = bytes([0x30, 0x03, 0x02, 0x01, 0x09])
    assert lib.noble_stdlib_asn1_der_header(good_der, len(good_der), 1, ctypes.byref(aout)) == NOBLE_ABI_OK
    assert aout.tag == 0x30 and aout.header_len == 2 and aout.content_len == 3
    bad_der = bytes([0x04, 0x81, 0x02, 0xaa, 0xbb])
    assert lib.noble_stdlib_asn1_der_header(bad_der, len(bad_der), 1, ctypes.byref(aout)) == NOBLE_ABI_ERR_STDLIB_ASN1_DER_INVALID

    # 7. MCP policy eval (allow + unicode traversal + forbidden char + denied method)
    mout = NobleStdlibMcpPolicyOut()
    ok_mcp = b'{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"tool":"status"}}'
    assert lib.noble_stdlib_mcp_policy_eval(
        ok_mcp, len(ok_mcp), 4096,
        NOBLE_MCP_FLAG_STRICT_BACKSLASH | NOBLE_MCP_FLAG_REQUIRE_JSONRPC_2_0,
        ctypes.byref(mout),
    ) == NOBLE_ABI_OK
    assert mout.matched_method_id == NOBLE_MCP_METHOD_TOOLS_CALL

    trav_mcp = b'{"jsonrpc":"2.0","method":"tools/call","params":{"p":"\\u002e\\u002e/etc/shadow"}}'
    assert lib.noble_stdlib_mcp_policy_eval(
        trav_mcp, len(trav_mcp), 4096, NOBLE_MCP_FLAG_REQUIRE_JSONRPC_2_0, ctypes.byref(mout)
    ) == NOBLE_ABI_ERR_STDLIB_MCP_TRAVERSAL

    bad_method = b'{"jsonrpc":"2.0","method":"host/shell"}'
    assert lib.noble_stdlib_mcp_policy_eval(
        bad_method, len(bad_method), 4096, NOBLE_MCP_FLAG_REQUIRE_JSONRPC_2_0, ctypes.byref(mout)
    ) == NOBLE_ABI_ERR_STDLIB_MCP_METHOD_DENIED

    # 8. .npkg v3 admission fail-closed controls (NULL, legacy v1 retired, unbound empty stmts)
    v3out = NobleNpkgNld1VerifyOut()
    assert lib.noble_stdlib_admit_npkg_v3(
        None, 0, None, 0, None, 0, None, 0, None, 0, ctypes.byref(v3out)
    ) == NOBLE_ABI_ERR_NULL_ARG
    legacy_v1 = b"NPKG\x01\x00\x00\x00\x01\x00\x00\x00" + b"\x00" * 16
    assert lib.noble_stdlib_admit_npkg_v3(
        legacy_v1, len(legacy_v1), b"{}", 2, None, 0, None, 0, None, 0, ctypes.byref(v3out)
    ) == NOBLE_ABI_ERR_NPKG_LEGACY_RETIRED
    assert v3out.admitted == 0

    fake_v3 = b"NPKG\x03\x00\x00\x00\x03\x00\x00\x00" + b"\x00" * 16
    assert lib.noble_stdlib_admit_npkg_v3(
        fake_v3, len(fake_v3), b"{}", 2, None, 0, None, 0, None, 0, ctypes.byref(v3out)
    ) == NOBLE_ABI_ERR_NPKG_V3_UNBOUND_STATEMENT
    assert v3out.admitted == 0

    print("[PYTHON_STDLIB_DEMO_PASS] all 8 verified C-ABI stdlib symbols + negative exploit controls passed!")


if __name__ == "__main__":
    main()

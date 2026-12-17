#include "noble_stdlib.h"

#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int hex_nibble(char c) {
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    if (c >= 'A' && c <= 'F') return c - 'A' + 10;
    return -1;
}

static size_t decode_hex(const char *hex, uint8_t *out, size_t max_out) {
    size_t n = strlen(hex);
    assert((n % 2) == 0);
    size_t bytes = n / 2;
    assert(bytes <= max_out);
    for (size_t i = 0; i < bytes; i++) {
        int hi = hex_nibble(hex[2 * i]);
        int lo = hex_nibble(hex[2 * i + 1]);
        assert(hi >= 0 && lo >= 0);
        out[i] = (uint8_t)((hi << 4) | lo);
    }
    return bytes;
}

/* Official SP 800-208 LMS_SHAKE_M32_H5 KAT vector (`pqc-lms-cnsa2.v1.json`) */
static const char *KAT_LMS_PUB_HEX =
    "0000000f0000000c0102030405060708090a0b0c0d0e0f10"
    "893a3cae5f1da52bbcb9bc07767ec16f841ed9385faec37ace8201c8f6e85dcb";

static const char *KAT_LMS_MSG_HEX =
    "434e534120322e30205665726966696564204669726d7761726520496d616765207631";

static const char *KAT_LMS_SIG_HEX =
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
    "e1260db8e0fc2cb36979428f";

/* Forbidden DEV_CI_LMS_PUBKEY_BLAKE3 (56 bytes) */
static const char *DEV_CI_LMS_PUB_HEX =
    "0000000f0000000c030e19242f3a45505b66717c87929da8"
    "d952a2e177187db6ca839a1b1379e2ea799130e26a8abce9318299ce7ec4141d";

int main(void) {
    assert(noble_verify_abi_version() == 1u);

    /* 1. BLAKE3-256 streaming + one-shot + NULL rejection */
    const uint8_t msg[] = "noble-c-stdlib-verified-hash";
    uint8_t digest_one[32];
    uint8_t digest_stream[32];
    assert(noble_stdlib_blake3_256(msg, sizeof(msg) - 1, digest_one) == NOBLE_ABI_OK);
    NobleStdlibByteSlice chunks[2] = {
        { msg, 12 },
        { msg + 12, (sizeof(msg) - 1) - 12 }
    };
    assert(noble_stdlib_blake3_256_chunks(chunks, 2, digest_stream) == NOBLE_ABI_OK);
    assert(memcmp(digest_one, digest_stream, 32) == 0);
    assert(noble_stdlib_blake3_256(NULL, 5, digest_one) == NOBLE_ABI_ERR_NULL_ARG);
    assert(noble_stdlib_blake3_256(msg, 5, NULL) == NOBLE_ABI_ERR_NULL_ARG);

    /* Overlapping in-place BLAKE3-256 (exact overlap, partial overlap, and chunked overlap) */
    uint8_t inplace_buf[64];
    memcpy(inplace_buf, msg, sizeof(msg) - 1);
    assert(noble_stdlib_blake3_256(inplace_buf, sizeof(msg) - 1, inplace_buf) == NOBLE_ABI_OK);
    assert(memcmp(inplace_buf, digest_stream, 32) == 0);

    memcpy(inplace_buf, msg, sizeof(msg) - 1);
    assert(noble_stdlib_blake3_256(inplace_buf, sizeof(msg) - 1, inplace_buf + 4) == NOBLE_ABI_OK);
    assert(memcmp(inplace_buf + 4, digest_stream, 32) == 0);

    memcpy(inplace_buf, msg, sizeof(msg) - 1);
    NobleStdlibByteSlice overlap_chunks[2] = {
        { inplace_buf, 12 },
        { inplace_buf + 12, (sizeof(msg) - 1) - 12 }
    };
    assert(noble_stdlib_blake3_256_chunks(overlap_chunks, 2, inplace_buf) == NOBLE_ABI_OK);
    assert(memcmp(inplace_buf, digest_stream, 32) == 0);

    /* 2. SP 800-208 LMS verify (valid KAT + DEV_CI_LMS_PUBKEY_BLAKE3 firewall) */
    uint8_t pk[56], lms_msg[64], sig[1292], dev_pk[56];
    size_t pk_len = decode_hex(KAT_LMS_PUB_HEX, pk, sizeof(pk));
    size_t lms_msg_len = decode_hex(KAT_LMS_MSG_HEX, lms_msg, sizeof(lms_msg));
    size_t sig_len = decode_hex(KAT_LMS_SIG_HEX, sig, sizeof(sig));
    size_t dev_pk_len = decode_hex(DEV_CI_LMS_PUB_HEX, dev_pk, sizeof(dev_pk));
    assert(pk_len == 56 && sig_len == 1292 && dev_pk_len == 56);

    /* Exercise intentionally unaligned output buffer (offset +1 byte) to verify zero alignment UB */
    uint8_t unaligned_lms_buf[sizeof(NobleStdlibLmsOut) + 1];
    memset(unaligned_lms_buf, 0, sizeof(unaligned_lms_buf));
    NobleStdlibLmsOut *unaligned_lms_out = (NobleStdlibLmsOut *)(unaligned_lms_buf + 1);
    assert(noble_stdlib_lms_verify(pk, pk_len, lms_msg, lms_msg_len, sig, sig_len, unaligned_lms_out) == NOBLE_ABI_OK);
    NobleStdlibLmsOut lms_out;
    memcpy(&lms_out, unaligned_lms_buf + 1, sizeof(lms_out));
    assert(lms_out.verified == 1u && lms_out.is_hss == 0u && lms_out.leaf_index == 0u);

    /* Dev-CI key MUST be rejected with NOBLE_ABI_ERR_RELEASE_DEV_KEY_FORBIDDEN (-130) */
    int32_t dev_rc = noble_stdlib_lms_verify(dev_pk, dev_pk_len, lms_msg, lms_msg_len, sig, sig_len, &lms_out);
    assert(dev_rc == NOBLE_ABI_ERR_RELEASE_DEV_KEY_FORBIDDEN);
    assert(lms_out.verified == 0u);

    /* Tampered message byte MUST be rejected */
    lms_msg[0] ^= 0x01;
    assert(noble_stdlib_lms_verify(pk, pk_len, lms_msg, lms_msg_len, sig, sig_len, &lms_out)
           == NOBLE_ABI_ERR_NPKG_LMS_SIGNATURE_INVALID);

    /* 3. Verus-verified strict JSON (valid + duplicate key + trailing garbage + depth) */
    const char *ok_json = "{\"id\":42,\"name\":\"noble\",\"nested\":{\"ok\":true}}";
    NobleStdlibJsonOut jout;
    assert(noble_stdlib_strict_json_validate((const uint8_t *)ok_json, strlen(ok_json), 16, &jout) == NOBLE_ABI_OK);
    assert(jout.valid == 1u);

    const char *dup_json = "{\"role\":\"user\",\"role\":\"admin\"}";
    assert(noble_stdlib_strict_json_validate((const uint8_t *)dup_json, strlen(dup_json), 16, &jout)
           == NOBLE_ABI_ERR_STDLIB_JSON_DUPLICATE_KEY);
    assert(jout.valid == 0u);

    const char *trailing_json = "{\"a\":1}{\"b\":2}";
    assert(noble_stdlib_strict_json_validate((const uint8_t *)trailing_json, strlen(trailing_json), 16, &jout)
           == NOBLE_ABI_ERR_STDLIB_JSON_TRAILING_GARBAGE);

    /* 4. Verus-backed UTF-8 validator (valid + overlong '/' + lone surrogate) */
    const uint8_t ok_utf8[] = { 'N', 'o', 'b', 'l', 'e', 0xce, 0xbb, 0xf0, 0x9f, 0x9a, 0x80 };
    NobleStdlibUtf8Out uout;
    assert(noble_stdlib_utf8_validate(ok_utf8, sizeof(ok_utf8), &uout) == NOBLE_ABI_OK);
    assert(uout.valid == 1u && uout.scalar_count == 7u);

    const uint8_t overlong_utf8[] = { 'a', 0xc0, 0xaf };
    assert(noble_stdlib_utf8_validate(overlong_utf8, sizeof(overlong_utf8), &uout)
           == NOBLE_ABI_ERR_STDLIB_INVALID_UTF8);
    assert(uout.offending_offset == 1u);

    const uint8_t surrogate_utf8[] = { 0xed, 0xa0, 0x80 };
    assert(noble_stdlib_utf8_validate(surrogate_utf8, sizeof(surrogate_utf8), &uout)
           == NOBLE_ABI_ERR_STDLIB_INVALID_UTF8);

    /* 5. DNS label validator (valid + leading hyphen + empty label + injection) */
    const char *ok_dns = "verify.v2.noble-lang.org";
    NobleStdlibDnsOut dout;
    assert(noble_stdlib_dns_label_validate((const uint8_t *)ok_dns, strlen(ok_dns), &dout) == NOBLE_ABI_OK);
    assert(dout.valid == 1u && dout.label_count == 4u);

    const char *bad_dns = "a..b.com";
    assert(noble_stdlib_dns_label_validate((const uint8_t *)bad_dns, strlen(bad_dns), &dout)
           == NOBLE_ABI_ERR_STDLIB_DNS_INVALID);

    const char *inject_dns = "host;rm -rf /";
    assert(noble_stdlib_dns_label_validate((const uint8_t *)inject_dns, strlen(inject_dns), &dout)
           == NOBLE_ABI_ERR_STDLIB_DNS_INVALID);

    /* 6. ASN.1 DER TLV header (valid + indefinite length + non-minimal long form) */
    const uint8_t ok_der[] = { 0x30, 0x03, 0x02, 0x01, 0x07 };
    NobleStdlibAsn1DerHeaderOut aout;
    assert(noble_stdlib_asn1_der_header(ok_der, sizeof(ok_der), 1, &aout) == NOBLE_ABI_OK);
    assert(aout.tag == 0x30 && aout.constructed == 1 && aout.header_len == 2 && aout.content_len == 3);

    const uint8_t indef_der[] = { 0x30, 0x80, 0x00, 0x00 };
    assert(noble_stdlib_asn1_der_header(indef_der, sizeof(indef_der), 1, &aout)
           == NOBLE_ABI_ERR_STDLIB_ASN1_DER_INVALID);

    const uint8_t nonmin_der[] = { 0x04, 0x81, 0x01, 0xff };
    assert(noble_stdlib_asn1_der_header(nonmin_der, sizeof(nonmin_der), 1, &aout)
           == NOBLE_ABI_ERR_STDLIB_ASN1_DER_INVALID);

    /* 7. MCP policy eval (valid tools/call + unicode traversal + shell metachar + bad method) */
    const char *ok_mcp = "{\"jsonrpc\":\"2.0\",\"id\":7,\"method\":\"tools/call\",\"params\":{\"name\":\"inspect\"}}";
    NobleStdlibMcpPolicyOut mout;
    assert(noble_stdlib_mcp_policy_eval(
               (const uint8_t *)ok_mcp, strlen(ok_mcp), 4096,
               NOBLE_MCP_FLAG_STRICT_BACKSLASH | NOBLE_MCP_FLAG_REQUIRE_JSONRPC_2_0, &mout)
           == NOBLE_ABI_OK);
    assert(mout.matched_method_id == NOBLE_MCP_METHOD_TOOLS_CALL);

    const char *trav_mcp = "{\"jsonrpc\":\"2.0\",\"method\":\"tools/call\",\"params\":{\"path\":\"\\u002e\\u002e/secret\"}}";
    assert(noble_stdlib_mcp_policy_eval(
               (const uint8_t *)trav_mcp, strlen(trav_mcp), 4096,
               NOBLE_MCP_FLAG_REQUIRE_JSONRPC_2_0, &mout)
           == NOBLE_ABI_ERR_STDLIB_MCP_TRAVERSAL);

    const char *shell_mcp = "{\"jsonrpc\":\"2.0\",\"method\":\"tools/call\",\"params\":{\"cmd\":\"ls;id\"}}";
    assert(noble_stdlib_mcp_policy_eval(
               (const uint8_t *)shell_mcp, strlen(shell_mcp), 4096,
               NOBLE_MCP_FLAG_REQUIRE_JSONRPC_2_0, &mout)
           == NOBLE_ABI_ERR_STDLIB_MCP_FORBIDDEN_CHAR);

    /* Unknown non-zero MCP flag bit MUST fail closed with NOBLE_ABI_ERR_INVALID_ARG */
    assert(noble_stdlib_mcp_policy_eval(
               (const uint8_t *)ok_mcp, strlen(ok_mcp), 4096,
               NOBLE_MCP_FLAG_REQUIRE_JSONRPC_2_0 | (1u << 2), &mout)
           == NOBLE_ABI_ERR_INVALID_ARG);
    assert(mout.decision_code == NOBLE_ABI_ERR_INVALID_ARG);

    /* 8. .npkg v3 statement-bound admission fail-closed controls (NULL & empty stmts) */
    NobleNpkgNld1VerifyOut v3out;
    assert(noble_stdlib_admit_npkg_v3(NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, &v3out)
           == NOBLE_ABI_ERR_NULL_ARG);
    const uint8_t dummy[16] = { 'N', 'P', 'K', 'G', 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 };
    assert(noble_stdlib_admit_npkg_v3(dummy, sizeof(dummy), dummy, 4, NULL, 0, NULL, 0, NULL, 0, &v3out)
           == NOBLE_ABI_ERR_NPKG_LEGACY_RETIRED);
    assert(v3out.admitted == 0u);

    printf("[C_STDLIB_TEST_PASS] all 8 verified C-ABI stdlib symbols + unaligned + negative exploit controls passed!\n");
    return 0;
}

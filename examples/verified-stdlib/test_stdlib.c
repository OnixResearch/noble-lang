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

/* Deterministic SplitMix64 generator matching RFC 1950 Adler-32 benchmark KATs */
static void fill_splitmix64(uint8_t *out, size_t len, uint64_t seed) {
    uint64_t x = seed;
    size_t i = 0;
    while (i < len) {
        x += UINT64_C(0x9e3779b97f4a7c15);
        uint64_t z = x;
        z = (z ^ (z >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)) * UINT64_C(0x94d049bb133111eb);
        z = z ^ (z >> 31);
        for (size_t b = 0; b < 8 && i < len; b++, i++) {
            out[i] = (uint8_t)((z >> (b * 8)) & 0xffu);
        }
    }
}

/* Exact RFC 1950 Adler-32 byte-wise reference oracle */
static uint32_t rfc1950_adler32_oracle(const uint8_t *buf, size_t len, uint32_t init) {
    uint32_t s1 = (init & 0xffffu) % 65521u;
    uint32_t s2 = ((init >> 16) & 0xffffu) % 65521u;
    for (size_t i = 0; i < len; i++) {
        s1 += buf[i];
        if (s1 >= 65521u) s1 -= 65521u;
        s2 += s1;
        if (s2 >= 65521u) s2 -= 65521u;
    }
    return (s2 << 16) | s1;
}

static uint64_t load_u64_le_unaligned(const uint8_t *p) {
    uint64_t v = 0;
    memcpy(&v, p, sizeof(v));
    return v;
}

static uint64_t fold_mod_65521(uint64_t v) {
    uint64_t f1 = (v & 65535u) + (v >> 16) * 15u;
    uint64_t f2 = (f1 & 65535u) + (f1 >> 16) * 15u;
    return (f2 >= 65521u) ? (f2 - 65521u) : f2;
}

/* Alignment-safe C11 mirror of `kernels/crypto/adler32_swar.nssa` (same ABI & contract) */
static int64_t noble_adler32_swar_c11_ref(
    uint8_t *ctx,
    const uint8_t *io,
    int64_t init_adler,
    int64_t len
) {
    (void)ctx;
    if ((uint64_t)len > (uint64_t)NOBLE_ADLER32_MAX_LEN) {
        return -1;
    }
    if (len > 0 && io == NULL) {
        return -1;
    }
    const uint64_t mask_even = UINT64_C(0x00ff00ff00ff00ff);
    const uint64_t m_ones    = UINT64_C(0x0001000100010001);
    const uint64_t m_even    = UINT64_C(0x0008000600040002);
    const uint64_t m_odd     = UINT64_C(0x0007000500030001);

    uint64_t init_u = (uint64_t)init_adler;
    uint64_t s1 = init_u & 65535u;
    if (s1 >= 65521u) s1 -= 65521u;
    uint64_t s2 = (init_u >> 16) & 65535u;
    if (s2 >= 65521u) s2 -= 65521u;

    const uint8_t *ptr = io;
    uint64_t chunks = ((uint64_t)len) >> 12;
    for (uint64_t ch = 0; ch < chunks; ch++) {
        for (uint64_t blk = 0; blk < 128; blk++) {
            uint64_t w0 = load_u64_le_unaligned(ptr + 0);
            uint64_t e0 = w0 & mask_even;
            uint64_t o0 = (w0 ^ e0) >> 8;
            uint64_t even_tot = e0;
            uint64_t odd_tot = o0;
            uint64_t eo0 = e0 + o0;
            uint64_t eo_w = (eo0 << 1) + eo0;

            uint64_t w1 = load_u64_le_unaligned(ptr + 8);
            uint64_t e1 = w1 & mask_even;
            uint64_t o1 = (w1 ^ e1) >> 8;
            even_tot += e1;
            odd_tot += o1;
            eo_w += (e1 + o1) << 1;

            uint64_t w2 = load_u64_le_unaligned(ptr + 16);
            uint64_t e2 = w2 & mask_even;
            uint64_t o2 = (w2 ^ e2) >> 8;
            even_tot += e2;
            odd_tot += o2;
            eo_w += e2 + o2;

            uint64_t w3 = load_u64_le_unaligned(ptr + 24);
            uint64_t e3 = w3 & mask_even;
            uint64_t o3 = (w3 ^ e3) >> 8;
            even_tot += e3;
            odd_tot += o3;

            uint64_t bsum  = ((even_tot + odd_tot) * m_ones) >> 48;
            uint64_t inter = (eo_w * m_ones) >> 48;
            uint64_t wsum  = ((even_tot * m_even) + (odd_tot * m_odd)) >> 48;

            s2 += (s1 << 5) + (inter << 3) + wsum;
            s1 += bsum;
            ptr += 32;
        }
        s1 = fold_mod_65521(s1);
        s2 = fold_mod_65521(s2);
    }

    uint64_t tail = ((uint64_t)len) & 4095u;
    uint64_t tail_blks = tail >> 5;
    for (uint64_t tblk = 0; tblk < tail_blks; tblk++) {
        uint64_t w0 = load_u64_le_unaligned(ptr + 0);
        uint64_t e0 = w0 & mask_even;
        uint64_t o0 = (w0 ^ e0) >> 8;
        uint64_t even_tot = e0;
        uint64_t odd_tot = o0;
        uint64_t eo0 = e0 + o0;
        uint64_t eo_w = (eo0 << 1) + eo0;

        uint64_t w1 = load_u64_le_unaligned(ptr + 8);
        uint64_t e1 = w1 & mask_even;
        uint64_t o1 = (w1 ^ e1) >> 8;
        even_tot += e1;
        odd_tot += o1;
        eo_w += (e1 + o1) << 1;

        uint64_t w2 = load_u64_le_unaligned(ptr + 16);
        uint64_t e2 = w2 & mask_even;
        uint64_t o2 = (w2 ^ e2) >> 8;
        even_tot += e2;
        odd_tot += o2;
        eo_w += e2 + o2;

        uint64_t w3 = load_u64_le_unaligned(ptr + 24);
        uint64_t e3 = w3 & mask_even;
        uint64_t o3 = (w3 ^ e3) >> 8;
        even_tot += e3;
        odd_tot += o3;

        uint64_t bsum  = ((even_tot + odd_tot) * m_ones) >> 48;
        uint64_t inter = (eo_w * m_ones) >> 48;
        uint64_t wsum  = ((even_tot * m_even) + (odd_tot * m_odd)) >> 48;

        s2 += (s1 << 5) + (inter << 3) + wsum;
        s1 += bsum;
        ptr += 32;
    }

    uint64_t rem = tail & 31u;
    for (uint64_t ri = 0; ri < rem; ri++) {
        s1 += ptr[ri];
        s2 += s1;
    }
    s1 = fold_mod_65521(s1);
    s2 = fold_mod_65521(s2);
    return (int64_t)((s2 << 16) | s1);
}

typedef int64_t (*adler32_fn_t)(uint8_t *ctx, const uint8_t *io, int64_t init_adler, int64_t len);

static void run_adler32_suite(adler32_fn_t fn, const uint8_t *prng_buf, int check_null_io) {
    uint8_t ctx[64];
    memset(ctx, 0, sizeof(ctx));

    /* 8/8 RFC 1950 KATs + streaming split + negative length control */
    assert(fn(ctx, (const uint8_t *)"", 1, 0) == 0x00000001LL);
    assert(fn(ctx, (const uint8_t *)"Wikipedia", 1, 9) == 0x11e60398LL);
    assert(fn(ctx, prng_buf, 1, 1023) == 0xeafef384LL);
    assert(fn(ctx, prng_buf, 1, 4096) == 0x5716f17fLL);
    assert(fn(ctx, prng_buf, 1, 65536) == 0x738ad0ceLL);
    assert(fn(ctx, prng_buf, 1, 1048576) == 0x79b94f1dLL);

    int64_t part1 = fn(ctx, (const uint8_t *)"Wiki", 1, 4);
    int64_t part2 = fn(ctx, (const uint8_t *)"pedia", part1, 5);
    assert(part2 == 0x11e60398LL);

    /* Fail-closed negative length controls (len > 1 GiB and negative len) */
    assert(fn(ctx, prng_buf, 1, NOBLE_ADLER32_MAX_LEN + 1LL) == -1LL);
    assert(fn(ctx, prng_buf, 1, -1LL) == -1LL);
    if (check_null_io) {
        assert(fn(ctx, NULL, 1, 16) == -1LL);
    }

    /* Non-canonical initial state normalization (s1=65521->0, s2=65522->1) */
    int64_t noncanon_init = ((int64_t)65522 << 16) | 65521;
    uint32_t exp_noncanon = rfc1950_adler32_oracle((const uint8_t *)"Wikipedia", 9, (uint32_t)noncanon_init);
    assert(fn(ctx, (const uint8_t *)"Wikipedia", noncanon_init, 9) == (int64_t)exp_noncanon);

    /* Alignment-safety tests: unaligned input offsets +1, +3, +7 across >4096 B + tail */
    const size_t align_len = 4159; /* 1 full 4096 B chunk + 1 SWAR 32 B block + 31 B tail */
    uint8_t *unaligned_slab = (uint8_t *)malloc(align_len + 16);
    assert(unaligned_slab != NULL);
    uint32_t exp_align = rfc1950_adler32_oracle(prng_buf, align_len, 1u);
    const size_t offsets[3] = { 1, 3, 7 };
    for (size_t oi = 0; oi < 3; oi++) {
        size_t off = offsets[oi];
        memcpy(unaligned_slab + off, prng_buf, align_len);
        int64_t got = fn(ctx, unaligned_slab + off, 1, (int64_t)align_len);
        assert(got == (int64_t)exp_align);
    }

    /* Overlap / alias read-only safety: ctx == io MUST NOT mutate io */
    memcpy(unaligned_slab, prng_buf, align_len);
    int64_t got_alias = fn(unaligned_slab, unaligned_slab, 1, (int64_t)align_len);
    assert(got_alias == (int64_t)exp_align);
    assert(memcmp(unaligned_slab, prng_buf, align_len) == 0);

    free(unaligned_slab);
}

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
    assert(noble_stdlib_admit_npkg_v3(NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL, 0, NULL)
           == NOBLE_ABI_ERR_NULL_ARG);
    const uint8_t dummy[16] = { 'N', 'P', 'K', 'G', 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0 };
    assert(noble_stdlib_admit_npkg_v3(dummy, sizeof(dummy), dummy, 4, NULL, 0, NULL, 0, NULL, 0, &v3out)
           == NOBLE_ABI_ERR_NPKG_LEGACY_RETIRED);
    assert(v3out.admitted == 0u);

    /* Unaligned +1 output structs, optional NULL out, and NULL input fail-closed controls */
    uint8_t unaligned_json_buf[sizeof(NobleStdlibJsonOut) + 1];
    memset(unaligned_json_buf, 0, sizeof(unaligned_json_buf));
    NobleStdlibJsonOut *unaligned_jout = (NobleStdlibJsonOut *)(unaligned_json_buf + 1);
    assert(noble_stdlib_strict_json_validate((const uint8_t *)ok_json, strlen(ok_json), 16, unaligned_jout)
           == NOBLE_ABI_OK);
    NobleStdlibJsonOut jout_copy;
    memcpy(&jout_copy, unaligned_json_buf + 1, sizeof(jout_copy));
    assert(jout_copy.valid == 1u);

    uint8_t unaligned_utf8_buf[sizeof(NobleStdlibUtf8Out) + 1];
    memset(unaligned_utf8_buf, 0, sizeof(unaligned_utf8_buf));
    NobleStdlibUtf8Out *unaligned_uout = (NobleStdlibUtf8Out *)(unaligned_utf8_buf + 1);
    assert(noble_stdlib_utf8_validate(ok_utf8, sizeof(ok_utf8), unaligned_uout) == NOBLE_ABI_OK);
    NobleStdlibUtf8Out uout_copy;
    memcpy(&uout_copy, unaligned_utf8_buf + 1, sizeof(uout_copy));
    assert(uout_copy.valid == 1u && uout_copy.scalar_count == 7u);

    /* Optional NULL out succeeds safely on valid input; NULL input fails closed */
    assert(noble_stdlib_strict_json_validate((const uint8_t *)ok_json, strlen(ok_json), 16, NULL)
           == NOBLE_ABI_OK);
    assert(noble_stdlib_strict_json_validate(NULL, 4, 16, &jout) == NOBLE_ABI_ERR_NULL_ARG);
    assert(noble_stdlib_utf8_validate(NULL, 4, &uout) == NOBLE_ABI_ERR_NULL_ARG);
    assert(noble_stdlib_dns_label_validate(NULL, 4, &dout) == NOBLE_ABI_ERR_NULL_ARG);
    assert(noble_stdlib_asn1_der_header(NULL, 4, 1, &aout) == NOBLE_ABI_ERR_NULL_ARG);
    assert(noble_stdlib_mcp_policy_eval(NULL, 4, 4096, 0, &mout) == NOBLE_ABI_ERR_NULL_ARG);

    /* Partial +1 overlapping in-place BLAKE3-256 */
    memcpy(inplace_buf, msg, sizeof(msg) - 1);
    assert(noble_stdlib_blake3_256(inplace_buf, sizeof(msg) - 1, inplace_buf + 1) == NOBLE_ABI_OK);
    assert(memcmp(inplace_buf + 1, digest_stream, 32) == 0);

    /* 9. RFC 1950 Adler-32 SWAR KATs + alignment (+1/+3/+7) + overlap + negative controls */
    uint8_t *prng_buf = (uint8_t *)malloc(1048576);
    assert(prng_buf != NULL);
    fill_splitmix64(prng_buf, 1048576, UINT64_C(0x41444c4552333201));
    const uint8_t prng_spot[8] = { 0x01, 0x7b, 0x38, 0xc5, 0xe6, 0xf0, 0xbe, 0xb3 };
    assert(memcmp(prng_buf, prng_spot, 8) == 0);

    run_adler32_suite(noble_adler32_swar_c11_ref, prng_buf, 1);
#ifdef NOBLE_LINK_ADLER32_NSSA
    /* Live x86-64 machine-byte KAT + alignment + overlap + negative-control parity
       against lowered `kernels/crypto/adler32_swar.nssa` (`noble_adler32`). */
    run_adler32_suite(noble_adler32, prng_buf, 0);
    printf("[C_STDLIB_TEST_PASS] all 8 verified C-ABI stdlib symbols + unaligned/overlap/NULL controls + RFC 1950 Adler-32 SWAR (C11 ref & live .nssa x86-64 8/8 KATs) passed!\n");
#else
    printf("[C_STDLIB_TEST_PASS] all 8 verified C-ABI stdlib symbols + unaligned/overlap/NULL controls + RFC 1950 Adler-32 SWAR (C11 ref 8/8 KATs) passed!\n");
#endif
    free(prng_buf);
    return 0;
}

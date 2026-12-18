//! Drop-in Rust usage example calling Noble's Verified C-ABI Stdlib (`libnoble_verify_abi`).
//!
//! Compile & run against `libnoble_verify_abi.so`:
//!   rustc examples/verified-stdlib/rust_ffi_example.rs -L "$CARGO_TARGET_DIR/debug" -l noble_verify_abi -o /tmp/rust_ffi_example
//!   LD_LIBRARY_PATH="$CARGO_TARGET_DIR/debug" /tmp/rust_ffi_example

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct NobleStdlibJsonOut {
    valid: u32,
    max_depth_allowed: u32,
    bytes_scanned: u64,
    doc_blake3: [u8; 32],
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct NobleStdlibUtf8Out {
    valid: u32,
    reserved: u32,
    scalar_count: u64,
    offending_offset: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct NobleStdlibDnsOut {
    valid: u32,
    label_count: u32,
    max_label_len: u32,
    offending_offset: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct NobleStdlibAsn1DerHeaderOut {
    tag: u8,
    tag_class: u8,
    constructed: u8,
    reserved: u8,
    header_len: u32,
    content_len: u64,
    total_len: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct NobleStdlibMcpPolicyOut {
    decision_code: i32,
    matched_method_id: u32,
    offending_offset: u64,
    scanned_bytes: u64,
}

#[link(name = "noble_verify_abi")]
extern "C" {
    fn noble_stdlib_blake3_256(data_ptr: *const u8, data_len: usize, out_digest_32: *mut u8) -> i32;
    fn noble_stdlib_strict_json_validate(
        json_ptr: *const u8,
        json_len: usize,
        max_depth: u32,
        out: *mut NobleStdlibJsonOut,
    ) -> i32;
    fn noble_stdlib_utf8_validate(
        bytes_ptr: *const u8,
        bytes_len: usize,
        out: *mut NobleStdlibUtf8Out,
    ) -> i32;
    fn noble_stdlib_dns_label_validate(
        name_ptr: *const u8,
        name_len: usize,
        out: *mut NobleStdlibDnsOut,
    ) -> i32;
    fn noble_stdlib_asn1_der_header(
        der_ptr: *const u8,
        der_len: usize,
        require_exact_len: u32,
        out: *mut NobleStdlibAsn1DerHeaderOut,
    ) -> i32;
    fn noble_stdlib_mcp_policy_eval(
        req_ptr: *const u8,
        req_len: usize,
        max_len: u32,
        flags: u32,
        out: *mut NobleStdlibMcpPolicyOut,
    ) -> i32;
}

#[cfg(noble_link_adler32_nssa)]
#[link(name = "noble_adler32_swar")]
extern "C" {
    fn noble_adler32(ctx: *mut u8, io: *const u8, init_adler: i64, len: i64) -> i64;
}

fn main() {
    // 1. BLAKE3-256 + overlapping in-place + NULL fail-closed control
    let mut digest = [0u8; 32];
    let input = b"noble-rust-ffi-stdlib";
    let rc_hash =
        unsafe { noble_stdlib_blake3_256(input.as_ptr(), input.len(), digest.as_mut_ptr()) };
    assert_eq!(rc_hash, 0);

    let mut overlap = [0u8; 64];
    overlap[..input.len()].copy_from_slice(input);
    assert_eq!(
        unsafe { noble_stdlib_blake3_256(overlap.as_ptr(), input.len(), overlap.as_mut_ptr().add(1)) },
        0
    );
    assert_eq!(&overlap[1..33], &digest);
    assert_eq!(
        unsafe { noble_stdlib_blake3_256(std::ptr::null(), 5, digest.as_mut_ptr()) },
        -1
    );

    // 2. Verus-verified strict JSON (valid + duplicate key fail-closed)
    let mut jout = NobleStdlibJsonOut::default();
    let ok_json = br#"{"verified":true,"depth":1}"#;
    assert_eq!(
        unsafe { noble_stdlib_strict_json_validate(ok_json.as_ptr(), ok_json.len(), 16, &mut jout) },
        0
    );
    assert_eq!(jout.valid, 1);

    let dup_json = br#"{"k":1,"k":2}"#;
    assert_eq!(
        unsafe { noble_stdlib_strict_json_validate(dup_json.as_ptr(), dup_json.len(), 16, &mut jout) },
        -402
    );

    // 3. Verus-backed UTF-8 (valid + overlong '/' fail-closed)
    let mut uout = NobleStdlibUtf8Out::default();
    let ok_utf8 = b"Noble\xce\xbb\xf0\x9f\x9a\x80";
    assert_eq!(
        unsafe { noble_stdlib_utf8_validate(ok_utf8.as_ptr(), ok_utf8.len(), &mut uout) },
        0
    );
    assert_eq!(uout.valid, 1);
    assert_eq!(uout.scalar_count, 7);
    let overlong = [b'a', 0xc0, 0xaf];
    assert_eq!(
        unsafe { noble_stdlib_utf8_validate(overlong.as_ptr(), overlong.len(), &mut uout) },
        -406
    );

    // 4. DNS + ASN.1 DER + MCP policy (valid + negative controls)
    let mut dout = NobleStdlibDnsOut::default();
    let ok_dns = b"verify.noble-lang.org";
    assert_eq!(
        unsafe { noble_stdlib_dns_label_validate(ok_dns.as_ptr(), ok_dns.len(), &mut dout) },
        0
    );
    assert_eq!(dout.valid, 1);
    assert_eq!(dout.label_count, 3);

    let mut aout = NobleStdlibAsn1DerHeaderOut::default();
    let ok_der = [0x30u8, 0x03, 0x02, 0x01, 0x07];
    assert_eq!(
        unsafe { noble_stdlib_asn1_der_header(ok_der.as_ptr(), ok_der.len(), 1, &mut aout) },
        0
    );
    assert_eq!(aout.tag, 0x30);
    assert_eq!(aout.content_len, 3);

    let mut mout = NobleStdlibMcpPolicyOut::default();
    let ok_mcp = br#"{"jsonrpc":"2.0","method":"tools/list"}"#;
    assert_eq!(
        unsafe { noble_stdlib_mcp_policy_eval(ok_mcp.as_ptr(), ok_mcp.len(), 4096, 3, &mut mout) },
        0
    );
    assert_eq!(mout.matched_method_id, 2);

    let bad_mcp = br#"{"jsonrpc":"2.0","method":"tools/call","params":{"cmd":"ls;id"}}"#;
    assert_eq!(
        unsafe { noble_stdlib_mcp_policy_eval(bad_mcp.as_ptr(), bad_mcp.len(), 4096, 2, &mut mout) },
        -410
    );

    #[cfg(noble_link_adler32_nssa)]
    {
        let mut ctx = [0u8; 64];
        let wiki = b"Wikipedia";
        let got = unsafe { noble_adler32(ctx.as_mut_ptr(), wiki.as_ptr(), 1, wiki.len() as i64) };
        assert_eq!(got, 0x11e6_0398);
        let p1 = unsafe { noble_adler32(ctx.as_mut_ptr(), b"Wiki".as_ptr(), 1, 4) };
        let p2 = unsafe { noble_adler32(ctx.as_mut_ptr(), b"pedia".as_ptr(), p1, 5) };
        assert_eq!(p2, 0x11e6_0398);
        let neg = unsafe { noble_adler32(ctx.as_mut_ptr(), wiki.as_ptr(), 1, 1_073_741_825) };
        assert_eq!(neg, -1);
    }

    println!(
        "[RUST_STDLIB_EXAMPLE_PASS] blake3+overlap+strict_json+utf8+dns+asn1_der+mcp_policy{} verified over libnoble_verify_abi",
        if cfg!(noble_link_adler32_nssa) {
            "+adler32_nssa"
        } else {
            ""
        }
    );
}

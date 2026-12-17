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
    fn noble_stdlib_mcp_policy_eval(
        req_ptr: *const u8,
        req_len: usize,
        max_len: u32,
        flags: u32,
        out: *mut NobleStdlibMcpPolicyOut,
    ) -> i32;
}

fn main() {
    let mut digest = [0u8; 32];
    let input = b"noble-rust-ffi-stdlib";
    let rc_hash = unsafe { noble_stdlib_blake3_256(input.as_ptr(), input.len(), digest.as_mut_ptr()) };
    assert_eq!(rc_hash, 0);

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

    let mut mout = NobleStdlibMcpPolicyOut::default();
    let ok_mcp = br#"{"jsonrpc":"2.0","method":"tools/list"}"#;
    assert_eq!(
        unsafe { noble_stdlib_mcp_policy_eval(ok_mcp.as_ptr(), ok_mcp.len(), 4096, 3, &mut mout) },
        0
    );
    assert_eq!(mout.matched_method_id, 2);

    println!("[RUST_STDLIB_EXAMPLE_PASS] blake3+strict_json+mcp_policy verified over libnoble_verify_abi");
}

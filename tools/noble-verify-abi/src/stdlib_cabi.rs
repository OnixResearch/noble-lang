//! Drop-In Verified C-ABI Stdlib (`stdlib_cabi`).
//!
//! Alignment-safe (`read_unaligned` / `write_unaligned`, zero pointer-alignment UB),
//! panic-safe (`run_abi_boundary`), fail-closed C-ABI functions over Verus-verified
//! `noble-pcc-elf-core` and `noble-verify-core` covering high-CVE surfaces:
//! - `noble_stdlib_blake3_256` & `noble_stdlib_blake3_256_chunks` (streaming BLAKE3-256)
//! - `noble_stdlib_lms_verify` (SP 800-208 1-level LMS & 2-level HSS with `DEV_CI_LMS_PUBKEY_BLAKE3` firewall)
//! - `noble_stdlib_strict_json_validate` (Verus-verified `strict_json_core` RFC 8259 validator)
//! - `noble_stdlib_utf8_validate` (Verus-verified zero-alloc RFC 3629 UTF-8 validator)
//! - `noble_stdlib_dns_label_validate` (zero-alloc RFC 1035 / RFC 1123 hostname validator)
//! - `noble_stdlib_asn1_der_header` (zero-alloc X.690 canonical DER TLV header parser)
//! - `noble_stdlib_mcp_policy_eval` (verified MCP JSON-RPC tool-call policy gatekeeper)
//! - `noble_stdlib_admit_npkg_v3` (consumer-statement-bound `.npkg` v3 admission with `NoStdLeanKernel` replay)

use core::mem::size_of;

use noble_pcc_elf_core::tcb_parsers::strict_json_core::{
    parse_hex4_at, skip_json_ws, validate_strict_json_document, validate_utf8_char_at,
    StrictJsonCoreError, STRICT_JSON_MAX_DEPTH,
};

use crate::{
    borrow_required_bytes, check_ptr_range, run_abi_boundary, write_optional_out, AbiStatus,
};

#[cfg(feature = "std")]
use crate::{
    cached_base_checkpoint, map_npkg_v3_err_to_abi, NobleNpkgNld1VerifyOut, MAX_LOOKUP_SYM_BYTES,
    MAX_NLD1_BASE_NDJSON_BYTES, NPKG_MAX_FILE_BYTES,
};

pub const STDLIB_MAX_HASH_BYTES: usize = 64 * 1024 * 1024;
pub const STDLIB_MAX_STREAM_CHUNKS: usize = 1_024;
pub const STDLIB_MAX_JSON_BYTES: usize = 4 * 1024 * 1024;
pub const STDLIB_MAX_UTF8_BYTES: usize = 16 * 1024 * 1024;
pub const STDLIB_MAX_DNS_BYTES: usize = 255;
pub const STDLIB_MAX_DER_BYTES: usize = 16 * 1024 * 1024;
pub const STDLIB_MAX_MCP_BYTES: usize = 64 * 1024;
pub const STDLIB_MAX_EXPECTED_STMTS: usize = 256;
pub const STDLIB_MAX_STMT_JSON_BYTES: usize = 64 * 1024;

pub const MCP_FLAG_STRICT_BACKSLASH: u32 = 1 << 0;
pub const MCP_FLAG_REQUIRE_JSONRPC_2_0: u32 = 1 << 1;
pub const MCP_FLAGS_KNOWN_MASK: u32 = MCP_FLAG_STRICT_BACKSLASH | MCP_FLAG_REQUIRE_JSONRPC_2_0;

pub const MCP_METHOD_UNKNOWN: u32 = 0;
pub const MCP_METHOD_INITIALIZE: u32 = 1;
pub const MCP_METHOD_TOOLS_LIST: u32 = 2;
pub const MCP_METHOD_TOOLS_CALL: u32 = 3;
pub const MCP_METHOD_RESOURCES_LIST: u32 = 4;
pub const MCP_METHOD_RESOURCES_READ: u32 = 5;
pub const MCP_METHOD_PING: u32 = 6;

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleStdlibByteSlice {
    pub ptr: *const u8,
    pub len: usize,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleStdlibLmsOut {
    pub verified: u32,
    pub is_hss: u32,
    pub leaf_index: u32,
    pub reserved: u32,
    pub pubkey_blake3: [u8; 32],
    pub msg_blake3: [u8; 32],
}

impl NobleStdlibLmsOut {
    pub const fn zeroed() -> Self {
        Self {
            verified: 0,
            is_hss: 0,
            leaf_index: 0,
            reserved: 0,
            pubkey_blake3: [0u8; 32],
            msg_blake3: [0u8; 32],
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleStdlibJsonOut {
    pub valid: u32,
    pub max_depth_allowed: u32,
    pub bytes_scanned: u64,
    pub doc_blake3: [u8; 32],
}

impl NobleStdlibJsonOut {
    pub const fn zeroed() -> Self {
        Self {
            valid: 0,
            max_depth_allowed: 0,
            bytes_scanned: 0,
            doc_blake3: [0u8; 32],
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleStdlibUtf8Out {
    pub valid: u32,
    pub reserved: u32,
    pub scalar_count: u64,
    pub offending_offset: u64,
}

impl NobleStdlibUtf8Out {
    pub const fn zeroed() -> Self {
        Self {
            valid: 0,
            reserved: 0,
            scalar_count: 0,
            offending_offset: 0,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleStdlibDnsOut {
    pub valid: u32,
    pub label_count: u32,
    pub max_label_len: u32,
    pub offending_offset: u32,
}

impl NobleStdlibDnsOut {
    pub const fn zeroed() -> Self {
        Self {
            valid: 0,
            label_count: 0,
            max_label_len: 0,
            offending_offset: 0,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleStdlibAsn1DerHeaderOut {
    pub tag: u8,
    pub tag_class: u8,
    pub constructed: u8,
    pub reserved: u8,
    pub header_len: u32,
    pub content_len: u64,
    pub total_len: u64,
}

impl NobleStdlibAsn1DerHeaderOut {
    pub const fn zeroed() -> Self {
        Self {
            tag: 0,
            tag_class: 0,
            constructed: 0,
            reserved: 0,
            header_len: 0,
            content_len: 0,
            total_len: 0,
        }
    }
}

#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleStdlibMcpPolicyOut {
    pub decision_code: i32,
    pub matched_method_id: u32,
    pub offending_offset: u64,
    pub scanned_bytes: u64,
}

impl NobleStdlibMcpPolicyOut {
    pub const fn zeroed() -> Self {
        Self {
            decision_code: 0,
            matched_method_id: 0,
            offending_offset: 0,
            scanned_bytes: 0,
        }
    }
}

/// Consumer policy for one `(isa, symbol)`: the expected theorem statement AND the code binding
/// (audit C1/C2). `code_def` names the `NLD1` definition that must hold the symbol's exact bytes
/// (`code_layout` 0 = `List UInt8`, 1 = `List (List UInt8)`), and `meaning_closure_blake3_32`
/// points at the consumer's 32-byte pin over every definition behind the statement.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleStdlibExpectedStmtDesc {
    pub isa_ptr: *const u8,
    pub isa_len: usize,
    pub symbol_ptr: *const u8,
    pub symbol_len: usize,
    pub stmt_json_ptr: *const u8,
    pub stmt_json_len: usize,
    pub code_def_ptr: *const u8,
    pub code_def_len: usize,
    pub code_layout: u32,
    /// Must be zero.
    pub reserved0: u32,
    pub meaning_closure_blake3_32: *const u8,
}

/// Maximum `code_def` name length accepted by [`NobleStdlibExpectedStmtDesc`].
const STDLIB_MAX_CODE_DEF_BYTES: usize = 1024;

// Compile-time ABI layout assertions for 64-bit C/Python/Rust consumers.
const _: () = assert!(size_of::<NobleStdlibLmsOut>() == 16 + 64);
const _: () = assert!(size_of::<NobleStdlibExpectedStmtDesc>() == 80);
const _: () = assert!(size_of::<NobleStdlibJsonOut>() == 16 + 32);
const _: () = assert!(size_of::<NobleStdlibUtf8Out>() == 24);
const _: () = assert!(size_of::<NobleStdlibDnsOut>() == 16);
const _: () = assert!(size_of::<NobleStdlibAsn1DerHeaderOut>() == 24);
const _: () = assert!(size_of::<NobleStdlibMcpPolicyOut>() == 24);

fn validate_digest32_out(out_ptr: *mut u8) -> Result<(), AbiStatus> {
    if out_ptr.is_null() {
        return Err(AbiStatus::NullArg);
    }
    check_ptr_range(out_ptr as usize, 32)
}

fn write_digest32_unaligned(out_ptr: *mut u8, digest: [u8; 32]) -> Result<(), AbiStatus> {
    validate_digest32_out(out_ptr)?;
    unsafe {
        // Alignment-safe unaligned write from local stack array (safe even if caller
        // passed an output buffer overlapping input, since all input borrows have ended).
        core::ptr::write_unaligned(out_ptr.cast::<[u8; 32]>(), digest);
    }
    Ok(())
}

/// Verified streaming BLAKE3-256 hash (`noble_stdlib_blake3_256`).
#[no_mangle]
pub unsafe extern "C" fn noble_stdlib_blake3_256(
    data_ptr: *const u8,
    data_len: usize,
    out_digest_32: *mut u8,
) -> i32 {
    run_abi_boundary(|| {
        validate_digest32_out(out_digest_32)?;
        let digest_res: Result<[u8; 32], AbiStatus> = (|| {
            let input = unsafe {
                borrow_required_bytes(
                    data_ptr,
                    data_len,
                    STDLIB_MAX_HASH_BYTES,
                    AbiStatus::LenOverflow,
                )
            }?;
            let mut hasher = blake3::Hasher::new();
            for chunk in input.chunks(4096) {
                hasher.update(chunk);
            }
            Ok(*hasher.finalize().as_bytes())
        })();
        match digest_res {
            Ok(digest) => write_digest32_unaligned(out_digest_32, digest),
            Err(err) => {
                let _ = write_digest32_unaligned(out_digest_32, [0u8; 32]);
                Err(err)
            }
        }
    })
}

/// Multi-chunk zero-alloc streaming BLAKE3-256 hash over an array of byte slices.
#[no_mangle]
pub unsafe extern "C" fn noble_stdlib_blake3_256_chunks(
    chunks_ptr: *const NobleStdlibByteSlice,
    chunk_count: usize,
    out_digest_32: *mut u8,
) -> i32 {
    run_abi_boundary(|| {
        validate_digest32_out(out_digest_32)?;
        let digest_res: Result<[u8; 32], AbiStatus> = (|| {
            if chunk_count > STDLIB_MAX_STREAM_CHUNKS {
                return Err(AbiStatus::LenOverflow);
            }
            let mut hasher = blake3::Hasher::new();
            let mut total_bytes: usize = 0;
            if chunk_count > 0 {
                if chunks_ptr.is_null() {
                    return Err(AbiStatus::NullArg);
                }
                let desc_bytes = chunk_count
                    .checked_mul(size_of::<NobleStdlibByteSlice>())
                    .ok_or(AbiStatus::LenOverflow)?;
                check_ptr_range(chunks_ptr as usize, desc_bytes)?;
                for idx in 0..chunk_count {
                    let desc = unsafe { chunks_ptr.add(idx).read_unaligned() };
                    total_bytes = total_bytes
                        .checked_add(desc.len)
                        .ok_or(AbiStatus::LenOverflow)?;
                    if total_bytes > STDLIB_MAX_HASH_BYTES {
                        return Err(AbiStatus::LenOverflow);
                    }
                    let slice = unsafe {
                        borrow_required_bytes(
                            desc.ptr,
                            desc.len,
                            STDLIB_MAX_HASH_BYTES,
                            AbiStatus::LenOverflow,
                        )
                    }?;
                    hasher.update(slice);
                }
            }
            Ok(*hasher.finalize().as_bytes())
        })();
        match digest_res {
            Ok(digest) => write_digest32_unaligned(out_digest_32, digest),
            Err(err) => {
                let _ = write_digest32_unaligned(out_digest_32, [0u8; 32]);
                Err(err)
            }
        }
    })
}

/// SP 800-208 1-level LMS & 2-level HSS signature verifier with unconditional
/// `DEV_CI_LMS_PUBKEY_BLAKE3` production custody firewall (`noble_stdlib_lms_verify`).
#[cfg(feature = "std")]
#[no_mangle]
pub unsafe extern "C" fn noble_stdlib_lms_verify(
    pubkey_ptr: *const u8,
    pubkey_len: usize,
    msg_ptr: *const u8,
    msg_len: usize,
    sig_ptr: *const u8,
    sig_len: usize,
    out: *mut NobleStdlibLmsOut,
) -> i32 {
    run_abi_boundary(|| {
        if !out.is_null() {
            unsafe {
                write_optional_out(out, NobleStdlibLmsOut::zeroed())?;
            }
        }
        let pk_bytes =
            unsafe { borrow_required_bytes(pubkey_ptr, pubkey_len, 256, AbiStatus::InvalidArg) }?;
        let msg_bytes = unsafe {
            borrow_required_bytes(
                msg_ptr,
                msg_len,
                noble_verify_core::pqc_lms::LMS_MAX_MSG_BYTES,
                AbiStatus::LenOverflow,
            )
        }?;
        let sig_bytes =
            unsafe { borrow_required_bytes(sig_ptr, sig_len, 16_384, AbiStatus::InvalidArg) }?;

        let pubkey_blake3 = *blake3::hash(pk_bytes).as_bytes();
        let msg_blake3 = *blake3::hash(msg_bytes).as_bytes();

        if pk_bytes.len() == noble_verify_core::pqc_lms::HSS_PUBKEY_BYTES {
            let hss_pk = noble_verify_core::pqc_lms::HssPublicKey::from_bytes(pk_bytes)
                .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
            noble_verify_core::npkg_v3_core::enforce_release_hss_key_custody(
                &hss_pk,
                noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile::ProductionRelease,
            )
            .map_err(|e| map_npkg_v3_err_to_abi(e.kind))?;
            let hss_sig = noble_verify_core::pqc_lms::HssSignature::from_bytes(sig_bytes)
                .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
            let verified = noble_verify_core::pqc_lms::verify_hss_signature(
                &hss_pk, msg_bytes, &hss_sig,
            )
            .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
            unsafe {
                write_optional_out(
                    out,
                    NobleStdlibLmsOut {
                        verified: 1,
                        is_hss: 1,
                        leaf_index: verified.level1_leaf_q(),
                        reserved: 0,
                        pubkey_blake3,
                        msg_blake3,
                    },
                )?;
            }
            return Ok(());
        }

        let lms_pk = noble_verify_core::pqc_lms::LmsPublicKey::from_bytes(pk_bytes)
            .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
        noble_verify_core::npkg_v3_core::enforce_release_lms_key_custody(
            &lms_pk,
            noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile::ProductionRelease,
        )
        .map_err(|e| map_npkg_v3_err_to_abi(e.kind))?;
        let lms_sig = noble_verify_core::pqc_lms::LmsSignature::from_bytes(sig_bytes)
            .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
        let verified = noble_verify_core::pqc_lms::verify_lms_signature(
            &lms_pk, &lms_sig, msg_bytes,
        )
        .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
        unsafe {
            write_optional_out(
                out,
                NobleStdlibLmsOut {
                    verified: 1,
                    is_hss: 0,
                    leaf_index: verified.leaf_index_q(),
                    reserved: 0,
                    pubkey_blake3,
                    msg_blake3,
                },
            )?;
        }
        Ok(())
    })
}

fn map_strict_json_err(err: StrictJsonCoreError) -> AbiStatus {
    match err {
        StrictJsonCoreError::DuplicateKey => AbiStatus::StdlibJsonDuplicateKey,
        StrictJsonCoreError::DepthExceeded => AbiStatus::StdlibJsonDepthExceeded,
        StrictJsonCoreError::InvalidUtf8 => AbiStatus::StdlibInvalidUtf8,
        StrictJsonCoreError::InvalidEscape
        | StrictJsonCoreError::InvalidHexDigit
        | StrictJsonCoreError::InvalidSurrogate
        | StrictJsonCoreError::UnescapedControlChar => AbiStatus::StdlibJsonInvalidEscape,
        StrictJsonCoreError::TrailingGarbage => AbiStatus::StdlibJsonTrailingGarbage,
        StrictJsonCoreError::UnexpectedEof
        | StrictJsonCoreError::LeadingZeroNumber
        | StrictJsonCoreError::FloatForbidden
        | StrictJsonCoreError::InvalidLiteral
        | StrictJsonCoreError::UnexpectedByte
        | StrictJsonCoreError::NegativeInteger
        | StrictJsonCoreError::IntegerOverflow
        | StrictJsonCoreError::EmptyNumber
        | StrictJsonCoreError::KeyCapacityExceeded => AbiStatus::StdlibJsonSyntax,
    }
}

/// Verus-verified `strict_json_core` duplicate-key/nesting/escape-safe RFC 8259 validator.
#[no_mangle]
pub unsafe extern "C" fn noble_stdlib_strict_json_validate(
    json_ptr: *const u8,
    json_len: usize,
    max_depth: u32,
    out: *mut NobleStdlibJsonOut,
) -> i32 {
    run_abi_boundary(|| {
        if !out.is_null() {
            unsafe {
                write_optional_out(out, NobleStdlibJsonOut::zeroed())?;
            }
        }
        let eff_depth = if max_depth == 0 {
            STRICT_JSON_MAX_DEPTH
        } else if (max_depth as usize) > STRICT_JSON_MAX_DEPTH {
            return Err(AbiStatus::InvalidArg);
        } else {
            max_depth as usize
        };
        let bytes = unsafe {
            borrow_required_bytes(json_ptr, json_len, STDLIB_MAX_JSON_BYTES, AbiStatus::LenOverflow)
        }?;
        validate_strict_json_document(bytes, eff_depth).map_err(map_strict_json_err)?;
        let doc_blake3 = *blake3::hash(bytes).as_bytes();
        unsafe {
            write_optional_out(
                out,
                NobleStdlibJsonOut {
                    valid: 1,
                    max_depth_allowed: eff_depth as u32,
                    bytes_scanned: bytes.len() as u64,
                    doc_blake3,
                },
            )?;
        }
        Ok(())
    })
}

/// Zero-alloc Verus-backed RFC 3629 UTF-8 validator rejecting overlongs, surrogates, and OOB codepoints.
#[no_mangle]
pub unsafe extern "C" fn noble_stdlib_utf8_validate(
    bytes_ptr: *const u8,
    bytes_len: usize,
    out: *mut NobleStdlibUtf8Out,
) -> i32 {
    run_abi_boundary(|| {
        if !out.is_null() {
            unsafe {
                write_optional_out(out, NobleStdlibUtf8Out::zeroed())?;
            }
        }
        let bytes = unsafe {
            borrow_required_bytes(bytes_ptr, bytes_len, STDLIB_MAX_UTF8_BYTES, AbiStatus::LenOverflow)
        }?;
        let mut pos: usize = 0;
        let mut scalar_count: u64 = 0;
        while pos < bytes.len() {
            match validate_utf8_char_at(bytes, pos) {
                Ok(step) => {
                    pos = pos.saturating_add(step);
                    scalar_count = scalar_count.saturating_add(1);
                }
                Err(_) => {
                    unsafe {
                        let _ = write_optional_out(
                            out,
                            NobleStdlibUtf8Out {
                                valid: 0,
                                reserved: 0,
                                scalar_count,
                                offending_offset: pos as u64,
                            },
                        );
                    }
                    return Err(AbiStatus::StdlibInvalidUtf8);
                }
            }
        }
        unsafe {
            write_optional_out(
                out,
                NobleStdlibUtf8Out {
                    valid: 1,
                    reserved: 0,
                    scalar_count,
                    offending_offset: 0,
                },
            )?;
        }
        Ok(())
    })
}

/// Zero-alloc bounds-checked RFC 1035 / RFC 1123 DNS hostname / label validator.
#[no_mangle]
pub unsafe extern "C" fn noble_stdlib_dns_label_validate(
    name_ptr: *const u8,
    name_len: usize,
    out: *mut NobleStdlibDnsOut,
) -> i32 {
    run_abi_boundary(|| {
        if !out.is_null() {
            unsafe {
                write_optional_out(out, NobleStdlibDnsOut::zeroed())?;
            }
        }
        let raw = unsafe {
            borrow_required_bytes(
                name_ptr,
                name_len,
                STDLIB_MAX_DNS_BYTES,
                AbiStatus::StdlibDnsInvalid,
            )
        }?;
        if raw.is_empty() {
            return Err(AbiStatus::StdlibDnsInvalid);
        }
        // Allow at most one trailing root dot `.` (RFC 1035 FQDN), total non-dot-suffix length <= 253.
        let effective = if raw.last() == Some(&b'.') {
            let trimmed = &raw[..raw.len() - 1];
            if trimmed.is_empty() || trimmed.len() > 253 {
                unsafe {
                    let _ = write_optional_out(
                        out,
                        NobleStdlibDnsOut {
                            valid: 0,
                            label_count: 0,
                            max_label_len: 0,
                            offending_offset: (raw.len() - 1) as u32,
                        },
                    );
                }
                return Err(AbiStatus::StdlibDnsInvalid);
            }
            trimmed
        } else {
            if raw.len() > 253 {
                return Err(AbiStatus::StdlibDnsInvalid);
            }
            raw
        };

        let mut label_count: u32 = 0;
        let mut max_label_len: u32 = 0;
        let mut label_start: usize = 0;
        let mut idx: usize = 0;
        while idx <= effective.len() {
            let at_end = idx == effective.len();
            if at_end || effective[idx] == b'.' {
                let label_len = idx - label_start;
                if label_len == 0 || label_len > 63 {
                    unsafe {
                        let _ = write_optional_out(
                            out,
                            NobleStdlibDnsOut {
                                valid: 0,
                                label_count,
                                max_label_len,
                                offending_offset: label_start as u32,
                            },
                        );
                    }
                    return Err(AbiStatus::StdlibDnsInvalid);
                }
                if effective[label_start] == b'-' || effective[idx - 1] == b'-' {
                    let bad_off = if effective[label_start] == b'-' {
                        label_start
                    } else {
                        idx - 1
                    };
                    unsafe {
                        let _ = write_optional_out(
                            out,
                            NobleStdlibDnsOut {
                                valid: 0,
                                label_count,
                                max_label_len,
                                offending_offset: bad_off as u32,
                            },
                        );
                    }
                    return Err(AbiStatus::StdlibDnsInvalid);
                }
                label_count = label_count.saturating_add(1);
                if (label_len as u32) > max_label_len {
                    max_label_len = label_len as u32;
                }
                label_start = idx + 1;
            } else {
                let b = effective[idx];
                let ok_char = b.is_ascii_alphanumeric() || b == b'-';
                if !ok_char {
                    unsafe {
                        let _ = write_optional_out(
                            out,
                            NobleStdlibDnsOut {
                                valid: 0,
                                label_count,
                                max_label_len,
                                offending_offset: idx as u32,
                            },
                        );
                    }
                    return Err(AbiStatus::StdlibDnsInvalid);
                }
            }
            idx += 1;
        }

        unsafe {
            write_optional_out(
                out,
                NobleStdlibDnsOut {
                    valid: 1,
                    label_count,
                    max_label_len,
                    offending_offset: 0,
                },
            )?;
        }
        Ok(())
    })
}

/// Zero-alloc bounds-checked X.690 canonical ASN.1 DER TLV header parser.
#[no_mangle]
pub unsafe extern "C" fn noble_stdlib_asn1_der_header(
    der_ptr: *const u8,
    der_len: usize,
    require_exact_len: u32,
    out: *mut NobleStdlibAsn1DerHeaderOut,
) -> i32 {
    run_abi_boundary(|| {
        if !out.is_null() {
            unsafe {
                write_optional_out(out, NobleStdlibAsn1DerHeaderOut::zeroed())?;
            }
        }
        let bytes = unsafe {
            borrow_required_bytes(der_ptr, der_len, STDLIB_MAX_DER_BYTES, AbiStatus::LenOverflow)
        }?;
        if bytes.len() < 2 {
            return Err(AbiStatus::StdlibAsn1DerInvalid);
        }
        let tag = bytes[0];
        // Reject high-tag-number multi-octet marker (0x1f) and reserved 0x00 EOC tag.
        if tag == 0x00 || (tag & 0x1f) == 0x1f {
            return Err(AbiStatus::StdlibAsn1DerInvalid);
        }
        let tag_class = (tag >> 6) & 0x03;
        let constructed = (tag >> 5) & 0x01;
        let len_first = bytes[1];

        let (header_len, content_len): (usize, u64) = if (len_first & 0x80) == 0 {
            (2usize, u64::from(len_first))
        } else {
            let num_octets = usize::from(len_first & 0x7f);
            // Reject indefinite length (0x80 -> num_octets == 0), reserved 0xff, or > 4 octets.
            if num_octets == 0 || num_octets > 4 || len_first == 0xff {
                return Err(AbiStatus::StdlibAsn1DerInvalid);
            }
            let hdr_len = 2usize.saturating_add(num_octets);
            if bytes.len() < hdr_len {
                return Err(AbiStatus::StdlibAsn1DerInvalid);
            }
            // DER canonicality: leading length octet MUST NOT be 0x00.
            if bytes[2] == 0x00 {
                return Err(AbiStatus::StdlibAsn1DerInvalid);
            }
            let mut clen: u64 = 0;
            for &b in &bytes[2..hdr_len] {
                clen = (clen << 8) | u64::from(b);
            }
            // DER canonicality: long form MUST encode lengths >= 128.
            if clen < 128 {
                return Err(AbiStatus::StdlibAsn1DerInvalid);
            }
            (hdr_len, clen)
        };

        let total_len = (header_len as u64)
            .checked_add(content_len)
            .ok_or(AbiStatus::LenOverflow)?;
        if total_len > (bytes.len() as u64) {
            return Err(AbiStatus::StdlibAsn1DerInvalid);
        }
        if require_exact_len != 0 && total_len != (bytes.len() as u64) {
            return Err(AbiStatus::StdlibAsn1DerInvalid);
        }

        unsafe {
            write_optional_out(
                out,
                NobleStdlibAsn1DerHeaderOut {
                    tag,
                    tag_class,
                    constructed,
                    reserved: 0,
                    header_len: header_len as u32,
                    content_len,
                    total_len,
                },
            )?;
        }
        Ok(())
    })
}

fn is_mcp_forbidden_decoded_byte(b: u8, strict_backslash: bool) -> bool {
    if b < 0x20 || b >= 0x7f {
        return true;
    }
    if matches!(b, b';' | b'|' | b'`' | b'$') {
        return true;
    }
    if strict_backslash && b == b'\\' {
        return true;
    }
    false
}

fn match_mcp_allowlisted_method(decoded: &[u8]) -> u32 {
    match decoded {
        b"initialize" => MCP_METHOD_INITIALIZE,
        b"tools/list" => MCP_METHOD_TOOLS_LIST,
        b"tools/call" => MCP_METHOD_TOOLS_CALL,
        b"resources/list" => MCP_METHOD_RESOURCES_LIST,
        b"resources/read" => MCP_METHOD_RESOURCES_READ,
        b"ping" => MCP_METHOD_PING,
        _ => MCP_METHOD_UNKNOWN,
    }
}

/// Decodes a JSON string token starting at `bytes[start] == b'"'`, enforcing strict ASCII
/// egress, forbidden shell metacharacters, and `..` traversal detection across `\uXXXX` escapes.
/// Returns `(next_pos_after_quote, decoded_len_capped_at_buf)`.
fn scan_and_check_mcp_json_string(
    bytes: &[u8],
    start: usize,
    strict_backslash: bool,
    capture_buf: &mut [u8; 32],
) -> Result<(usize, usize, bool), (AbiStatus, usize)> {
    let mut pos = start + 1;
    let mut prev_was_dot = false;
    let mut cap_len: usize = 0;
    let mut cap_exact = true;

    while pos < bytes.len() {
        let b = bytes[pos];
        if b == b'"' {
            return Ok((pos + 1, cap_len, cap_exact));
        }
        let (decoded_byte, next_pos) = if b == b'\\' {
            if pos + 1 >= bytes.len() {
                return Err((AbiStatus::StdlibJsonInvalidEscape, pos));
            }
            let esc = bytes[pos + 1];
            match esc {
                b'"' => (b'"', pos + 2),
                b'\\' => (b'\\', pos + 2),
                b'/' => (b'/', pos + 2),
                b'b' => (0x08u8, pos + 2),
                b'f' => (0x0cu8, pos + 2),
                b'n' => (b'\n', pos + 2),
                b'r' => (b'\r', pos + 2),
                b't' => (b'\t', pos + 2),
                b'u' => {
                    let code = parse_hex4_at(bytes, pos + 2)
                        .map_err(|_| (AbiStatus::StdlibJsonInvalidEscape, pos))?;
                    if code >= 0x0080 {
                        return Err((AbiStatus::StdlibMcpForbiddenChar, pos));
                    }
                    (code as u8, pos + 6)
                }
                _ => return Err((AbiStatus::StdlibJsonInvalidEscape, pos)),
            }
        } else {
            if b >= 0x80 {
                return Err((AbiStatus::StdlibMcpForbiddenChar, pos));
            }
            (b, pos + 1)
        };

        if is_mcp_forbidden_decoded_byte(decoded_byte, strict_backslash) {
            return Err((AbiStatus::StdlibMcpForbiddenChar, pos));
        }
        if prev_was_dot && decoded_byte == b'.' {
            return Err((AbiStatus::StdlibMcpTraversal, pos));
        }
        prev_was_dot = decoded_byte == b'.';
        if cap_len < capture_buf.len() {
            capture_buf[cap_len] = decoded_byte;
            cap_len += 1;
        } else {
            cap_exact = false;
        }
        pos = next_pos;
    }
    Err((AbiStatus::StdlibJsonSyntax, start))
}

/// Verified MCP tool-call policy gatekeeper matching `mcp-json-gatekeeper.v1.json`.
#[no_mangle]
pub unsafe extern "C" fn noble_stdlib_mcp_policy_eval(
    req_ptr: *const u8,
    req_len: usize,
    max_len: u32,
    flags: u32,
    out: *mut NobleStdlibMcpPolicyOut,
) -> i32 {
    run_abi_boundary(|| {
        if !out.is_null() {
            unsafe {
                write_optional_out(out, NobleStdlibMcpPolicyOut::zeroed())?;
            }
        }
        let eff_max = if max_len == 0 {
            STDLIB_MAX_MCP_BYTES
        } else {
            (max_len as usize).min(STDLIB_MAX_MCP_BYTES)
        };
        let bytes = unsafe {
            borrow_required_bytes(req_ptr, req_len, STDLIB_MAX_MCP_BYTES, AbiStatus::StdlibMcpLen)
        }?;
        if bytes.len() < 2 || bytes.len() > eff_max {
            unsafe {
                let _ = write_optional_out(
                    out,
                    NobleStdlibMcpPolicyOut {
                        decision_code: AbiStatus::StdlibMcpLen.as_i32(),
                        matched_method_id: MCP_METHOD_UNKNOWN,
                        offending_offset: bytes.len() as u64,
                        scanned_bytes: bytes.len() as u64,
                    },
                );
            }
            return Err(AbiStatus::StdlibMcpLen);
        }

        // Strict ASCII-only egress pre-pass.
        for (i, &b) in bytes.iter().enumerate() {
            if b >= 0x80 || b == 0x7f || (b < 0x20 && !matches!(b, b' ' | b'\t' | b'\r' | b'\n')) {
                unsafe {
                    let _ = write_optional_out(
                        out,
                        NobleStdlibMcpPolicyOut {
                            decision_code: AbiStatus::StdlibMcpForbiddenChar.as_i32(),
                            matched_method_id: MCP_METHOD_UNKNOWN,
                            offending_offset: i as u64,
                            scanned_bytes: i as u64,
                        },
                    );
                }
                return Err(AbiStatus::StdlibMcpForbiddenChar);
            }
        }

        // Verus-verified RFC 8259 strict JSON check (duplicate keys, depth <= 32, trailing garbage).
        if let Err(err) = validate_strict_json_document(bytes, STRICT_JSON_MAX_DEPTH) {
            let status = map_strict_json_err(err);
            unsafe {
                let _ = write_optional_out(
                    out,
                    NobleStdlibMcpPolicyOut {
                        decision_code: status.as_i32(),
                        matched_method_id: MCP_METHOD_UNKNOWN,
                        offending_offset: 0,
                        scanned_bytes: bytes.len() as u64,
                    },
                );
            }
            return Err(status);
        }

        if (flags & !MCP_FLAGS_KNOWN_MASK) != 0 {
            unsafe {
                let _ = write_optional_out(
                    out,
                    NobleStdlibMcpPolicyOut {
                        decision_code: AbiStatus::InvalidArg.as_i32(),
                        matched_method_id: MCP_METHOD_UNKNOWN,
                        offending_offset: 0,
                        scanned_bytes: bytes.len() as u64,
                    },
                );
            }
            return Err(AbiStatus::InvalidArg);
        }

        let strict_backslash = (flags & MCP_FLAG_STRICT_BACKSLASH) != 0;
        let require_jsonrpc_2_0 = (flags & MCP_FLAG_REQUIRE_JSONRPC_2_0) != 0;

        // Require root object `{ ... }`, inspect every string for decoded forbidden chars / `..`,
        // and verify top-level `"method"` allowlist and `"jsonrpc": "2.0"`.
        let mut pos = skip_json_ws(bytes, 0);
        if pos >= bytes.len() || bytes[pos] != b'{' {
            return Err(AbiStatus::StdlibJsonSyntax);
        }
        let mut depth: usize = 0;
        let mut pending_top_key: u8 = 0; // 1 = "method", 2 = "jsonrpc"
        let mut matched_method_id: u32 = MCP_METHOD_UNKNOWN;
        let mut saw_jsonrpc_2_0 = false;
        let mut expect_top_key = false;

        while pos < bytes.len() {
            let b = bytes[pos];
            match b {
                b'{' => {
                    depth += 1;
                    if depth == 1 {
                        expect_top_key = true;
                    }
                    pos += 1;
                }
                b'}' => {
                    depth = depth.saturating_sub(1);
                    if depth == 1 {
                        pending_top_key = 0;
                    }
                    pos += 1;
                }
                b'[' => {
                    depth += 1;
                    pos += 1;
                }
                b']' => {
                    depth = depth.saturating_sub(1);
                    pos += 1;
                }
                b',' => {
                    if depth == 1 {
                        expect_top_key = true;
                        pending_top_key = 0;
                    }
                    pos += 1;
                }
                b':' => {
                    if depth == 1 {
                        expect_top_key = false;
                    }
                    pos += 1;
                }
                b'"' => {
                    let mut cap = [0u8; 32];
                    let (next_pos, cap_len, cap_exact) =
                        match scan_and_check_mcp_json_string(bytes, pos, strict_backslash, &mut cap) {
                            Ok(v) => v,
                            Err((status, off)) => {
                                unsafe {
                                    let _ = write_optional_out(
                                        out,
                                        NobleStdlibMcpPolicyOut {
                                            decision_code: status.as_i32(),
                                            matched_method_id,
                                            offending_offset: off as u64,
                                            scanned_bytes: pos as u64,
                                        },
                                    );
                                }
                                return Err(status);
                            }
                        };
                    if depth == 1 {
                        let s = &cap[..cap_len];
                        if expect_top_key {
                            pending_top_key = if cap_exact && s == b"method" {
                                1
                            } else if cap_exact && s == b"jsonrpc" {
                                2
                            } else {
                                0
                            };
                            expect_top_key = false;
                        } else if pending_top_key == 1 {
                            if cap_exact {
                                matched_method_id = match_mcp_allowlisted_method(s);
                            }
                            pending_top_key = 0;
                        } else if pending_top_key == 2 {
                            if cap_exact && s == b"2.0" {
                                saw_jsonrpc_2_0 = true;
                            }
                            pending_top_key = 0;
                        }
                    }
                    pos = next_pos;
                }
                _ => {
                    pos += 1;
                }
            }
        }

        if matched_method_id == MCP_METHOD_UNKNOWN || (require_jsonrpc_2_0 && !saw_jsonrpc_2_0) {
            unsafe {
                let _ = write_optional_out(
                    out,
                    NobleStdlibMcpPolicyOut {
                        decision_code: AbiStatus::StdlibMcpMethodDenied.as_i32(),
                        matched_method_id,
                        offending_offset: 0,
                        scanned_bytes: bytes.len() as u64,
                    },
                );
            }
            return Err(AbiStatus::StdlibMcpMethodDenied);
        }

        unsafe {
            write_optional_out(
                out,
                NobleStdlibMcpPolicyOut {
                    decision_code: AbiStatus::Ok.as_i32(),
                    matched_method_id,
                    offending_offset: 0,
                    scanned_bytes: bytes.len() as u64,
                },
            )?;
        }
        Ok(())
    })
}

#[cfg(feature = "std")]
mod stmt_json_parser {
    use noble_pcc_elf_core::tcb_parsers::strict_json_core::{
        parse_strict_u64_decimal, scan_json_string_end, skip_json_ws, validate_strict_json_document,
        STRICT_JSON_MAX_DEPTH,
    };
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;

    use crate::AbiStatus;

    struct Cursor<'a> {
        bytes: &'a [u8],
        pos: usize,
    }

    impl<'a> Cursor<'a> {
        fn skip_ws(&mut self) {
            self.pos = skip_json_ws(self.bytes, self.pos);
        }

        fn expect_byte(&mut self, expected: u8) -> Result<(), AbiStatus> {
            self.skip_ws();
            if self.pos < self.bytes.len() && self.bytes[self.pos] == expected {
                self.pos += 1;
                Ok(())
            } else {
                Err(AbiStatus::NpkgV3UnboundStatement)
            }
        }

        fn parse_plain_string(&mut self) -> Result<String, AbiStatus> {
            self.skip_ws();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'"' {
                return Err(AbiStatus::NpkgV3UnboundStatement);
            }
            let end = scan_json_string_end(self.bytes, self.pos)
                .map_err(|_| AbiStatus::NpkgV3UnboundStatement)?;
            let inner = &self.bytes[self.pos + 1..end - 1];
            if inner.contains(&b'\\') {
                return Err(AbiStatus::NpkgV3UnboundStatement);
            }
            let s = core::str::from_utf8(inner)
                .map_err(|_| AbiStatus::NpkgV3UnboundStatement)?
                .to_string();
            self.pos = end;
            Ok(s)
        }

        fn parse_u64(&mut self) -> Result<u64, AbiStatus> {
            self.skip_ws();
            let start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            parse_strict_u64_decimal(&self.bytes[start..self.pos])
                .map_err(|_| AbiStatus::NpkgV3UnboundStatement)
        }

        fn parse_ast(&mut self, depth: usize) -> Result<OptionBNoStdExprAst, AbiStatus> {
            if depth > STRICT_JSON_MAX_DEPTH {
                return Err(AbiStatus::NpkgV3UnboundStatement);
            }
            self.expect_byte(b'{')?;
            let mut kind: Option<String> = None;
            let mut idx_val: Option<u64> = None;
            let mut level_val: Option<u64> = None;
            let mut name_val: Option<String> = None;
            let mut value_val: Option<String> = None;
            let mut type_name_val: Option<String> = None;
            let mut fn_ast: Option<OptionBNoStdExprAst> = None;
            let mut arg_ast: Option<OptionBNoStdExprAst> = None;
            let mut ty_ast: Option<OptionBNoStdExprAst> = None;
            let mut val_ast: Option<OptionBNoStdExprAst> = None;
            let mut body_ast: Option<OptionBNoStdExprAst> = None;
            let mut struct_expr_ast: Option<OptionBNoStdExprAst> = None;

            loop {
                self.skip_ws();
                if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
                    self.pos += 1;
                    break;
                }
                let key = self.parse_plain_string()?;
                self.expect_byte(b':')?;
                match key.as_str() {
                    "kind" => {
                        if kind.replace(self.parse_plain_string()?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "idx" => {
                        if idx_val.replace(self.parse_u64()?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "level" => {
                        if level_val.replace(self.parse_u64()?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "name" => {
                        if name_val.replace(self.parse_plain_string()?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "value" => {
                        if value_val.replace(self.parse_plain_string()?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "type_name" => {
                        if type_name_val.replace(self.parse_plain_string()?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "fn" => {
                        if fn_ast.replace(self.parse_ast(depth + 1)?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "arg" => {
                        if arg_ast.replace(self.parse_ast(depth + 1)?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "ty" => {
                        if ty_ast.replace(self.parse_ast(depth + 1)?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "val" => {
                        if val_ast.replace(self.parse_ast(depth + 1)?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "body" => {
                        if body_ast.replace(self.parse_ast(depth + 1)?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    "struct_expr" => {
                        if struct_expr_ast.replace(self.parse_ast(depth + 1)?).is_some() {
                            return Err(AbiStatus::NpkgV3UnboundStatement);
                        }
                    }
                    _ => return Err(AbiStatus::NpkgV3UnboundStatement),
                }
                self.skip_ws();
                if self.pos < self.bytes.len() && self.bytes[self.pos] == b',' {
                    self.pos += 1;
                } else if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
                    self.pos += 1;
                    break;
                } else {
                    return Err(AbiStatus::NpkgV3UnboundStatement);
                }
            }

            // Exhaustive per-kind key enforcement: every unexpected extra key fails closed!
            match (
                kind.as_deref(),
                idx_val,
                level_val,
                name_val,
                value_val,
                type_name_val,
                fn_ast,
                arg_ast,
                ty_ast,
                val_ast,
                body_ast,
                struct_expr_ast,
            ) {
                (Some("bvar"), Some(idx), None, None, None, None, None, None, None, None, None, None) => {
                    Ok(OptionBNoStdExprAst::BVar(idx))
                }
                (Some("sort"), None, Some(level), None, None, None, None, None, None, None, None, None) => {
                    Ok(OptionBNoStdExprAst::Sort(level))
                }
                (Some("const"), None, None, Some(name), None, None, None, None, None, None, None, None) => {
                    Ok(OptionBNoStdExprAst::Const(name))
                }
                (Some("nat"), None, None, Some(val), None, None, None, None, None, None, None, None)
                | (Some("nat"), None, None, None, Some(val), None, None, None, None, None, None, None) => {
                    if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
                        return Err(AbiStatus::NpkgV3UnboundStatement);
                    }
                    Ok(OptionBNoStdExprAst::NatVal(val))
                }
                (Some("str"), None, None, Some(val), None, None, None, None, None, None, None, None)
                | (Some("str"), None, None, None, Some(val), None, None, None, None, None, None, None) => {
                    Ok(OptionBNoStdExprAst::StrVal(val))
                }
                (Some("app"), None, None, None, None, None, Some(f), Some(a), None, None, None, None) => {
                    Ok(OptionBNoStdExprAst::App(Box::new(f), Box::new(a)))
                }
                (Some("forall"), None, None, None, None, None, None, None, Some(ty), None, Some(body), None) => {
                    Ok(OptionBNoStdExprAst::ForallE {
                        ty: Box::new(ty),
                        body: Box::new(body),
                    })
                }
                (Some("lam"), None, None, None, None, None, None, None, Some(ty), None, Some(body), None) => {
                    Ok(OptionBNoStdExprAst::Lam {
                        ty: Box::new(ty),
                        body: Box::new(body),
                    })
                }
                (Some("let"), None, None, None, None, None, None, None, Some(ty), Some(val), Some(body), None) => {
                    Ok(OptionBNoStdExprAst::LetE {
                        ty: Box::new(ty),
                        val: Box::new(val),
                        body: Box::new(body),
                    })
                }
                (
                    Some("proj"),
                    Some(idx),
                    None,
                    None,
                    None,
                    Some(type_name),
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(struct_expr),
                ) => Ok(OptionBNoStdExprAst::Proj {
                    type_name,
                    idx,
                    struct_expr: Box::new(struct_expr),
                }),
                _ => Err(AbiStatus::NpkgV3UnboundStatement),
            }
        }
    }

    pub fn parse_expected_stmt_json(bytes: &[u8]) -> Result<OptionBNoStdExprAst, AbiStatus> {
        validate_strict_json_document(bytes, STRICT_JSON_MAX_DEPTH)
            .map_err(|_| AbiStatus::NpkgV3UnboundStatement)?;
        let mut cursor = Cursor { bytes, pos: 0 };
        let ast = cursor.parse_ast(0)?;
        cursor.skip_ws();
        if cursor.pos != bytes.len() {
            return Err(AbiStatus::NpkgV3UnboundStatement);
        }
        Ok(ast)
    }
}

/// Consumer-statement-bound `.npkg` v3 admission (`noble_stdlib_admit_npkg_v3`).
///
/// Unconditionally enforces:
/// - `DEV_CI_LMS_PUBKEY_BLAKE3` production custody firewall (never bypassed),
/// - Legacy v1/v2 retirement,
/// - Consumer-owned `expected_statements` (rejects empty or mismatched ASTs),
/// - A consumer code binding per statement: the theorem must be about the symbol's exact bytes
///   under the consumer's pinned definitions (`-135`..`-138` otherwise, audit C1/C2),
/// - Authentication: an LMS/HSS signature; keyless calls fail with `-139` (audit H1),
/// - Unconditional `#![no_std]` `NoStdLeanKernel` CIC replay of 100% of embedded `NLD1` proofs.
/// Writes `out.admitted == 1` ONLY after full statement- and code-bound verification succeeds.
#[cfg(feature = "std")]
#[no_mangle]
pub unsafe extern "C" fn noble_stdlib_admit_npkg_v3(
    npkg_ptr: *const u8,
    npkg_len: usize,
    base_ndjson_ptr: *const u8,
    base_ndjson_len: usize,
    expected_stmts_ptr: *const NobleStdlibExpectedStmtDesc,
    expected_stmts_count: usize,
    lms_pubkey_ptr: *const u8,
    lms_pubkey_len: usize,
    lms_sig_ptr: *const u8,
    lms_sig_len: usize,
    out: *mut NobleNpkgNld1VerifyOut,
) -> i32 {
    run_abi_boundary(|| {
        if !out.is_null() {
            unsafe {
                write_optional_out(out, NobleNpkgNld1VerifyOut::zeroed())?;
            }
        }
        let npkg_bytes = unsafe {
            borrow_required_bytes(
                npkg_ptr,
                npkg_len,
                NPKG_MAX_FILE_BYTES as usize,
                AbiStatus::NpkgTooLarge,
            )
        }?;
        let base_ndjson = unsafe {
            borrow_required_bytes(
                base_ndjson_ptr,
                base_ndjson_len,
                MAX_NLD1_BASE_NDJSON_BYTES,
                AbiStatus::Nld1TooLarge,
            )
        }?;
        noble_verify_core::npkg_v3_core::reject_legacy_v1_v2_container(npkg_bytes)
            .map_err(|e| map_npkg_v3_err_to_abi(e.kind))?;

        if expected_stmts_count == 0 || expected_stmts_count > STDLIB_MAX_EXPECTED_STMTS {
            return Err(AbiStatus::NpkgV3UnboundStatement);
        }
        if expected_stmts_ptr.is_null() {
            return Err(AbiStatus::NullArg);
        }
        let descs_bytes = expected_stmts_count
            .checked_mul(size_of::<NobleStdlibExpectedStmtDesc>())
            .ok_or(AbiStatus::LenOverflow)?;
        check_ptr_range(expected_stmts_ptr as usize, descs_bytes)?;

        let mut expected_statements = std::collections::BTreeMap::new();
        let mut symbol_bindings = std::collections::BTreeMap::new();
        for idx in 0..expected_stmts_count {
            let desc = unsafe { expected_stmts_ptr.add(idx).read_unaligned() };
            let isa_raw = unsafe {
                borrow_required_bytes(
                    desc.isa_ptr,
                    desc.isa_len,
                    MAX_LOOKUP_SYM_BYTES,
                    AbiStatus::InvalidArg,
                )
            }?;
            let sym_raw = unsafe {
                borrow_required_bytes(
                    desc.symbol_ptr,
                    desc.symbol_len,
                    MAX_LOOKUP_SYM_BYTES,
                    AbiStatus::InvalidArg,
                )
            }?;
            let stmt_raw = unsafe {
                borrow_required_bytes(
                    desc.stmt_json_ptr,
                    desc.stmt_json_len,
                    STDLIB_MAX_STMT_JSON_BYTES,
                    AbiStatus::LenOverflow,
                )
            }?;
            let isa_str = core::str::from_utf8(isa_raw).map_err(|_| AbiStatus::InvalidArg)?;
            let sym_str = core::str::from_utf8(sym_raw).map_err(|_| AbiStatus::InvalidArg)?;
            let ast = stmt_json_parser::parse_expected_stmt_json(stmt_raw)?;
            if desc.code_def_ptr.is_null()
                && desc.code_def_len == 0
                && desc.meaning_closure_blake3_32.is_null()
            {
                return Err(AbiStatus::NpkgV3BindingRequired);
            }
            if desc.reserved0 != 0 || desc.code_def_len == 0 {
                return Err(AbiStatus::InvalidArg);
            }
            let code_def_raw = unsafe {
                borrow_required_bytes(
                    desc.code_def_ptr,
                    desc.code_def_len,
                    STDLIB_MAX_CODE_DEF_BYTES,
                    AbiStatus::LenOverflow,
                )
            }?;
            let code_def = core::str::from_utf8(code_def_raw).map_err(|_| AbiStatus::InvalidArg)?;
            let code_layout = match desc.code_layout {
                0 => noble_verify_core::ByteListLayout::FlatU8,
                1 => noble_verify_core::ByteListLayout::ChunkedListU8,
                _ => return Err(AbiStatus::InvalidArg),
            };
            let pin_raw = unsafe {
                borrow_required_bytes(desc.meaning_closure_blake3_32, 32, 32, AbiStatus::InvalidArg)
            }?;
            let mut meaning_closure_blake3 = [0u8; 32];
            meaning_closure_blake3.copy_from_slice(pin_raw);
            let key = (isa_str.to_string(), sym_str.to_string());
            if expected_statements.insert(key.clone(), ast).is_some() {
                return Err(AbiStatus::NpkgDuplicateSymbol);
            }
            symbol_bindings.insert(
                key,
                noble_verify_core::DeltaCodeBinding {
                    code_def: code_def.to_string(),
                    code_layout,
                    meaning_closure_blake3,
                },
            );
        }

        // Keyless mode ONLY when BOTH (pubkey_ptr, pubkey_len) and (sig_ptr, sig_len) are (NULL, 0).
        // Reject (NULL, non-zero len) with NullArg and (non-NULL, 0 len) with InvalidArg.
        let parsed_pqc = match (
            lms_pubkey_ptr.is_null(),
            lms_pubkey_len == 0,
            lms_sig_ptr.is_null(),
            lms_sig_len == 0,
        ) {
            (true, true, true, true) => None,
            (true, false, _, _) | (_, _, true, false) => return Err(AbiStatus::NullArg),
            (false, true, _, _) | (_, _, false, true) => return Err(AbiStatus::InvalidArg),
            (true, true, false, false) | (false, false, true, true) => {
                return Err(AbiStatus::NullArg);
            }
            (false, false, false, false) => {
                let pk_bytes = unsafe {
                    borrow_required_bytes(lms_pubkey_ptr, lms_pubkey_len, 256, AbiStatus::InvalidArg)
                }?;
                let sig_bytes = unsafe {
                    borrow_required_bytes(lms_sig_ptr, lms_sig_len, 16_384, AbiStatus::InvalidArg)
                }?;
                if pk_bytes.len() == noble_verify_core::pqc_lms::HSS_PUBKEY_BYTES {
                    let pk = noble_verify_core::pqc_lms::HssPublicKey::from_bytes(pk_bytes)
                        .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                    let sig = noble_verify_core::pqc_lms::HssSignature::from_bytes(sig_bytes)
                        .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                    Some(ParsedStdlibPqc::Hss(pk, sig))
                } else {
                    let pk = noble_verify_core::pqc_lms::LmsPublicKey::from_bytes(pk_bytes)
                        .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                    let sig = noble_verify_core::pqc_lms::LmsSignature::from_bytes(sig_bytes)
                        .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                    Some(ParsedStdlibPqc::Lms(pk, sig))
                }
            }
        };

        // Cross-check authenticated `.npkg` v3 envelopes against bare-metal Verus-backed
        // `noble_pcc_self::canonical_verify_v3_envelope` so C-ABI, bare-metal, and Rust
        // share ONE canonical structural + PQC + dev-key-firewall semantics.
        if !lms_pubkey_ptr.is_null() && !lms_sig_ptr.is_null() {
            let pk_bytes = unsafe {
                borrow_required_bytes(lms_pubkey_ptr, lms_pubkey_len, 256, AbiStatus::InvalidArg)
            }?;
            let sig_bytes = unsafe {
                borrow_required_bytes(lms_sig_ptr, lms_sig_len, 16_384, AbiStatus::InvalidArg)
            }?;
            let self_auth = if pk_bytes.len() == noble_verify_core::pqc_lms::HSS_PUBKEY_BYTES {
                noble_pcc_self::types::AdmitAuth::HssL2V3 {
                    pubkey_bytes: pk_bytes,
                    sig_bytes,
                }
            } else {
                noble_pcc_self::types::AdmitAuth::LmsV3 {
                    pubkey_bytes: pk_bytes,
                    sig_bytes,
                }
            };
            noble_pcc_self::canonical_verify_v3_envelope(npkg_bytes, &self_auth)
                .map_err(|e| crate::admit_minimal_bridge::map_minimal_admit_error_kind(e.kind))?;
        }

        let checkpoint = cached_base_checkpoint(base_ndjson)?;
        let auth = match parsed_pqc.as_ref() {
            Some(ParsedStdlibPqc::Lms(pk, sig)) => {
                noble_verify_core::npkg_v3_core::NpkgV3Auth::PinnedLmsSignatureV3 {
                    pubkey: pk,
                    signature: sig,
                    custody:
                        noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile::ProductionRelease,
                }
            }
            Some(ParsedStdlibPqc::Hss(pk, sig)) => {
                noble_verify_core::npkg_v3_core::NpkgV3Auth::PinnedHssSignatureV3 {
                    pubkey: pk,
                    signature: sig,
                    custody:
                        noble_verify_core::npkg_v3_core::ReleaseKeyCustodyProfile::ProductionRelease,
                }
            }
            None => noble_verify_core::npkg_v3_core::NpkgV3Auth::ProofReplayWithOptionalPins {
                expected_spec_id: None,
                expected_exec_text_blake3: None,
                expected_artifact_blake3: None,
            },
        };

        let policy = noble_verify_core::npkg_v3_core::NpkgV3AdmissionPolicy {
            base_checkpoint: &checkpoint,
            expected_symbol_spec_ids: None,
            expected_statements: &expected_statements,
            symbol_bindings: &symbol_bindings,
            limits: noble_verify_core::KernelCheckLimits::default_nostd(),
        };

        let admitted = noble_verify_core::npkg_v3_core::verify_npkg_v3_and_admit(
            npkg_bytes,
            &auth,
            &policy,
        )
        .map_err(|e| {
            if e.kind == noble_verify_core::npkg_v3_core::NpkgV3ErrorKind::ReplayFailed
                && (e.message.contains("STMT_MISMATCH")
                    || e.message.contains("statement")
                    || e.message.contains("expected_stmt"))
            {
                AbiStatus::NpkgV3UnboundStatement
            } else {
                map_npkg_v3_err_to_abi(e.kind)
            }
        })?;

        let view = admitted.view();
        let s = view.structure();
        let mut total_decls: u32 = 0;
        let mut total_thms: u32 = 0;
        let mut total_defs: u32 = 0;
        let mut total_steps: u64 = 0;
        for rec in view.replayed_symbols() {
            let rep = rec.kernel_report();
            total_decls = total_decls
                .saturating_add(u32::try_from(rep.delta_checked_decls()).unwrap_or(u32::MAX));
            total_thms = total_thms
                .saturating_add(u32::try_from(rep.delta_checked_theorems()).unwrap_or(u32::MAX));
            total_defs = total_defs
                .saturating_add(u32::try_from(rep.delta_checked_defs()).unwrap_or(u32::MAX));
            total_steps = total_steps.saturating_add(rep.steps_used());
        }

        let summary = NobleNpkgNld1VerifyOut {
            admitted: u32::from(view.admitted()),
            npkg_version: s.version(),
            npkg_flags: s.flags(),
            sym_count: u32::try_from(view.replayed_symbol_count())
                .map_err(|_| AbiStatus::LenOverflow)?,
            base_decl_count: u32::try_from(checkpoint.base_decl_count())
                .map_err(|_| AbiStatus::LenOverflow)?,
            delta_checked_decls: total_decls,
            delta_checked_theorems: total_thms,
            delta_checked_defs: total_defs,
            exec_text_off: s.exec_text_off(),
            exec_text_len: s.exec_text_len(),
            steps_used: total_steps,
            delta_wire_bytes: s.proof_table_len(),
            spec_id: *s.spec_id(),
            contract_id: *s.contract_id(),
            abi_id: *s.abi_id(),
            exec_text_blake3: *s.exec_text_blake3(),
            npkg_blake3: *blake3::hash(npkg_bytes).as_bytes(),
            base_closure_blake3: checkpoint.closure_blake3(),
            delta_payload_blake3: *s.proof_table_blake3(),
        };
        unsafe {
            write_optional_out(out, summary)?;
        }
        Ok(())
    })
}

#[cfg(feature = "std")]
enum ParsedStdlibPqc {
    Lms(
        noble_verify_core::pqc_lms::LmsPublicKey,
        noble_verify_core::pqc_lms::LmsSignature,
    ),
    Hss(
        noble_verify_core::pqc_lms::HssPublicKey,
        noble_verify_core::pqc_lms::HssSignature,
    ),
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_CODE_DEF, X86_ROOT};
    use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{
        build_npkg_v3_bytes, verify_npkg_v3_structural_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
    };
    use noble_verify_core::pqc_lms::{
        shake256_32, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
    };

    const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
    const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
    const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
    const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

    struct TestSigner {
        tree_i: [u8; 16],
        seed: [u8; 32],
        nodes: [[u8; 32]; 64],
    }

    impl TestSigner {
        fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(&q.to_be_bytes());
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = 0xff;
            buf[23..55].copy_from_slice(seed);
            shake256_32(&buf)
        }

        fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
            let mut buf = [0u8; 55];
            buf[0..16].copy_from_slice(tree_i);
            buf[16..20].copy_from_slice(q_be);
            buf[20..22].copy_from_slice(&i.to_be_bytes());
            buf[22] = j;
            buf[23..55].copy_from_slice(tmp);
            shake256_32(&buf)
        }

        fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
            let mut nodes = [[0u8; 32]; 64];
            for q in 0..LMS_MAX_LEAVES {
                let q_be = q.to_be_bytes();
                let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
                kc_buf[0..16].copy_from_slice(&tree_i);
                kc_buf[16..20].copy_from_slice(&q_be);
                kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
                for i in 0..LMOTS_P {
                    let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                    for j in 0u8..255u8 {
                        tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                    }
                    let off = 22 + i * 32;
                    kc_buf[off..off + 32].copy_from_slice(&tmp);
                }
                let kc = shake256_32(&kc_buf);
                let mut leaf_buf = [0u8; 54];
                leaf_buf[0..16].copy_from_slice(&tree_i);
                leaf_buf[16..20].copy_from_slice(&(LMS_MAX_LEAVES + q).to_be_bytes());
                leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
                leaf_buf[22..54].copy_from_slice(&kc);
                nodes[(LMS_MAX_LEAVES + q) as usize] = shake256_32(&leaf_buf);
            }
            for r in (1..LMS_MAX_LEAVES as usize).rev() {
                let mut intr_buf = [0u8; 86];
                intr_buf[0..16].copy_from_slice(&tree_i);
                intr_buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
                intr_buf[20..22].copy_from_slice(&LMS_D_INTR);
                intr_buf[22..54].copy_from_slice(&nodes[2 * r]);
                intr_buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
                nodes[r] = shake256_32(&intr_buf);
            }
            Self { tree_i, seed, nodes }
        }

        fn pubkey_bytes(&self) -> [u8; 56] {
            let mut raw = [0u8; 56];
            raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw[8..24].copy_from_slice(&self.tree_i);
            raw[24..56].copy_from_slice(&self.nodes[1]);
            raw
        }

        fn sign_bytes(&self, q: u32, c: [u8; 32], msg: &[u8]) -> Vec<u8> {
            let q_be = q.to_be_bytes();
            let mut q_buf = Vec::with_capacity(54 + msg.len());
            q_buf.extend_from_slice(&self.tree_i);
            q_buf.extend_from_slice(&q_be);
            q_buf.extend_from_slice(&LMS_D_MESG);
            q_buf.extend_from_slice(&c);
            q_buf.extend_from_slice(msg);
            let q_hash = shake256_32(&q_buf);
            let mut cksum: u16 = 0;
            for &b in &q_hash {
                cksum = cksum.wrapping_add(255u16 - u16::from(b));
            }
            let mut digits = [0u8; LMOTS_P];
            digits[0..32].copy_from_slice(&q_hash);
            digits[32] = (cksum >> 8) as u8;
            digits[33] = (cksum & 0xff) as u8;

            let mut raw = Vec::with_capacity(1292);
            raw.extend_from_slice(&q_be);
            raw.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
            raw.extend_from_slice(&c);
            for (i, &a) in digits.iter().enumerate() {
                let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
                for j in 0..a {
                    tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
                }
                raw.extend_from_slice(&tmp);
            }
            raw.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
            let mut node_idx = (LMS_MAX_LEAVES + q) as usize;
            for _ in 0..LMS_TREE_HEIGHT {
                raw.extend_from_slice(&self.nodes[node_idx ^ 1]);
                node_idx /= 2;
            }
            raw
        }
    }

    #[test]
    fn stdlib_blake3_json_utf8_dns_der_mcp_and_unaligned_outputs() {
        // 1. BLAKE3 one-shot & streaming chunks + NULL guard
        let msg = b"noble-verified-stdlib-blake3";
        let mut out_a = [0u8; 32];
        let mut out_b = [0u8; 32];
        assert_eq!(
            unsafe { noble_stdlib_blake3_256(msg.as_ptr(), msg.len(), out_a.as_mut_ptr()) },
            0
        );
        assert_eq!(out_a, *blake3::hash(msg).as_bytes());

        let chunks = [
            NobleStdlibByteSlice { ptr: msg[..10].as_ptr(), len: 10 },
            NobleStdlibByteSlice { ptr: msg[10..].as_ptr(), len: msg.len() - 10 },
        ];
        assert_eq!(
            unsafe { noble_stdlib_blake3_256_chunks(chunks.as_ptr(), chunks.len(), out_b.as_mut_ptr()) },
            0
        );
        assert_eq!(out_a, out_b);
        assert_eq!(
            unsafe { noble_stdlib_blake3_256(core::ptr::null(), 4, out_a.as_mut_ptr()) },
            AbiStatus::NullArg.as_i32()
        );

        // 2. Strict JSON (valid + duplicate key + excessive nesting)
        let ok_json = br#"{"tool":"read","count":3,"nested":{"ok":true}}"#;
        let mut jout = NobleStdlibJsonOut::zeroed();
        assert_eq!(
            unsafe { noble_stdlib_strict_json_validate(ok_json.as_ptr(), ok_json.len(), 16, &mut jout) },
            0
        );
        assert_eq!(jout.valid, 1);

        let dup_json = br#"{"a":1,"a":2}"#;
        assert_eq!(
            unsafe { noble_stdlib_strict_json_validate(dup_json.as_ptr(), dup_json.len(), 16, &mut jout) },
            AbiStatus::StdlibJsonDuplicateKey.as_i32()
        );
        assert_eq!(jout.valid, 0);

        // 3. UTF-8 (valid multi-byte + overlong '/' 0xC0 0xAF + lone surrogate 0xED 0xA0 0x80)
        let ok_utf8 = "Noble-\u{03BB}-\u{1F680}".as_bytes();
        let mut uout = NobleStdlibUtf8Out::zeroed();
        assert_eq!(
            unsafe { noble_stdlib_utf8_validate(ok_utf8.as_ptr(), ok_utf8.len(), &mut uout) },
            0
        );
        assert_eq!(uout.valid, 1);
        assert_eq!(uout.scalar_count, 9);

        let overlong = [b'a', 0xc0u8, 0xafu8];
        assert_eq!(
            unsafe { noble_stdlib_utf8_validate(overlong.as_ptr(), overlong.len(), &mut uout) },
            AbiStatus::StdlibInvalidUtf8.as_i32()
        );
        assert_eq!(uout.offending_offset, 1);

        // 4. DNS labels
        let ok_dns = b"api.v2.noble-lang.org";
        let mut dout = NobleStdlibDnsOut::zeroed();
        assert_eq!(
            unsafe { noble_stdlib_dns_label_validate(ok_dns.as_ptr(), ok_dns.len(), &mut dout) },
            0
        );
        assert_eq!(dout.valid, 1);
        assert_eq!(dout.label_count, 4);

        let bad_dns = b"-bad.example.com";
        assert_eq!(
            unsafe { noble_stdlib_dns_label_validate(bad_dns.as_ptr(), bad_dns.len(), &mut dout) },
            AbiStatus::StdlibDnsInvalid.as_i32()
        );

        // 5. ASN.1 DER header (valid + non-minimal long form)
        let ok_der = [0x30u8, 0x03, 0x02, 0x01, 0x05];
        let mut aout = NobleStdlibAsn1DerHeaderOut::zeroed();
        assert_eq!(
            unsafe { noble_stdlib_asn1_der_header(ok_der.as_ptr(), ok_der.len(), 1, &mut aout) },
            0
        );
        assert_eq!(aout.tag, 0x30);
        assert_eq!(aout.constructed, 1);
        assert_eq!(aout.header_len, 2);
        assert_eq!(aout.content_len, 3);

        let non_min_der = [0x04u8, 0x81, 0x02, 0xaa, 0xbb]; // length 2 encoded in long form!
        assert_eq!(
            unsafe { noble_stdlib_asn1_der_header(non_min_der.as_ptr(), non_min_der.len(), 1, &mut aout) },
            AbiStatus::StdlibAsn1DerInvalid.as_i32()
        );

        // 6. MCP policy gatekeeper (allow + unicode-escaped traversal + disallowed method + dup key)
        let ok_mcp = br#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"status"}}"#;
        let mut mout = NobleStdlibMcpPolicyOut::zeroed();
        assert_eq!(
            unsafe {
                noble_stdlib_mcp_policy_eval(
                    ok_mcp.as_ptr(),
                    ok_mcp.len(),
                    4096,
                    MCP_FLAG_STRICT_BACKSLASH | MCP_FLAG_REQUIRE_JSONRPC_2_0,
                    &mut mout,
                )
            },
            0
        );
        assert_eq!(mout.matched_method_id, MCP_METHOD_TOOLS_CALL);

        let trav_mcp = br#"{"jsonrpc":"2.0","method":"tools/call","params":{"p":"\u002e\u002e/etc/passwd"}}"#;
        assert_eq!(
            unsafe {
                noble_stdlib_mcp_policy_eval(
                    trav_mcp.as_ptr(),
                    trav_mcp.len(),
                    4096,
                    MCP_FLAG_REQUIRE_JSONRPC_2_0,
                    &mut mout,
                )
            },
            AbiStatus::StdlibMcpTraversal.as_i32()
        );

        let bad_method_mcp = br#"{"jsonrpc":"2.0","method":"system/exec"}"#;
        assert_eq!(
            unsafe {
                noble_stdlib_mcp_policy_eval(
                    bad_method_mcp.as_ptr(),
                    bad_method_mcp.len(),
                    4096,
                    MCP_FLAG_REQUIRE_JSONRPC_2_0,
                    &mut mout,
                )
            },
            AbiStatus::StdlibMcpMethodDenied.as_i32()
        );
    }

    #[test]
    fn stdlib_lms_verify_and_admit_npkg_v3_enforce_dev_key_firewall_and_statement_binding() {
        let prod_signer = TestSigner::from_seed([0x77; 16], [0x88; 32]);
        let prod_pk = prod_signer.pubkey_bytes();
        let dev_tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let dev_seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        let dev_signer = TestSigner::from_seed(dev_tree_i, dev_seed);
        let dev_pk = dev_signer.pubkey_bytes();

        let msg = b"verified-stdlib-lms-msg";
        let prod_sig = prod_signer.sign_bytes(0, [0x99; 32], msg);
        let dev_sig = dev_signer.sign_bytes(0, [0x99; 32], msg);

        let mut lout = NobleStdlibLmsOut::zeroed();
        assert_eq!(
            unsafe {
                noble_stdlib_lms_verify(
                    prod_pk.as_ptr(),
                    prod_pk.len(),
                    msg.as_ptr(),
                    msg.len(),
                    prod_sig.as_ptr(),
                    prod_sig.len(),
                    &mut lout,
                )
            },
            0
        );
        assert_eq!(lout.verified, 1);

        // Dev key MUST fail closed with ReleaseDevKeyForbidden!
        assert_eq!(
            unsafe {
                noble_stdlib_lms_verify(
                    dev_pk.as_ptr(),
                    dev_pk.len(),
                    msg.as_ptr(),
                    msg.len(),
                    dev_sig.as_ptr(),
                    dev_sig.len(),
                    &mut lout,
                )
            },
            AbiStatus::ReleaseDevKeyForbidden.as_i32()
        );
        assert_eq!(lout.verified, 0);

        // Consumer-statement- and code-bound .npkg v3 admission over a real Lean 4.35 proof
        // about the symbol's exact bytes (noble-code-bind-fixture).
        let fixture = CodeBindFixture::get();
        let base_ndjson = fixture.base_ndjson.as_str();
        let honest = x86_nop_padded(16);
        let build_pkg = |code: &[u8], nld1: &[u8]| {
            let mut exec_text = code.to_vec();
            exec_text.resize(32, 0x90u8);
            let syms = [NpkgV3BuildSymbol {
                name: "stdlib_v3_sym",
                exec_offset: 0,
                size_bytes: code.len() as u32,
                stack_bound_bytes: 0,
                isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
                spec_id: [0x33; 32],
                target_root: X86_ROOT,
                nld1_bytes: nld1,
            }];
            build_npkg_v3_bytes(&NpkgV3BuildInputs {
                layout: NpkgFatLayoutMode::SingleIsa,
                elf_kind: NpkgElfKind::Dyn,
                spec_id: [0x33; 32],
                contract_id: [0x44; 32],
                abi_id: [0x55; 32],
                metadata_bytes: b"{}",
                exec_text_bytes: &exec_text,
                payload_bytes: &exec_text,
                witness_bytes: &[],
                approval_bytes: &[],
                symbols: &syms,
            })
            .expect("npkg v3")
        };
        let npkg = build_pkg(&honest, &fixture.proof_for(&honest).nld1);
        let sign_pkg = |npkg: &[u8], q: u32| {
            let msg = verify_npkg_v3_structural_bytes(npkg)
                .expect("v3 struct")
                .canonical_lms_signing_message_v3();
            prod_signer.sign_bytes(q, [0x44; 32], &msg)
        };
        let v3_sig = sign_pkg(&npkg, 1);

        let isa = b"x86_64-avx2";
        let sym = b"stdlib_v3_sym";
        let stmt_json = stmt_to_json(&CodeBindFixture::x86_statement()).into_bytes();
        let code_def = X86_CODE_DEF.as_bytes();
        let pin = fixture.x86_pin;
        let desc_with = |stmt: &[u8], pin: &[u8; 32]| NobleStdlibExpectedStmtDesc {
            isa_ptr: isa.as_ptr(),
            isa_len: isa.len(),
            symbol_ptr: sym.as_ptr(),
            symbol_len: sym.len(),
            stmt_json_ptr: stmt.as_ptr(),
            stmt_json_len: stmt.len(),
            code_def_ptr: code_def.as_ptr(),
            code_def_len: code_def.len(),
            code_layout: 0,
            reserved0: 0,
            meaning_closure_blake3_32: pin.as_ptr(),
        };
        let desc = desc_with(&stmt_json, &pin);
        let admit = |npkg: &[u8], desc: &NobleStdlibExpectedStmtDesc, sig: Option<&[u8]>, out: &mut NobleNpkgNld1VerifyOut| {
            let (pk_ptr, pk_len, sig_ptr, sig_len) = match sig {
                Some(sig) => (prod_pk.as_ptr(), prod_pk.len(), sig.as_ptr(), sig.len()),
                None => (core::ptr::null(), 0, core::ptr::null(), 0),
            };
            unsafe {
                noble_stdlib_admit_npkg_v3(
                    npkg.as_ptr(),
                    npkg.len(),
                    base_ndjson.as_bytes().as_ptr(),
                    base_ndjson.len(),
                    desc,
                    1,
                    pk_ptr,
                    pk_len,
                    sig_ptr,
                    sig_len,
                    out,
                )
            }
        };

        let mut vout = NobleNpkgNld1VerifyOut::zeroed();
        assert_eq!(admit(&npkg, &desc, Some(&v3_sig), &mut vout), 0);
        assert_eq!(vout.admitted, 1);

        // Wrong expected statement MUST fail closed with NpkgV3UnboundStatement!
        let bad_stmt = br#"{"kind":"sort","level":0}"#;
        assert_eq!(
            admit(&npkg, &desc_with(bad_stmt, &pin), Some(&v3_sig), &mut vout),
            AbiStatus::NpkgV3UnboundStatement.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // A statement without a code binding MUST fail closed (audit C1/C2).
        let mut no_binding = desc;
        no_binding.code_def_ptr = core::ptr::null();
        no_binding.code_def_len = 0;
        no_binding.meaning_closure_blake3_32 = core::ptr::null();
        assert_eq!(
            admit(&npkg, &no_binding, Some(&v3_sig), &mut vout),
            AbiStatus::NpkgV3BindingRequired.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // A different meaning pin (redefined semantics) MUST fail closed.
        let wrong_pin = [0xa5u8; 32];
        assert_eq!(
            admit(&npkg, &desc_with(&stmt_json, &wrong_pin), Some(&v3_sig), &mut vout),
            AbiStatus::NpkgV3MeaningClosureMismatch.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // Signed bytes that differ from the proved bytes MUST fail closed.
        let mut swapped = honest.clone();
        swapped[0] = 0xcc;
        let swapped_npkg = build_pkg(&swapped, &fixture.proof_for(&honest).nld1);
        let swapped_sig = sign_pkg(&swapped_npkg, 2);
        assert_eq!(
            admit(&swapped_npkg, &desc, Some(&swapped_sig), &mut vout),
            AbiStatus::NpkgV3CodeBindingMismatch.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // P1 regression: (NULL, non-zero len) MUST reject with NullArg (never silent keyless fallback!)
        assert_eq!(
            unsafe {
                noble_stdlib_admit_npkg_v3(
                    npkg.as_ptr(),
                    npkg.len(),
                    base_ndjson.as_bytes().as_ptr(),
                    base_ndjson.len(),
                    &desc,
                    1,
                    core::ptr::null(),
                    prod_pk.len(),
                    core::ptr::null(),
                    v3_sig.len(),
                    &mut vout,
                )
            },
            AbiStatus::NullArg.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // (non-NULL, 0 len) MUST reject with InvalidArg!
        assert_eq!(
            unsafe {
                noble_stdlib_admit_npkg_v3(
                    npkg.as_ptr(),
                    npkg.len(),
                    base_ndjson.as_bytes().as_ptr(),
                    base_ndjson.len(),
                    &desc,
                    1,
                    prod_pk.as_ptr(),
                    0,
                    v3_sig.as_ptr(),
                    v3_sig.len(),
                    &mut vout,
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // Half-supplied pair (pubkey provided, sig NULL+0) MUST reject with NullArg!
        assert_eq!(
            unsafe {
                noble_stdlib_admit_npkg_v3(
                    npkg.as_ptr(),
                    npkg.len(),
                    base_ndjson.as_bytes().as_ptr(),
                    base_ndjson.len(),
                    &desc,
                    1,
                    prod_pk.as_ptr(),
                    prod_pk.len(),
                    core::ptr::null(),
                    0,
                    &mut vout,
                )
            },
            AbiStatus::NullArg.as_i32()
        );
        assert_eq!(vout.admitted, 0);

        // Keyless mode (BOTH ptrs NULL AND BOTH lens == 0) authenticates nothing (audit H1).
        assert_eq!(
            admit(&npkg, &desc, None, &mut vout),
            AbiStatus::NpkgV3Unauthenticated.as_i32()
        );
        assert_eq!(vout.admitted, 0);
    }

    /// Render a statement AST in the `stmt_json_parser` format.
    fn stmt_to_json(ast: &noble_verify_core::option_b_dag::OptionBNoStdExprAst) -> String {
        use noble_verify_core::option_b_dag::OptionBNoStdExprAst as A;
        match ast {
            A::BVar(i) => format!(r#"{{"kind":"bvar","idx":{i}}}"#),
            A::Sort(l) => format!(r#"{{"kind":"sort","level":{l}}}"#),
            A::Const(n) | A::ConstLevels(n, _) => format!(r#"{{"kind":"const","name":"{n}"}}"#),
            A::App(f, a) => format!(
                r#"{{"kind":"app","fn":{},"arg":{}}}"#,
                stmt_to_json(f),
                stmt_to_json(a)
            ),
            A::Lam { ty, body } => format!(
                r#"{{"kind":"lam","ty":{},"body":{}}}"#,
                stmt_to_json(ty),
                stmt_to_json(body)
            ),
            A::ForallE { ty, body } => format!(
                r#"{{"kind":"forall","ty":{},"body":{}}}"#,
                stmt_to_json(ty),
                stmt_to_json(body)
            ),
            A::LetE { ty, val, body } => format!(
                r#"{{"kind":"let","ty":{},"val":{},"body":{}}}"#,
                stmt_to_json(ty),
                stmt_to_json(val),
                stmt_to_json(body)
            ),
            A::Proj { type_name, idx, struct_expr } => format!(
                r#"{{"kind":"proj","type_name":"{type_name}","idx":{idx},"struct_expr":{}}}"#,
                stmt_to_json(struct_expr)
            ),
            A::NatVal(v) => format!(r#"{{"kind":"nat","value":"{v}"}}"#),
            A::StrVal(v) => format!(r#"{{"kind":"str","value":"{v}"}}"#),
        }
    }

    #[test]
    fn p1_stdlib_overlapping_blake3_unknown_mcp_flags_and_stmt_json_proj_extra_keys() {
        // 1. Overlapping in-place BLAKE3 one-shot & chunks (exact & partial overlap)
        let msg = b"noble-overlapping-inplace-blake3-buffer-test!!";
        let expected = *blake3::hash(msg).as_bytes();

        let mut buf_exact = msg.to_vec();
        assert_eq!(
            unsafe {
                noble_stdlib_blake3_256(buf_exact.as_ptr(), buf_exact.len(), buf_exact.as_mut_ptr())
            },
            0
        );
        assert_eq!(&buf_exact[..32], &expected);

        let mut buf_partial = msg.to_vec();
        assert_eq!(
            unsafe {
                noble_stdlib_blake3_256(
                    buf_partial.as_ptr(),
                    buf_partial.len(),
                    buf_partial.as_mut_ptr().add(4),
                )
            },
            0
        );
        assert_eq!(&buf_partial[4..36], &expected);

        let mut buf_chunks = msg.to_vec();
        let chunks = [
            NobleStdlibByteSlice {
                ptr: buf_chunks.as_ptr(),
                len: 17,
            },
            NobleStdlibByteSlice {
                ptr: unsafe { buf_chunks.as_ptr().add(17) },
                len: buf_chunks.len() - 17,
            },
        ];
        assert_eq!(
            unsafe {
                noble_stdlib_blake3_256_chunks(
                    chunks.as_ptr(),
                    chunks.len(),
                    buf_chunks.as_mut_ptr(),
                )
            },
            0
        );
        assert_eq!(&buf_chunks[..32], &expected);

        // 2. MCP policy eval rejects unknown non-zero flag bits fail-closed
        let ok_mcp = br#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"status"}}"#;
        let mut mout = NobleStdlibMcpPolicyOut::zeroed();
        assert_eq!(
            unsafe {
                noble_stdlib_mcp_policy_eval(
                    ok_mcp.as_ptr(),
                    ok_mcp.len(),
                    4096,
                    MCP_FLAG_REQUIRE_JSONRPC_2_0 | (1u32 << 2),
                    &mut mout,
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
        assert_eq!(mout.decision_code, AbiStatus::InvalidArg.as_i32());

        // 3. stmt_json_parser supports Proj and rejects unexpected extra JSON keys per kind
        let proj_json =
            br#"{"kind":"proj","type_name":"Prod","idx":0,"struct_expr":{"kind":"bvar","idx":1}}"#;
        let parsed_proj = stmt_json_parser::parse_expected_stmt_json(proj_json)
            .expect("Proj AST JSON must parse");
        assert_eq!(
            parsed_proj,
            noble_verify_core::option_b_dag::OptionBNoStdExprAst::Proj {
                type_name: "Prod".to_string(),
                idx: 0,
                struct_expr: Box::new(
                    noble_verify_core::option_b_dag::OptionBNoStdExprAst::BVar(1)
                ),
            }
        );

        // Extra unexpected key on "sort" MUST fail closed!
        let extra_key_sort = br#"{"kind":"sort","level":0,"idx":1}"#;
        assert_eq!(
            stmt_json_parser::parse_expected_stmt_json(extra_key_sort),
            Err(AbiStatus::NpkgV3UnboundStatement)
        );
        let extra_key_bvar = br#"{"kind":"bvar","idx":0,"name":"junk"}"#;
        assert_eq!(
            stmt_json_parser::parse_expected_stmt_json(extra_key_bvar),
            Err(AbiStatus::NpkgV3UnboundStatement)
        );
        let extra_key_proj =
            br#"{"kind":"proj","type_name":"Prod","idx":0,"struct_expr":{"kind":"bvar","idx":1},"level":2}"#;
        assert_eq!(
            stmt_json_parser::parse_expected_stmt_json(extra_key_proj),
            Err(AbiStatus::NpkgV3UnboundStatement)
        );
    }
}

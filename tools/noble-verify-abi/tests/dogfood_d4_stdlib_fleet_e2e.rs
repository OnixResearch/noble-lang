//! Wave D4 End-to-End Native `.npkg` v3 Dogfooding for 7 Proved Stdlib, Parser & Fleet Kernels
//! (expanding live OS-W^X native dogfooded kernels from 12 -> 19):
//!
//! Compiles all 7 pure `.nssa` kernels to real x86-64 machine code via `noble-lower`, packages
//! them into ONE real Lean 4.35 code-bound `.npkg` v3 container, admits + seals RX into
//! `AdmittedStoreWorldRuntime`, and executes every kernel natively with positive KATs, hostile
//! fail-closed negative controls, and 100% parity against `stdlib_cabi` / reference specs:
//! 1. `kernels/crypto/adler32_swar.nssa` (`noble_adler32`) — RFC 1950 Adler-32 SWAR
//! 2. `kernels/parse/asn1_der_parse.nssa` (`noble_asn1_der_parse`) — X.690 DER TLV parser
//! 3. `kernels/parse/cbor_canon_parse.nssa` (`noble_cbor_canon_parse`) — RFC 8949 canonical CBOR
//! 4. `kernels/stdlib/utf8_validate.nssa` (`noble_stdlib_utf8_validate`) — RFC 3629 UTF-8
//! 5. `kernels/stdlib/json_scan_validate.nssa` (`noble_stdlib_json_scan_validate`) — RFC 8259 JSON
//! 6. `kernels/fleet/onix_mesh_drop_fsm.nssa` (`onix_mesh_drop_transition`) — Onix Mesh Drop FSM
//! 7. `kernels/fleet/rising_tide_promotion_gate.nssa` (`rising_tide_promotion_gate`) — Rising Tide Gate

#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]

mod dogfood_harness;

use std::fs;
use std::sync::Arc;

use dogfood_harness::{build_and_admit_x86_npkg_v3, repo_root};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_verify_abi::stdlib_cabi::{
    noble_stdlib_asn1_der_header, noble_stdlib_strict_json_validate, noble_stdlib_utf8_validate,
    NobleStdlibAsn1DerHeaderOut, NobleStdlibJsonOut, NobleStdlibUtf8Out,
};
use noble_verify_abi::{AdmittedStdlibRuntime, RisingTideGateInput};

fn reference_adler32(init: u32, data: &[u8]) -> u32 {
    const MOD: u32 = 65_521;
    let mut s1 = (init & 0xFFFF) % MOD;
    let mut s2 = (init >> 16) % MOD;
    for &b in data {
        s1 = (s1 + u32::from(b)) % MOD;
        s2 = (s2 + s1) % MOD;
    }
    (s2 << 16) | s1
}

#[test]
fn d4_seven_proved_stdlib_parser_and_fleet_kernels_native_npkg_v3_e2e() {
    let root = repo_root();
    let specs = [
        ("noble_adler32", "kernels/crypto/adler32_swar.nssa"),
        ("noble_asn1_der_parse", "kernels/parse/asn1_der_parse.nssa"),
        ("noble_cbor_canon_parse", "kernels/parse/cbor_canon_parse.nssa"),
        ("noble_stdlib_utf8_validate", "kernels/stdlib/utf8_validate.nssa"),
        ("noble_stdlib_json_scan_validate", "kernels/stdlib/json_scan_validate.nssa"),
        ("onix_mesh_drop_transition", "kernels/fleet/onix_mesh_drop_fsm.nssa"),
        ("rising_tide_promotion_gate", "kernels/fleet/rising_tide_promotion_gate.nssa"),
    ];

    let mut compiled = Vec::with_capacity(specs.len());
    for (sym, rel) in specs {
        let src = fs::read_to_string(root.join(rel))
            .unwrap_or_else(|e| panic!("read {rel}: {e}"));
        let art = compile_store_world_ssa_regalloc(&src, None)
            .unwrap_or_else(|e| panic!("compile {rel}: {e}"));
        assert!(
            !art.text_bytes.is_empty(),
            "compiled {sym} from {rel} must be non-empty"
        );
        compiled.push((sym, art.text_bytes));
    }

    let rt = Arc::new(build_and_admit_x86_npkg_v3("d4", "stdlib_fleet_7", &compiled));
    assert_eq!(rt.replayed_symbol_count(), 7);
    let stdlib = AdmittedStdlibRuntime::new(rt).expect("construct AdmittedStdlibRuntime");

    // -----------------------------------------------------------------------
    // 1. RFC 1950 Adler-32 SWAR (`noble_adler32`) — KATs, chunk boundaries, 0xFF worst case
    // -----------------------------------------------------------------------
    assert_eq!(stdlib.adler32(1, b"").expect("empty adler32"), 1);
    assert_eq!(
        stdlib.adler32(1, b"Wikipedia").expect("Wikipedia adler32"),
        0x11E6_0398
    );
    let ff_4096 = vec![0xFFu8; 4_096];
    let ff_4097 = vec![0xFFu8; 4_097];
    let mixed_9000: Vec<u8> = (0..9_000usize).map(|i| ((i * 37 + 13) & 0xFF) as u8).collect();
    for (init, buf) in [
        (1u32, b"a".as_slice()),
        (1u32, b"abc".as_slice()),
        (1u32, b"0123456789abcdef0123456789abcdef".as_slice()),
        (1u32, &ff_4096),
        (1u32, &ff_4097),
        (0x11E6_0398u32, &mixed_9000),
    ] {
        let got = stdlib.adler32(init, buf).expect("native adler32");
        let want = reference_adler32(init, buf);
        assert_eq!(got, want, "adler32 mismatch on len={}", buf.len());
    }
    // Streaming chunk continuity: adler32(adler32(1, A), B) == adler32(1, A || B)
    let split = 4_111usize;
    let s_a = stdlib.adler32(1, &mixed_9000[..split]).expect("stream part A");
    let s_ab = stdlib.adler32(s_a, &mixed_9000[split..]).expect("stream part B");
    let s_full = stdlib.adler32(1, &mixed_9000).expect("stream full");
    assert_eq!(s_ab, s_full, "streaming adler32 associativity");

    // -----------------------------------------------------------------------
    // 2. X.690 Canonical ASN.1 DER (`noble_asn1_der_parse`) + parity vs `noble_stdlib_asn1_der_header`
    // -----------------------------------------------------------------------
    let valid_der_seq: &[u8] = &[
        0x30, 0x09, // SEQUENCE (len=9)
        0x02, 0x01, 0x2A, // INTEGER 42
        0x04, 0x04, 0xDE, 0xAD, 0xBE, 0xEF, // OCTET STRING (4 bytes)
    ];
    let valid_der_int: &[u8] = &[0x02, 0x01, 0x00];
    let hostile_noncanon_len: &[u8] = &[0x04, 0x81, 0x01, 0xAA]; // long-form length for 1 byte
    let hostile_indef_len: &[u8] = &[0x30, 0x80, 0x00, 0x00]; // BER indefinite length
    let hostile_truncated: &[u8] = &[0x30, 0x05, 0x02, 0x01, 0x01]; // claims 5, only 3 bytes
    let hostile_trailing: &[u8] = &[0x02, 0x01, 0x01, 0x00]; // trailing byte after TLV

    for (der, expect_ok) in [
        (valid_der_seq, true),
        (valid_der_int, true),
        (hostile_noncanon_len, false),
        (hostile_indef_len, false),
        (hostile_truncated, false),
        (hostile_trailing, false),
    ] {
        let v = stdlib.parse_asn1_der(der).expect("native asn1_der_parse");
        assert_eq!(v.rc == 0, expect_ok, "DER verdict mismatch on {:02X?}: {v:?}", der);
        let mut hdr_out = NobleStdlibAsn1DerHeaderOut::zeroed();
        // SAFETY: `der` is a valid byte slice and `hdr_out` is valid writable memory.
        let cabi_rc = unsafe {
            noble_stdlib_asn1_der_header(der.as_ptr(), der.len(), 1, &mut hdr_out)
        };
        assert_eq!(
            v.rc == 0,
            cabi_rc == 0,
            "native DER kernel vs Verus C-ABI header parity mismatch on {:02X?}",
            der
        );
    }
    let seq_v = stdlib.parse_asn1_der(valid_der_seq).expect("der seq");
    assert_eq!(seq_v.tlv_count, 3);
    assert_eq!(seq_v.max_depth, 1);
    assert_eq!(seq_v.bytes_consumed, valid_der_seq.len() as u64);

    // -----------------------------------------------------------------------
    // 3. RFC 8949 Canonical CBOR (`noble_cbor_canon_parse`)
    // -----------------------------------------------------------------------
    // Valid: map { 1: "hi", 2: [0, 24] } -> A2 01 62 68 69 02 82 00 18 18
    let valid_cbor: &[u8] = &[0xA2, 0x01, 0x62, 0x68, 0x69, 0x02, 0x82, 0x00, 0x18, 0x18];
    let cbor_ok = stdlib.parse_cbor_canon(valid_cbor).expect("valid cbor");
    assert_eq!(cbor_ok.rc, 0, "valid canonical CBOR must pass: {cbor_ok:?}");
    assert_eq!(cbor_ok.bytes_consumed, valid_cbor.len() as u64);
    assert!(cbor_ok.item_count >= 5);

    // Hostile CBOR negative controls:
    let cbor_noncanon_int: &[u8] = &[0x18, 0x05]; // 5 encoded with 1-byte extra instead of tiny 0x05
    let cbor_indef_array: &[u8] = &[0x9F, 0x01, 0xFF]; // indefinite-length array forbidden in canonical CBOR
    let cbor_truncated: &[u8] = &[0x63, 0x61, 0x62]; // text string len=3, only 2 bytes
    let cbor_trailing: &[u8] = &[0x01, 0x02]; // trailing top-level item
    for bad in [cbor_noncanon_int, cbor_indef_array, cbor_truncated, cbor_trailing] {
        let v = stdlib.parse_cbor_canon(bad).expect("bad cbor call");
        assert!(v.rc < 0, "hostile CBOR {:02X?} MUST fail closed, got {v:?}", bad);
    }

    // -----------------------------------------------------------------------
    // 4. RFC 3629 Strict UTF-8 (`noble_stdlib_utf8_validate`) + 100% parity vs `noble_stdlib_utf8_validate` C-ABI
    // -----------------------------------------------------------------------
    let utf8_cases: &[(&[u8], bool)] = &[
        (b"", true),
        (b"Pure Noble SSA verified x86-64 machine bytes!", true),
        ("héllo 世界 🚀🔥".as_bytes(), true),
        (&[0xC0, 0xAF], false),       // 2-byte overlong '/'
        (&[0xE0, 0x80, 0xAF], false), // 3-byte overlong '/'
        (&[0xED, 0xA0, 0x80], false), // UTF-16 surrogate U+D800
        (&[0xF0, 0x80, 0x80, 0x80], false), // 4-byte overlong NUL
        (&[0xF4, 0x90, 0x80, 0x80], false), // > U+10FFFF
        (&[0x80], false),             // stray continuation
        (&[0xE2, 0x82], false),       // truncated 3-byte euro sign
    ];
    for &(input, expect_ok) in utf8_cases {
        let v = stdlib.validate_utf8(input).expect("native utf8");
        assert_eq!(v.rc == 0, expect_ok, "native UTF-8 mismatch on {:02X?}: {v:?}", input);
        let mut out = NobleStdlibUtf8Out::zeroed();
        // SAFETY: `input` is a valid slice and `out` is valid writable memory.
        let cabi_rc = unsafe { noble_stdlib_utf8_validate(input.as_ptr(), input.len(), &mut out) };
        assert_eq!(
            v.rc == 0,
            cabi_rc == 0,
            "native UTF-8 vs Verus C-ABI parity mismatch on {:02X?}",
            input
        );
    }

    // -----------------------------------------------------------------------
    // 5. RFC 8259 Strict JSON (`noble_stdlib_json_scan_validate`) + 100% parity vs `noble_stdlib_strict_json_validate` C-ABI
    // -----------------------------------------------------------------------
    let deep_65 = format!("{}{}", "[".repeat(65), "]".repeat(65));
    // Verify RFC 8259 float/exponent support directly on native `noble_stdlib_json_scan_validate`
    let float_v = stdlib
        .validate_json(br#"{"escaped":"line1\n\t\"ok\"\u0041","num":-0.25e+3}"#)
        .expect("native json float");
    assert_eq!(float_v.rc, 0, "RFC 8259 float JSON must pass: {float_v:?}");
    let json_cases: &[(&[u8], bool)] = &[
        (br#"{"kernel":"noble","verified":true,"tiers":[1,2,3],"meta":null}"#, true),
        (br#"{"escaped":"line1\n\t\"ok\"\u0041","num":-4200}"#, true),
        (br#""#, false),                      // empty
        (br#"{"a":1,}"#, false),              // trailing comma
        (br#"{"a":01}"#, false),              // leading zero number
        (br#"{"a":1} trailing"#, false),      // trailing garbage
        (b"{\"bad\":\"ctrl\x07char\"}", false), // unescaped control char
        (br#"{"a":[1,2}"#, false),            // mismatched bracket
        (deep_65.as_bytes(), false),          // depth 65 > MAX_DEPTH 64
    ];
    for &(input, expect_ok) in json_cases {
        let v = stdlib.validate_json(input).expect("native json");
        assert_eq!(
            v.rc == 0,
            expect_ok,
            "native JSON mismatch on {:?}: {v:?}",
            String::from_utf8_lossy(input)
        );
        let mut out = NobleStdlibJsonOut::zeroed();
        // SAFETY: `input` is a valid slice and `out` is valid writable memory.
        let cabi_rc = unsafe {
            noble_stdlib_strict_json_validate(input.as_ptr(), input.len(), 0, &mut out)
        };
        assert_eq!(
            v.rc == 0,
            cabi_rc == 0,
            "native JSON vs Verus C-ABI parity mismatch on {:?}",
            String::from_utf8_lossy(input)
        );
    }

    // -----------------------------------------------------------------------
    // 6. Wave C2 Proved Fleet Kernel #1: `onix_mesh_drop_transition` (exhaustive 7x7 matrix)
    // -----------------------------------------------------------------------
    for from in 0..=6i64 {
        for to in 0..=6i64 {
            let expected = matches!(
                (from, to),
                (0, 1) | (0, 4) | (0, 5) | (1, 2) | (1, 5) | (2, 3) | (2, 5)
            );
            let got = stdlib
                .check_onix_mesh_drop_transition(from, to)
                .expect("native onix_mesh_drop_transition");
            assert_eq!(
                got, expected,
                "onix_mesh_drop_transition({from} -> {to}) mismatch"
            );
        }
    }

    // -----------------------------------------------------------------------
    // 7. Wave C2 Proved Fleet Kernel #2: `rising_tide_promotion_gate` (all 7 laws: ALLOW + -1..-6)
    // -----------------------------------------------------------------------
    let gate_cases = [
        // Law 6 ALLOW: full coverage, no stale, no substitution, non-empty non-claims
        (
            RisingTideGateInput {
                required_mask: 0b1011,
                verified_mask: 0b1111,
                substituted_mask: 0,
                stale_mask: 0,
                empty_non_claims: 0,
                hardware_override: 0,
            },
            0,
        ),
        // Law 6 DENY (-1): missing required provenance
        (
            RisingTideGateInput {
                required_mask: 0b1011,
                verified_mask: 0b0011,
                substituted_mask: 0,
                stale_mask: 0,
                empty_non_claims: 0,
                hardware_override: 0,
            },
            -1,
        ),
        // Law 2 DENY (-2): provenance substitution forbidden EVEN on hardware_override=1
        (
            RisingTideGateInput {
                required_mask: 0b0001,
                verified_mask: 0b0001,
                substituted_mask: 0b0001,
                stale_mask: 0,
                empty_non_claims: 0,
                hardware_override: 1,
            },
            -2,
        ),
        // Law 4 DENY (-3): stale receipt without override
        (
            RisingTideGateInput {
                required_mask: 0b0001,
                verified_mask: 0b0001,
                substituted_mask: 0,
                stale_mask: 0b0001,
                empty_non_claims: 0,
                hardware_override: 0,
            },
            -3,
        ),
        // Law 1 DENY (-4): empty_non_claims forbidden EVEN on hardware_override=1
        (
            RisingTideGateInput {
                required_mask: 0b0001,
                verified_mask: 0b0001,
                substituted_mask: 0,
                stale_mask: 0,
                empty_non_claims: 1,
                hardware_override: 1,
            },
            -4,
        ),
        // Law 5 DENY (-5): empty required_mask fails closed
        (
            RisingTideGateInput {
                required_mask: 0,
                verified_mask: 0b1111,
                substituted_mask: 0,
                stale_mask: 0,
                empty_non_claims: 0,
                hardware_override: 0,
            },
            -5,
        ),
        // Law 0 DENY (-6): invalid non-boolean flag (>= 2) fails closed
        (
            RisingTideGateInput {
                required_mask: 0b0001,
                verified_mask: 0b0001,
                substituted_mask: 0,
                stale_mask: 0,
                empty_non_claims: 2,
                hardware_override: 0,
            },
            -6,
        ),
        // Law 3 ALLOW (0): clean hardware break-glass override (non-claims present, zero substitution)
        (
            RisingTideGateInput {
                required_mask: 0b1111,
                verified_mask: 0,
                substituted_mask: 0,
                stale_mask: 0b1111,
                empty_non_claims: 0,
                hardware_override: 1,
            },
            0,
        ),
    ];
    for (idx, (input, expected_rc)) in gate_cases.into_iter().enumerate() {
        let rc = stdlib
            .check_rising_tide_promotion_gate(input)
            .expect("native rising_tide_promotion_gate");
        assert_eq!(rc, expected_rc, "rising_tide_promotion_gate case {idx} mismatch");
    }
}

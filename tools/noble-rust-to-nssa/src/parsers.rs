#![forbid(unsafe_code)]
//! Built-in hostile-input parser definitions (ASN.1 DER & RFC 8949 Canonical CBOR):
//! independent dual-spec oracles, adversarial corpora, and >= 10 semantic mutants each.

use crate::dossier::{
    synthesize_frozen_dossier, DecisionRow, DossierBuildInput, DossierError, FrozenSpecDossier,
    ParserTestCase, SemanticMutant,
};

pub const ASN1_DER_RUST_SOURCE: &str = include_str!("../sources/asn1_der_parse.rs");
pub const CBOR_CANON_RUST_SOURCE: &str = include_str!("../sources/cbor_canon_parse.rs");

/* =========================================================================
 * Parser A: X.509 / ASN.1 DER Structural Validator (ITU-T X.690 §8.1, §10.1)
 * ========================================================================= */

#[derive(Clone, Copy)]
struct DerRules {
    check_op: bool,
    check_len_bounds: bool,
    reject_indefinite: bool,
    reject_non_minimal_short: bool,
    reject_leading_zero_len: bool,
    reject_len_octs_gt4: bool,
    reject_bad_high_tag: bool,
    reject_truncated: bool,
    reject_depth_gt31: bool,
    reject_trailing: bool,
}

impl DerRules {
    const STRICT: Self = Self {
        check_op: true,
        check_len_bounds: true,
        reject_indefinite: true,
        reject_non_minimal_short: true,
        reject_leading_zero_len: true,
        reject_len_octs_gt4: true,
        reject_bad_high_tag: true,
        reject_truncated: true,
        reject_depth_gt31: true,
        reject_trailing: true,
    };
}

/// Independent Spec A (recursive structural DER evaluator).
fn eval_der_recursive(buf: &[u8], off: usize, limit: usize, depth: usize, rules: DerRules) -> Result<usize, i64> {
    if off >= limit {
        return Err(-5);
    }
    let tag = buf[off];
    let mut cur = off + 1;
    let is_constructed = (tag & 0x20) != 0;
    if (tag & 0x1f) == 0x1f {
        let mut tag_val: u64 = 0;
        let mut finished = false;
        for ti in 0..4 {
            if cur >= limit {
                return Err(if rules.reject_bad_high_tag { -4 } else { -5 });
            }
            let tb = buf[cur];
            cur += 1;
            if rules.reject_bad_high_tag && ti == 0 && (tb & 0x7f) == 0 {
                return Err(-4);
            }
            tag_val = (tag_val << 7) | u64::from(tb & 0x7f);
            if (tb & 0x80) == 0 {
                finished = true;
                break;
            }
        }
        if rules.reject_bad_high_tag && (!finished || tag_val < 31) {
            return Err(-4);
        }
    }

    if cur >= limit {
        return Err(-5);
    }
    let len_byte = buf[cur];
    cur += 1;
    let content_len: usize = if len_byte == 0x80 {
        if rules.reject_indefinite {
            return Err(-2);
        }
        0
    } else if len_byte == 0xff {
        if rules.reject_len_octs_gt4 {
            return Err(-3);
        }
        0
    } else if len_byte < 0x80 {
        usize::from(len_byte)
    } else {
        let num_octs = usize::from(len_byte & 0x7f);
        if rules.reject_len_octs_gt4 && num_octs > 4 {
            return Err(-3);
        }
        if cur.saturating_add(num_octs) > limit {
            return Err(-5);
        }
        if rules.reject_leading_zero_len && num_octs > 1 && buf[cur] == 0 {
            return Err(-3);
        }
        let mut clen: u64 = 0;
        for _ in 0..num_octs {
            clen = (clen << 8) | u64::from(buf[cur]);
            cur += 1;
        }
        if rules.reject_non_minimal_short && clen < 128 {
            return Err(-3);
        }
        usize::try_from(clen).map_err(|_| -5i64)?
    };

    let rem = limit.saturating_sub(cur);
    if content_len > rem {
        if rules.reject_truncated {
            return Err(-5);
        }
        return Ok(limit);
    }
    let tlv_end = cur.saturating_add(content_len);

    if is_constructed && content_len > 0 {
        if rules.reject_depth_gt31 && depth >= 31 {
            return Err(-6);
        }
        let mut child_off = cur;
        while child_off < tlv_end {
            child_off = eval_der_recursive(buf, child_off, tlv_end, depth + 1, rules)?;
        }
        if child_off != tlv_end {
            return Err(-7);
        }
    }
    Ok(tlv_end)
}

fn eval_der_with_rules(op: i64, wire: &[u8], rules: DerRules) -> i64 {
    if rules.check_op && op != 1 {
        return -44;
    }
    if rules.check_len_bounds && (wire.len() < 2 || wire.len() > 4096) {
        return -1;
    }
    if wire.is_empty() {
        return -5;
    }
    match eval_der_recursive(wire, 0, wire.len(), 0, rules) {
        Ok(end) => {
            if rules.reject_trailing && end != wire.len() {
                -7
            } else {
                0
            }
        }
        Err(e) => e,
    }
}

/// Independent Spec A for ASN.1 DER (recursive).
pub fn asn1_der_spec_a(op: i64, wire: &[u8]) -> i64 {
    eval_der_with_rules(op, wire, DerRules::STRICT)
}

/// Independent Spec B for ASN.1 DER (iterative explicit-stack mirror of `.nssa`).
pub fn asn1_der_spec_b(op: i64, wire: &[u8]) -> i64 {
    if op != 1 {
        return -44;
    }
    if wire.len() < 2 || wire.len() > 4096 {
        return -1;
    }
    let mut stack = [0usize; 32];
    let mut depth = 0usize;
    let mut off = 0usize;
    let mut tlv_count = 0usize;

    for _ in 0..2048 {
        while depth > 0 {
            let top_end = stack[depth - 1];
            if off == top_end {
                depth -= 1;
            } else if off > top_end {
                return -7;
            } else {
                break;
            }
        }
        if depth == 0 && tlv_count > 0 {
            return if off == wire.len() { 0 } else { -7 };
        }
        let limit = if depth == 0 { wire.len() } else { stack[depth - 1] };
        if off >= limit {
            return -5;
        }
        let tag = wire[off];
        off += 1;
        let is_constructed = (tag & 0x20) != 0;
        if (tag & 0x1f) == 0x1f {
            let mut tv = 0u64;
            let mut done = false;
            for ti in 0..4 {
                if off >= limit {
                    return -4;
                }
                let tb = wire[off];
                off += 1;
                if ti == 0 && (tb & 0x7f) == 0 {
                    return -4;
                }
                tv = (tv << 7) | u64::from(tb & 0x7f);
                if (tb & 0x80) == 0 {
                    done = true;
                    break;
                }
            }
            if !done || tv < 31 {
                return -4;
            }
        }
        if off >= limit {
            return -5;
        }
        let lb = wire[off];
        off += 1;
        let clen: usize = if lb == 0x80 {
            return -2;
        } else if lb == 0xff {
            return -3;
        } else if lb < 0x80 {
            usize::from(lb)
        } else {
            let n = usize::from(lb & 0x7f);
            if n > 4 {
                return -3;
            }
            if off + n > limit {
                return -5;
            }
            if n > 1 && wire[off] == 0 {
                return -3;
            }
            let mut acc = 0u64;
            for _ in 0..n {
                acc = (acc << 8) | u64::from(wire[off]);
                off += 1;
            }
            if acc < 128 {
                return -3;
            }
            match usize::try_from(acc) {
                Ok(v) => v,
                Err(_) => return -5,
            }
        };
        if clen > limit - off {
            return -5;
        }
        let tlv_end = off + clen;
        tlv_count += 1;
        if is_constructed {
            if clen > 0 {
                if depth >= 31 {
                    return -6;
                }
                stack[depth] = tlv_end;
                depth += 1;
            }
        } else {
            off = tlv_end;
        }
    }
    -7
}

pub fn asn1_der_corpus() -> Vec<ParserTestCase> {
    // Build a valid 128-byte OCTET STRING using canonical long-form 0x81 0x80
    let mut long_128 = vec![0x04, 0x81, 0x80];
    long_128.extend_from_slice(&[0x41u8; 128]);

    // Build depth-32 nested SEQUENCEs (overflows depth cap 31 -> -6)
    let mut deep32 = vec![0x05, 0x00]; // NULL leaf
    for _ in 0..32 {
        let len = deep32.len() as u8;
        let mut wrap = vec![0x30, len];
        wrap.extend_from_slice(&deep32);
        deep32 = wrap;
    }

    // Build depth-31 nested SEQUENCEs (exact maximum valid depth -> 0)
    let mut deep31 = vec![0x05, 0x00];
    for _ in 0..31 {
        let len = deep31.len() as u8;
        let mut wrap = vec![0x30, len];
        wrap.extend_from_slice(&deep31);
        deep31 = wrap;
    }

    vec![
        ParserTestCase {
            name: "valid_integer".to_string(),
            op: 1,
            wire_bytes: vec![0x02, 0x01, 0x05],
            expected_rc: 0,
            violated_clause: "valid_primitive_integer".to_string(),
        },
        ParserTestCase {
            name: "valid_x509_sequence".to_string(),
            op: 1,
            wire_bytes: vec![0x30, 0x05, 0x02, 0x01, 0x01, 0x05, 0x00],
            expected_rc: 0,
            violated_clause: "valid_nested_sequence".to_string(),
        },
        ParserTestCase {
            name: "valid_long_form_128".to_string(),
            op: 1,
            wire_bytes: long_128,
            expected_rc: 0,
            violated_clause: "valid_minimal_long_form_128".to_string(),
        },
        ParserTestCase {
            name: "valid_high_tag_31".to_string(),
            op: 1,
            wire_bytes: vec![0x1f, 0x1f, 0x01, 0xaa],
            expected_rc: 0,
            violated_clause: "valid_high_tag_31".to_string(),
        },
        ParserTestCase {
            name: "valid_depth_31_boundary".to_string(),
            op: 1,
            wire_bytes: deep31,
            expected_rc: 0,
            violated_clause: "valid_max_depth_31".to_string(),
        },
        ParserTestCase {
            name: "reject_bad_op".to_string(),
            op: 9,
            wire_bytes: vec![0x02, 0x01, 0x05],
            expected_rc: -44,
            violated_clause: "op_dispatch_eq_1".to_string(),
        },
        ParserTestCase {
            name: "reject_short_len_1".to_string(),
            op: 1,
            wire_bytes: vec![0x05],
            expected_rc: -1,
            violated_clause: "min_tlv_bytes_ge_2".to_string(),
        },
        ParserTestCase {
            name: "reject_indefinite_length_0x80".to_string(),
            op: 1,
            wire_bytes: vec![0x30, 0x80, 0x00, 0x00],
            expected_rc: -2,
            violated_clause: "x690_10_1_forbid_indefinite_length".to_string(),
        },
        ParserTestCase {
            name: "reject_non_minimal_long_len_127".to_string(),
            op: 1,
            wire_bytes: {
                let mut v = vec![0x04, 0x81, 0x7f];
                v.extend_from_slice(&[0x00u8; 127]);
                v
            },
            expected_rc: -3,
            violated_clause: "x690_10_1_minimal_length_encoding".to_string(),
        },
        ParserTestCase {
            name: "reject_leading_zero_long_len".to_string(),
            op: 1,
            wire_bytes: {
                let mut v = vec![0x04, 0x82, 0x00, 0x80];
                v.extend_from_slice(&[0x00u8; 128]);
                v
            },
            expected_rc: -3,
            violated_clause: "x690_10_1_no_leading_zero_length".to_string(),
        },
        ParserTestCase {
            name: "reject_len_octets_gt4".to_string(),
            op: 1,
            wire_bytes: vec![0x04, 0x85, 0x01, 0x00, 0x00, 0x00, 0x00],
            expected_rc: -3,
            violated_clause: "der_len_octets_le_4".to_string(),
        },
        ParserTestCase {
            name: "reject_reserved_len_0xff".to_string(),
            op: 1,
            wire_bytes: vec![0x04, 0xff, 0x01],
            expected_rc: -3,
            violated_clause: "x690_forbid_len_0xff".to_string(),
        },
        ParserTestCase {
            name: "reject_high_tag_non_minimal_lt31".to_string(),
            op: 1,
            wire_bytes: vec![0x1f, 0x1e, 0x00],
            expected_rc: -4,
            violated_clause: "x690_8_1_2_4_high_tag_ge_31".to_string(),
        },
        ParserTestCase {
            name: "reject_high_tag_leading_0x80".to_string(),
            op: 1,
            wire_bytes: vec![0x1f, 0x80, 0x1f, 0x00],
            expected_rc: -4,
            violated_clause: "x690_8_1_2_4_high_tag_no_leading_zero".to_string(),
        },
        ParserTestCase {
            name: "reject_high_tag_overflow_5bytes".to_string(),
            op: 1,
            wire_bytes: vec![0x1f, 0x81, 0x81, 0x81, 0x81, 0x01, 0x00],
            expected_rc: -4,
            violated_clause: "der_high_tag_max_4_octets".to_string(),
        },
        ParserTestCase {
            name: "reject_truncated_payload".to_string(),
            op: 1,
            wire_bytes: vec![0x04, 0x05, 0x01, 0x02],
            expected_rc: -5,
            violated_clause: "tlv_length_within_remaining_buffer".to_string(),
        },
        ParserTestCase {
            name: "reject_depth_overflow_32".to_string(),
            op: 1,
            wire_bytes: deep32,
            expected_rc: -6,
            violated_clause: "der_nesting_depth_le_31".to_string(),
        },
        ParserTestCase {
            name: "reject_trailing_junk".to_string(),
            op: 1,
            wire_bytes: vec![0x05, 0x00, 0xde],
            expected_rc: -7,
            violated_clause: "der_no_trailing_junk".to_string(),
        },
    ]
}

pub fn asn1_der_mutants() -> Vec<SemanticMutant> {
    let mk = |id: &str, desc: &str, rules: DerRules| SemanticMutant {
        id: id.to_string(),
        description: desc.to_string(),
        eval: Box::new(move |op, w| eval_der_with_rules(op, w, rules)),
    };
    vec![
        mk("M1_allow_bad_op", "Accept op != 1", DerRules { check_op: false, ..DerRules::STRICT }),
        mk("M2_allow_short_buf", "Skip min/max buffer length guard", DerRules { check_len_bounds: false, ..DerRules::STRICT }),
        mk("M3_allow_indefinite_0x80", "Accept DER indefinite length 0x80", DerRules { reject_indefinite: false, ..DerRules::STRICT }),
        mk("M4_allow_non_minimal_long_len", "Accept long-form length for content < 128", DerRules { reject_non_minimal_short: false, ..DerRules::STRICT }),
        mk("M5_allow_leading_zero_len", "Accept leading 0x00 octet in multi-byte length", DerRules { reject_leading_zero_len: false, ..DerRules::STRICT }),
        mk("M6_allow_len_octs_gt4", "Accept length-of-length > 4 or 0xFF", DerRules { reject_len_octs_gt4: false, ..DerRules::STRICT }),
        mk("M7_allow_bad_high_tag", "Accept non-minimal or overflowing high-tag-number", DerRules { reject_bad_high_tag: false, ..DerRules::STRICT }),
        mk("M8_allow_truncated_payload", "Accept content_len exceeding remaining buffer", DerRules { reject_truncated: false, ..DerRules::STRICT }),
        mk("M9_allow_depth_overflow", "Accept ASN.1 nesting depth >= 32", DerRules { reject_depth_gt31: false, ..DerRules::STRICT }),
        mk("M10_allow_trailing_junk", "Accept trailing bytes after root DER TLV", DerRules { reject_trailing: false, ..DerRules::STRICT }),
    ]
}

/* =========================================================================
 * Parser B: RFC 8949 §4.2 Deterministic/Canonical CBOR Structural Gate
 * ========================================================================= */

#[derive(Clone, Copy)]
struct CborRules {
    check_op: bool,
    check_len_bounds: bool,
    reject_indefinite_31: bool,
    reject_reserved_28_30: bool,
    reject_non_canon_24: bool,
    reject_non_canon_25: bool,
    reject_non_canon_26: bool,
    reject_non_canon_27: bool,
    reject_non_canon_simple: bool,
    reject_truncated: bool,
    reject_depth_gt31: bool,
    reject_trailing: bool,
}

impl CborRules {
    const STRICT: Self = Self {
        check_op: true,
        check_len_bounds: true,
        reject_indefinite_31: true,
        reject_reserved_28_30: true,
        reject_non_canon_24: true,
        reject_non_canon_25: true,
        reject_non_canon_26: true,
        reject_non_canon_27: true,
        reject_non_canon_simple: true,
        reject_truncated: true,
        reject_depth_gt31: true,
        reject_trailing: true,
    };
}

/// Independent Spec A (recursive RFC 8949 §4.2 CBOR evaluator).
fn eval_cbor_recursive(buf: &[u8], off: usize, depth: usize, rules: CborRules) -> Result<usize, i64> {
    if off >= buf.len() {
        return Err(-5);
    }
    let ib = buf[off];
    let mut cur = off + 1;
    let major = ib >> 5;
    let ai = ib & 0x1f;

    if ai == 31 {
        if rules.reject_indefinite_31 {
            return Err(-2);
        }
        return Ok(cur);
    }
    if (28..=30).contains(&ai) {
        if rules.reject_reserved_28_30 {
            return Err(-3);
        }
        return Ok(cur);
    }

    let (arg_bytes, min_canon): (usize, u64) = match ai {
        0..=23 => (0, 0),
        24 => (1, 24),
        25 => (2, 256),
        26 => (4, 65_536),
        27 => (8, 4_294_967_296),
        _ => unreachable!(),
    };

    let arg_val: u64 = if arg_bytes == 0 {
        u64::from(ai)
    } else {
        if cur.saturating_add(arg_bytes) > buf.len() {
            return Err(-5);
        }
        let mut acc = 0u64;
        for _ in 0..arg_bytes {
            acc = (acc << 8) | u64::from(buf[cur]);
            cur += 1;
        }
        if major != 7 {
            let check = match ai {
                24 => rules.reject_non_canon_24,
                25 => rules.reject_non_canon_25,
                26 => rules.reject_non_canon_26,
                27 => rules.reject_non_canon_27,
                _ => false,
            };
            if check && acc < min_canon {
                return Err(-4);
            }
        } else if ai == 24 && rules.reject_non_canon_simple && acc < 32 {
            return Err(-4);
        }
        acc
    };

    match major {
        0 | 1 | 7 => Ok(cur),
        2 | 3 => {
            let rem = (buf.len() - cur) as u64;
            if arg_val > rem {
                if rules.reject_truncated {
                    return Err(-5);
                }
                return Ok(buf.len());
            }
            Ok(cur + (arg_val as usize))
        }
        4 => {
            if arg_val == 0 {
                return Ok(cur);
            }
            if rules.reject_depth_gt31 && depth >= 31 {
                return Err(-6);
            }
            if arg_val > 4096 {
                return Err(-5);
            }
            for _ in 0..arg_val {
                cur = eval_cbor_recursive(buf, cur, depth + 1, rules)?;
            }
            Ok(cur)
        }
        5 => {
            if arg_val == 0 {
                return Ok(cur);
            }
            if rules.reject_depth_gt31 && depth >= 31 {
                return Err(-6);
            }
            if arg_val > 2048 {
                return Err(-5);
            }
            for _ in 0..(arg_val * 2) {
                cur = eval_cbor_recursive(buf, cur, depth + 1, rules)?;
            }
            Ok(cur)
        }
        6 => {
            if rules.reject_depth_gt31 && depth >= 31 {
                return Err(-6);
            }
            eval_cbor_recursive(buf, cur, depth + 1, rules)
        }
        _ => unreachable!(),
    }
}

fn eval_cbor_with_rules(op: i64, wire: &[u8], rules: CborRules) -> i64 {
    if rules.check_op && op != 1 {
        return -44;
    }
    if rules.check_len_bounds && (wire.is_empty() || wire.len() > 4096) {
        return -1;
    }
    if wire.is_empty() {
        return -5;
    }
    match eval_cbor_recursive(wire, 0, 1, rules) {
        Ok(end) => {
            if rules.reject_trailing && end != wire.len() {
                -7
            } else {
                0
            }
        }
        Err(e) => e,
    }
}

/// Independent Spec A for Canonical CBOR (recursive).
pub fn cbor_canon_spec_a(op: i64, wire: &[u8]) -> i64 {
    eval_cbor_with_rules(op, wire, CborRules::STRICT)
}

/// Independent Spec B for Canonical CBOR (iterative explicit-stack mirror of `.nssa`).
pub fn cbor_canon_spec_b(op: i64, wire: &[u8]) -> i64 {
    if op != 1 {
        return -44;
    }
    if wire.is_empty() || wire.len() > 4096 {
        return -1;
    }
    let mut stack = [0u64; 32];
    let mut depth = 1usize;
    stack[0] = 1;
    let mut off = 0usize;

    for _ in 0..4096 {
        if depth == 0 {
            break;
        }
        if off >= wire.len() {
            return -5;
        }
        stack[depth - 1] -= 1;
        let ib = wire[off];
        off += 1;
        let major = ib >> 5;
        let ai = ib & 0x1f;
        if ai == 31 {
            return -2;
        }
        if ai >= 28 {
            return -3;
        }
        let (ab, mc): (usize, u64) = match ai {
            0..=23 => (0, 0),
            24 => (1, 24),
            25 => (2, 256),
            26 => (4, 65_536),
            27 => (8, 4_294_967_296),
            _ => unreachable!(),
        };
        let mut arg_val = u64::from(ai);
        if ab > 0 {
            if off + ab > wire.len() {
                return -5;
            }
            arg_val = 0;
            for _ in 0..ab {
                arg_val = (arg_val << 8) | u64::from(wire[off]);
                off += 1;
            }
            if major != 7 && arg_val < mc {
                return -4;
            }
            if major == 7 && ai == 24 && arg_val < 32 {
                return -4;
            }
        }
        match major {
            2 | 3 => {
                if arg_val > (wire.len() - off) as u64 {
                    return -5;
                }
                off += arg_val as usize;
            }
            4 => {
                if arg_val > 0 {
                    if depth >= 31 {
                        return -6;
                    }
                    if arg_val > 4096 {
                        return -5;
                    }
                    stack[depth] = arg_val;
                    depth += 1;
                }
            }
            5 => {
                if arg_val > 0 {
                    if depth >= 31 {
                        return -6;
                    }
                    if arg_val > 2048 {
                        return -5;
                    }
                    stack[depth] = arg_val * 2;
                    depth += 1;
                }
            }
            6 => {
                if depth >= 31 {
                    return -6;
                }
                stack[depth] = 1;
                depth += 1;
            }
            _ => {}
        }
        while depth > 0 && stack[depth - 1] == 0 {
            depth -= 1;
        }
    }

    if depth != 0 {
        -5
    } else if off != wire.len() {
        -7
    } else {
        0
    }
}

pub fn cbor_canon_corpus() -> Vec<ParserTestCase> {
    let mut deep31 = vec![0x81u8; 31];
    deep31.push(0x00); // depth=31 arrays around uint 0 -> overflows depth>=31 on 31st push (root=1)

    let mut deep30 = vec![0x81u8; 30];
    deep30.push(0x00); // exact max valid depth (root=1 + 30 = 31)

    vec![
        ParserTestCase {
            name: "valid_uint_23".to_string(),
            op: 1,
            wire_bytes: vec![0x17],
            expected_rc: 0,
            violated_clause: "valid_inline_uint".to_string(),
        },
        ParserTestCase {
            name: "valid_uint_24".to_string(),
            op: 1,
            wire_bytes: vec![0x18, 0x18],
            expected_rc: 0,
            violated_clause: "valid_minimal_ai24".to_string(),
        },
        ParserTestCase {
            name: "valid_uint_256".to_string(),
            op: 1,
            wire_bytes: vec![0x19, 0x01, 0x00],
            expected_rc: 0,
            violated_clause: "valid_minimal_ai25".to_string(),
        },
        ParserTestCase {
            name: "valid_uint_65536".to_string(),
            op: 1,
            wire_bytes: vec![0x1a, 0x00, 0x01, 0x00, 0x00],
            expected_rc: 0,
            violated_clause: "valid_minimal_ai26".to_string(),
        },
        ParserTestCase {
            name: "valid_uint_4294967296".to_string(),
            op: 1,
            wire_bytes: vec![0x1b, 0x00, 0x00, 0x00, 0x01, 0x00, 0x00, 0x00, 0x00],
            expected_rc: 0,
            violated_clause: "valid_minimal_ai27".to_string(),
        },
        ParserTestCase {
            name: "valid_map_and_text".to_string(),
            op: 1,
            wire_bytes: vec![0xa1, 0x61, 0x61, 0x82, 0x01, 0x42, 0xde, 0xad],
            expected_rc: 0,
            violated_clause: "valid_canonical_map_array_bytes".to_string(),
        },
        ParserTestCase {
            name: "valid_depth_boundary".to_string(),
            op: 1,
            wire_bytes: deep30,
            expected_rc: 0,
            violated_clause: "valid_max_depth".to_string(),
        },
        ParserTestCase {
            name: "reject_bad_op".to_string(),
            op: 7,
            wire_bytes: vec![0x00],
            expected_rc: -44,
            violated_clause: "op_dispatch_eq_1".to_string(),
        },
        ParserTestCase {
            name: "reject_empty_buf".to_string(),
            op: 1,
            wire_bytes: vec![],
            expected_rc: -1,
            violated_clause: "min_cbor_bytes_ge_1".to_string(),
        },
        ParserTestCase {
            name: "reject_indefinite_array_ai31".to_string(),
            op: 1,
            wire_bytes: vec![0x9f, 0x01, 0xff],
            expected_rc: -2,
            violated_clause: "rfc8949_4_2_1_forbid_indefinite_ai31".to_string(),
        },
        ParserTestCase {
            name: "reject_reserved_ai28".to_string(),
            op: 1,
            wire_bytes: vec![0x1c],
            expected_rc: -3,
            violated_clause: "rfc8949_forbid_reserved_ai28_30".to_string(),
        },
        ParserTestCase {
            name: "reject_reserved_ai30".to_string(),
            op: 1,
            wire_bytes: vec![0x3e],
            expected_rc: -3,
            violated_clause: "rfc8949_forbid_reserved_ai28_30".to_string(),
        },
        ParserTestCase {
            name: "reject_non_canon_ai24_val23".to_string(),
            op: 1,
            wire_bytes: vec![0x18, 0x17],
            expected_rc: -4,
            violated_clause: "rfc8949_4_2_1_minimal_ai24".to_string(),
        },
        ParserTestCase {
            name: "reject_non_canon_ai25_val255".to_string(),
            op: 1,
            wire_bytes: vec![0x19, 0x00, 0xff],
            expected_rc: -4,
            violated_clause: "rfc8949_4_2_1_minimal_ai25".to_string(),
        },
        ParserTestCase {
            name: "reject_non_canon_ai26_val65535".to_string(),
            op: 1,
            wire_bytes: vec![0x1a, 0x00, 0x00, 0xff, 0xff],
            expected_rc: -4,
            violated_clause: "rfc8949_4_2_1_minimal_ai26".to_string(),
        },
        ParserTestCase {
            name: "reject_non_canon_ai27_val_u32max".to_string(),
            op: 1,
            wire_bytes: vec![0x1b, 0x00, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff],
            expected_rc: -4,
            violated_clause: "rfc8949_4_2_1_minimal_ai27".to_string(),
        },
        ParserTestCase {
            name: "reject_non_canon_simple_lt32".to_string(),
            op: 1,
            wire_bytes: vec![0xf8, 0x14],
            expected_rc: -4,
            violated_clause: "rfc8949_3_3_simple_value_ge_32".to_string(),
        },
        ParserTestCase {
            name: "reject_truncated_bstr".to_string(),
            op: 1,
            wire_bytes: vec![0x44, 0x01, 0x02],
            expected_rc: -5,
            violated_clause: "cbor_payload_within_buffer".to_string(),
        },
        ParserTestCase {
            name: "reject_depth_overflow".to_string(),
            op: 1,
            wire_bytes: deep31,
            expected_rc: -6,
            violated_clause: "cbor_nesting_depth_le_31".to_string(),
        },
        ParserTestCase {
            name: "reject_trailing_junk".to_string(),
            op: 1,
            wire_bytes: vec![0x01, 0x02],
            expected_rc: -7,
            violated_clause: "cbor_single_item_no_trailing_junk".to_string(),
        },
    ]
}

pub fn cbor_canon_mutants() -> Vec<SemanticMutant> {
    let mk = |id: &str, desc: &str, rules: CborRules| SemanticMutant {
        id: id.to_string(),
        description: desc.to_string(),
        eval: Box::new(move |op, w| eval_cbor_with_rules(op, w, rules)),
    };
    vec![
        mk("M1_allow_bad_op", "Accept op != 1", CborRules { check_op: false, ..CborRules::STRICT }),
        mk("M2_allow_empty_buf", "Skip 1..=4096 buffer bounds guard", CborRules { check_len_bounds: false, ..CborRules::STRICT }),
        mk("M3_allow_indefinite_ai31", "Accept RFC 8949 indefinite-length ai=31", CborRules { reject_indefinite_31: false, ..CborRules::STRICT }),
        mk("M4_allow_reserved_ai28_30", "Accept reserved additional info ai=28..30", CborRules { reject_reserved_28_30: false, ..CborRules::STRICT }),
        mk("M5_allow_non_canon_ai24", "Accept non-canonical ai=24 with val < 24", CborRules { reject_non_canon_24: false, ..CborRules::STRICT }),
        mk("M6_allow_non_canon_ai25", "Accept non-canonical ai=25 with val < 256", CborRules { reject_non_canon_25: false, ..CborRules::STRICT }),
        mk("M7_allow_non_canon_ai26", "Accept non-canonical ai=26 with val < 65536", CborRules { reject_non_canon_26: false, ..CborRules::STRICT }),
        mk("M8_allow_non_canon_ai27", "Accept non-canonical ai=27 with val < 2^32", CborRules { reject_non_canon_27: false, ..CborRules::STRICT }),
        mk("M9_allow_non_canon_simple", "Accept major 7 ai=24 simple value < 32", CborRules { reject_non_canon_simple: false, ..CborRules::STRICT }),
        mk("M10_allow_truncated_payload", "Accept truncated byte/text string payload", CborRules { reject_truncated: false, ..CborRules::STRICT }),
        mk("M11_allow_depth_overflow", "Accept CBOR nesting depth overflow >= 32", CborRules { reject_depth_gt31: false, ..CborRules::STRICT }),
        mk("M12_allow_trailing_junk", "Accept trailing bytes after root CBOR item", CborRules { reject_trailing: false, ..CborRules::STRICT }),
    ]
}

pub fn build_asn1_der_dossier(ssa_blake3: &str) -> Result<FrozenSpecDossier, DossierError> {
    let corpus = asn1_der_corpus();
    let mutants = asn1_der_mutants();
    synthesize_frozen_dossier(DossierBuildInput {
        entry_symbol: "noble_asn1_der_parse",
        standard: "ITU-T X.690 / RFC 5280 ASN.1 DER",
        spec_sem_id: "noble-x690-asn1-der-parse-sem/v1",
        ssa_blake3,
        lean_module: "verification/gpu-lower/proofs/NobleAsn1DerByteProof.lean",
        lean_spec_def: "NobleAsn1DerByteProof.asn1DerGateSpec",
        pure_spec_ast: serde_json::json!({
            "entry_symbol": "noble_asn1_der_parse",
            "standard": "X.690-DER",
            "min_packet_bytes": 2,
            "max_packet_bytes": 4096,
            "max_depth": 31,
            "max_len_octets": 4,
            "invariants": [
                "forbid_indefinite_length_0x80",
                "forbid_non_minimal_long_form_length_lt_128",
                "forbid_leading_zero_long_form_length",
                "forbid_len_octets_gt_4_and_0xff",
                "forbid_high_tag_overflow_and_non_minimal_base128",
                "forbid_length_exceeding_remaining_buffer",
                "forbid_nesting_depth_gt_31",
                "forbid_trailing_junk"
            ],
            "return_codes": {
                "ok": 0,
                "bad_len": -1,
                "indefinite_len": -2,
                "non_minimal_or_bad_len": -3,
                "bad_high_tag": -4,
                "truncated": -5,
                "depth_overflow": -6,
                "trailing_junk": -7,
                "unknown_op": -44
            }
        }),
        capabilities: vec!["parse.x690.asn1_der".to_string()],
        decision_table: vec![
            DecisionRow { case: "op != 1".to_string(), rc: -44, mutation: "none".to_string() },
            DecisionRow { case: "len < 2 or len > 4096".to_string(), rc: -1, mutation: "none".to_string() },
            DecisionRow { case: "indefinite length 0x80".to_string(), rc: -2, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "non-minimal long-form length / leading zero / len_octets > 4 / 0xFF".to_string(), rc: -3, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "high-tag-number overflow or non-minimal base-128".to_string(), rc: -4, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "truncated header or content_len > remaining".to_string(), rc: -5, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "constructed nesting depth > 31".to_string(), rc: -6, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "trailing junk or unclosed container".to_string(), rc: -7, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "valid strict DER TLV tree".to_string(), rc: 0, mutation: "ctx[0..32) audit".to_string() },
        ],
        corpus: &corpus,
        spec_a: &asn1_der_spec_a,
        spec_b: &asn1_der_spec_b,
        mutants: &mutants,
    })
}

pub fn build_cbor_canon_dossier(ssa_blake3: &str) -> Result<FrozenSpecDossier, DossierError> {
    let corpus = cbor_canon_corpus();
    let mutants = cbor_canon_mutants();
    synthesize_frozen_dossier(DossierBuildInput {
        entry_symbol: "noble_cbor_canon_parse",
        standard: "IETF RFC 8949 §4.2 Deterministic CBOR",
        spec_sem_id: "noble-rfc8949-cbor-canon-parse-sem/v1",
        ssa_blake3,
        lean_module: "verification/gpu-lower/proofs/NobleCborCanonByteProof.lean",
        lean_spec_def: "NobleCborCanonByteProof.cborCanonGateSpec",
        pure_spec_ast: serde_json::json!({
            "entry_symbol": "noble_cbor_canon_parse",
            "standard": "RFC-8949-4.2",
            "min_packet_bytes": 1,
            "max_packet_bytes": 4096,
            "max_depth": 31,
            "invariants": [
                "forbid_indefinite_length_ai_31",
                "forbid_reserved_additional_info_28_30",
                "enforce_minimal_additional_info_24_25_26_27",
                "forbid_non_canonical_simple_value_lt_32",
                "forbid_truncated_arg_and_payload",
                "forbid_nesting_depth_gt_31",
                "forbid_trailing_junk"
            ],
            "return_codes": {
                "ok": 0,
                "bad_len": -1,
                "indefinite_ai31": -2,
                "reserved_ai28_30": -3,
                "non_canonical_ai": -4,
                "truncated": -5,
                "depth_overflow": -6,
                "trailing_junk": -7,
                "unknown_op": -44
            }
        }),
        capabilities: vec!["parse.rfc8949.cbor_canon".to_string()],
        decision_table: vec![
            DecisionRow { case: "op != 1".to_string(), rc: -44, mutation: "none".to_string() },
            DecisionRow { case: "len < 1 or len > 4096".to_string(), rc: -1, mutation: "none".to_string() },
            DecisionRow { case: "indefinite-length item ai=31".to_string(), rc: -2, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "reserved additional info ai=28..30".to_string(), rc: -3, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "non-canonical ai=24..27 or simple < 32".to_string(), rc: -4, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "truncated argument, string payload, or container".to_string(), rc: -5, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "container nesting depth > 31".to_string(), rc: -6, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "trailing junk after root CBOR item".to_string(), rc: -7, mutation: "ctx[0..32) audit".to_string() },
            DecisionRow { case: "valid RFC 8949 §4.2 deterministic CBOR item".to_string(), rc: 0, mutation: "ctx[0..32) audit".to_string() },
        ],
        corpus: &corpus,
        spec_a: &cbor_canon_spec_a,
        spec_b: &cbor_canon_spec_b,
        mutants: &mutants,
    })
}

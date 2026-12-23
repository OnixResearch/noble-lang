//! Untrusted compiler location hint strict `#![no_std]` JSON parser
//! (extracted submodule of [`super`] for bedrock LOC discipline; `#![no_std]` + `alloc`).

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

use noble_verify_core::witness_envelope::mini_json::{parse_strict_json, JsonValue};

use super::{
    decode_hex, decode_hex32_strict, HintFragment, VcGenRefineError, CALLEE_SAVED_R12_BIT,
    CALLEE_SAVED_R13_BIT, CALLEE_SAVED_R14_BIT, CALLEE_SAVED_R15_BIT, CALLEE_SAVED_RBP_BIT,
    CALLEE_SAVED_RBX_BIT, E_VCGEN_HINT_DISPLACED, E_VCGEN_SPEC_MISMATCH, E_VCGEN_TAMPERED_BYTES,
    MAX_VCGEN_FRAGMENTS,
};

/// Untrusted compiler location hint envelope (`fragment_offsets`, `spill_frame_bytes`,
/// `callee_saved_mask`).
///
/// Explicitly NEVER trusted as authority for the source program, `@post`/`@inv` spec,
/// or consumer theorem statement — every fragment offset and byte range is re-checked
/// fail-closed against the loader-view executable bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedLocationHints {
    pub claimed_fn_name: String,
    pub claimed_ssa_blake3: Option<[u8; 32]>,
    pub claimed_text_blake3: Option<[u8; 32]>,
    pub claimed_text_bytes: u64,
    pub epilogue_offset: u64,
    pub spill_frame_bytes: u64,
    pub callee_saved_mask: u16,
    pub fragment_offsets: Vec<HintFragment>,
}

fn callee_saved_reg_bit(name: &str) -> Result<u16, VcGenRefineError> {
    match name {
        "rbx" => Ok(CALLEE_SAVED_RBX_BIT),
        "rbp" => Ok(CALLEE_SAVED_RBP_BIT),
        "r12" => Ok(CALLEE_SAVED_R12_BIT),
        "r13" => Ok(CALLEE_SAVED_R13_BIT),
        "r14" => Ok(CALLEE_SAVED_R14_BIT),
        "r15" => Ok(CALLEE_SAVED_R15_BIT),
        other => Err(VcGenRefineError::new(
            E_VCGEN_HINT_DISPLACED,
            format!("unsupported callee-saved register name `{other}` in location hints"),
        )),
    }
}

fn parse_u64_json(val: &JsonValue, field: &str) -> Result<u64, VcGenRefineError> {
    val.as_u64_strict().map_err(|e| {
        VcGenRefineError::new(
            E_VCGEN_HINT_DISPLACED,
            format!("invalid u64 field `{field}` in location hints: {e:?}"),
        )
    })
}

fn parse_str_json<'a>(val: &'a JsonValue, field: &str) -> Result<&'a str, VcGenRefineError> {
    val.as_str().map_err(|e| {
        VcGenRefineError::new(
            E_VCGEN_HINT_DISPLACED,
            format!("invalid string field `{field}` in location hints: {e:?}"),
        )
    })
}

fn parse_hex32_opt(
    obj: &BTreeMap<String, JsonValue>,
    key: &str,
) -> Result<Option<[u8; 32]>, VcGenRefineError> {
    let Some(val) = obj.get(key) else {
        return Ok(None);
    };
    let s = parse_str_json(val, key)?;
    let d = decode_hex32_strict(s).map_err(|e| {
        VcGenRefineError::new(
            E_VCGEN_SPEC_MISMATCH,
            format!("invalid 32-byte hex in hint field `{key}`: {e}"),
        )
    })?;
    Ok(Some(d))
}

impl UntrustedLocationHints {
    /// Parses untrusted compiler location hints from strict `#![no_std]` JSON (rejecting
    /// duplicate keys, deep nesting, malformed hex, or missing fragment offsets).
    pub fn parse_strict_json(raw_json: &str) -> Result<Self, VcGenRefineError> {
        let root = parse_strict_json(raw_json).map_err(|e| {
            VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!("untrusted location hints strict JSON parse failed: {e:?}"),
            )
        })?;
        let obj = root.as_object().map_err(|_| {
            VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                "untrusted location hints JSON root must be an object",
            )
        })?;

        let claimed_fn_name = obj
            .get("fn_name")
            .ok_or_else(|| {
                VcGenRefineError::new(E_VCGEN_HINT_DISPLACED, "location hints missing `fn_name`")
            })
            .and_then(|v| parse_str_json(v, "fn_name"))?
            .to_string();

        let claimed_ssa_blake3 = parse_hex32_opt(obj, "ssa_blake3")?;
        let claimed_text_blake3 = match parse_hex32_opt(obj, "raw_text_blake3")? {
            Some(h) => Some(h),
            None => parse_hex32_opt(obj, "text_blake3")?,
        };

        let claimed_text_bytes = obj
            .get("text_bytes")
            .ok_or_else(|| {
                VcGenRefineError::new(E_VCGEN_HINT_DISPLACED, "location hints missing `text_bytes`")
            })
            .and_then(|v| parse_u64_json(v, "text_bytes"))?;

        let epilogue_offset = obj
            .get("epilogue_offset")
            .ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "location hints missing `epilogue_offset`",
                )
            })
            .and_then(|v| parse_u64_json(v, "epilogue_offset"))?;

        let spill_frame_bytes = match obj.get("spill_frame_bytes").or_else(|| obj.get("frame_bytes"))
        {
            Some(v) => parse_u64_json(v, "spill_frame_bytes")?,
            None => {
                return Err(VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "location hints missing `spill_frame_bytes` / `frame_bytes`",
                ));
            }
        };

        let callee_saved_mask = if let Some(mask_val) = obj.get("callee_saved_mask") {
            let raw_u64 = parse_u64_json(mask_val, "callee_saved_mask")?;
            u16::try_from(raw_u64).map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    format!("callee_saved_mask {raw_u64} exceeds u16"),
                )
            })?
        } else if let Some(regs_val) = obj.get("saved_callee_regs") {
            let regs = regs_val.as_array().map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "`saved_callee_regs` must be a JSON array",
                )
            })?;
            let mut mask = 0u16;
            for item in regs {
                let name = parse_str_json(item, "saved_callee_regs[]")?;
                mask |= callee_saved_reg_bit(name)?;
            }
            mask
        } else {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                "location hints missing `callee_saved_mask` or `saved_callee_regs`",
            ));
        };

        let frags_arr = obj
            .get("fragment_offsets")
            .or_else(|| obj.get("fragments"))
            .ok_or_else(|| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "location hints missing `fragment_offsets` array",
                )
            })?
            .as_array()
            .map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    "`fragment_offsets` must be a JSON array",
                )
            })?;

        if frags_arr.is_empty() || frags_arr.len() > MAX_VCGEN_FRAGMENTS {
            return Err(VcGenRefineError::new(
                E_VCGEN_HINT_DISPLACED,
                format!(
                    "fragment_offsets length {} outside 1..={MAX_VCGEN_FRAGMENTS}",
                    frags_arr.len()
                ),
            ));
        }

        let mut fragment_offsets = Vec::with_capacity(frags_arr.len());
        for (idx, item) in frags_arr.iter().enumerate() {
            let fobj = item.as_object().map_err(|_| {
                VcGenRefineError::new(
                    E_VCGEN_HINT_DISPLACED,
                    format!("fragment_offsets[{idx}] must be an object"),
                )
            })?;
            let offset = fobj
                .get("offset")
                .ok_or_else(|| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}] missing `offset`"),
                    )
                })
                .and_then(|v| parse_u64_json(v, "fragment.offset"))?;
            let len = fobj
                .get("len")
                .ok_or_else(|| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}] missing `len`"),
                    )
                })
                .and_then(|v| parse_u64_json(v, "fragment.len"))?;
            let bytes_hex = fobj
                .get("bytes_hex")
                .ok_or_else(|| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}] missing `bytes_hex`"),
                    )
                })
                .and_then(|v| parse_str_json(v, "fragment.bytes_hex"))?;
            let bytes = decode_hex(bytes_hex).map_err(|e| {
                VcGenRefineError::new(
                    E_VCGEN_TAMPERED_BYTES,
                    format!("fragment_offsets[{idx}] invalid `bytes_hex`: {e}"),
                )
            })?;
            let mut jump_targets = Vec::new();
            if let Some(jt_val) = fobj.get("jump_targets") {
                let jt_arr = jt_val.as_array().map_err(|_| {
                    VcGenRefineError::new(
                        E_VCGEN_HINT_DISPLACED,
                        format!("fragment_offsets[{idx}].jump_targets must be an array"),
                    )
                })?;
                for jt in jt_arr {
                    jump_targets.push(parse_u64_json(jt, "fragment.jump_targets[]")?);
                }
            }
            fragment_offsets.push(HintFragment {
                offset,
                len,
                bytes,
                jump_targets,
            });
        }

        Ok(Self {
            claimed_fn_name,
            claimed_ssa_blake3,
            claimed_text_blake3,
            claimed_text_bytes,
            epilogue_offset,
            spill_frame_bytes,
            callee_saved_mask,
            fragment_offsets,
        })
    }
}


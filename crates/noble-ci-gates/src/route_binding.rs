#![forbid(unsafe_code)]
//! Direct Rust port of `scripts/pcc-route-binding.mjs`.
//!
//! Ensures a successful diagnostic regalloc verification receipt binds one exact
//! lowering, one exported symbol, one SSA hash, one alloc map, and one byte slice.

use serde_json::Value;

/// The two automatic zero-bespoke-Lean regalloc proof routes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoverageRouteId {
    RegallocLeaf,
    RegallocLinked,
}

impl CoverageRouteId {
    pub fn as_str(self) -> &'static str {
        match self {
            Self::RegallocLeaf => "regalloc_leaf",
            Self::RegallocLinked => "regalloc_linked",
        }
    }

    pub fn parse(raw: &str) -> Result<Self, String> {
        match raw {
            "regalloc_leaf" => Ok(Self::RegallocLeaf),
            "regalloc_linked" => Ok(Self::RegallocLinked),
            other => Err(format!("unknown route {other}")),
        }
    }
}

fn is_lower_hex_64(val: Option<&str>) -> bool {
    match val {
        Some(s) => {
            s.len() == 64
                && s.bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        }
        None => false,
    }
}

fn positive_safe_u64(val: Option<&Value>) -> Option<u64> {
    let n = val?.as_u64()?;
    if n > 0 && n <= 9_007_199_254_740_991 {
        Some(n)
    } else {
        None
    }
}

/// Enforce exact diagnostic route-binding invariants (1:1 parity with `scripts/pcc-route-binding.mjs`).
pub fn require_route_binding(
    route: CoverageRouteId,
    compiled: &Value,
    verified: &Value,
    map_digest: &str,
) -> Result<(), String> {
    let linked = matches!(route, CoverageRouteId::RegallocLinked);
    let route_name = route.as_str();

    let fn_name = compiled
        .get("fn_name")
        .and_then(Value::as_str)
        .filter(|s| !s.is_empty());
    let ssa_blake3 = compiled.get("ssa_blake3").and_then(Value::as_str);
    let raw = if linked {
        compiled
            .get("raw_linked_text_blake3")
            .and_then(Value::as_str)
    } else {
        compiled.get("raw_text_blake3").and_then(Value::as_str)
    };
    let length = if linked {
        positive_safe_u64(compiled.get("linked_text_len"))
    } else {
        positive_safe_u64(compiled.get("regalloc_text_len"))
    };
    let caller_text_len = if linked {
        positive_safe_u64(compiled.get("caller_len"))
    } else {
        length
    };
    let axioms_ok = verified.get("axioms").and_then(Value::as_array).is_some();
    let stmt_blake3 = verified.get("stmt_blake3").and_then(Value::as_str);
    let semantics_blake3 = verified.get("semantics_blake3").and_then(Value::as_str);

    let (Some(fn_name), Some(length), Some(caller_text_len), Some(raw), Some(ssa_blake3)) =
        (fn_name, length, caller_text_len, raw, ssa_blake3)
    else {
        return Err(format!("incomplete {route_name} diagnostic evidence"));
    };

    let missing_bindings = u32::from(
        caller_text_len > length
            || !axioms_ok
            || !is_lower_hex_64(Some(raw))
            || !is_lower_hex_64(Some(ssa_blake3))
            || !is_lower_hex_64(Some(map_digest))
            || !is_lower_hex_64(stmt_blake3)
            || !is_lower_hex_64(semantics_blake3),
    );
    if noble_verified_cores::ci_gates_core::check_lean_dup_and_route_binding(
        0,
        missing_bindings,
        0,
    )
    .is_err()
    {
        return Err(format!("incomplete {route_name} diagnostic evidence"));
    }

    let expected_scope = format!("component_elf_so_{route_name}");
    let expected_depth = if linked {
        "source_refinement"
    } else {
        "lowered_program_execution"
    };

    let expected_fields: [(&str, Value); 19] = [
        ("schema", Value::String("noble-pcc-store-world-regalloc-verify/v1".to_string())),
        ("verification_scope", Value::String(expected_scope)),
        ("status", Value::String("verified".to_string())),
        ("verified", Value::Bool(true)),
        ("trust_model", Value::String("unpinned-dev".to_string())),
        ("semantic_depth", Value::String(expected_depth.to_string())),
        ("source_equivalence_verified", Value::Bool(linked)),
        ("access_safety_verified", Value::Bool(linked)),
        ("entry_pre_inhabited", Value::Bool(true)),
        ("entry_pre_inhabited_verified", Value::Bool(linked)),
        ("release_eligible", Value::Bool(false)),
        ("fn_name", Value::String(fn_name.to_string())),
        ("elf_symbol", Value::String(fn_name.to_string())),
        ("ssa_blake3", Value::String(ssa_blake3.to_string())),
        ("alloc_map_blake3", Value::String(map_digest.to_string())),
        ("raw_text_blake3", Value::String(raw.to_string())),
        ("elf_text_len", Value::Number(length.into())),
        ("whole_linked_text_len", Value::Number(length.into())),
        ("caller_text_len", Value::Number(caller_text_len.into())),
    ];

    for (field, expected_val) in expected_fields {
        if verified.get(field) != Some(&expected_val) {
            return Err(format!("{route_name} {fn_name}: mismatched {field}"));
        }
    }

    Ok(())
}


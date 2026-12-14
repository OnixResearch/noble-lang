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

    if caller_text_len > length
        || !axioms_ok
        || !is_lower_hex_64(Some(raw))
        || !is_lower_hex_64(Some(ssa_blake3))
        || !is_lower_hex_64(Some(map_digest))
        || !is_lower_hex_64(stmt_blake3)
        || !is_lower_hex_64(semantics_blake3)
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

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn another_lowering_symbol_or_allocation_cannot_fill_linked_coverage_slot() {
        let hex_a = "a".repeat(64);
        let hex_b = "b".repeat(64);
        let hex_c = "c".repeat(64);
        let hex_d = "d".repeat(64);
        let hex_e = "e".repeat(64);
        let hex_f = "f".repeat(64);

        let compiled = json!({
            "fn_name": "parse",
            "ssa_blake3": hex_a,
            "caller_len": 16,
            "linked_text_len": 20,
            "raw_linked_text_blake3": hex_b,
        });
        let receipt = json!({
            "schema": "noble-pcc-store-world-regalloc-verify/v1",
            "verification_scope": "component_elf_so_regalloc_linked",
            "semantic_depth": "source_refinement",
            "entry_pre_inhabited": true,
            "entry_pre_inhabited_verified": true,
            "source_equivalence_verified": true,
            "access_safety_verified": true,
            "release_eligible": false,
            "status": "verified",
            "verified": true,
            "trust_model": "unpinned-dev",
            "fn_name": "parse",
            "elf_symbol": "parse",
            "ssa_blake3": hex_a,
            "alloc_map_blake3": hex_c,
            "stmt_blake3": hex_d,
            "semantics_blake3": hex_e,
            "raw_text_blake3": hex_b,
            "elf_text_len": 20,
            "whole_linked_text_len": 20,
            "caller_text_len": 16,
            "axioms": [],
        });

        require_route_binding(CoverageRouteId::RegallocLinked, &compiled, &receipt, &hex_c)
            .expect("valid linked receipt must bind");

        let mutations: [(&str, Value); 13] = [
            ("verification_scope", json!("component_elf_so_regalloc_leaf")),
            ("elf_symbol", json!("gate")),
            ("ssa_blake3", json!(hex_f)),
            ("raw_text_blake3", json!(hex_e)),
            ("alloc_map_blake3", json!(hex_d)),
            ("semantic_depth", json!("lowered_program_execution")),
            ("entry_pre_inhabited_verified", json!(false)),
            ("source_equivalence_verified", json!(false)),
            ("access_safety_verified", json!(false)),
            ("release_eligible", json!(true)),
            ("elf_text_len", json!(16)),
            ("caller_text_len", json!(20)),
            ("whole_linked_text_len", json!(16)),
        ];
        for (field, val) in mutations {
            let mut mutated = receipt.clone();
            mutated
                .as_object_mut()
                .expect("object")
                .insert(field.to_string(), val);
            let err = require_route_binding(
                CoverageRouteId::RegallocLinked,
                &compiled,
                &mutated,
                &hex_c,
            )
            .expect_err("mutated field must be rejected");
            assert!(
                err.contains(&format!("mismatched {field}")),
                "expected mismatched {field}, got: {err}"
            );
        }

        let mut no_axioms = receipt.clone();
        no_axioms.as_object_mut().expect("object").remove("axioms");
        let err = require_route_binding(
            CoverageRouteId::RegallocLinked,
            &compiled,
            &no_axioms,
            &hex_c,
        )
        .expect_err("missing axioms must be rejected");
        assert!(err.contains("incomplete"));

        let mut leaf = receipt.clone();
        {
            let obj = leaf.as_object_mut().expect("object");
            obj.insert(
                "verification_scope".to_string(),
                json!("component_elf_so_regalloc_leaf"),
            );
            obj.insert("caller_text_len".to_string(), json!(20));
            obj.insert(
                "semantic_depth".to_string(),
                json!("lowered_program_execution"),
            );
            obj.insert("entry_pre_inhabited_verified".to_string(), json!(false));
            obj.insert("source_equivalence_verified".to_string(), json!(false));
            obj.insert("access_safety_verified".to_string(), json!(false));
        }
        let mut artifact = compiled.clone();
        {
            let obj = artifact.as_object_mut().expect("object");
            obj.insert("raw_text_blake3".to_string(), json!(hex_b));
            obj.insert("regalloc_text_len".to_string(), json!(20));
        }
        require_route_binding(CoverageRouteId::RegallocLeaf, &artifact, &leaf, &hex_c)
            .expect("valid leaf receipt must bind");

        let mut bad_leaf = leaf.clone();
        bad_leaf
            .as_object_mut()
            .expect("object")
            .insert("source_equivalence_verified".to_string(), json!(true));
        let err = require_route_binding(
            CoverageRouteId::RegallocLeaf,
            &artifact,
            &bad_leaf,
            &hex_c,
        )
        .expect_err("leaf claiming source_equivalence_verified must fail");
        assert!(err.contains("mismatched source_equivalence_verified"));
    }
}

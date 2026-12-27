//! Wave D4 Typed Safe Native Wrappers over Admitted `.npkg` v3 Stdlib, Parser & Fleet Kernels.
//!
//! Executes 7 real proved `.nssa` kernels directly from OS-W^X `PROT_READ | PROT_EXEC` memory
//! admitted via Gate 17 (`AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3`):
//! 1. `noble_adler32` (`kernels/crypto/adler32_swar.nssa`) — RFC 1950 SWAR Adler-32
//! 2. `noble_asn1_der_parse` (`kernels/parse/asn1_der_parse.nssa`) — X.690 canonical DER parser
//! 3. `noble_cbor_canon_parse` (`kernels/parse/cbor_canon_parse.nssa`) — RFC 8949 canonical CBOR
//! 4. `noble_stdlib_utf8_validate` (`kernels/stdlib/utf8_validate.nssa`) — RFC 3629 UTF-8 SWAR DFA
//! 5. `noble_stdlib_json_scan_validate` (`kernels/stdlib/json_scan_validate.nssa`) — RFC 8259 JSON
//! 6. `onix_mesh_drop_transition` (`kernels/fleet/onix_mesh_drop_fsm.nssa`) — Onix Mesh Drop FSM
//! 7. `rising_tide_promotion_gate` (`kernels/fleet/rising_tide_promotion_gate.nssa`) — Rising Tide Gate

use std::sync::Arc;

use crate::dogfood_runtime::{AdmittedStoreWorldRuntime, DogfoodRuntimeError};

pub const E_STDLIB_INPUT_TOO_LARGE: &str = "E_STDLIB_INPUT_TOO_LARGE";
pub const E_STDLIB_RO_INPUT_MUTATED: &str = "E_STDLIB_RO_INPUT_MUTATED";

const MAX_DER_CBOR_BYTES: usize = 4_096;
const MAX_UTF8_JSON_BYTES: usize = 65_536;
const MAX_ADLER32_BYTES: usize = 1_048_576;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Asn1DerVerdict {
    pub rc: i64,
    pub tlv_count: u64,
    pub max_depth: u64,
    pub bytes_consumed: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CborCanonVerdict {
    pub rc: i64,
    pub item_count: u64,
    pub max_depth: u64,
    pub bytes_consumed: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Utf8ValidateVerdict {
    pub rc: i64,
    pub valid_up_to: u64,
    pub final_state: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JsonValidateVerdict {
    pub rc: i64,
    pub offset: u64,
    pub max_depth: u64,
    pub values_scanned: u64,
    pub final_state: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RisingTideGateInput {
    pub required_mask: i64,
    pub verified_mask: i64,
    pub substituted_mask: i64,
    pub stale_mask: i64,
    pub empty_non_claims: i64,
    pub hardware_override: i64,
}

use crate::dogfood_runtime::read_u64_le_at;

/// Safe typed facade executing 7 admitted `.npkg` v3 stdlib, parser, and fleet kernels natively.
pub struct AdmittedStdlibRuntime {
    runtime: Arc<AdmittedStoreWorldRuntime>,
}

impl AdmittedStdlibRuntime {
    /// Validate that all 7 Wave D4 symbols exist inside the admitted OS-W^X runtime.
    pub fn new(runtime: Arc<AdmittedStoreWorldRuntime>) -> Result<Self, DogfoodRuntimeError> {
        runtime.require_symbols(
            "AdmittedStdlibRuntime",
            &[
                "noble_adler32",
                "noble_asn1_der_parse",
                "noble_cbor_canon_parse",
                "noble_stdlib_utf8_validate",
                "noble_stdlib_json_scan_validate",
                "onix_mesh_drop_transition",
                "rising_tide_promotion_gate",
            ],
        )?;
        Ok(Self { runtime })
    }

    pub fn runtime(&self) -> &AdmittedStoreWorldRuntime {
        &self.runtime
    }

    fn call_stdlib_ro_io(
        &self,
        sym: &str,
        ctx_len: usize,
        input: &[u8],
        io_cap: usize,
        arg2: i64,
    ) -> Result<(i64, Vec<u8>), DogfoodRuntimeError> {
        let len_i64 = i64::try_from(input.len())
            .map_err(|_| DogfoodRuntimeError::new(E_STDLIB_INPUT_TOO_LARGE, "length overflow"))?;
        let mut ctx = vec![0u8; ctx_len];
        // SAFETY: caller supplies `@pre` `ctx_len` and `io_cap` matching the admitted symbol.
        let rc = unsafe {
            self.runtime.call_ctx_ro_io(
                sym,
                &mut ctx,
                input,
                io_cap,
                arg2,
                len_i64,
                E_STDLIB_INPUT_TOO_LARGE,
                E_STDLIB_RO_INPUT_MUTATED,
            )?
        };
        Ok((rc, ctx))
    }

    /// Execute native admitted `noble_adler32` (`kernels/crypto/adler32_swar.nssa`).
    pub fn adler32(&self, init_adler: u32, data: &[u8]) -> Result<u32, DogfoodRuntimeError> {
        if data.len() > MAX_ADLER32_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_INPUT_TOO_LARGE,
                format!("adler32 input {} exceeds {MAX_ADLER32_BYTES} B", data.len()),
            ));
        }
        let (rc, _) = self.call_stdlib_ro_io(
            "noble_adler32",
            64,
            data,
            data.len().max(64),
            i64::from(init_adler),
        )?;
        u32::try_from(rc).map_err(|_| {
            DogfoodRuntimeError::new(
                E_STDLIB_INPUT_TOO_LARGE,
                format!("noble_adler32 returned error rc={rc}"),
            )
        })
    }

    /// Execute native admitted `noble_asn1_der_parse` (`kernels/parse/asn1_der_parse.nssa`).
    pub fn parse_asn1_der(&self, der: &[u8]) -> Result<Asn1DerVerdict, DogfoodRuntimeError> {
        let (rc, ctx) =
            self.call_stdlib_ro_io("noble_asn1_der_parse", 512, der, MAX_DER_CBOR_BYTES, 1)?;
        Ok(Asn1DerVerdict {
            rc,
            tlv_count: read_u64_le_at(&ctx, 8),
            max_depth: read_u64_le_at(&ctx, 16),
            bytes_consumed: read_u64_le_at(&ctx, 24),
        })
    }

    /// Execute native admitted `noble_cbor_canon_parse` (`kernels/parse/cbor_canon_parse.nssa`).
    pub fn parse_cbor_canon(&self, cbor: &[u8]) -> Result<CborCanonVerdict, DogfoodRuntimeError> {
        let (rc, ctx) =
            self.call_stdlib_ro_io("noble_cbor_canon_parse", 512, cbor, MAX_DER_CBOR_BYTES, 1)?;
        Ok(CborCanonVerdict {
            rc,
            item_count: read_u64_le_at(&ctx, 8),
            max_depth: read_u64_le_at(&ctx, 16),
            bytes_consumed: read_u64_le_at(&ctx, 24),
        })
    }

    /// Execute native admitted `noble_stdlib_utf8_validate` (`kernels/stdlib/utf8_validate.nssa`).
    pub fn validate_utf8(&self, bytes: &[u8]) -> Result<Utf8ValidateVerdict, DogfoodRuntimeError> {
        let (rc, ctx) = self.call_stdlib_ro_io(
            "noble_stdlib_utf8_validate",
            64,
            bytes,
            MAX_UTF8_JSON_BYTES,
            1,
        )?;
        Ok(Utf8ValidateVerdict {
            rc,
            valid_up_to: read_u64_le_at(&ctx, 0),
            final_state: read_u64_le_at(&ctx, 8),
        })
    }

    /// Execute native admitted `noble_stdlib_json_scan_validate` (`kernels/stdlib/json_scan_validate.nssa`).
    pub fn validate_json(&self, json: &[u8]) -> Result<JsonValidateVerdict, DogfoodRuntimeError> {
        let (rc, ctx) = self.call_stdlib_ro_io(
            "noble_stdlib_json_scan_validate",
            128,
            json,
            MAX_UTF8_JSON_BYTES,
            1,
        )?;
        Ok(JsonValidateVerdict {
            rc,
            offset: read_u64_le_at(&ctx, 0),
            max_depth: read_u64_le_at(&ctx, 8),
            values_scanned: read_u64_le_at(&ctx, 16),
            final_state: read_u64_le_at(&ctx, 24),
        })
    }

    /// Execute native admitted `onix_mesh_drop_transition` (`kernels/fleet/onix_mesh_drop_fsm.nssa`).
    pub fn check_onix_mesh_drop_transition(
        &self,
        from_state: i64,
        to_state: i64,
    ) -> Result<bool, DogfoodRuntimeError> {
        // SAFETY: `onix_mesh_drop_transition` is a pure 2-arg scalar function with zero memory ops.
        let rc = unsafe {
            self.runtime.call_symbol_scalar_6arg(
                "onix_mesh_drop_transition",
                from_state,
                to_state,
                0,
                0,
                0,
                0,
            )?
        };
        Ok(rc == 1)
    }

    /// Execute native admitted `rising_tide_promotion_gate` (`kernels/fleet/rising_tide_promotion_gate.nssa`).
    pub fn check_rising_tide_promotion_gate(
        &self,
        req: RisingTideGateInput,
    ) -> Result<i64, DogfoodRuntimeError> {
        let RisingTideGateInput {
            required_mask,
            verified_mask,
            substituted_mask,
            stale_mask,
            empty_non_claims,
            hardware_override,
        } = req;
        // SAFETY: `rising_tide_promotion_gate` is a pure 6-arg scalar function with zero memory ops.
        unsafe {
            self.runtime.call_symbol_scalar_6arg(
                "rising_tide_promotion_gate",
                required_mask,
                verified_mask,
                substituted_mask,
                stale_mask,
                empty_non_claims,
                hardware_override,
            )
        }
    }
}

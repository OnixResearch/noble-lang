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

fn read_u64_le_at(buf: &[u8], off: usize) -> u64 {
    let mut bytes = [0u8; 8];
    bytes.copy_from_slice(&buf[off..off + 8]);
    u64::from_le_bytes(bytes)
}

/// Safe typed facade executing 7 admitted `.npkg` v3 stdlib, parser, and fleet kernels natively.
pub struct AdmittedStdlibRuntime {
    runtime: Arc<AdmittedStoreWorldRuntime>,
}

impl AdmittedStdlibRuntime {
    /// Validate that all 7 Wave D4 symbols exist inside the admitted OS-W^X runtime.
    pub fn new(runtime: Arc<AdmittedStoreWorldRuntime>) -> Result<Self, DogfoodRuntimeError> {
        for sym in [
            "noble_adler32",
            "noble_asn1_der_parse",
            "noble_cbor_canon_parse",
            "noble_stdlib_utf8_validate",
            "noble_stdlib_json_scan_validate",
            "onix_mesh_drop_transition",
            "rising_tide_promotion_gate",
        ] {
            if runtime.symbol_info(sym).is_none() {
                return Err(DogfoodRuntimeError::new(
                    crate::dogfood_runtime::E_DOGFOOD_UNKNOWN_SYMBOL,
                    format!("AdmittedStdlibRuntime missing required symbol `{sym}`"),
                ));
            }
        }
        Ok(Self { runtime })
    }

    pub fn runtime(&self) -> &AdmittedStoreWorldRuntime {
        &self.runtime
    }

    /// Execute native admitted `noble_adler32` (`kernels/crypto/adler32_swar.nssa`).
    pub fn adler32(&self, init_adler: u32, data: &[u8]) -> Result<u32, DogfoodRuntimeError> {
        if data.len() > MAX_ADLER32_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_INPUT_TOO_LARGE,
                format!("adler32 input {} exceeds {MAX_ADLER32_BYTES} B", data.len()),
            ));
        }
        let mut ctx = [0u8; 64];
        let mut io = vec![0u8; data.len().max(64)];
        io[..data.len()].copy_from_slice(data);
        let len_i64 = i64::try_from(data.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_STDLIB_INPUT_TOO_LARGE, "adler32 length overflow")
        })?;
        // SAFETY: `noble_adler32` takes `(ctx[64], io[>=len], init_adler, len)` and reads `io[0..len)`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "noble_adler32",
                &mut ctx,
                &mut io,
                i64::from(init_adler),
                len_i64,
            )?
        };
        if &io[..data.len()] != data {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_RO_INPUT_MUTATED,
                "noble_adler32 mutated read-only input slice",
            ));
        }
        u32::try_from(rc).map_err(|_| {
            DogfoodRuntimeError::new(
                E_STDLIB_INPUT_TOO_LARGE,
                format!("noble_adler32 returned error rc={rc}"),
            )
        })
    }

    /// Execute native admitted `noble_asn1_der_parse` (`kernels/parse/asn1_der_parse.nssa`).
    pub fn parse_asn1_der(&self, der: &[u8]) -> Result<Asn1DerVerdict, DogfoodRuntimeError> {
        if der.len() > MAX_DER_CBOR_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_INPUT_TOO_LARGE,
                format!("DER input {} exceeds {MAX_DER_CBOR_BYTES} B", der.len()),
            ));
        }
        let mut ctx = vec![0u8; 512];
        let mut io = vec![0u8; MAX_DER_CBOR_BYTES];
        io[..der.len()].copy_from_slice(der);
        let len_i64 = i64::try_from(der.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_STDLIB_INPUT_TOO_LARGE, "DER length overflow")
        })?;
        // SAFETY: `@pre writable_const 0 512`, `@pre readable_const 1 4096`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("noble_asn1_der_parse", &mut ctx, &mut io, 1, len_i64)?
        };
        if &io[..der.len()] != der {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_RO_INPUT_MUTATED,
                "noble_asn1_der_parse mutated read-only input buffer",
            ));
        }
        Ok(Asn1DerVerdict {
            rc,
            tlv_count: read_u64_le_at(&ctx, 8),
            max_depth: read_u64_le_at(&ctx, 16),
            bytes_consumed: read_u64_le_at(&ctx, 24),
        })
    }

    /// Execute native admitted `noble_cbor_canon_parse` (`kernels/parse/cbor_canon_parse.nssa`).
    pub fn parse_cbor_canon(&self, cbor: &[u8]) -> Result<CborCanonVerdict, DogfoodRuntimeError> {
        if cbor.len() > MAX_DER_CBOR_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_INPUT_TOO_LARGE,
                format!("CBOR input {} exceeds {MAX_DER_CBOR_BYTES} B", cbor.len()),
            ));
        }
        let mut ctx = vec![0u8; 512];
        let mut io = vec![0u8; MAX_DER_CBOR_BYTES];
        io[..cbor.len()].copy_from_slice(cbor);
        let len_i64 = i64::try_from(cbor.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_STDLIB_INPUT_TOO_LARGE, "CBOR length overflow")
        })?;
        // SAFETY: `@pre writable_const 0 512`, `@pre readable_const 1 4096`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("noble_cbor_canon_parse", &mut ctx, &mut io, 1, len_i64)?
        };
        if &io[..cbor.len()] != cbor {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_RO_INPUT_MUTATED,
                "noble_cbor_canon_parse mutated read-only input buffer",
            ));
        }
        Ok(CborCanonVerdict {
            rc,
            item_count: read_u64_le_at(&ctx, 8),
            max_depth: read_u64_le_at(&ctx, 16),
            bytes_consumed: read_u64_le_at(&ctx, 24),
        })
    }

    /// Execute native admitted `noble_stdlib_utf8_validate` (`kernels/stdlib/utf8_validate.nssa`).
    pub fn validate_utf8(&self, bytes: &[u8]) -> Result<Utf8ValidateVerdict, DogfoodRuntimeError> {
        if bytes.len() > MAX_UTF8_JSON_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_INPUT_TOO_LARGE,
                format!("UTF-8 input {} exceeds {MAX_UTF8_JSON_BYTES} B", bytes.len()),
            ));
        }
        let mut ctx = vec![0u8; 64];
        let mut io = vec![0u8; MAX_UTF8_JSON_BYTES];
        io[..bytes.len()].copy_from_slice(bytes);
        let len_i64 = i64::try_from(bytes.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_STDLIB_INPUT_TOO_LARGE, "UTF-8 length overflow")
        })?;
        // SAFETY: `@pre writable_const 0 64`, `@pre readable_const 1 65536`.
        let rc = unsafe {
            self.runtime
                .call_symbol_rw("noble_stdlib_utf8_validate", &mut ctx, &mut io, 1, len_i64)?
        };
        if &io[..bytes.len()] != bytes {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_RO_INPUT_MUTATED,
                "noble_stdlib_utf8_validate mutated read-only input buffer",
            ));
        }
        Ok(Utf8ValidateVerdict {
            rc,
            valid_up_to: read_u64_le_at(&ctx, 0),
            final_state: read_u64_le_at(&ctx, 8),
        })
    }

    /// Execute native admitted `noble_stdlib_json_scan_validate` (`kernels/stdlib/json_scan_validate.nssa`).
    pub fn validate_json(&self, json: &[u8]) -> Result<JsonValidateVerdict, DogfoodRuntimeError> {
        if json.len() > MAX_UTF8_JSON_BYTES {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_INPUT_TOO_LARGE,
                format!("JSON input {} exceeds {MAX_UTF8_JSON_BYTES} B", json.len()),
            ));
        }
        let mut ctx = vec![0u8; 128];
        let mut io = vec![0u8; MAX_UTF8_JSON_BYTES];
        io[..json.len()].copy_from_slice(json);
        let len_i64 = i64::try_from(json.len()).map_err(|_| {
            DogfoodRuntimeError::new(E_STDLIB_INPUT_TOO_LARGE, "JSON length overflow")
        })?;
        // SAFETY: `@pre writable_const 0 128`, `@pre readable_const 1 65536`.
        let rc = unsafe {
            self.runtime.call_symbol_rw(
                "noble_stdlib_json_scan_validate",
                &mut ctx,
                &mut io,
                1,
                len_i64,
            )?
        };
        if &io[..json.len()] != json {
            return Err(DogfoodRuntimeError::new(
                E_STDLIB_RO_INPUT_MUTATED,
                "noble_stdlib_json_scan_validate mutated read-only input buffer",
            ));
        }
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

pub mod base_olean_stage;
pub mod boundary_ledger;
pub mod check;
pub mod custody;
pub mod option_b_sandbox;
pub mod option_b_stmt_builder;
pub mod receipt;
mod runner;
pub mod spec_manifest;

pub use base_olean_stage::*;
pub use boundary_ledger::*;
pub use check::*;
pub use custody::*;
pub use noble_verify_core::{
    evidence, linked_admission, pilot_binding, resource_bound, witness_envelope,
};
pub use option_b_sandbox::*;
pub use option_b_stmt_builder::*;
pub use receipt::OptionBStatementAuthority;
pub use receipt::*;

use alloc::{borrow::ToOwned, string::String};
use pilot_binding::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) type RRes<T> = Result<T, ReleaseDenial>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn dn(c: &'static str, m: impl Into<String>) -> ReleaseDenial {
    ReleaseDenial::new(c, m)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn de(c: &'static str) -> ReleaseDenial {
    dn(c, c.to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn chk(ok: bool, c: &'static str) -> RRes<()> {
    if ok {
        Ok(())
    } else {
        Err(de(c))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn op<T>(o: Option<T>, c: &'static str, w: &str) -> RRes<T> {
    match o {
        Some(v) => Ok(v),
        None => Err(dn(c, w.to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn hex32(b: &[u8; 32]) -> String {
    crate::pqc_lms::encode_hex(b)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait FromJsonObj: Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn decode_json_obj(
        obj: crate::strict_json::DecodeObj<'_>,
    ) -> Result<Self, crate::strict_json::DecodeObjError>;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn parse_json_obj_denial<T: FromJsonObj>(
    raw: &str,
    codes: [&'static str; 3],
    ctx: &str,
) -> RRes<T> {
    let map = match crate::strict_json::parse_strict_json_object(raw) {
        Ok(m) => m,
        Err(crate::strict_json::StrictJsonError::DuplicateKey(k)) => return Err(dn(codes[0], k)),
        Err(crate::strict_json::StrictJsonError::NonObjectRoot) => {
            return Err(dn(codes[2], "non-object".to_owned()))
        }
        Err(crate::strict_json::StrictJsonError::Syntax(m)) => return Err(dn(codes[2], m)),
    };
    match T::decode_json_obj(crate::strict_json::DecodeObj::new(&map)) {
        Ok(v) => Ok(v),
        Err(e) => {
            let (c, m) = crate::strict_json::map_decode_err(e, codes[0], codes[1], codes[2], ctx);
            Err(ReleaseDenial::new(c, m))
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, Default)]
pub struct NobleSsaAstParser;

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NssaSourceParserPort for NobleSsaAstParser {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn parse_and_hash_nssa(&self, src: &str) -> Result<ConsumerParsedNssa, PilotBindingError> {
        let p = match noble_ssa_ast::parse_store_world_ssa(src) {
            Ok(v) => v,
            Err(x) => {
                return Err(PilotBindingError::new(
                    E_PILOT_SOURCE_PARSE_FAILED,
                    x.message,
                ))
            }
        };
        let h = match noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::decode_hex32_nostd(
            p.ssa_blake3().as_bytes(),
        ) {
            Ok(v) => v,
            Err(_) => {
                return Err(PilotBindingError::new(
                    E_PILOT_SOURCE_PARSE_FAILED,
                    "invalid ssa_blake3 hex",
                ))
            }
        };
        ConsumerParsedNssa::new(p.fn_name(), h, p.arity(), p.num_slots())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn build_consumer_pilot_statement(
    s: &str,
    h: &LocationHints,
    rx: &[u8],
    len: u64,
    id: Option<[u8; 32]>,
) -> Result<ConsumerPilotStatement, PilotBindingError> {
    ConsumerPilotStatement::build(&NobleSsaAstParser, s, h, rx, len, id)
}

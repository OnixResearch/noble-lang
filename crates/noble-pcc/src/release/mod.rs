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
pub(crate) type RRes<T> = Result<T, ReleaseDenial>;
pub(crate) fn dn(c: &'static str, m: impl Into<String>) -> ReleaseDenial {
    ReleaseDenial::new(c, m)
}
pub(crate) fn de(c: &'static str) -> ReleaseDenial {
    dn(c, c)
}
pub(crate) fn chk(ok: bool, c: &'static str) -> RRes<()> {
    ok.then_some(()).ok_or_else(|| de(c))
}
pub(crate) fn chks(xs: &[(bool, &'static str)]) -> RRes<()> {
    xs.iter().try_for_each(|&(ok, c)| chk(ok, c))
}
pub(crate) fn er<T, E: std::fmt::Display>(r: Result<T, E>, c: &'static str, w: &str) -> RRes<T> {
    r.map_err(|e| dn(c, format!("{w}: {e}")))
}
pub(crate) fn op<T>(o: Option<T>, c: &'static str, w: &str) -> RRes<T> {
    o.ok_or_else(|| dn(c, w))
}
pub(crate) fn hex32(b: &[u8; 32]) -> String {
    crate::pqc_lms::encode_hex(b)
}
use pilot_binding::*;
#[derive(Clone, Copy, Debug, Default)]
pub struct NobleSsaAstParser;
impl NssaSourceParserPort for NobleSsaAstParser {
    fn parse_and_hash_nssa(&self, src: &str) -> Result<ConsumerParsedNssa, PilotBindingError> {
        let e = |m: String| PilotBindingError::new(E_PILOT_SOURCE_PARSE_FAILED, m);
        let p = noble_ssa_ast::parse_store_world_ssa(src).map_err(|x| e(format!("{x}")))?;
        let h = noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::decode_hex32_nostd(
            p.ssa_blake3().as_bytes(),
        )
        .map_err(|x| e(format!("{x:?}")))?;
        ConsumerParsedNssa::new(p.fn_name(), h, p.arity(), p.num_slots())
    }
}
pub fn build_consumer_pilot_statement(
    s: &str,
    h: &LocationHints,
    rx: &[u8],
    len: u64,
    id: Option<[u8; 32]>,
) -> Result<ConsumerPilotStatement, PilotBindingError> {
    ConsumerPilotStatement::build(&NobleSsaAstParser, s, h, rx, len, id)
}

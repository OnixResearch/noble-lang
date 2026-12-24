#![forbid(unsafe_code)]
//! Minimal `#![no_std]` + `alloc` caller-import compatibility check (`noble-verify-core::recipe`)
//! plus crate-internal error/getter/hashing/guard utilities.

use alloc::{format, string::String};

pub const E_RECIPE_INVALID_DIGEST: &str = "E_RECIPE_INVALID_DIGEST";
pub const E_RECIPE_STALE_CALLER_CONTRACT: &str = "E_RECIPE_STALE_CALLER_CONTRACT";

macro_rules! ensure { ($cond:expr, $err:expr) => { if !($cond) { return Err($err); } }; }
pub(crate) use ensure;
macro_rules! pub_err_codes { ($($name:ident),* $(,)?) => { $(pub const $name: &str = stringify!($name);)* }; }
pub(crate) use pub_err_codes;

macro_rules! define_coded_error {
    ($name:ident) => {
        #[derive(Clone, Debug, PartialEq, Eq)] pub struct $name { pub code: &'static str, pub message: alloc::string::String }
        impl $name { #[must_use] pub fn new(code: &'static str, message: impl Into<alloc::string::String>) -> Self { Self { code, message: message.into() } } }
        impl core::fmt::Display for $name { fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { write!(f, "{}: {}", self.code, self.message) } }
    };
    ($name:ident, core_error) => { $crate::recipe::define_coded_error!($name); impl core::error::Error for $name {} };
}
pub(crate) use define_coded_error;

macro_rules! define_kind_error {
    ($err:ident, $kind:ident) => {
        #[derive(Clone, Debug, PartialEq, Eq)] pub struct $err { pub kind: $kind, pub code: &'static str, pub message: alloc::string::String }
        impl $err { pub fn new(kind: $kind, message: impl Into<alloc::string::String>) -> Self { Self { kind, code: kind.code(), message: message.into() } } }
        impl core::fmt::Display for $err { fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result { write!(f, "{}: {}", self.code, self.message) } }
        impl core::error::Error for $err {}
    };
}
pub(crate) use define_kind_error;

macro_rules! define_kind_enum {
    ($name:ident { $($variant:ident => $code:expr),* $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)] pub enum $name { $($variant),* }
        impl $name { pub const fn code(self) -> &'static str { match self { $(Self::$variant => $code),* } } }
    };
}
pub(crate) use define_kind_enum;

macro_rules! impl_str_enum {
    ($name:ident, $method:ident { $($variant:ident => $s:expr),* $(,)? }) => {
        impl $name { pub const fn $method(self) -> &'static str { match self { $(Self::$variant => $s),* } } }
    };
    ($name:ident, $method:ident, parse_opt $parse:ident { $($variant:ident => $s:expr),* $(,)? }) => {
        impl $name {
            pub const fn $method(self) -> &'static str { match self { $(Self::$variant => $s),* } }
            pub fn $parse(raw: &str) -> Option<Self> { match raw { $($s => Some(Self::$variant),)* _ => None } }
        }
    };
    ($name:ident, $method:ident, parse_err $parse:ident : $err:ty, $code:expr, $lbl:literal { $($variant:ident => $s:literal),* $(,)? }) => {
        impl $name {
            pub const fn $method(self) -> &'static str { match self { $(Self::$variant => $s),* } }
            pub fn $parse(raw: &str) -> Result<Self, $err> { match raw { $($s => Ok(Self::$variant),)* o => Err(<$err>::new($code, alloc::format!("unknown {} `{o}`", $lbl))) } }
        }
    };
}
pub(crate) use impl_str_enum;

macro_rules! impl_getters {
    (@one copy $field:ident : $ty:ty) => { pub const fn $field(&self) -> $ty { self.$field } };
    (@one cref $field:ident : $ty:ty) => { pub const fn $field(&self) -> &$ty { &self.$field } };
    (@one ref $field:ident : $ty:ty) => { pub fn $field(&self) -> &$ty { &self.$field } };
    (@one opt $field:ident : $ty:ty) => { pub fn $field(&self) -> Option<&$ty> { self.$field.as_ref() } };
    ($ty:ident $(<$lt:lifetime>)? { $($kind:ident $field:ident : $ret:ty),* $(,)? }) => { impl $(<$lt>)? $ty $(<$lt>)? { $($crate::recipe::impl_getters!(@one $kind $field : $ret);)* } };
}
pub(crate) use impl_getters;

macro_rules! delegate_getters {
    (@one const $sub:ident $m:ident : $ret:ty) => { pub const fn $m(&self) -> $ret { self.$sub.$m() } };
    (@one fn $sub:ident $m:ident : $ret:ty) => { pub fn $m(&self) -> $ret { self.$sub.$m() } };
    (@one copy $sub:ident $m:ident => $f:ident : $ret:ty) => { pub const fn $m(&self) -> $ret { self.$sub.$f } };
    (@one cref $sub:ident $m:ident => $f:ident : $ret:ty) => { pub const fn $m(&self) -> &$ret { &self.$sub.$f } };
    (@one copy $sub:ident $f:ident : $ret:ty) => { pub const fn $f(&self) -> $ret { self.$sub.$f } };
    (@one cref $sub:ident $f:ident : $ret:ty) => { pub const fn $f(&self) -> &$ret { &self.$sub.$f } };
    (@one ref $sub:ident $f:ident : $ret:ty) => { pub fn $f(&self) -> &$ret { &self.$sub.$f } };
    (@one opt $sub:ident $f:ident : $ret:ty) => { pub fn $f(&self) -> Option<&$ret> { self.$sub.$f.as_ref() } };
    ($ty:ident $(<$lt:lifetime>)? => $sub:ident { $($kind:ident $m:ident $(=> $f:ident)? : $ret:ty),* $(,)? }) => { impl $(<$lt>)? $ty $(<$lt>)? { $($crate::recipe::delegate_getters!(@one $kind $sub $m $(=> $f)? : $ret);)* } };
}
pub(crate) use delegate_getters;

pub(crate) fn blake3_bytes(data: &[u8]) -> [u8; 32] { *blake3::hash(data).as_bytes() }
pub(crate) fn hash_domain(domain: &str) -> blake3::Hasher { let mut h = blake3::Hasher::new(); h.update(domain.as_bytes()); h.update(&[0u8]); h }
pub(crate) fn hash_cstr(h: &mut blake3::Hasher, s: &str) { h.update(s.as_bytes()); h.update(&[0u8]); }
pub(crate) fn hash_len_str(h: &mut blake3::Hasher, s: &str) { h.update(&(s.len() as u64).to_le_bytes()); h.update(s.as_bytes()); }
pub(crate) fn hash_len_cstr(h: &mut blake3::Hasher, s: &str) { hash_len_str(h, s); h.update(&[0u8]); }
pub(crate) fn hash_u32(h: &mut blake3::Hasher, v: u32) { h.update(&v.to_le_bytes()); }
pub(crate) fn hash_u64(h: &mut blake3::Hasher, v: u64) { h.update(&v.to_le_bytes()); }
pub(crate) fn hash_opt_32(h: &mut blake3::Hasher, opt: Option<&[u8; 32]>) { match opt { None => { h.update(&[0u8]); } Some(b) => { h.update(&[1u8]); h.update(b); } } }
pub(crate) fn check_allowed_keys<K: AsRef<str>, E>(keys: impl IntoIterator<Item = K>, allowed: &[&str], mk_err: impl Fn(&str) -> E) -> Result<(), E> { for k in keys { let s = k.as_ref(); if !allowed.contains(&s) { return Err(mk_err(s)); } } Ok(()) }
pub(crate) fn is_ascii_graphic_ident(s: &str) -> bool { !s.is_empty() && s.bytes().all(|b| b.is_ascii_graphic()) }
pub(crate) fn is_ascii_alnum_us(s: &str) -> bool { !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') }

define_coded_error!(RecipeError, core_error);
pub fn validate_blake3_hex64(value: &str, field_name: &str) -> Result<(), RecipeError> {
    ensure!(value.len() == 64 && value.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)), RecipeError::new(E_RECIPE_INVALID_DIGEST, format!("field `{field_name}` must be 64 lowercase hex chars")));
    Ok(())
}
#[derive(Clone, Debug, PartialEq, Eq)] pub struct RecipeLayerIdentity { pub canonical_ssa_blake3: String, pub contract_id: String, pub abi_id: String }
impl RecipeLayerIdentity {
    pub fn new(canonical_ssa_blake3: impl Into<String>, contract_id: impl Into<String>, abi_id: impl Into<String>) -> Result<Self, RecipeError> { let id = Self { canonical_ssa_blake3: canonical_ssa_blake3.into(), contract_id: contract_id.into(), abi_id: abi_id.into() }; id.validate()?; Ok(id) }
    pub fn validate(&self) -> Result<(), RecipeError> { let Self { canonical_ssa_blake3, contract_id, abi_id } = self; for (v, k) in [(canonical_ssa_blake3, "canonical_ssa_blake3"), (contract_id, "contract_id"), (abi_id, "abi_id")] { validate_blake3_hex64(v, k)?; } Ok(()) }
}
pub fn verify_caller_import_compatibility(caller_expected_contract_id: &str, new_callee: &RecipeLayerIdentity) -> Result<(), RecipeError> {
    validate_blake3_hex64(caller_expected_contract_id, "caller_expected_contract_id")?; new_callee.validate()?;
    ensure!(caller_expected_contract_id == new_callee.contract_id, RecipeError::new(E_RECIPE_STALE_CALLER_CONTRACT, format!("stale caller contract_id `{caller_expected_contract_id}` != `{}`", new_callee.contract_id)));
    Ok(())
}

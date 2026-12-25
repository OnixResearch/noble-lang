#![forbid(unsafe_code)]
use alloc::{format, string::String};
pub const E_RECIPE_INVALID_DIGEST: &str = "E_RECIPE_INVALID_DIGEST";
pub const E_RECIPE_STALE_CALLER_CONTRACT: &str = "E_RECIPE_STALE_CALLER_CONTRACT";
macro_rules! ensure {
    ($cond:expr, $err:expr) => {
        if !($cond) {
            return Err($err);
        }
    };
}
pub(crate) use ensure;
macro_rules! pub_err_codes {
    ($($name:ident),* $(,)?) => {
        $(pub const $name: &str = stringify!($name);)*
    };
}
pub(crate) use pub_err_codes;
macro_rules! define_coded_error {
    ($name:ident) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name {
            pub code: &'static str,
            pub message: alloc::string::String,
        }
        impl $name {
            #[must_use]
            pub fn new(code: &'static str, message: impl Into<alloc::string::String>) -> Self {
                Self {
                    code,
                    message: message.into(),
                }
            }
        }
        impl core::fmt::Display for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{}: {}", self.code, self.message)
            }
        }
    };
    ($name:ident, core_error) => {
        $crate::recipe::define_coded_error!($name);
        impl core::error::Error for $name {}
    };
}
pub(crate) use define_coded_error;
macro_rules! define_kind_error {
    ($err:ident, $kind:ident) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $err {
            pub kind: $kind,
            pub code: &'static str,
            pub message: alloc::string::String,
        }
        impl $err {
            pub fn new(kind: $kind, message: impl Into<alloc::string::String>) -> Self {
                Self {
                    kind,
                    code: kind.code(),
                    message: message.into(),
                }
            }
        }
        impl core::fmt::Display for $err {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{}: {}", self.code, self.message)
            }
        }
        impl core::error::Error for $err {}
    };
}
pub(crate) use define_kind_error;
macro_rules! define_kind_enum {
    ($name:ident { $($variant:ident => $code:expr),* $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum $name {
            $($variant),*
        }
        impl $name {
            pub const fn code(self) -> &'static str {
                match self {
                    $(Self::$variant => $code),*
                }
            }
        }
    };
}
pub(crate) use define_kind_enum;
macro_rules! impl_str_enum {
    ($name:ident, $method:ident { $($variant:ident => $s:expr),* $(,)? }) => {
        impl $name {
            pub const fn $method(self) -> &'static str {
                match self {
                    $(Self::$variant => $s),*
                }
            }
        }
    };
    ($name:ident, $method:ident, parse_opt $parse:ident { $($variant:ident => $s:expr),* $(,)? }) => {
        impl $name {
            pub const fn $method(self) -> &'static str {
                match self {
                    $(Self::$variant => $s),*
                }
            }
            pub fn $parse(raw: &str) -> Option<Self> {
                match raw {
                    $($s => Some(Self::$variant),)*
                    _ => None,
                }
            }
        }
    };
    (
        $name:ident,
        $method:ident,
        parse_err $parse:ident : $err:ty,
        $code:expr,
        $lbl:literal
        { $($variant:ident => $s:literal),* $(,)? }
    ) => {
        impl $name {
            pub const fn $method(self) -> &'static str {
                match self {
                    $(Self::$variant => $s),*
                }
            }
            pub fn $parse(raw: &str) -> Result<Self, $err> {
                match raw {
                    $($s => Ok(Self::$variant),)*
                    o => Err(<$err>::new($code, alloc::format!("unknown {} `{o}`", $lbl))),
                }
            }
        }
    };
}
pub(crate) use impl_str_enum;
macro_rules! impl_getters {
    (@one copy $f:ident : $t:ty) => {
        pub const fn $f(&self) -> $t {
            self.$f
        }
    };
    (@one cref $f:ident : $t:ty) => {
        pub const fn $f(&self) -> &$t {
            &self.$f
        }
    };
    (@one ref $f:ident : $t:ty) => {
        pub fn $f(&self) -> &$t {
            &self.$f
        }
    };
    (@one opt $f:ident : $t:ty) => {
        pub fn $f(&self) -> Option<&$t> {
            self.$f.as_ref()
        }
    };
    ($ty:ident $(<$lt:lifetime>)? { $($kind:ident $f:ident : $ret:ty),* $(,)? }) => {
        impl $(<$lt>)? $ty $(<$lt>)? {
            $($crate::recipe::impl_getters!(@one $kind $f : $ret);)*
        }
    };
}
pub(crate) use impl_getters;
macro_rules! delegate_getters {
    (@one const $s:ident $m:ident : $r:ty) => {
        pub const fn $m(&self) -> $r {
            self.$s.$m()
        }
    };
    (@one fn $s:ident $m:ident : $r:ty) => {
        pub fn $m(&self) -> $r {
            self.$s.$m()
        }
    };
    (@one copy $s:ident $m:ident => $f:ident : $r:ty) => {
        pub const fn $m(&self) -> $r {
            self.$s.$f
        }
    };
    (@one cref $s:ident $m:ident => $f:ident : $r:ty) => {
        pub const fn $m(&self) -> &$r {
            &self.$s.$f
        }
    };
    (@one copy $s:ident $f:ident : $r:ty) => {
        pub const fn $f(&self) -> $r {
            self.$s.$f
        }
    };
    (@one cref $s:ident $f:ident : $r:ty) => {
        pub const fn $f(&self) -> &$r {
            &self.$s.$f
        }
    };
    (@one ref $s:ident $f:ident : $r:ty) => {
        pub fn $f(&self) -> &$r {
            &self.$s.$f
        }
    };
    (@one opt $s:ident $f:ident : $r:ty) => {
        pub fn $f(&self) -> Option<&$r> {
            self.$s.$f.as_ref()
        }
    };
    ($ty:ident $(<$lt:lifetime>)? => $sub:ident { $($kind:ident $m:ident $(=> $f:ident)? : $ret:ty),* $(,)? }) => {
        impl $(<$lt>)? $ty $(<$lt>)? {
            $($crate::recipe::delegate_getters!(@one $kind $sub $m $(=> $f)? : $ret);)*
        }
    };
}
pub(crate) use delegate_getters;
pub(crate) fn blake3_bytes(data: &[u8]) -> [u8; 32] {
    *blake3::hash(data).as_bytes()
}
pub(crate) fn blake3_slices(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    hash_slices(&mut h, parts);
    *h.finalize().as_bytes()
}
pub(crate) fn hash_domain(domain: &str) -> blake3::Hasher {
    let mut h = blake3::Hasher::new();
    hash_cstr(&mut h, domain);
    h
}
pub(crate) fn hash_cstr(h: &mut blake3::Hasher, s: &str) {
    h.update(s.as_bytes());
    h.update(&[0u8]);
}
pub(crate) fn hash_len_str(h: &mut blake3::Hasher, s: &str) {
    hash_u64(h, s.len() as u64);
    h.update(s.as_bytes());
}
pub(crate) fn hash_len_cstr(h: &mut blake3::Hasher, s: &str) {
    hash_len_str(h, s);
    h.update(&[0u8]);
}
pub(crate) fn hash_u32(h: &mut blake3::Hasher, v: u32) {
    h.update(&v.to_le_bytes());
}
pub(crate) fn hash_u64(h: &mut blake3::Hasher, v: u64) {
    h.update(&v.to_le_bytes());
}
pub(crate) fn hash_slices(h: &mut blake3::Hasher, parts: &[&[u8]]) {
    for p in parts {
        h.update(p);
    }
}
pub(crate) fn hash_opt<T>(
    h: &mut blake3::Hasher,
    opt: Option<&T>,
    f: impl FnOnce(&mut blake3::Hasher, &T),
) {
    match opt {
        None => {
            h.update(&[0u8]);
        }
        Some(v) => {
            h.update(&[1u8]);
            f(h, v);
        }
    }
}
pub(crate) fn hash_opt_32(h: &mut blake3::Hasher, opt: Option<&[u8; 32]>) {
    hash_opt(h, opt, |h, b| {
        h.update(b);
    });
}
pub(crate) fn check_allowed_keys<K: AsRef<str>, E>(
    keys: impl IntoIterator<Item = K>,
    allowed: &[&str],
    mk_err: impl Fn(&str) -> E,
) -> Result<(), E> {
    for k in keys {
        let s = k.as_ref();
        if !allowed.contains(&s) {
            return Err(mk_err(s));
        }
    }
    Ok(())
}
pub(crate) fn is_ascii_graphic_ident(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_graphic())
}
pub(crate) fn is_ascii_alnum_us(s: &str) -> bool {
    !s.is_empty() && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}
define_coded_error!(RecipeError, core_error);
pub fn validate_blake3_hex64(value: &str, field_name: &str) -> Result<(), RecipeError> {
    ensure!(
        value.len() == 64
            && value
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
        RecipeError::new(
            E_RECIPE_INVALID_DIGEST,
            format!("field `{field_name}` must be 64 lowercase hex")
        )
    );
    Ok(())
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecipeLayerIdentity {
    pub canonical_ssa_blake3: String,
    pub contract_id: String,
    pub abi_id: String,
}
impl RecipeLayerIdentity {
    pub fn new(
        canonical_ssa_blake3: impl Into<String>,
        contract_id: impl Into<String>,
        abi_id: impl Into<String>,
    ) -> Result<Self, RecipeError> {
        let id = Self {
            canonical_ssa_blake3: canonical_ssa_blake3.into(),
            contract_id: contract_id.into(),
            abi_id: abi_id.into(),
        };
        id.validate()?;
        Ok(id)
    }
    pub fn validate(&self) -> Result<(), RecipeError> {
        let Self {
            canonical_ssa_blake3,
            contract_id,
            abi_id,
        } = self;
        for (v, k) in [
            (canonical_ssa_blake3, "canonical_ssa_blake3"),
            (contract_id, "contract_id"),
            (abi_id, "abi_id"),
        ] {
            validate_blake3_hex64(v, k)?;
        }
        Ok(())
    }
}
pub fn verify_caller_import_compatibility(
    caller_expected_contract_id: &str,
    new_callee: &RecipeLayerIdentity,
) -> Result<(), RecipeError> {
    validate_blake3_hex64(caller_expected_contract_id, "caller_expected_contract_id")?;
    new_callee.validate()?;
    ensure!(
        caller_expected_contract_id == new_callee.contract_id,
        RecipeError::new(
            E_RECIPE_STALE_CALLER_CONTRACT,
            format!(
                "stale caller contract_id `{caller_expected_contract_id}` != `{}`",
                new_callee.contract_id
            )
        )
    );
    Ok(())
}

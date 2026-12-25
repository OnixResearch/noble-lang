#![forbid(unsafe_code)]
use alloc::{format, string::String};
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
macro_rules! pub_strs {
    ($($name:ident = $val:expr),* $(,)?) => {
        $(pub const $name: &str = $val;)*
    };
}
pub(crate) use pub_strs;
pub_err_codes!(E_RECIPE_INVALID_DIGEST, E_RECIPE_STALE_CALLER_CONTRACT);
macro_rules! impl_err_fmt {
    ($name:ident) => {
        impl core::fmt::Display for $name {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{}: {}", self.code, self.message)
            }
        }
    };
    ($name:ident, core_error) => {
        $crate::recipe::impl_err_fmt!($name);
        impl core::error::Error for $name {}
    };
}
pub(crate) use impl_err_fmt;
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
        $crate::recipe::impl_err_fmt!($name);
    };
    ($name:ident, core_error) => {
        $crate::recipe::define_coded_error!($name);
        impl core::error::Error for $name {}
    };
    ($name:ident, fn $ctor:ident) => {
        $crate::recipe::define_coded_error!($name);
        #[inline]
        fn $ctor(c: &'static str, m: impl Into<alloc::string::String>) -> $name {
            $name::new(c, m)
        }
    };
    ($name:ident, core_error, fn $ctor:ident) => {
        $crate::recipe::define_coded_error!($name, fn $ctor);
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
        $crate::recipe::impl_err_fmt!($err, core_error);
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
        $crate::recipe::impl_str_enum!($name, $method { $($variant => $s),* });
        impl $name {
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
        $crate::recipe::impl_str_enum!($name, $method { $($variant => $s),* });
        impl $name {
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
macro_rules! str_enum {
    (pub enum $name:ident { $($v:ident => $s:literal),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $name { $($v),+ }
        $crate::recipe::impl_str_enum!($name, as_str { $($v => $s),+ });
    };
    (
        pub enum $name:ident,
        parse $err:ty,
        $code:expr,
        $lbl:literal { $($v:ident => $s:literal),+ $(,)? }
    ) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $name { $($v),+ }
        $crate::recipe::impl_str_enum!(
            $name, as_str, parse_err parse_strict : $err, $code, $lbl { $($v => $s),+ }
        );
    };
}
pub(crate) use str_enum;
macro_rules! impl_getters {
    (@one copy $f:ident : $t:ty) => { pub const fn $f(&self) -> $t { self.$f } };
    (@one cref $f:ident : $t:ty) => { pub const fn $f(&self) -> &$t { &self.$f } };
    (@one ref $f:ident : $t:ty) => { pub fn $f(&self) -> &$t { &self.$f } };
    (@one opt $f:ident : $t:ty) => { pub fn $f(&self) -> Option<&$t> { self.$f.as_ref() } };
    ($ty:ident $(<$lt:lifetime>)? { $($kind:ident $f:ident : $ret:ty),* $(,)? }) => {
        impl $(<$lt>)? $ty $(<$lt>)? {
            $($crate::recipe::impl_getters!(@one $kind $f : $ret);)*
        }
    };
}
pub(crate) use impl_getters;
macro_rules! sealed_record {
    ($(#[$m:meta])* pub struct $ty:ident { $($k:ident $f:ident : $t:ty $(=> $r:ty)?),* $(,)? }) => {
        $(#[$m])*
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $ty { $($f: $t,)* }
        impl $ty {
            $($crate::recipe::sealed_record!(@g $k $f : $t $(=> $r)?);)*
        }
    };
    (@g copy $f:ident : $t:ty) => { pub const fn $f(&self) -> $t { self.$f } };
    (@g cref $f:ident : $t:ty) => { pub const fn $f(&self) -> &$t { &self.$f } };
    (@g ref $f:ident : $t:ty) => { pub fn $f(&self) -> &$t { &self.$f } };
    (@g ref $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> &$r { &self.$f } };
    (@g opt $f:ident : $t:ty => $r:ty) => { pub fn $f(&self) -> Option<&$r> { self.$f.as_ref() } };
    (@g raw $f:ident : $t:ty) => {};
}
pub(crate) use sealed_record;
macro_rules! pub_structs {
    ($($(#[$m:meta])* pub struct $ty:ident { $($f:ident : $t:ty),* $(,)? })*) => {
        $(
            $(#[$m])*
            #[derive(Clone, Debug, PartialEq, Eq)]
            pub struct $ty { $(pub $f: $t,)* }
        )*
    };
}
pub(crate) use pub_structs;
macro_rules! delegate_getters {
    (@one const $s:ident $m:ident : $r:ty) => { pub const fn $m(&self) -> $r { self.$s.$m() } };
    (@one fn $s:ident $m:ident : $r:ty) => { pub fn $m(&self) -> $r { self.$s.$m() } };
    (@one copy $s:ident $m:ident => $f:ident : $r:ty) => { pub const fn $m(&self) -> $r { self.$s.$f } };
    (@one copy $s:ident $f:ident : $r:ty) => { pub const fn $f(&self) -> $r { self.$s.$f } };
    (@one cref $s:ident $f:ident : $r:ty) => { pub const fn $f(&self) -> &$r { &self.$s.$f } };
    ($ty:ident $(<$lt:lifetime>)? => $sub:ident { $($k:ident $m:ident $(=> $f:ident)? : $r:ty),* $(,)? }) => {
        impl $(<$lt>)? $ty $(<$lt>)? {
            $($crate::recipe::delegate_getters!(@one $k $sub $m $(=> $f)? : $r);)*
        }
    };
}
pub(crate) use delegate_getters;
pub(crate) struct H(blake3::Hasher);
impl H {
    pub(crate) fn dom(d: &str) -> Self {
        Self(hash_domain(d))
    }
    pub(crate) fn raw(prefix: &[u8]) -> Self {
        let mut h = Self(blake3::Hasher::new());
        h.u(prefix);
        h
    }
    pub(crate) fn u(&mut self, b: &[u8]) -> &mut Self {
        self.0.update(b);
        self
    }
    pub(crate) fn b(&mut self, b: u8) -> &mut Self {
        self.u(&[b])
    }
    pub(crate) fn cs(&mut self, s: &str) -> &mut Self {
        self.bs(&[s.as_bytes(), &[0]])
    }
    pub(crate) fn ls(&mut self, s: &str) -> &mut Self {
        self.bs(&[&(s.len() as u64).to_le_bytes(), s.as_bytes()])
    }
    pub(crate) fn bs(&mut self, parts: &[&[u8]]) -> &mut Self {
        for p in parts {
            self.0.update(p);
        }
        self
    }
    pub(crate) fn u64s(&mut self, vals: &[u64]) -> &mut Self {
        for &v in vals {
            self.u64(v);
        }
        self
    }
    pub(crate) fn opt<T>(&mut self, opt: Option<&T>, f: impl FnOnce(&mut Self, &T)) -> &mut Self {
        match opt {
            None => self.b(0),
            Some(v) => {
                self.b(1);
                f(self, v);
                self
            }
        }
    }
    pub(crate) fn opt32(&mut self, opt: Option<&[u8; 32]>) -> &mut Self {
        self.opt(opt, |h, b| {
            h.u(b);
        })
    }
    pub(crate) fn list<T>(&mut self, items: &[T], mut f: impl FnMut(&mut Self, &T)) -> &mut Self {
        self.u64(items.len() as u64);
        for x in items {
            f(self, x);
        }
        self
    }
    pub(crate) fn fin(&self) -> [u8; 32] {
        self.0.finalize().into()
    }
}
macro_rules! h_le {
    ($($t:ident),+) => {
        impl H {
            $(pub(crate) fn $t(&mut self, v: $t) -> &mut Self { self.u(&v.to_le_bytes()) })+
        }
    };
}
h_le!(u32, u64);
pub(crate) fn nz32(x: &[u8; 32]) -> bool {
    *x != [0u8; 32]
}
pub(crate) fn blake3_bytes(d: &[u8]) -> [u8; 32] {
    blake3_slices(&[d])
}
pub(crate) fn blake3_slices(parts: &[&[u8]]) -> [u8; 32] {
    H(blake3::Hasher::new()).bs(parts).fin()
}
pub(crate) fn hash_domain(d: &str) -> blake3::Hasher {
    let mut h = blake3::Hasher::new();
    hash_cstr(&mut h, d);
    h
}
macro_rules! fwd_hash {
    ($($f:ident ($h:ident, $v:ident : $t:ty) => $body:expr),+ $(,)?) => {
        $(pub(crate) fn $f($h: &mut blake3::Hasher, $v: $t) { $body })+
    };
}
fwd_hash!(
    hash_cstr(h, s: &str) => hash_slices(h, &[s.as_bytes(), &[0]]),
    hash_len_str(h, s: &str) => hash_slices(h, &[&(s.len() as u64).to_le_bytes(), s.as_bytes()]),
    hash_len_cstr(h, s: &str) => { hash_len_str(h, s); h.update(&[0]); },
    hash_u32(h, v: u32) => { h.update(&v.to_le_bytes()); },
    hash_u64(h, v: u64) => { h.update(&v.to_le_bytes()); },
    hash_slices(h, p: &[&[u8]]) => for s in p { h.update(s); },
);
pub(crate) fn check_allowed_keys<K: AsRef<str>, E>(
    keys: impl IntoIterator<Item = K>,
    allowed: &[&str],
    mk_err: impl Fn(&str) -> E,
) -> Result<(), E> {
    keys.into_iter().try_for_each(|k| {
        let s = k.as_ref();
        ensure!(allowed.contains(&s), mk_err(s));
        Ok(())
    })
}
fn is_ident_by(s: &str, p: fn(u8) -> bool) -> bool {
    !s.is_empty() && s.bytes().all(p)
}
pub(crate) fn is_ascii_graphic_ident(s: &str) -> bool {
    is_ident_by(s, |b| b.is_ascii_graphic())
}
pub(crate) fn is_ascii_alnum_us(s: &str) -> bool {
    is_ident_by(s, |b| b.is_ascii_alphanumeric() || b == b'_')
}
define_coded_error!(RecipeError, core_error);
pub fn validate_blake3_hex64(v: &str, f: &str) -> Result<(), RecipeError> {
    ensure!(
        v.len() == 64
            && v.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
        RecipeError::new(
            E_RECIPE_INVALID_DIGEST,
            format!("field `{f}` must be 64 hex")
        )
    );
    Ok(())
}
pub_structs! {
    pub struct RecipeLayerIdentity {
        canonical_ssa_blake3: String,
        contract_id: String,
        abi_id: String,
    }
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
            canonical_ssa_blake3: a,
            contract_id: b,
            abi_id: c,
        } = self;
        [
            (a, "canonical_ssa_blake3"),
            (b, "contract_id"),
            (c, "abi_id"),
        ]
        .into_iter()
        .try_for_each(|(v, k)| validate_blake3_hex64(v, k))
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
                "stale `{caller_expected_contract_id}` != `{}`",
                new_callee.contract_id
            )
        )
    );
    Ok(())
}

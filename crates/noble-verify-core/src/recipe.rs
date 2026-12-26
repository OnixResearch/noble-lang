#![forbid(unsafe_code)]
pub(crate) use crate::option_b_dag::t::{pub_codes as pub_err_codes, *};
pub(crate) use noble_pcc_elf_core::{
    blake3_core::blake3_hash_256 as blake3_bytes,
    tcb_parsers::ssa_ast_recipe_core::{self as sar, blake3_slices_core as blake3_slices},
};
pub use sar::{E_RECIPE_INVALID_DIGEST, E_RECIPE_STALE_CALLER_CONTRACT};
pub(crate) trait ErrKey: Sized {
    type K;
    fn ke(k: Self::K) -> Self;
}
pub(crate) trait ToEk<T> {
    fn ek<E: ErrKey>(self, k: E::K) -> Result<T, E>;
}
impl<T> ToEk<T> for O<T> {
    fn ek<E: ErrKey>(self, k: E::K) -> Result<T, E> {
        self.ok_or_else(|| E::ke(k))
    }
}
impl<T, X> ToEk<T> for Result<T, X> {
    fn ek<E: ErrKey>(self, k: E::K) -> Result<T, E> {
        self.ok().ek(k)
    }
}
pub(crate) fn to_u<E: ErrKey>(v: u64, k: E::K) -> Result<U, E> {
    U::try_from(v).ek(k)
}
pub(crate) trait Hi {
    fn hi(&self, h: &mut H);
}
impl Hi for B3 {
    fn hi(&self, h: &mut H) {
        h.u(self);
    }
}
macro_rules! wf {
    ($o:expr, $($t:tt)*) => {{ let _ = core::fmt::Write::write_fmt($o, format_args!($($t)*)); }};
}
macro_rules! ensure {
    ($c:expr, $e:expr) => {
        if !($c) {
            return Err($e);
        }
    };
}
macro_rules! ck {
    ($c:expr, $k:expr) => {
        if !($c) {
            return Err($crate::recipe::ErrKey::ke($k));
        }
    };
}
macro_rules! pub_strs {
    ($($n:ident $(=> $a:ident)? = $v:expr),* $(,)?) => { $(pub const $n: &str = $v; $(const $a: &str = $n;)?)* };
}
macro_rules! impl_from_err {
    ($d:ty; $($t:ty),+ $(,)?) => { $(impl From<$t> for $d { fn from(e: $t) -> Self { Self { code: e.code, message: e.message } } })+ };
}
macro_rules! err_k {
    ($e:ty, $k:ty) => {
        trait _Ek<T>: $crate::recipe::ToEk<T> + Sized {
            fn k(self, k: $k) -> Result<T, $e> { self.ek(k) }
        }
        impl<T, I: $crate::recipe::ToEk<T>> _Ek<T> for I {}
    };
}
macro_rules! err_impl {
    ($e:ident, $k:ty) => {
        impl $crate::recipe::ErrKey for $e {
            type K = $k;
            fn ke(k: $k) -> Self {
                Self::new(k, "")
            }
        }
        impl core::fmt::Display for $e {
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                write!(f, "{}: {}", self.code, self.message)
            }
        }
    };
}
macro_rules! define_coded_error {
    ($n:ident $(, fn $c:ident)?) => {
        $crate::recipe::der_eq! { pub struct $n { pub code: &'static str, pub message: $crate::recipe::String } }
        impl $n {
            #[must_use]
            pub fn new(code: &'static str, m: impl Into<$crate::recipe::String>) -> Self {
                Self { code, message: m.into() }
            }
        }
        $crate::recipe::err_impl!($n, &'static str);
        $(#[inline] fn $c(c: &'static str, m: impl Into<$crate::recipe::String>) -> $n { $n::new(c, m) })?
    };
    ($n:ident, k) => { $crate::recipe::define_coded_error!($n); $crate::recipe::err_k!($n, &'static str); };
    ($n:ident, core_error $(, $k:ident)?) => {
        $crate::recipe::define_coded_error!($n $(, $k)?);
        impl core::error::Error for $n {}
    };
}
macro_rules! define_kind_error {
    ($e:ident, $k:ident) => {
        $crate::recipe::der_eq! { pub struct $e { pub kind: $k, pub code: &'static str, pub message: $crate::recipe::String } }
        impl $e {
            pub fn new(kind: $k, m: impl Into<$crate::recipe::String>) -> Self {
                Self { kind, code: kind.code(), message: m.into() }
            }
        }
        $crate::recipe::err_impl!($e, $k);
        $crate::recipe::err_k!($e, $k);
        impl core::error::Error for $e {}
    };
}
macro_rules! define_kind_enum {
    ($n:ident { $($v:ident => $c:expr),* $(,)? }) => {
        $crate::recipe::der_c! { pub enum $n { $($v),* } }
        $crate::recipe::impl_str_enum!($n, code { $($v => $c),* });
    };
}
macro_rules! impl_str_enum {
    ($n:ident, $m:ident { $($v:ident => $s:expr),* $(,)? }) => {
        impl $n {
            pub const fn $m(self) -> &'static str {
                match self {
                    $(Self::$v => $s),*
                }
            }
        }
    };
    ($n:ident, $m:ident, parse_err $p:ident : $e:ty, $c:expr, $l:literal { $($v:ident => $s:literal),* $(,)? }) => {
        $crate::recipe::impl_str_enum!($n, $m { $($v => $s),* });
        impl $n {
            pub fn $p(raw: &str) -> Result<Self, $e> {
                match raw {
                    $($s => Ok(Self::$v),)*
                    o => Err(<$e>::new($c, alloc::format!("unknown {} `{o}`", $l))),
                }
            }
        }
    };
}
macro_rules! str_enum {
    (pub enum $n:ident $(, parse $e:ty, $c:expr, $l:literal)? { $($v:ident => $s:literal),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $n { $($v),+ }
        $crate::recipe::impl_str_enum!($n, as_str $(, parse_err parse_strict : $e, $c, $l)? { $($v => $s),+ });
    };
}
macro_rules! impl_getters {
    (@g copy $g:ident $f:tt : $t:ty) => { pub const fn $g(&self) -> $t { self.$f } };
    (@g cref $g:ident $f:tt : $t:ty) => { pub const fn $g(&self) -> &$t { &self.$f } };
    (@g ref $g:ident $f:tt : $t:ty) => { pub fn $g(&self) -> &$t { &self.$f } };
    (@g ref $g:ident $f:tt : $t:ty => $r:ty) => { pub fn $g(&self) -> &$r { &self.$f } };
    (@g opt $g:ident $f:tt : $t:ty => $r:ty) => { pub fn $g(&self) -> Option<&$r> { self.$f.as_ref() } };
    (@g raw $g:ident $f:tt : $t:ty) => {};
    (@f $k:ident $g:ident : $t:ty $(=> $r:ty)?) => { $crate::recipe::impl_getters!(@g $k $g $g : $t $(=> $r)?); };
    (@f $k:ident $g:ident $f:tt : $t:ty $(=> $r:ty)?) => { $crate::recipe::impl_getters!(@g $k $g $f : $t $(=> $r)?); };
    ($ty:ident $(<$lt:lifetime>)? { $($k:ident $g:ident $(at $f:tt)? : $t:ty $(=> $r:ty)?),* $(,)? }) => {
        impl $(<$lt>)? $ty $(<$lt>)? { $($crate::recipe::impl_getters!(@f $k $g $($f)? : $t $(=> $r)?);)* }
    };
}
macro_rules! sealed_record {
    ($(#[$m:meta])* pub struct $ty:ident $(<$lt:lifetime>)? ( $($i:tt $k:ident $g:ident : $t:ty $(=> $r:ty)?),* $(,)? )) => {
        $crate::recipe::der_eq! { $(#[$m])* pub struct $ty $(<$lt>)? ($($t,)*); }
        impl $(<$lt>)? $ty $(<$lt>)? { $($crate::recipe::impl_getters!(@g $k $g $i : $t $(=> $r)?);)* }
    };
}
macro_rules! pub_structs {
    ($($(#[$m:meta])* pub struct $ty:ident $(<$($g:tt),+>)? { $($f:ident : $t:ty),* $(,)? })*) => {
        $($crate::recipe::der_eq! { $(#[$m])* pub struct $ty $(<$($g),+>)? { $(pub $f: $t,)* } })*
    };
}
macro_rules! pub_tup {
    ($($(#[$m:meta])* pub struct $ty:ident $(<$lt:lifetime>)? { $($f:ident : $t:ty),* $(,)? })*) => {
        $(
            $crate::recipe::pub_structs! { $(#[$m])* pub struct $ty $(<$lt>)? { $($f: $t,)* } }
            impl $(<$lt>)? $ty $(<$lt>)? {
                pub(crate) fn tup(&self) -> ($(&$t,)*) { let Self { $($f,)* } = self; ($($f,)*) }
            }
        )*
    };
}
macro_rules! delegate_getters {
    (@one const $s:tt $m:ident : $r:ty) => { pub const fn $m(&self) -> $r { self.$s.$m() } };
    (@one fn $s:tt $m:ident : $r:ty) => { pub fn $m(&self) -> $r { self.$s.$m() } };
    (@one copy $s:tt $f:ident : $r:ty) => { pub const fn $f(&self) -> $r { self.$s.$f } };
    ($ty:ident $(<$lt:lifetime>)? => $sub:tt { $($k:ident $m:ident : $r:ty),* $(,)? }) => {
        impl $(<$lt>)? $ty $(<$lt>)? { $($crate::recipe::delegate_getters!(@one $k $sub $m : $r);)* }
    };
}
macro_rules! cim {
    ($s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) -> $r:ty => $b:expr);+ $(;)?) => {
        $($p const fn $f(&self $(, $a: $t)*) -> $r { let $s = self; $b })+
    };
    (val $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) -> $r:ty => $b:expr);+ $(;)?) => {
        $($p const fn $f(self $(, $a: $t)*) -> $r { let $s = self; $b })+
    };
}
pub(crate) use {
    cim, ck, define_coded_error, define_kind_enum, define_kind_error, delegate_getters, ensure,
    err_impl, err_k, impl_from_err, impl_getters, impl_str_enum, pub_strs, pub_structs, pub_tup,
    sealed_record, str_enum, wf,
};
macro_rules! hm {
    ($s:ident; $($f:ident ($($a:ident : $t:ty),*) => $b:expr);+ $(;)?) => {
        $(pub(crate) fn $f(&mut self $(, $a: $t)*) -> &mut Self { let $s = self; $b; $s })+
    };
}
pub(crate) struct H(sar::CoreDomainHasher);
impl H {
    pub(crate) fn dom(d: &str) -> Self {
        Self(sar::CoreDomainHasher::new_domain(d.as_bytes()))
    }
    pub(crate) fn raw(p: &[u8]) -> Self {
        Self(sar::CoreDomainHasher::new_raw(p))
    }
    hm! {
        s;
        u(b: &[u8]) => s.0.update_bytes(b);
        fl(v: B) => s.0.update_bool(v);
        cs(x: &str) => s.0.update_cstr(x.as_bytes());
        ls(x: &str) => s.0.update_len_prefixed(x.as_bytes());
        lcs(x: &str) => s.0.update_len_prefixed_cstr(x.as_bytes());
        bs(ps: &[&[u8]]) => s.0.update_slices(ps);
        lss(xs: &[&str]) => s.0.update_str_lp_slice(xs);
        lcss(xs: &[&str]) => s.0.update_str_lpc_slice(xs);
        u64s(vs: &[u64]) => s.0.update_u64_slice(vs);
        u16(v: u16) => s.0.update_u16_le(v);
        u32(v: u32) => s.0.update_u32_le(v);
        u64(v: u64) => s.0.update_u64_le(v);
    }
    pub(crate) fn oh<T: Hi>(&mut self, o: O<&T>) -> &mut Self {
        self.fl(o.is_some());
        if let Some(v) = o {
            v.hi(self);
        }
        self
    }
    pub(crate) fn fin(&self) -> B3 {
        self.0.finalize()
    }
}
pub(crate) fn check_allowed_keys<K: AsRef<str>, E>(
    ks: impl IntoIterator<Item = K>,
    ok: &[&str],
    err: impl Fn(&str) -> E,
) -> Result<(), E> {
    ks.into_iter().try_for_each(|k| {
        let s = k.as_ref();
        ensure!(ok.contains(&s), err(s));
        Ok(())
    })
}
define_coded_error!(RecipeError, core_error);
type R<T = ()> = Result<T, RecipeError>;
fn re(e: sar::SsaAstRecipeError) -> RecipeError {
    RecipeError::ke(e.error_code())
}
pub fn validate_blake3_hex64(v: &str, _f: &str) -> R {
    sar::validate_recipe_blake3_hex64(v.as_bytes()).map_err(re)
}
pub_tup! {
    pub struct RecipeLayerIdentity {
        canonical_ssa_blake3: String,
        contract_id: String,
        abi_id: String,
    }
}
impl RecipeLayerIdentity {
    pub fn new(a: impl Into<String>, b: impl Into<String>, c: impl Into<String>) -> R<Self> {
        let id = Self {
            canonical_ssa_blake3: a.into(),
            contract_id: b.into(),
            abi_id: c.into(),
        };
        id.validate()?;
        Ok(id)
    }
    pub fn validate(&self) -> R {
        let (a, b, c) = self.tup();
        let w = sar::verify_recipe_layer_identity_core(a.as_bytes(), b.as_bytes(), c.as_bytes())
            .map_err(re)?;
        ck!(w.layer_digests_valid(), E_RECIPE_INVALID_DIGEST);
        Ok(())
    }
}
pub fn verify_caller_import_compatibility(exp: &str, nc: &RecipeLayerIdentity) -> R {
    let (a, b, c) = nc.tup();
    let w = sar::verify_recipe_caller_compat_core(
        exp.as_bytes(),
        a.as_bytes(),
        b.as_bytes(),
        c.as_bytes(),
    )
    .map_err(re)?;
    ck!(
        w.layer_digests_valid() && w.contract_match(),
        E_RECIPE_STALE_CALLER_CONTRACT
    );
    Ok(())
}

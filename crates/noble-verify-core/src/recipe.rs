#![forbid(unsafe_code)]
pub(crate) use crate::option_b_dag::t::*;
pub(crate) use noble_pcc_elf_core::{
    blake3_core::blake3_hash_256 as blake3_bytes,
    tcb_parsers::{dag_cic_link_core as dcl, ssa_ast_recipe_core as sar},
};
pub use sar::{E_RECIPE_INVALID_DIGEST, E_RECIPE_STALE_CALLER_CONTRACT};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait ErrKey: Sized {
    type K;
    fn ke(k: Self::K) -> Self;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) trait ToEk<T> {
    fn ek<E: ErrKey>(self, k: E::K) -> Result<T, E>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T> ToEk<T> for O<T> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ek<E: ErrKey>(self, k: E::K) -> Result<T, E> {
        self.ok_or_else(|| E::ke(k))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T, X> ToEk<T> for Result<T, X> {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn ek<E: ErrKey>(self, k: E::K) -> Result<T, E> {
        self.ok().ek(k)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn to_u<E: ErrKey>(v: u64, k: E::K) -> Result<U, E> {
    dcl::recipe_checked_u64_to_usize(v).ek(k)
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
    (@m $m:meta; $($n:ident $(=> $a:ident)? = $v:expr),* $(,)?) => { $(#[$m] pub const $n: &'static str = $v; $(#[$m] const $a: &'static str = $n;)?)* };
    (@v $($x:tt)*) => { $crate::recipe::pub_strs!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::pub_strs!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! impl_from_err {
    (@m $m:meta; $d:ty; $($t:ty),+ $(,)?) => {
        $(#[$m] impl From<$t> for $d { #[$m] fn from(e: $t) -> Self { Self { code: e.code, message: e.message } } })+
    };
    (@v $($x:tt)*) => { $crate::recipe::impl_from_err!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::impl_from_err!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! err_k {
    (@m $m:meta; $e:ty, $k:ty) => {
        #[$m]
        trait _Ek<T>: $crate::recipe::ToEk<T> + Sized {
            #[$m]
            fn k(self, k: $k) -> Result<T, $e> {
                self.ek(k)
            }
        }
        #[$m]
        impl<T, I: $crate::recipe::ToEk<T>> _Ek<T> for I {}
    };
}
macro_rules! err_impl {
    (@m $m:meta; $e:ident, $k:ty) => {
        #[$m]
        impl $crate::recipe::ErrKey for $e {
            type K = $k;
            #[$m]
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
    (@m $m:meta; $n:ident $(, fn $c:ident)?) => {
        $crate::recipe::der_eq! { @m $m; pub struct $n { pub code: &'static str, pub message: $crate::recipe::String } }
        #[$m]
        impl $n {
            #[must_use]
            #[$m]
            pub fn new(code: &'static str, m: impl Into<$crate::recipe::String>) -> Self {
                Self { code, message: m.into() }
            }
        }
        $crate::recipe::err_impl!(@m $m; $n, &'static str);
        $(#[inline] #[$m] fn $c(c: &'static str, m: impl Into<$crate::recipe::String>) -> $n { $n::new(c, m) })?
    };
    (@m $m:meta; $n:ident, k) => {
        $crate::recipe::define_coded_error!(@m $m; $n);
        $crate::recipe::err_k!(@m $m; $n, &'static str);
    };
    (@m $m:meta; $n:ident, core_error $(, $k:ident)?) => {
        $crate::recipe::define_coded_error!(@m $m; $n $(, $k)?);
        impl core::error::Error for $n {}
    };
    (@v $($x:tt)*) => { $crate::recipe::define_coded_error!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::define_coded_error!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! define_kind_error {
    (@m $m:meta; $e:ident, $k:ident) => {
        $crate::recipe::der_eq! { @m $m; pub struct $e { pub kind: $k, pub code: &'static str, pub message: $crate::recipe::String } }
        #[$m]
        impl $e {
            #[$m]
            pub fn new(kind: $k, m: impl Into<$crate::recipe::String>) -> Self {
                Self { kind, code: kind.code(), message: m.into() }
            }
        }
        $crate::recipe::err_impl!(@m $m; $e, $k);
        $crate::recipe::err_k!(@m $m; $e, $k);
        impl core::error::Error for $e {}
    };
    (@v $($x:tt)*) => { $crate::recipe::define_kind_error!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::define_kind_error!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! impl_str_enum {
    (@m $m:meta; $n:ident, $f:ident { $($v:ident => $s:expr),* $(,)? }) => {
        #[$m]
        impl $n {
            #[$m]
            pub const fn $f(self) -> &'static str {
                match self {
                    $(Self::$v => $s),*
                }
            }
        }
    };
    (@m $m:meta; $n:ident, $f:ident, parse_err $p:ident : $e:ty, $c:expr, $l:literal { $($v:ident => $s:literal),* $(,)? }) => {
        $crate::recipe::impl_str_enum!(@m $m; $n, $f { $($v => $s),* });
        #[$m]
        impl $n {
            #[$m]
            pub fn $p(raw: &str) -> Result<Self, $e> {
                match raw {
                    $($s => Ok(Self::$v),)*
                    o => Err(<$e>::new($c, alloc::format!("unknown {} `{o}`", $l))),
                }
            }
        }
    };
    (@v $($x:tt)*) => { $crate::recipe::impl_str_enum!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::impl_str_enum!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! str_enum {
    (@m $m:meta; pub enum $n:ident $(, parse $e:ty, $c:expr, $l:literal)? { $($v:ident => $s:literal),+ $(,)? }) => {
        #[$m]
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $n { $($v),+ }
        $crate::recipe::impl_str_enum!(@m $m; $n, as_str $(, parse_err parse_strict : $e, $c, $l)? { $($v => $s),+ });
    };
    (@v $($x:tt)*) => { $crate::recipe::str_enum!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::str_enum!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! impl_getters {
    (@g $m:meta; copy $g:ident $f:tt : $t:ty) => { #[$m] pub const fn $g(&self) -> $t { self.$f } };
    (@g $m:meta; cref $g:ident $f:tt : $t:ty) => { #[$m] pub const fn $g(&self) -> &$t { &self.$f } };
    (@g $m:meta; ref $g:ident $f:tt : $t:ty) => { #[$m] pub fn $g(&self) -> &$t { &self.$f } };
    (@g $m:meta; ref $g:ident $f:tt : $t:ty => $r:ty) => { #[$m] pub fn $g(&self) -> &$r { &self.$f } };
    (@g $m:meta; opt $g:ident $f:tt : $t:ty => $r:ty) => { #[$m] pub fn $g(&self) -> Option<&$r> { self.$f.as_ref() } };
    (@g $m:meta; raw $g:ident $f:tt : $t:ty) => {};
    (@f $m:meta; $k:ident $g:ident : $t:ty $(=> $r:ty)?) => { $crate::recipe::impl_getters!(@g $m; $k $g $g : $t $(=> $r)?); };
    (@f $m:meta; $k:ident $g:ident $f:tt : $t:ty $(=> $r:ty)?) => { $crate::recipe::impl_getters!(@g $m; $k $g $f : $t $(=> $r)?); };
    (@m $m:meta; $ty:ident $(<$lt:lifetime>)? { $($k:ident $g:ident $(at $f:tt)? : $t:ty $(=> $r:ty)?),* $(,)? }) => {
        #[$m]
        impl $(<$lt>)? $ty $(<$lt>)? { $($crate::recipe::impl_getters!(@f $m; $k $g $($f)? : $t $(=> $r)?);)* }
    };
    (@v $($x:tt)*) => { $crate::recipe::impl_getters!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::impl_getters!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! sealed_record {
    (@m $m:meta; $(#[$a:meta])* pub struct $ty:ident $(<$lt:lifetime>)? ( $($i:tt $k:ident $g:ident : $t:ty $(=> $r:ty)?),* $(,)? )) => {
        $crate::recipe::der_eq! { @m $m; $(#[$a])* pub struct $ty $(<$lt>)? ($($t,)*); }
        #[$m]
        impl $(<$lt>)? $ty $(<$lt>)? { $($crate::recipe::impl_getters!(@g $m; $k $g $i : $t $(=> $r)?);)* }
    };
    (@v $($x:tt)*) => { $crate::recipe::sealed_record!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::sealed_record!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! pub_structs {
    (@m $m:meta; $($(#[$a:meta])* pub struct $ty:ident $(<$($g:tt),+>)? { $($f:ident : $t:ty),* $(,)? })*) => {
        $($crate::recipe::der_eq! { @m $m; $(#[$a])* pub struct $ty $(<$($g),+>)? { $(pub $f: $t,)* } })*
    };
    (@v $($x:tt)*) => { $crate::recipe::pub_structs!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::pub_structs!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! pub_tup {
    (@m $m:meta; $($(#[$a:meta])* pub struct $ty:ident $(<$lt:lifetime>)? { $($f:ident : $t:ty),* $(,)? })*) => {
        $(
            $crate::recipe::pub_structs! { @m $m; $(#[$a])* pub struct $ty $(<$lt>)? { $($f: $t,)* } }
            #[$m]
            impl $(<$lt>)? $ty $(<$lt>)? {
                #[$m]
                pub(crate) fn tup(&self) -> ($(&$t,)*) { let Self { $($f,)* } = self; ($($f,)*) }
            }
        )*
    };
    (@v $($x:tt)*) => { $crate::recipe::pub_tup!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::pub_tup!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! delegate_getters {
    (@one $a:meta; const $s:tt $m:ident : $r:ty) => { #[$a] pub const fn $m(&self) -> $r { self.$s.$m() } };
    (@one $a:meta; fn $s:tt $m:ident : $r:ty) => { #[$a] pub fn $m(&self) -> $r { self.$s.$m() } };
    (@one $a:meta; copy $s:tt $f:ident : $r:ty) => { #[$a] pub const fn $f(&self) -> $r { self.$s.$f } };
    (@m $a:meta; $ty:ident $(<$lt:lifetime>)? => $sub:tt { $($k:ident $m:ident : $r:ty),* $(,)? }) => {
        #[$a]
        impl $(<$lt>)? $ty $(<$lt>)? { $($crate::recipe::delegate_getters!(@one $a; $k $sub $m : $r);)* }
    };
    (@v $($x:tt)*) => { $crate::recipe::delegate_getters!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::delegate_getters!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
macro_rules! cim {
    (@m $m:meta; $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) -> $r:ty => $b:expr);+ $(;)?) => {
        $(#[$m] $p const fn $f(&self $(, $a: $t)*) -> $r { let $s = self; $b })+
    };
    (@m $m:meta; val $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) -> $r:ty => $b:expr);+ $(;)?) => {
        $(#[$m] $p const fn $f(self $(, $a: $t)*) -> $r { let $s = self; $b })+
    };
    (@v $($x:tt)*) => { $crate::recipe::cim!(@m cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify); $($x)*); };
    ($($x:tt)*) => { $crate::recipe::cim!(@m cfg_attr(any(), vstd::prelude::verus_verify); $($x)*); };
}
pub(crate) use {
    cim, ck, define_coded_error, define_kind_error, delegate_getters, ensure, err_impl, err_k,
    impl_from_err, impl_getters, impl_str_enum, pub_strs, pub_structs, pub_tup, sealed_record,
    str_enum,
};
macro_rules! hm {
    ($s:ident; $($f:ident ($($a:ident : $t:ty),*) => $b:expr);+ $(;)?) => {
        $(#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)] pub(crate) fn $f(&mut self $(, $a: $t)*) -> &mut Self { let $s = self; $b; $s })+
    };
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) struct H(sar::CoreDomainHasher);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl H {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn dom(d: &str) -> Self {
        Self(sar::CoreDomainHasher::new_domain(d.as_bytes()))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn raw(p: &[u8]) -> Self {
        Self(sar::CoreDomainHasher::new_raw(p))
    }
    hm! {
        s;
        u(b: &[u8]) => s.0.update_bytes(b);
        fl(v: B) => s.0.update_bool(v);
        cs(x: &str) => s.0.update_cstr(x.as_bytes());
        lcs(x: &str) => s.0.update_len_prefixed_cstr(x.as_bytes());
        bs(ps: &[&[u8]]) => s.0.update_slices(ps);
        lss(xs: &[&str]) => s.0.update_str_lp_slice(xs);
        lcss(xs: &[&str]) => s.0.update_str_lpc_slice(xs);
        u64s(vs: &[u64]) => s.0.update_u64_slice(vs);
        u64(v: u64) => s.0.update_u64_le(v);
        oh(o: O<&B3>) => dcl::recipe_hash_opt_b3(&mut s.0, o);
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub(crate) fn fin(&self) -> B3 {
        self.0.finalize()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn bytes_eq(a: &[u8], b: &[u8]) -> B {
    if a.len() != b.len() {
        return false;
    }
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= a.len(),
            a.len() == b.len(),
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn check_allowed_keys<V_>(m: &M<String, V_>, ok: &[&str]) -> B {
    let mut found: U = 0;
    let mut i: U = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= ok.len(),
            found <= i,
        decreases ok.len() - i,
    ))]
    while i < ok.len() {
        let mut dup = false;
        let mut j: U = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                j <= i,
                i < ok.len(),
            decreases i - j,
        ))]
        while j < i {
            if bytes_eq(ok[j].as_bytes(), ok[i].as_bytes()) {
                dup = true;
            }
            j = j + 1;
        }
        if !dup && m.contains_key(ok[i]) {
            found = found + 1;
        }
        i = i + 1;
    }
    found == m.len()
}
define_coded_error!(@v RecipeError, core_error);
type R<T = ()> = Result<T, RecipeError>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_blake3_hex64(v: &str, _f: &str) -> R {
    sar::validate_recipe_blake3_hex64(v.as_bytes()).map_err(|e| RecipeError::ke(e.error_code()))
}
pub_tup! {
    @v pub struct RecipeLayerIdentity {
        canonical_ssa_blake3: String,
        contract_id: String,
        abi_id: String,
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl RecipeLayerIdentity {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn new(a: impl Into<String>, b: impl Into<String>, c: impl Into<String>) -> R<Self> {
        let id = Self {
            canonical_ssa_blake3: a.into(),
            contract_id: b.into(),
            abi_id: c.into(),
        };
        id.validate()?;
        Ok(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn validate(&self) -> R {
        let (a, b, c) = self.tup();
        dcl::recipe_validate_layer_identity_bytes(
            a.as_str().as_bytes(),
            b.as_str().as_bytes(),
            c.as_str().as_bytes(),
        )
        .map_err(RecipeError::ke)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_caller_import_compatibility(exp: &str, nc: &RecipeLayerIdentity) -> R {
    let (a, b, c) = nc.tup();
    dcl::recipe_verify_caller_compat_bytes(
        exp.as_bytes(),
        a.as_str().as_bytes(),
        b.as_str().as_bytes(),
        c.as_str().as_bytes(),
    )
    .map_err(RecipeError::ke)
}

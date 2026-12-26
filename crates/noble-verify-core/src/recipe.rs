#![forbid(unsafe_code)]
pub(crate) use crate::option_b_dag::t::pub_codes as pub_err_codes;
use crate::option_b_dag::t::{String, B, B3, O};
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
pub(crate) trait Hi {
    fn hi(&self, h: &mut H);
}
impl Hi for B3 {
    fn hi(&self, h: &mut H) {
        h.u(self);
    }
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
    ($($n:ident $(=> $a:ident)? = $v:expr),* $(,)?) => {
        $(
            pub const $n: &str = $v;
            $(const $a: &str = $n;)?
        )*
    };
}
pub_err_codes!(E_RECIPE_INVALID_DIGEST, E_RECIPE_STALE_CALLER_CONTRACT);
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
        $crate::option_b_dag::t::der_eq! {
            pub struct $n {
                pub code: &'static str,
                pub message: alloc::string::String,
            }
        }
        impl $n {
            #[must_use]
            pub fn new(code: &'static str, m: impl Into<alloc::string::String>) -> Self {
                Self { code, message: m.into() }
            }
        }
        $crate::recipe::err_impl!($n, &'static str);
        $(
            #[inline]
            fn $c(c: &'static str, m: impl Into<alloc::string::String>) -> $n {
                $n::new(c, m)
            }
        )?
    };
    ($n:ident, core_error $(, fn $c:ident)?) => {
        $crate::recipe::define_coded_error!($n $(, fn $c)?);
        impl core::error::Error for $n {}
    };
}
macro_rules! define_kind_error {
    ($e:ident, $k:ident) => {
        $crate::option_b_dag::t::der_eq! {
            pub struct $e {
                pub kind: $k,
                pub code: &'static str,
                pub message: alloc::string::String,
            }
        }
        impl $e {
            pub fn new(kind: $k, m: impl Into<alloc::string::String>) -> Self {
                Self {
                    kind,
                    code: kind.code(),
                    message: m.into(),
                }
            }
        }
        $crate::recipe::err_impl!($e, $k);
        impl core::error::Error for $e {}
    };
}
macro_rules! define_kind_enum {
    ($n:ident { $($v:ident => $c:expr),* $(,)? }) => {
        $crate::option_b_dag::t::der_c! { pub enum $n { $($v),* } }
        $crate::recipe::impl_str_enum!($n, code { $($v => $c),* });
    };
}
macro_rules! impl_str_enum {
    ($n:ident, $m:ident { $($v:ident => $s:expr),* $(,)? }) => {
        impl $n {
            pub const fn $m(self) -> &'static str {
                match self { $(Self::$v => $s),* }
            }
        }
    };
    ($n:ident, $m:ident, parse_opt $p:ident { $($v:ident => $s:expr),* $(,)? }) => {
        $crate::recipe::impl_str_enum!($n, $m { $($v => $s),* });
        impl $n {
            pub fn $p(raw: &str) -> Option<Self> {
                match raw { $($s => Some(Self::$v),)* _ => None }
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
        $crate::recipe::str_enum!(pub enum $n, as_str $(, parse $e, $c, $l)? { $($v => $s),+ });
    };
    (pub enum $n:ident, $m:ident $(, parse $e:ty, $c:expr, $l:literal)? { $($v:ident => $s:literal),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
        pub enum $n { $($v),+ }
        $crate::recipe::impl_str_enum!($n, $m $(, parse_err parse_strict : $e, $c, $l)? { $($v => $s),+ });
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
        impl $(<$lt>)? $ty $(<$lt>)? {
            $($crate::recipe::impl_getters!(@f $k $g $($f)? : $t $(=> $r)?);)*
        }
    };
}
macro_rules! sealed_record {
    ($(#[$m:meta])* pub struct $ty:ident $(<$lt:lifetime>)? { $($k:ident $f:ident : $t:ty $(=> $r:ty)?),* $(,)? }) => {
        $crate::option_b_dag::t::der_eq! { $(#[$m])* pub struct $ty $(<$lt>)? { $($f: $t,)* } }
        $crate::recipe::impl_getters!($ty $(<$lt>)? { $($k $f : $t $(=> $r)?),* });
    };
    ($(#[$m:meta])* pub struct $ty:ident $(<$lt:lifetime>)? ( $($i:tt $k:ident $g:ident : $t:ty $(=> $r:ty)?),* $(,)? )) => {
        $crate::option_b_dag::t::der_eq! { $(#[$m])* pub struct $ty $(<$lt>)? ($($t,)*); }
        impl $(<$lt>)? $ty $(<$lt>)? {
            $($crate::recipe::impl_getters!(@g $k $g $i : $t $(=> $r)?);)*
        }
    };
}
macro_rules! pub_structs {
    ($($(#[$m:meta])* pub struct $ty:ident $(<$lt:lifetime>)? { $($f:ident : $t:ty),* $(,)? })*) => {
        $($crate::option_b_dag::t::der_eq! { $(#[$m])* pub struct $ty $(<$lt>)? { $(pub $f: $t,)* } })*
    };
}
macro_rules! pub_tup {
    ($($(#[$m:meta])* pub struct $ty:ident $(<$lt:lifetime>)? { $($f:ident : $t:ty),* $(,)? })*) => {
        $(
            $crate::recipe::pub_structs! { $(#[$m])* pub struct $ty $(<$lt>)? { $($f: $t,)* } }
            impl $(<$lt>)? $ty $(<$lt>)? {
                pub(crate) fn tup(&self) -> ($(&$t,)*) {
                    let Self { $($f,)* } = self;
                    ($($f,)*)
                }
            }
        )*
    };
}
macro_rules! delegate_getters {
    (@one const $s:tt $m:ident : $r:ty) => { pub const fn $m(&self) -> $r { self.$s.$m() } };
    (@one fn $s:tt $m:ident : $r:ty) => { pub fn $m(&self) -> $r { self.$s.$m() } };
    (@one copy $s:tt $m:ident => $f:tt : $r:ty) => { pub const fn $m(&self) -> $r { self.$s.$f } };
    (@one copy $s:tt $f:ident : $r:ty) => { pub const fn $f(&self) -> $r { self.$s.$f } };
    (@one cref $s:tt $f:ident : $r:ty) => { pub const fn $f(&self) -> &$r { &self.$s.$f } };
    ($ty:ident $(<$lt:lifetime>)? => $sub:tt { $($k:ident $m:ident $(=> $f:tt)? : $r:ty),* $(,)? }) => {
        impl $(<$lt>)? $ty $(<$lt>)? {
            $($crate::recipe::delegate_getters!(@one $k $sub $m $(=> $f)? : $r);)*
        }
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
    err_impl, impl_getters, impl_str_enum, pub_strs, pub_structs, pub_tup, sealed_record, str_enum,
};
macro_rules! hm {
    ($s:ident; $($f:ident ($($a:ident : $t:ty),*) => $b:expr);+ $(;)?) => {
        $(pub(crate) fn $f(&mut self $(, $a: $t)*) -> &mut Self { let $s = self; $b; $s })+
    };
}
pub(crate) struct H(blake3::Hasher);
impl H {
    pub(crate) fn dom(d: &str) -> Self {
        Self(hash_domain(d))
    }
    pub(crate) fn raw(p: &[u8]) -> Self {
        let mut h = Self(blake3::Hasher::new());
        h.u(p);
        h
    }
    hm! {
        s;
        u(b: &[u8]) => s.0.update(b);
        b(b: u8) => s.0.update(&[b]);
        fl(v: B) => s.0.update(&[u8::from(v)]);
        ls(x: &str) => hash_len_str(&mut s.0, x);
        bs(ps: &[&[u8]]) => hash_slices(&mut s.0, ps);
        css(xs: &[&str]) => for x in xs { hash_cstr(&mut s.0, x); };
        u64s(vs: &[u64]) => for &v in vs { s.u64(v); };
        u32(v: u32) => s.0.update(&v.to_le_bytes());
        u64(v: u64) => s.0.update(&v.to_le_bytes());
        hi(x: &dyn Hi) => x.hi(s);
        hl(l: &str, x: &dyn Hi) => { s.ls(l).hi(x); };
        opt32(o: O<&B3>) => { s.oh(o); };
    }
    pub(crate) fn oh<T: Hi>(&mut self, o: O<&T>) -> &mut Self {
        self.opt(o, |h, x| x.hi(h))
    }
    pub(crate) fn opt<T>(&mut self, o: O<&T>, f: impl FnOnce(&mut Self, &T)) -> &mut Self {
        if let Some(v) = o {
            self.b(1);
            f(self, v);
            self
        } else {
            self.b(0)
        }
    }
    pub(crate) fn list<T>(&mut self, xs: &[T], mut f: impl FnMut(&mut Self, &T)) -> &mut Self {
        self.u64(xs.len() as u64);
        for x in xs {
            f(self, x);
        }
        self
    }
    pub(crate) fn fin(&self) -> B3 {
        self.0.finalize().into()
    }
}
pub(crate) fn nz32(x: &B3) -> B {
    *x != [0u8; 32]
}
pub(crate) fn blake3_bytes(d: &[u8]) -> B3 {
    blake3_slices(&[d])
}
pub(crate) fn blake3_slices(p: &[&[u8]]) -> B3 {
    H::raw(&[]).bs(p).fin()
}
pub(crate) fn hash_domain(d: &str) -> blake3::Hasher {
    let mut h = blake3::Hasher::new();
    hash_cstr(&mut h, d);
    h
}
macro_rules! fwd_hash {
    ($($f:ident ($h:ident, $v:ident : $t:ty) => $b:expr),+ $(,)?) => {
        $(pub(crate) fn $f($h: &mut blake3::Hasher, $v: $t) { $b })+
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
    ks: impl IntoIterator<Item = K>,
    ok: &[&str],
    err: impl Fn(&str) -> E,
) -> Result<(), E> {
    for k in ks {
        let s = k.as_ref();
        ensure!(ok.contains(&s), err(s));
    }
    Ok(())
}
fn is_id(s: &str, p: fn(&u8) -> B) -> B {
    !s.is_empty() && s.as_bytes().iter().all(p)
}
pub(crate) fn is_ascii_graphic_ident(s: &str) -> B {
    is_id(s, u8::is_ascii_graphic)
}
pub(crate) fn is_ascii_alnum_us(s: &str) -> B {
    is_id(s, |b| b.is_ascii_alphanumeric() || *b == b'_')
}
define_coded_error!(RecipeError, core_error);
type R<T = ()> = Result<T, RecipeError>;
pub fn validate_blake3_hex64(v: &str, _f: &str) -> R {
    ck!(
        v.len() == 64 && v.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        E_RECIPE_INVALID_DIGEST
    );
    Ok(())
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
        [a, b, c]
            .into_iter()
            .try_for_each(|v| validate_blake3_hex64(v, ""))
    }
}
pub fn verify_caller_import_compatibility(exp: &str, nc: &RecipeLayerIdentity) -> R {
    validate_blake3_hex64(exp, "")?;
    nc.validate()?;
    ck!(exp == nc.contract_id, E_RECIPE_STALE_CALLER_CONTRACT);
    Ok(())
}

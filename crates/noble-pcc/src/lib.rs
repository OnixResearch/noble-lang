#![forbid(unsafe_code)]
macro_rules! pub_codes { ($($n:ident),* $(,)?) => { $(pub const $n: &str = stringify!($n);)* }; }
macro_rules! ecodes { ($($a:ident = $c:ident),+ $(,)?) => { $(pub const $c: &str = stringify!($c); const $a: &str = $c;)+ }; }
macro_rules! ensure_err {
    ($c:expr, $e:expr) => {
        if !($c) {
            return Err($e);
        }
    };
}
macro_rules! ensure_dn {
    ($c:expr, $k:expr, $($a:tt)+) => { if !($c) { return Err(crate::release::dn($k, format!($($a)+))); } };
}
macro_rules! ta { ($($a:ident = $t:ty),+ $(,)?) => { $(type $a = $t;)+ }; }
macro_rules! cs { ($v:vis $($n:ident = $x:expr),+ $(,)?) => { $($v const $n: &str = $x;)+ }; }
macro_rules! st {
    ($(#[$m:meta])* $v:vis $n:ident $(<$l:lifetime>)? { $($fv:vis $($f:ident),+ : $t:ty;)+ }) => {
        $(#[$m])* $v struct $n $(<$l>)? { $($($fv $f: $t,)+)+ }
    };
}
pub(crate) fn pcc_err(code: &'static str, msg: impl Into<String>) -> pcc_elf::PccElfError {
    pcc_elf::PccElfError::new(code, msg)
}
pub(crate) struct HashBuf(pub(crate) blake3::Hasher);
impl HashBuf {
    pub(crate) fn new(d: &str) -> Self {
        let mut h = Self(blake3::Hasher::new());
        h.cstr(d);
        h
    }
    pub(crate) fn raw(&mut self, b: &[u8]) {
        self.0.update(b);
    }
    pub(crate) fn u64(&mut self, v: u64) {
        self.raw(&v.to_le_bytes());
    }
    pub(crate) fn cstr(&mut self, s: &str) {
        self.raw(s.as_bytes());
        self.raw(&[0]);
    }
    pub(crate) fn lstr(&mut self, s: &str) {
        self.u64(s.len() as u64);
        self.raw(s.as_bytes());
    }
    pub(crate) fn lstr0(&mut self, s: &str) {
        self.lstr(s);
        self.raw(&[0]);
    }
    pub(crate) fn opt_str(&mut self, o: Option<&str>, nul: bool) {
        if let Some(s) = o {
            self.raw(&[1]);
            self.lstr(s);
            if nul {
                self.raw(&[0]);
            }
        } else {
            self.raw(&[0]);
        }
    }
    pub(crate) fn strs(&mut self, xs: &[String], nul: bool) {
        self.u64(xs.len() as u64);
        for s in xs {
            self.lstr(s);
            if nul {
                self.raw(&[0]);
            }
        }
    }
    pub(crate) fn kv_map<V: AsRef<[u8]>>(
        &mut self,
        m: &std::collections::BTreeMap<String, V>,
        z: bool,
    ) {
        for (k, v) in m {
            self.cstr(k);
            self.raw(v.as_ref());
            if z {
                self.raw(&[0]);
            }
        }
    }
    pub(crate) fn bytes(self) -> [u8; 32] {
        *self.0.finalize().as_bytes()
    }
    pub(crate) fn hex(self) -> String {
        self.0.finalize().to_hex().to_string()
    }
}
macro_rules! getters {
    ($k:ident [$($n:ident $(=> $f:tt $(.$g:tt)?)?),+]: $t:ty; $($r:tt)*) => { $(getters!(@1 $k $n $(=> $f $(.$g)?)?: $t);)+ getters!($($r)*); };
    (str [$($n:ident $(=> $f:tt $(.$g:tt)?)?),+]; $($r:tt)*) => { $(getters!(@1 str $n $(=> $f $(.$g)?)?: &str);)+ getters!($($r)*); };
    (opt_str [$($n:ident $(=> $f:tt $(.$g:tt)?)?),+]; $($r:tt)*) => { $(getters!(@1 opt_str $n $(=> $f $(.$g)?)?: &str);)+ getters!($($r)*); };
    ($k:ident $n:ident $(=> $f:tt $(.$g:tt)?)? : $t:ty; $($r:tt)*) => { getters!(@1 $k $n $(=> $f $(.$g)?)?: $t); getters!($($r)*); };
    () => {};
    (@1 $k:ident $n:ident : $t:ty) => { getters!(@1 $k $n => $n: $t); };
    (@1 copy $n:ident => $f:tt $(.$g:tt)? : $t:ty) => { pub const fn $n(&self) -> $t { self.$f $(.$g)? } };
    (@1 cref $n:ident => $f:tt $(.$g:tt)? : $t:ty) => { pub const fn $n(&self) -> &$t { &self.$f $(.$g)? } };
    (@1 ref $n:ident => $f:tt $(.$g:tt)? : $t:ty) => { pub fn $n(&self) -> &$t { &self.$f $(.$g)? } };
    (@1 str $n:ident => $f:tt $(.$g:tt)? : $t:ty) => { pub fn $n(&self) -> &str { &self.$f $(.$g)? } };
    (@1 opt_str $n:ident => $f:tt $(.$g:tt)? : $t:ty) => { pub fn $n(&self) -> Option<&str> { self.$f $(.$g)?.as_deref() } };
    (@1 slice $n:ident => $f:tt $(.$g:tt)? : $t:ty) => { pub fn $n(&self) -> &[$t] { &self.$f $(.$g)? } };
}
macro_rules! define_string_error {
    ($name:ident) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $name {
            pub code: String,
            pub message: String,
        }
        impl $name {
            pub fn new(code: &'static str, msg: impl Into<String>) -> Self {
                Self {
                    code: code.into(),
                    message: msg.into(),
                }
            }
        }
        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(f, "{}: {}", self.code, self.message)
            }
        }
        impl std::error::Error for $name {}
    };
}
pub(crate) use define_string_error;
pub mod claim_registry;
pub mod cli;
pub mod loader_image;
pub mod pcc_elf;
pub mod pcc_report;
pub mod pqc_lms;
pub mod release;
pub mod strict_json;

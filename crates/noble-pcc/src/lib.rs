#![forbid(unsafe_code)]
macro_rules! pub_codes {
    ($($n:ident),* $(,)?) => {
        $(pub const $n: &str = stringify!($n);)*
    };
}
macro_rules! ensure_err {
    ($cond:expr, $err:expr) => {
        if !($cond) {
            return Err($err);
        }
    };
}
macro_rules! ensure_dn {
    ($cond:expr, $code:expr, $($arg:tt)+) => {
        if !($cond) {
            return Err(crate::release::dn($code, format!($($arg)+)));
        }
    };
}
pub(crate) fn pcc_err(code: &'static str, msg: impl Into<String>) -> pcc_elf::PccElfError {
    pcc_elf::PccElfError::new(code, msg)
}
pub(crate) struct HashBuf(pub(crate) blake3::Hasher);
impl HashBuf {
    pub(crate) fn new(domain: &str) -> Self {
        let mut h = Self(blake3::Hasher::new());
        h.cstr(domain);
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
        match o {
            Some(s) => {
                self.raw(&[1]);
                if nul {
                    self.lstr0(s);
                } else {
                    self.lstr(s);
                }
            }
            None => self.raw(&[0]),
        }
    }
    pub(crate) fn strs(&mut self, xs: &[String], nul: bool) {
        self.u64(xs.len() as u64);
        for s in xs {
            if nul {
                self.lstr0(s);
            } else {
                self.lstr(s);
            }
        }
    }
    pub(crate) fn kv_map<V: AsRef<[u8]>>(
        &mut self,
        m: &std::collections::BTreeMap<String, V>,
        val_nul: bool,
    ) {
        for (k, v) in m {
            self.cstr(k);
            self.raw(v.as_ref());
            if val_nul {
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
    ($($k:ident $n:ident $(=> $f:ident)? : $t:ty);* $(;)?) => {
        $( getters!(@1 $k $n $(=> $f)? : $t); )*
    };
    (@1 copy $n:ident : $t:ty) => {
        pub const fn $n(&self) -> $t {
            self.$n
        }
    };
    (@1 cref $n:ident : $t:ty) => {
        pub const fn $n(&self) -> &$t {
            &self.$n
        }
    };
    (@1 ref $n:ident : $t:ty) => {
        pub fn $n(&self) -> &$t {
            &self.$n
        }
    };
    (@1 ref $n:ident => $f:ident : $t:ty) => {
        pub fn $n(&self) -> &$t {
            &self.$f
        }
    };
    (@1 str $n:ident : $t:ty) => {
        pub fn $n(&self) -> &str {
            &self.$n
        }
    };
    (@1 str $n:ident => $f:ident : $t:ty) => {
        pub fn $n(&self) -> &str {
            &self.$f
        }
    };
    (@1 opt_str $n:ident : $t:ty) => {
        pub fn $n(&self) -> Option<&str> {
            self.$n.as_deref()
        }
    };
    (@1 slice $n:ident : $t:ty) => {
        pub fn $n(&self) -> &[$t] {
            &self.$n
        }
    };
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

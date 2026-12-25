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

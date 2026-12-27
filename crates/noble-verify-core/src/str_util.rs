use alloc::{borrow::ToOwned, string::String, vec::Vec};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res <= a && res <= b))]
pub const fn min_usize(a: usize, b: usize) -> usize {
    if a <= b {
        a
    } else {
        b
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn decode_utf8_prefix_or(b: &[u8], n: usize, fallback: &str) -> String {
    let end = if n <= b.len() { n } else { b.len() };
    match crate::option_b_dag::decode_utf8_string(&b[0..end]) {
        Some(v) => v,
        None => fallback.to_owned(),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn opt_str_ref<'a>(v: &'a Option<String>) -> Option<&'a str> {
    match v {
        Some(s) => Some(s.as_str()),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn try_str_slice_sub<'a>(s: &'a str, a: usize, b: usize) -> Option<&'a str> {
    if a <= b && b <= s.len() && s.is_char_boundary(a) && s.is_char_boundary(b) {
        let (_, tail) = s.split_at(a);
        let len = b - a;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return Some(mid);
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn str_slice_sub<'a>(s: &'a str, a: usize, b: usize) -> &'a str {
    match try_str_slice_sub(s, a, b) {
        Some(mid) => mid,
        None => "",
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn trim_ascii<'a>(s: &'a str) -> &'a str {
    let b = s.as_bytes();
    let mut lo: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= b@.len(), decreases b@.len() - lo))]
    while lo < b.len() && (b[lo] == 0x20u8 || b[lo] == 0x09u8 || b[lo] == 0x0Au8 || b[lo] == 0x0Du8)
    {
        lo = lo + 1;
    }
    let mut hi = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= hi <= b@.len(), decreases hi - lo))]
    while hi > lo
        && (b[hi - 1] == 0x20u8
            || b[hi - 1] == 0x09u8
            || b[hi - 1] == 0x0Au8
            || b[hi - 1] == 0x0Du8)
    {
        hi = hi - 1;
    }
    str_slice_sub(s, lo, hi)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn str_slice_eq(a: &[String], b: &[String]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= a@.len(), a@.len() == b@.len(), decreases a@.len() - i))]
    while i < a.len() {
        if a[i].as_str() != b[i].as_str() {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn opt_str_bytes<'a>(o: &'a Option<String>) -> Option<&'a [u8]> {
    match o {
        Some(s) => Some(s.as_str().as_bytes()),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn str_vec_bytes<'a>(xs: &'a [String]) -> Vec<&'a [u8]> {
    let mut out: Vec<&'a [u8]> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= xs@.len(), decreases xs@.len() - i))]
    while i < xs.len() {
        out.push(xs[i].as_str().as_bytes());
        i = i + 1;
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait StrKeyed: Sized {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn str_key(&self) -> &str;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dup_item(&self) -> Self;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StrKeyed for String {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn str_key(&self) -> &str {
        self.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dup_item(&self) -> Self {
        self.clone()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl StrKeyed for (String, String) {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn str_key(&self) -> &str {
        self.0.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn dup_item(&self) -> Self {
        (self.0.clone(), self.1.clone())
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn sort_by_str_key<T: StrKeyed>(xs: &mut Vec<T>) {
    let mut si: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant si <= xs@.len() || xs@.len() == 0,
        decreases if xs@.len() > si { xs@.len() - si } else { 0 },
    ))]
    while si < xs.len() {
        #[cfg(verus_keep_ghost)]
        let n_before = xs.len();
        let item = xs[si].dup_item();
        let mut sj = si;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant sj <= si < xs@.len(), xs@.len() == n_before,
            decreases sj,
        ))]
        while sj > 0 && item.str_key().as_bytes() < xs[sj - 1].str_key().as_bytes() {
            let prev = xs[sj - 1].dup_item();
            xs[sj] = prev;
            sj = sj - 1;
        }
        xs[sj] = item;
        si = si + 1;
    }
}

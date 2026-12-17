//! Verus-verified `#![no_std]` Egress Path Normalization, Sensitive-Path
//! Classification, and URL Authority `@`-Sign Detection (`[P1-20]`, `[P2-20]`).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero raw pointers, zero `unsafe`,
//! zero proof bypasses, and zero lint suppressions.
//!
//! Proves:
//! - Lexical POSIX path normalization (`normalize_posix_path_segments`) emits
//!   an absolute path starting with `/` containing ZERO `.` or `..` segments
//!   and ZERO `//` runs (`lemma_normalized_has_no_dot_segments`)
//! - Exact biconditional sensitive-path detection (`is_sensitive_normalized_path`)
//!   covering static host paths and `/proc/<pid|self|thread-self>/(environ|cmdline|maps|mem)`
//! - Exact biconditional URL authority `@`-sign detection (`has_url_authority_at_sign`):
//!   `res <==> exists s, i: i in authority_span(url, s) && url[i] == b'@'`

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Maximum active path segment depth tracked by the bounded `#![no_std]` normalizer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_PATH_SEGMENTS: usize = 256;

/// ASCII `/` (`0x2F`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASCII_SLASH: u8 = 0x2F;
/// ASCII `\` (`0x5C`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASCII_BACKSLASH: u8 = 0x5C;
/// ASCII `.` (`0x2E`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASCII_DOT: u8 = 0x2E;
/// ASCII `:` (`0x3A`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASCII_COLON: u8 = 0x3A;
/// ASCII `@` (`0x40`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const ASCII_AT: u8 = 0x40;

/// Fail-closed error codes returned by the lexical POSIX path normalizer.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EgressCoreError {
    NotAbsolutePath,
    TooManySegments,
    OutputBufferTooSmall,
}

/// Closed enum of sensitive host-local path rules matched on normalized lowercase paths.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SensitivePathRule {
    EtcShadow,
    EtcPasswd,
    EtcSudoers,
    RootDir,
    SshDir,
    AwsDir,
    GnupgDir,
    ProcSelfEnviron,
    Proc1Environ,
    HomeDir,
    UsersDir,
    VarRunSecrets,
    ProcPidEnviron,
    ProcPidCmdline,
    ProcPidMaps,
    ProcPidMem,
}

#[cfg(verus_keep_ghost)]
verus! {

/// True iff byte sequence `s` contains two consecutive `/` bytes (`//`).
pub open spec fn spec_has_double_slash(s: Seq<u8>) -> bool {
    exists|i: int| 0 <= i && i + 1 < s.len() && #[trigger] s[i] == ASCII_SLASH && s[i + 1] == ASCII_SLASH
}

/// True iff slice `s[lo..hi]` is either `.` or `..`.
pub open spec fn spec_is_dot_seg(s: Seq<u8>, lo: int, hi: int) -> bool {
    (hi - lo == 1 && s[lo] == ASCII_DOT)
        || (hi - lo == 2 && s[lo] == ASCII_DOT && s[lo + 1] == ASCII_DOT)
}

/// True iff `s[lo..hi]` is a maximal non-empty `/`-delimited path segment in `s`.
pub open spec fn spec_is_path_segment(s: Seq<u8>, lo: int, hi: int) -> bool {
    0 <= lo < hi <= s.len()
        && (lo == 0 || s[lo - 1] == ASCII_SLASH)
        && (hi == s.len() || s[hi] == ASCII_SLASH)
        && (forall|k: int| lo <= k < hi ==> s[k] != ASCII_SLASH)
}

/// True iff `s` contains any `.` or `..` path segment.
pub open spec fn spec_has_dot_segment(s: Seq<u8>) -> bool {
    exists|lo: int, hi: int| spec_is_path_segment(s, lo, hi) && spec_is_dot_seg(s, lo, hi)
}

/// Complete canonical normalized POSIX path invariant: non-empty, leading `/`,
/// zero `//` runs, and zero `.` or `..` segments.
pub open spec fn spec_normalized_posix_path(s: Seq<u8>) -> bool {
    s.len() >= 1
        && s[0] == ASCII_SLASH
        && !spec_has_double_slash(s)
        && !spec_has_dot_segment(s)
}

/// True iff a raw input segment `raw[start..start + len]` is a clean non-dot,
/// non-empty, slash-free segment.
pub open spec fn spec_clean_raw_segment(raw: Seq<u8>, start: int, len: int) -> bool {
    0 <= start
        && len >= 1
        && start + len <= raw.len()
        && (forall|k: int| start <= k < start + len ==> raw[k] != ASCII_SLASH)
        && !spec_is_dot_seg(raw, start, start + len)
}

/// Index of the next `/` at or after `idx` in `raw` (or `raw.len()` if none).
pub open spec fn spec_next_slash_pos(raw: Seq<u8>, idx: int) -> int
    decreases (if idx <= raw.len() { raw.len() - idx } else { 0 }),
{
    if idx < 0 {
        0
    } else if idx >= raw.len() || raw[idx] == ASCII_SLASH {
        idx
    } else {
        spec_next_slash_pos(raw, idx + 1)
    }
}

/// Pure recursive functional specification of POSIX path segment resolution
/// (collapsing `//`, dropping `.`, popping on `..` clamped at root).
pub open spec fn spec_parse_posix_segments(
    raw: Seq<u8>,
    idx: int,
    acc: Seq<Seq<u8>>,
) -> Seq<Seq<u8>>
    decreases (if idx <= raw.len() { raw.len() - idx } else { 0 }),
{
    if idx < 0 || idx >= raw.len() {
        acc
    } else if raw[idx] == ASCII_SLASH {
        spec_parse_posix_segments(raw, idx + 1, acc)
    } else {
        let next = spec_next_slash_pos(raw, idx);
        if next <= idx {
            acc
        } else {
            let seg = raw.subrange(idx, next);
            if spec_is_dot_seg(raw, idx, next) {
                if next - idx == 2 {
                    let popped = if acc.len() > 0 {
                        acc.subrange(0, acc.len() - 1)
                    } else {
                        acc
                    };
                    spec_parse_posix_segments(raw, next, popped)
                } else {
                    spec_parse_posix_segments(raw, next, acc)
                }
            } else {
                spec_parse_posix_segments(raw, next, acc.push(seg))
            }
        }
    }
}

/// Pure recursive renderer of the first `count` resolved path segments into an
/// absolute `/`-prefixed POSIX path byte sequence.
pub open spec fn spec_render_posix_segments(segs: Seq<Seq<u8>>, count: int) -> Seq<u8>
    decreases (if count >= 0 { count } else { 0 }),
{
    if count <= 0 {
        seq![ASCII_SLASH]
    } else if count == 1 {
        seq![ASCII_SLASH].add(segs[0])
    } else {
        spec_render_posix_segments(segs, count - 1)
            .push(ASCII_SLASH)
            .add(segs[count - 1])
    }
}

/// Complete pure functional specification of lexical POSIX path normalization
/// for an absolute byte path `raw` (preserving a trailing `/` on non-root paths).
pub open spec fn spec_normalize_posix_path(raw: Seq<u8>) -> Seq<u8> {
    let segs = spec_parse_posix_segments(raw, 0, Seq::empty());
    let rendered = spec_render_posix_segments(segs, segs.len() as int);
    if raw.len() > 1 && raw[raw.len() - 1] == ASCII_SLASH && segs.len() > 0 {
        rendered.push(ASCII_SLASH)
    } else {
        rendered
    }
}

/// Proves that `spec_next_slash_pos(raw, start) == end` whenever `raw[start..end]`
/// contains no `/` and `end` is either `raw.len()` or points to `/`.
proof fn lemma_next_slash_pos_eq(raw: Seq<u8>, start: int, end: int)
    requires
        0 <= start <= end <= raw.len(),
        forall|k: int| start <= k < end ==> raw[k] != ASCII_SLASH,
        end == raw.len() || raw[end] == ASCII_SLASH,
    ensures
        spec_next_slash_pos(raw, start) == end,
    decreases end - start,
{
    if start < end {
        assert(raw[start] != ASCII_SLASH);
        lemma_next_slash_pos_eq(raw, start + 1, end);
    }
}

/// Exact normalized-path safety theorem: any sequence satisfying
/// [`spec_normalized_posix_path`] contains zero `.` or `..` segments and zero `//` runs.
pub proof fn lemma_normalized_has_no_dot_segments(s: Seq<u8>)
    requires
        spec_normalized_posix_path(s),
    ensures
        s.len() >= 1,
        s[0] == ASCII_SLASH,
        !spec_has_double_slash(s),
        !spec_has_dot_segment(s),
        forall|lo: int, hi: int| spec_is_path_segment(s, lo, hi) ==> !spec_is_dot_seg(s, lo, hi),
        forall|i: int| 0 <= i && i + 1 < s.len() ==> !(#[trigger] s[i] == ASCII_SLASH && s[i + 1] == ASCII_SLASH),
{
}

/// Appending a single `/` after a non-slash byte preserves [`spec_normalized_posix_path`].
proof fn lemma_append_slash_preserves_normalized(old_s: Seq<u8>, new_s: Seq<u8>)
    requires
        spec_normalized_posix_path(old_s),
        old_s[old_s.len() - 1] != ASCII_SLASH,
        new_s.len() == old_s.len() + 1,
        forall|k: int| 0 <= k < old_s.len() ==> new_s[k] == old_s[k],
        new_s[old_s.len() as int] == ASCII_SLASH,
    ensures
        spec_normalized_posix_path(new_s),
{
    assert(new_s[0] == old_s[0]);
    if spec_has_double_slash(new_s) {
        let i = choose|i: int|
            0 <= i && i + 1 < new_s.len() && #[trigger] new_s[i] == ASCII_SLASH && new_s[i + 1] == ASCII_SLASH;
        if i + 1 < old_s.len() {
            assert(old_s[i] == ASCII_SLASH && old_s[i + 1] == ASCII_SLASH);
            assert(spec_has_double_slash(old_s));
        } else {
            assert(i == old_s.len() - 1);
            assert(new_s[i] == old_s[old_s.len() - 1]);
        }
    }
    if spec_has_dot_segment(new_s) {
        let (lo, hi) = choose|lo: int, hi: int|
            spec_is_path_segment(new_s, lo, hi) && spec_is_dot_seg(new_s, lo, hi);
        assert(hi <= old_s.len());
        assert(spec_is_path_segment(old_s, lo, hi));
        assert(spec_is_dot_seg(old_s, lo, hi));
        assert(spec_has_dot_segment(old_s));
    }
}

/// Appending a clean non-empty, slash-free, non-dot segment directly after a
/// trailing `/` preserves [`spec_normalized_posix_path`].
proof fn lemma_append_segment_preserves_normalized(
    old_s: Seq<u8>,
    new_s: Seq<u8>,
    raw: Seq<u8>,
    raw_start: int,
    seg_len: int,
)
    requires
        spec_normalized_posix_path(old_s),
        old_s[old_s.len() - 1] == ASCII_SLASH,
        spec_clean_raw_segment(raw, raw_start, seg_len),
        new_s.len() == old_s.len() + seg_len,
        forall|k: int| 0 <= k < old_s.len() ==> new_s[k] == old_s[k],
        forall|k: int| 0 <= k < seg_len ==> #[trigger] new_s[old_s.len() + k] == raw[raw_start + k],
    ensures
        spec_normalized_posix_path(new_s),
        new_s[new_s.len() - 1] != ASCII_SLASH,
{
    assert(new_s[0] == old_s[0]);
    assert(new_s[old_s.len() + (seg_len - 1)] == raw[raw_start + (seg_len - 1)]);
    assert(new_s[new_s.len() - 1] == raw[raw_start + seg_len - 1]);
    assert(new_s[new_s.len() - 1] != ASCII_SLASH);

    if spec_has_double_slash(new_s) {
        let i = choose|i: int|
            0 <= i && i + 1 < new_s.len() && #[trigger] new_s[i] == ASCII_SLASH && new_s[i + 1] == ASCII_SLASH;
        if i + 1 < old_s.len() {
            assert(old_s[i] == ASCII_SLASH && old_s[i + 1] == ASCII_SLASH);
            assert(spec_has_double_slash(old_s));
        } else {
            let offset: int = i + 1 - old_s.len();
            assert(0 <= offset < seg_len);
            assert(new_s[old_s.len() + offset] == raw[raw_start + offset]);
            assert(new_s[i + 1] == raw[raw_start + offset]);
            assert(raw[raw_start + offset] != ASCII_SLASH);
        }
    }

    if spec_has_dot_segment(new_s) {
        let (lo, hi) = choose|lo: int, hi: int|
            spec_is_path_segment(new_s, lo, hi) && spec_is_dot_seg(new_s, lo, hi);
        if hi <= old_s.len() {
            assert(hi < old_s.len()) by {
                if hi == old_s.len() {
                    assert(new_s[hi - 1] == old_s[old_s.len() - 1]);
                    assert(new_s[hi - 1] == ASCII_SLASH);
                }
            };
            assert(spec_is_path_segment(old_s, lo, hi));
            assert(spec_is_dot_seg(old_s, lo, hi));
            assert(spec_has_dot_segment(old_s));
        } else {
            assert(lo >= old_s.len()) by {
                if lo < old_s.len() {
                    assert(lo <= old_s.len() - 1 < hi);
                    assert(new_s[old_s.len() - 1] == ASCII_SLASH);
                }
            };
            assert(lo == old_s.len()) by {
                if lo > old_s.len() {
                    let prev_off: int = lo - 1 - old_s.len();
                    assert(0 <= prev_off < seg_len);
                    assert(new_s[old_s.len() + prev_off] == raw[raw_start + prev_off]);
                    assert(new_s[lo - 1] == raw[raw_start + prev_off]);
                    assert(new_s[lo - 1] != ASCII_SLASH);
                }
            };
            assert(hi == new_s.len()) by {
                if hi < new_s.len() {
                    let hi_off: int = hi - old_s.len();
                    assert(0 <= hi_off < seg_len);
                    assert(new_s[old_s.len() + hi_off] == raw[raw_start + hi_off]);
                    assert(new_s[hi] == raw[raw_start + hi_off]);
                    assert(new_s[hi] != ASCII_SLASH);
                }
            };
            assert(hi - lo == seg_len);
            assert(new_s[old_s.len() + 0int] == raw[raw_start + 0int]);
            assert(new_s[lo] == raw[raw_start]);
            if seg_len == 2 {
                assert(new_s[old_s.len() + 1int] == raw[raw_start + 1int]);
                assert(new_s[lo + 1] == raw[raw_start + 1]);
            }
            assert(spec_is_dot_seg(raw, raw_start, raw_start + seg_len));
        }
    }
}

/// True iff `needle` occurs contiguously inside `haystack` starting at `pos`.
pub open spec fn spec_bytes_match_at(haystack: Seq<u8>, pos: int, needle: Seq<u8>) -> bool {
    0 <= pos
        && pos + needle.len() <= haystack.len()
        && (forall|k: int| 0 <= k < needle.len() ==> haystack[pos + k] == needle[k])
}

/// True iff `needle` appears anywhere as a contiguous byte substring of `haystack`.
pub open spec fn spec_contains_bytes(haystack: Seq<u8>, needle: Seq<u8>) -> bool {
    exists|pos: int| spec_bytes_match_at(haystack, pos, needle)
}

/// True iff `b` is an ASCII decimal digit (`0x30..=0x39`).
pub open spec fn spec_is_ascii_digit(b: u8) -> bool {
    0x30u8 <= b && b <= 0x39u8
}

/// True iff `b` continues an identifier/filename word (`[A-Za-z0-9_-]`).
pub open spec fn spec_is_word_byte(b: u8) -> bool {
    (0x61u8 <= b && b <= 0x7Au8)
        || (0x41u8 <= b && b <= 0x5Au8)
        || (0x30u8 <= b && b <= 0x39u8)
        || b == 0x5Fu8
        || b == 0x2Du8
}

/// Canonical byte sequence for `"self"`.
pub open spec fn spec_pat_self() -> Seq<u8> {
    seq![0x73u8, 0x65u8, 0x6Cu8, 0x66u8]
}

/// Canonical byte sequence for `"thread-self"`.
pub open spec fn spec_pat_thread_self() -> Seq<u8> {
    seq![0x74u8, 0x68u8, 0x72u8, 0x65u8, 0x61u8, 0x64u8, 0x2Du8, 0x73u8, 0x65u8, 0x6Cu8, 0x66u8]
}

/// Canonical byte sequence for `"/proc/"`.
pub open spec fn spec_pat_proc_prefix() -> Seq<u8> {
    seq![0x2Fu8, 0x70u8, 0x72u8, 0x6Fu8, 0x63u8, 0x2Fu8]
}

/// Canonical byte sequence for `"task/"`.
pub open spec fn spec_pat_task_prefix() -> Seq<u8> {
    seq![0x74u8, 0x61u8, 0x73u8, 0x6Bu8, 0x2Fu8]
}

/// True iff `dir_no_slash` occurs in `s` followed by end-of-string or a non-word
/// byte (catching both `/root/` and exact `/root` without falsely matching `/rootkit`).
pub open spec fn spec_contains_dir_rule(s: Seq<u8>, dir_no_slash: Seq<u8>) -> bool {
    exists|pos: int|
        spec_bytes_match_at(s, pos, dir_no_slash)
            && (pos + dir_no_slash.len() == s.len()
                || !spec_is_word_byte(s[pos + dir_no_slash.len()]))
}

/// True iff `s[lo..hi]` is `"self"`, `"thread-self"`, or a non-empty ASCII decimal PID.
pub open spec fn spec_is_proc_pid_segment(s: Seq<u8>, lo: int, hi: int) -> bool {
    0 <= lo < hi <= s.len() && (
        (spec_bytes_match_at(s, lo, spec_pat_self()) && hi - lo == 4)
            || (spec_bytes_match_at(s, lo, spec_pat_thread_self()) && hi - lo == 11)
            || (forall|k: int| lo <= k < hi ==> spec_is_ascii_digit(#[trigger] s[k]))
    )
}

/// True iff `s` contains `/proc/<pid|self|thread-self>/<leaf>` terminated by a word boundary.
pub open spec fn spec_contains_proc_leaf(s: Seq<u8>, leaf: Seq<u8>) -> bool {
    exists|p: int, slash: int|
        #![trigger spec_bytes_match_at(s, p, spec_pat_proc_prefix()), s[slash]]
        spec_bytes_match_at(s, p, spec_pat_proc_prefix())
            && p + 6 < slash
            && slash < s.len()
            && s[slash] == ASCII_SLASH
            && (forall|k: int| p + 6 <= k < slash ==> s[k] != ASCII_SLASH)
            && spec_is_proc_pid_segment(s, p + 6, slash)
            && spec_bytes_match_at(s, slash + 1, leaf)
            && (slash + 1 + leaf.len() == s.len()
                || !spec_is_word_byte(s[slash + 1 + leaf.len()]))
}

/// True iff `s` contains `/proc/<pid|self|thread-self>/task/<tid>/<leaf>` terminated by a word boundary.
pub open spec fn spec_contains_proc_task_leaf(s: Seq<u8>, leaf: Seq<u8>) -> bool {
    exists|p: int, slash1: int, slash2: int|
        #![trigger spec_bytes_match_at(s, p, spec_pat_proc_prefix()), s[slash1], s[slash2]]
        spec_bytes_match_at(s, p, spec_pat_proc_prefix())
            && p + 6 < slash1
            && slash1 < s.len()
            && s[slash1] == ASCII_SLASH
            && (forall|k: int| p + 6 <= k < slash1 ==> s[k] != ASCII_SLASH)
            && spec_is_proc_pid_segment(s, p + 6, slash1)
            && spec_bytes_match_at(s, slash1 + 1, spec_pat_task_prefix())
            && slash1 + 6 < slash2
            && slash2 < s.len()
            && s[slash2] == ASCII_SLASH
            && (forall|k: int| slash1 + 6 <= k < slash2 ==> s[k] != ASCII_SLASH)
            && spec_is_proc_pid_segment(s, slash1 + 6, slash2)
            && spec_bytes_match_at(s, slash2 + 1, leaf)
            && (slash2 + 1 + leaf.len() == s.len()
                || !spec_is_word_byte(s[slash2 + 1 + leaf.len()]))
}

/// Complete sensitive normalized lowercase path predicate matching all static
/// sensitive host paths (including directory rules with or without trailing `/`),
/// dynamic `/proc/<pid>/(environ|cmdline|maps|mem)`, and `/proc/<pid>/task/<tid>/(environ|cmdline|maps|mem)`.
pub open spec fn spec_is_sensitive_normalized_path(s: Seq<u8>) -> bool {
    spec_contains_proc_leaf(s, seq![0x65u8, 0x6Eu8, 0x76u8, 0x69u8, 0x72u8, 0x6Fu8, 0x6Eu8])
        || spec_contains_proc_task_leaf(s, seq![0x65u8, 0x6Eu8, 0x76u8, 0x69u8, 0x72u8, 0x6Fu8, 0x6Eu8])
        || spec_contains_proc_leaf(s, seq![0x63u8, 0x6Du8, 0x64u8, 0x6Cu8, 0x69u8, 0x6Eu8, 0x65u8])
        || spec_contains_proc_task_leaf(s, seq![0x63u8, 0x6Du8, 0x64u8, 0x6Cu8, 0x69u8, 0x6Eu8, 0x65u8])
        || spec_contains_proc_leaf(s, seq![0x6Du8, 0x61u8, 0x70u8, 0x73u8])
        || spec_contains_proc_task_leaf(s, seq![0x6Du8, 0x61u8, 0x70u8, 0x73u8])
        || spec_contains_proc_leaf(s, seq![0x6Du8, 0x65u8, 0x6Du8])
        || spec_contains_proc_task_leaf(s, seq![0x6Du8, 0x65u8, 0x6Du8])
        || spec_contains_bytes(s, seq![0x2Fu8, 0x65u8, 0x74u8, 0x63u8, 0x2Fu8, 0x73u8, 0x68u8, 0x61u8, 0x64u8, 0x6Fu8, 0x77u8])
        || spec_contains_bytes(s, seq![0x2Fu8, 0x65u8, 0x74u8, 0x63u8, 0x2Fu8, 0x70u8, 0x61u8, 0x73u8, 0x73u8, 0x77u8, 0x64u8])
        || spec_contains_bytes(s, seq![0x2Fu8, 0x65u8, 0x74u8, 0x63u8, 0x2Fu8, 0x73u8, 0x75u8, 0x64u8, 0x6Fu8, 0x65u8, 0x72u8, 0x73u8])
        || spec_contains_dir_rule(s, seq![0x2Fu8, 0x72u8, 0x6Fu8, 0x6Fu8, 0x74u8])
        || spec_contains_dir_rule(s, seq![0x2Fu8, 0x2Eu8, 0x73u8, 0x73u8, 0x68u8])
        || spec_contains_dir_rule(s, seq![0x2Fu8, 0x2Eu8, 0x61u8, 0x77u8, 0x73u8])
        || spec_contains_dir_rule(s, seq![0x2Fu8, 0x2Eu8, 0x67u8, 0x6Eu8, 0x75u8, 0x70u8, 0x67u8])
        || spec_contains_bytes(
            s,
            seq![
                0x2Fu8, 0x70u8, 0x72u8, 0x6Fu8, 0x63u8, 0x2Fu8, 0x73u8, 0x65u8, 0x6Cu8, 0x66u8,
                0x2Fu8, 0x65u8, 0x6Eu8, 0x76u8, 0x69u8, 0x72u8, 0x6Fu8, 0x6Eu8
            ],
        )
        || spec_contains_bytes(
            s,
            seq![
                0x2Fu8, 0x70u8, 0x72u8, 0x6Fu8, 0x63u8, 0x2Fu8, 0x31u8, 0x2Fu8,
                0x65u8, 0x6Eu8, 0x76u8, 0x69u8, 0x72u8, 0x6Fu8, 0x6Eu8
            ],
        )
        || spec_contains_dir_rule(s, seq![0x2Fu8, 0x68u8, 0x6Fu8, 0x6Du8, 0x65u8])
        || spec_contains_dir_rule(s, seq![0x2Fu8, 0x75u8, 0x73u8, 0x65u8, 0x72u8, 0x73u8])
        || spec_contains_dir_rule(
            s,
            seq![
                0x2Fu8, 0x76u8, 0x61u8, 0x72u8, 0x2Fu8, 0x72u8, 0x75u8, 0x6Eu8, 0x2Fu8,
                0x73u8, 0x65u8, 0x63u8, 0x72u8, 0x65u8, 0x74u8, 0x73u8
            ],
        )
}

/// True iff byte `b` is a WHATWG special-scheme URL slash (`/` or `\`).
pub open spec fn spec_is_url_sep_slash(b: u8) -> bool {
    b == ASCII_SLASH || b == ASCII_BACKSLASH
}

/// True iff byte `b` terminates a URL authority component (RFC 3986 + WHATWG backslash +
/// space/quotes). Tabs (`\t`), CR/LF, and ASCII control bytes are deliberately NOT
/// authority delimiters because WHATWG/lenient URL parsers strip them inside userinfo
/// (`https://user\t:pass@host`).
pub open spec fn spec_is_authority_delim(b: u8) -> bool {
    b == ASCII_SLASH
        || b == ASCII_BACKSLASH
        || b == 0x3Fu8
        || b == 0x23u8
        || b == 0x20u8
        || b == 0x22u8
        || b == 0x27u8
}

/// True iff byte index `idx` lies strictly inside the authority span of a `://`, `:\\`,
/// `:\/`, or `:/\` scheme separator located at `scheme_sep`.
pub open spec fn spec_in_url_authority_span(url: Seq<u8>, scheme_sep: int, idx: int) -> bool {
    0 <= scheme_sep
        && scheme_sep + 3 <= url.len()
        && url[scheme_sep] == ASCII_COLON
        && spec_is_url_sep_slash(url[scheme_sep + 1])
        && spec_is_url_sep_slash(url[scheme_sep + 2])
        && scheme_sep + 3 <= idx < url.len()
        && (forall|k: int| scheme_sep + 3 <= k <= idx ==> !spec_is_authority_delim(#[trigger] url[k]))
}

/// Exact URL authority `@`-sign predicate: true iff there exists some `://` / `:\\` / `:\/` / `:/\`
/// authority span in `url` containing `@` (`0x40`).
pub open spec fn spec_has_url_authority_at_sign(url: Seq<u8>) -> bool {
    exists|s: int, i: int| spec_in_url_authority_span(url, s, i) && url[i] == ASCII_AT
}

/// Soundness witness lemma: any `@` byte inside a URL authority span (including
/// empty-user `https://:pass@host`, user-only `https://token@host`, backslash schemes
/// `https:\\user:pass@host`, and tab/control obfuscation `https://user\t:pass@host`)
/// satisfies [`spec_has_url_authority_at_sign`].
pub proof fn lemma_url_authority_at_sign_catches_userinfo(
    url: Seq<u8>,
    scheme_sep: int,
    at_idx: int,
)
    requires
        spec_in_url_authority_span(url, scheme_sep, at_idx),
        url[at_idx] == ASCII_AT,
    ensures
        spec_has_url_authority_at_sign(url),
{
}

/// Exact UTF-8 byte length (`2` or `3`, else `0`) of an invisible confusable / formatting
/// code point starting at `s[idx]`:
/// - `U+00AD` SOFT HYPHEN (`[0xC2, 0xAD]`)
/// - `U+034F` COMBINING GRAPHEME JOINER (`[0xCD, 0x8F]`)
/// - `U+061C` ARABIC LETTER MARK (`[0xD8, 0x9C]`)
/// - `U+200B..=U+200F` zero-width & directional marks (`[0xE2, 0x80, 0x8B..=0x8F]`)
/// - `U+202A..=U+202E` bidi embedding/override controls (`[0xE2, 0x80, 0xAA..=0xAE]`)
/// - `U+2060..=U+2064` word joiner & invisible operators (`[0xE2, 0x81, 0xA0..=0xA4]`)
/// - `U+2066..=U+2069` bidi isolate controls (`[0xE2, 0x81, 0xA6..=0xA9]`)
/// - `U+FEFF` BOM / ZWNBSP (`[0xEF, 0xBB, 0xBF]`)
pub open spec fn spec_invisible_utf8_len_at(s: Seq<u8>, idx: int) -> int {
    if idx < 0 || idx >= s.len() {
        0
    } else if idx + 2 <= s.len()
        && ((s[idx] == 0xC2u8 && s[idx + 1] == 0xADu8)
            || (s[idx] == 0xCDu8 && s[idx + 1] == 0x8Fu8)
            || (s[idx] == 0xD8u8 && s[idx + 1] == 0x9Cu8))
    {
        2
    } else if idx + 3 <= s.len()
        && ((s[idx] == 0xE2u8
            && s[idx + 1] == 0x80u8
            && ((0x8Bu8 <= s[idx + 2] && s[idx + 2] <= 0x8Fu8)
                || (0xAAu8 <= s[idx + 2] && s[idx + 2] <= 0xAEu8)))
            || (s[idx] == 0xE2u8
                && s[idx + 1] == 0x81u8
                && ((0xA0u8 <= s[idx + 2] && s[idx + 2] <= 0xA4u8)
                    || (0xA6u8 <= s[idx + 2] && s[idx + 2] <= 0xA9u8)))
            || (s[idx] == 0xEFu8 && s[idx + 1] == 0xBBu8 && s[idx + 2] == 0xBFu8))
    {
        3
    } else {
        0
    }
}

/// Pure recursive functional specification of stripping Unicode soft hyphen (`U+00AD`)
/// and invisible zero-width / bidi confusable UTF-8 sequences from `s[idx..]`.
pub open spec fn spec_strip_invisible_utf8(s: Seq<u8>, idx: int) -> Seq<u8>
    decreases (if idx <= s.len() { s.len() - idx } else { 0 }),
{
    if idx < 0 || idx >= s.len() {
        Seq::empty()
    } else {
        let skip = spec_invisible_utf8_len_at(s, idx);
        if skip > 0 {
            spec_strip_invisible_utf8(s, idx + skip)
        } else {
            seq![s[idx]].add(spec_strip_invisible_utf8(s, idx + 1))
        }
    }
}

/// Proves that `spec_strip_invisible_utf8` skips Unicode soft hyphen `U+00AD` (`[0xC2, 0xAD]`).
pub proof fn lemma_strip_invisible_utf8_skips_soft_hyphen(s: Seq<u8>, idx: int)
    requires
        0 <= idx,
        idx + 2 <= s.len(),
        s[idx] == 0xC2u8,
        s[idx + 1] == 0xADu8,
    ensures
        spec_invisible_utf8_len_at(s, idx) == 2,
        spec_strip_invisible_utf8(s, idx) == spec_strip_invisible_utf8(s, idx + 2),
{
}

} // verus!

/// Lexically normalizes an absolute POSIX byte path `raw_path` (collapsing `//`,
/// dropping `.`, and resolving `..` against a bounded segment stack) into `out`,
/// returning the exact byte count written.
///
/// Proves BOTH well-formedness AND exact functional correspondence: on `Ok(written)`,
/// `out[0..written]` equals [`spec_normalize_posix_path`]`(raw_path@)` AND satisfies
/// [`spec_normalized_posix_path`] (starts with `/`, ZERO `//` runs, ZERO `.` or `..` segments).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out).len() == old(out).len(),
            (raw_path@.len() == 0 || raw_path@[0] != ASCII_SLASH) ==> res == Err(EgressCoreError::NotAbsolutePath),
            match res {
                Ok(written) => {
                    raw_path@.len() >= 1
                        && raw_path@[0] == ASCII_SLASH
                        && written >= 1
                        && written <= final(out).len()
                        && spec_normalized_posix_path(final(out)@.subrange(0, written as int))
                        && final(out)@.subrange(0, written as int) == spec_normalize_posix_path(raw_path@)
                },
                Err(_) => true,
            },
    )
)]
pub fn normalize_posix_path_segments(
    raw_path: &[u8],
    out: &mut [u8],
) -> Result<usize, EgressCoreError> {
    let n = raw_path.len();
    if n == 0 || raw_path[0] != ASCII_SLASH {
        return Err(EgressCoreError::NotAbsolutePath);
    }
    if out.is_empty() {
        return Err(EgressCoreError::OutputBufferTooSmall);
    }

    let trailing_slash = n > 1 && raw_path[n.saturating_sub(1)] == ASCII_SLASH;
    let mut seg_starts: [usize; MAX_PATH_SEGMENTS] = [0usize; MAX_PATH_SEGMENTS];
    let mut seg_lens: [usize; MAX_PATH_SEGMENTS] = [0usize; MAX_PATH_SEGMENTS];
    let mut depth: usize = 0;

    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut seg_stack: Seq<Seq<u8>> = Seq::empty();
    }

    let mut idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == raw_path.len(),
            n >= 1,
            raw_path@[0] == ASCII_SLASH,
            idx <= n,
            depth <= MAX_PATH_SEGMENTS,
            seg_stack.len() == depth as int,
            forall|s: int| #![trigger seg_starts@[s], seg_lens@[s]]
                0 <= s < depth ==> spec_clean_raw_segment(
                    raw_path@,
                    seg_starts@[s] as int,
                    seg_lens@[s] as int,
                ),
            forall|s: int| #![trigger seg_stack[s]]
                0 <= s < depth ==> seg_stack[s] =~= raw_path@.subrange(
                    seg_starts@[s] as int,
                    (seg_starts@[s] as int) + (seg_lens@[s] as int),
                ),
            spec_parse_posix_segments(raw_path@, 0, Seq::empty())
                == spec_parse_posix_segments(raw_path@, idx as int, seg_stack),
        decreases n - idx,
    ))]
    while idx < n {
        if raw_path[idx] == ASCII_SLASH {
            idx = idx.saturating_add(1);
            continue;
        }
        let seg_start = idx;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == raw_path.len(),
                seg_start < n,
                seg_start <= idx <= n,
                forall|k: int| seg_start <= k < idx ==> raw_path@[k] != ASCII_SLASH,
            decreases n - idx,
        ))]
        while idx < n && raw_path[idx] != ASCII_SLASH {
            idx = idx.saturating_add(1);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_next_slash_pos_eq(raw_path@, seg_start as int, idx as int);
            assert(spec_next_slash_pos(raw_path@, seg_start as int) == idx as int);
        }
        let seg_len = idx.saturating_sub(seg_start);
        let is_single_dot = seg_len == 1 && raw_path[seg_start] == ASCII_DOT;
        let is_double_dot = seg_len == 2
            && raw_path[seg_start] == ASCII_DOT
            && raw_path[seg_start.saturating_add(1)] == ASCII_DOT;
        if is_single_dot {
            continue;
        }
        if is_double_dot {
            if depth > 0 {
                depth = depth.saturating_sub(1);
                #[cfg(verus_keep_ghost)]
                proof! {
                    seg_stack = seg_stack.subrange(0, seg_stack.len() - 1);
                }
            }
            continue;
        }
        if depth >= MAX_PATH_SEGMENTS {
            return Err(EgressCoreError::TooManySegments);
        }
        seg_starts[depth] = seg_start;
        seg_lens[depth] = seg_len;
        depth = depth.saturating_add(1);
        #[cfg(verus_keep_ghost)]
        proof! {
            seg_stack = seg_stack.push(raw_path@.subrange(seg_start as int, idx as int));
        }
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(seg_stack == spec_parse_posix_segments(raw_path@, 0, Seq::empty()));
    }

    out[0] = ASCII_SLASH;
    let mut write_pos: usize = 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        let p0 = out@.subrange(0, 1);
        assert(p0.len() == 1);
        assert(p0[0] == ASCII_SLASH);
        assert(p0 =~= spec_render_posix_segments(seg_stack, 0));
        assert(!spec_has_double_slash(p0));
        if spec_has_dot_segment(p0) {
            let (lo, hi) = choose|lo: int, hi: int|
                spec_is_path_segment(p0, lo, hi) && spec_is_dot_seg(p0, lo, hi);
            assert(lo == 0 && hi == 1);
            assert(p0[0] == ASCII_SLASH);
        }
        assert(spec_normalized_posix_path(p0));
    }

    let mut s_idx: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            out.len() == old(out).len(),
            n == raw_path.len(),
            n >= 1,
            raw_path@[0] == ASCII_SLASH,
            depth <= MAX_PATH_SEGMENTS,
            s_idx <= depth,
            1 <= write_pos <= out.len(),
            seg_stack.len() == depth as int,
            seg_stack == spec_parse_posix_segments(raw_path@, 0, Seq::empty()),
            spec_normalized_posix_path(out@.subrange(0, write_pos as int)),
            out@.subrange(0, write_pos as int) == spec_render_posix_segments(seg_stack, s_idx as int),
            s_idx == 0 ==> out@[(write_pos as int) - 1] == ASCII_SLASH,
            s_idx > 0 ==> out@[(write_pos as int) - 1] != ASCII_SLASH,
            forall|s: int| #![trigger seg_starts@[s], seg_lens@[s]]
                0 <= s < depth ==> spec_clean_raw_segment(
                    raw_path@,
                    seg_starts@[s] as int,
                    seg_lens@[s] as int,
                ),
            forall|s: int| #![trigger seg_stack[s]]
                0 <= s < depth ==> seg_stack[s] =~= raw_path@.subrange(
                    seg_starts@[s] as int,
                    (seg_starts@[s] as int) + (seg_lens@[s] as int),
                ),
        decreases depth - s_idx,
    ))]
    while s_idx < depth {
        if s_idx > 0 {
            if write_pos >= out.len() {
                return Err(EgressCoreError::OutputBufferTooSmall);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost prev_prefix: Seq<u8> = out@.subrange(0, write_pos as int); }
            out[write_pos] = ASCII_SLASH;
            write_pos = write_pos.saturating_add(1);
            #[cfg(verus_keep_ghost)]
            proof! {
                let cur_prefix = out@.subrange(0, write_pos as int);
                lemma_append_slash_preserves_normalized(prev_prefix, cur_prefix);
                assert(cur_prefix =~= prev_prefix.push(ASCII_SLASH));
            }
        }

        let r_start = seg_starts[s_idx];
        let r_len = seg_lens[s_idx];
        if out.len().saturating_sub(write_pos) < r_len {
            return Err(EgressCoreError::OutputBufferTooSmall);
        }

        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before_seg: Seq<u8> = out@.subrange(0, write_pos as int); }
        let seg_out_start = write_pos;
        let mut k: usize = 0;

        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                out.len() == old(out).len(),
                n == raw_path.len(),
                spec_clean_raw_segment(raw_path@, r_start as int, r_len as int),
                spec_normalized_posix_path(before_seg),
                before_seg.len() == seg_out_start as int,
                before_seg[before_seg.len() - 1] == ASCII_SLASH,
                k <= r_len,
                (seg_out_start as int) + (r_len as int) <= out.len(),
                forall|j: int| 0 <= j < seg_out_start as int ==> out@[j] == #[trigger] before_seg[j],
                forall|j: int| 0 <= j < k ==> #[trigger] out@[(seg_out_start as int) + j] == raw_path@[(r_start as int) + j],
            decreases r_len - k,
        ))]
        while k < r_len {
            let dst = seg_out_start.saturating_add(k);
            let src = r_start.saturating_add(k);
            out[dst] = raw_path[src];
            k = k.saturating_add(1);
        }

        write_pos = seg_out_start.saturating_add(r_len);
        #[cfg(verus_keep_ghost)]
        proof! {
            let after_seg = out@.subrange(0, write_pos as int);
            lemma_append_segment_preserves_normalized(
                before_seg,
                after_seg,
                raw_path@,
                r_start as int,
                r_len as int,
            );
            let cur_seg = seg_stack[s_idx as int];
            assert(cur_seg =~= raw_path@.subrange(r_start as int, (r_start as int) + (r_len as int)));
            let expected_after = before_seg.add(cur_seg);
            assert(after_seg.len() == expected_after.len());
            assert forall|p: int| 0 <= p < after_seg.len() implies after_seg[p] == expected_after[p] by {
                if p < seg_out_start as int {
                    assert(out@[p] == before_seg[p]);
                } else {
                    let j: int = p - (seg_out_start as int);
                    assert(0 <= j < r_len as int);
                    assert(out@[(seg_out_start as int) + j] == raw_path@[(r_start as int) + j]);
                }
            };
            assert(after_seg =~= expected_after);
            assert(after_seg =~= spec_render_posix_segments(seg_stack, (s_idx + 1) as int));
        }
        s_idx = s_idx.saturating_add(1);
    }

    if trailing_slash && depth > 0 {
        if write_pos >= out.len() {
            return Err(EgressCoreError::OutputBufferTooSmall);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before_trail: Seq<u8> = out@.subrange(0, write_pos as int); }
        out[write_pos] = ASCII_SLASH;
        write_pos = write_pos.saturating_add(1);
        #[cfg(verus_keep_ghost)]
        proof! {
            let after_trail = out@.subrange(0, write_pos as int);
            lemma_append_slash_preserves_normalized(before_trail, after_trail);
            assert(after_trail =~= before_trail.push(ASCII_SLASH));
        }
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        let final_out = out@.subrange(0, write_pos as int);
        lemma_normalized_has_no_dot_segments(final_out);
        assert(final_out =~= spec_normalize_posix_path(raw_path@));
    }

    Ok(write_pos)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_bytes_match_at(haystack@, pos as int, needle@),
    )
)]
fn bytes_match_at(haystack: &[u8], pos: usize, needle: &[u8]) -> bool {
    let hlen = haystack.len();
    let nlen = needle.len();
    if pos > hlen || hlen.saturating_sub(pos) < nlen {
        return false;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hlen == haystack.len(),
            nlen == needle.len(),
            (pos as int) + (nlen as int) <= hlen,
            k <= nlen,
            forall|j: int| 0 <= j < k ==> haystack@[(pos as int) + j] == needle@[j],
        decreases nlen - k,
    ))]
    while k < nlen {
        if haystack[pos.saturating_add(k)] != needle[k] {
            return false;
        }
        k = k.saturating_add(1);
    }
    true
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_contains_bytes(haystack@, needle@),
    )
)]
fn contains_bytes(haystack: &[u8], needle: &[u8]) -> bool {
    let hlen = haystack.len();
    let nlen = needle.len();
    if nlen > hlen {
        return false;
    }
    let max_pos = hlen.saturating_sub(nlen);
    let mut pos: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hlen == haystack.len(),
            nlen == needle.len(),
            max_pos as int == hlen - nlen,
            pos <= max_pos,
            forall|p: int| 0 <= p < pos ==> !spec_bytes_match_at(haystack@, p, needle@),
        decreases max_pos - pos,
    ))]
    while pos < max_pos {
        if bytes_match_at(haystack, pos, needle) {
            return true;
        }
        pos = pos.saturating_add(1);
    }
    bytes_match_at(haystack, max_pos, needle)
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_contains_dir_rule(haystack@, dir_no_slash@),
    )
)]
fn contains_dir_rule(haystack: &[u8], dir_no_slash: &[u8]) -> bool {
    let hlen = haystack.len();
    let dlen = dir_no_slash.len();
    if dlen > hlen {
        return false;
    }
    let max_pos = hlen.saturating_sub(dlen);
    let mut pos: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            hlen == haystack.len(),
            dlen == dir_no_slash.len(),
            max_pos as int == hlen - dlen,
            pos <= max_pos,
            forall|p: int| 0 <= p < pos ==> !(
                spec_bytes_match_at(haystack@, p, dir_no_slash@)
                    && (p + dlen == hlen || !spec_is_word_byte(haystack@[p + dlen]))
            ),
        decreases max_pos - pos,
    ))]
    while pos < max_pos {
        if bytes_match_at(haystack, pos, dir_no_slash) {
            let end = pos.saturating_add(dlen);
            if end == hlen || !is_word_byte(haystack[end]) {
                return true;
            }
        }
        pos = pos.saturating_add(1);
    }
    if bytes_match_at(haystack, max_pos, dir_no_slash) {
        let end = max_pos.saturating_add(dlen);
        end == hlen || !is_word_byte(haystack[end])
    } else {
        false
    }
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_ascii_digit(b),
    )
)]
fn is_ascii_digit_byte(b: u8) -> bool {
    b >= 0x30 && b <= 0x39
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_word_byte(b),
    )
)]
fn is_word_byte(b: u8) -> bool {
    (b >= 0x61 && b <= 0x7A)
        || (b >= 0x41 && b <= 0x5A)
        || (b >= 0x30 && b <= 0x39)
        || b == 0x5F
        || b == 0x2D
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        requires
            lo <= hi <= s.len(),
        ensures
            res <==> spec_is_proc_pid_segment(s@, lo as int, hi as int),
    )
)]
fn is_proc_pid_segment(s: &[u8], lo: usize, hi: usize) -> bool {
    if lo >= hi {
        return false;
    }
    let len = hi.saturating_sub(lo);
    let pat_self: [u8; 4] = [0x73, 0x65, 0x6C, 0x66];
    let pat_thread_self: [u8; 11] = [
        0x74, 0x68, 0x72, 0x65, 0x61, 0x64, 0x2D, 0x73, 0x65, 0x6C, 0x66,
    ];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pat_self@ =~= spec_pat_self());
        assert(pat_thread_self@ =~= spec_pat_thread_self());
    }
    if len == 4 && bytes_match_at(s, lo, &pat_self) {
        return true;
    }
    if len == 11 && bytes_match_at(s, lo, &pat_thread_self) {
        return true;
    }
    let mut k = lo;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            lo <= k <= hi <= s.len(),
            !(hi - lo == 4 && spec_bytes_match_at(s@, lo as int, spec_pat_self())),
            !(hi - lo == 11 && spec_bytes_match_at(s@, lo as int, spec_pat_thread_self())),
            forall|j: int| lo <= j < k ==> spec_is_ascii_digit(#[trigger] s@[j]),
        decreases hi - k,
    ))]
    while k < hi {
        if !is_ascii_digit_byte(s[k]) {
            return false;
        }
        k = k.saturating_add(1);
    }
    true
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_contains_proc_leaf(s@, leaf@),
    )
)]
fn contains_proc_leaf(s: &[u8], leaf: &[u8]) -> bool {
    let n = s.len();
    let llen = leaf.len();
    if n < 8 {
        return false;
    }
    let pat_proc: [u8; 6] = [0x2F, 0x70, 0x72, 0x6F, 0x63, 0x2F];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pat_proc@ =~= spec_pat_proc_prefix());
    }
    let max_p = n.saturating_sub(6);
    let mut p: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.len(),
            llen == leaf.len(),
            pat_proc@ == spec_pat_proc_prefix(),
            max_p as int == n - 6,
            p <= max_p,
            forall|p0: int, sl: int|
                #![trigger spec_bytes_match_at(s@, p0, spec_pat_proc_prefix()), s@[sl]]
                0 <= p0 < p
                    && spec_bytes_match_at(s@, p0, spec_pat_proc_prefix())
                    && p0 + 6 < sl < n
                    && s@[sl] == ASCII_SLASH
                    && (forall|k: int| p0 + 6 <= k < sl ==> s@[k] != ASCII_SLASH)
                    ==> !(spec_is_proc_pid_segment(s@, p0 + 6, sl)
                        && spec_bytes_match_at(s@, sl + 1, leaf@)
                        && (sl + 1 + llen == n || !spec_is_word_byte(s@[sl + 1 + llen]))),
        decreases max_p - p,
    ))]
    while p < max_p {
        if bytes_match_at(s, p, &pat_proc) {
            let pid_start = p.saturating_add(6);
            let mut slash = pid_start;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == s.len(),
                    pid_start as int == (p as int) + 6,
                    pid_start <= slash <= n,
                    forall|k: int| pid_start <= k < slash ==> s@[k] != ASCII_SLASH,
                decreases n - slash,
            ))]
            while slash < n && s[slash] != ASCII_SLASH {
                slash = slash.saturating_add(1);
            }
            if slash > pid_start && slash < n {
                let tail_start = slash.saturating_add(1);
                if is_proc_pid_segment(s, pid_start, slash)
                    && bytes_match_at(s, tail_start, leaf)
                {
                    let end = tail_start.saturating_add(llen);
                    if end == n || !is_word_byte(s[end]) {
                        return true;
                    }
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|sl: int|
                    #![trigger s@[sl]]
                    (p as int) + 6 < sl < n
                        && s@[sl] == ASCII_SLASH
                        && (forall|k: int| (p as int) + 6 <= k < sl ==> s@[k] != ASCII_SLASH)
                    implies !(spec_is_proc_pid_segment(s@, (p as int) + 6, sl)
                        && spec_bytes_match_at(s@, sl + 1, leaf@)
                        && (sl + 1 + llen == n || !spec_is_word_byte(s@[sl + 1 + llen]))) by {
                    assert(sl == slash as int) by {
                        if sl < slash as int {
                            assert(s@[sl] != ASCII_SLASH);
                        } else if sl > slash as int {
                            assert(slash < n);
                            assert(s@[slash as int] == ASCII_SLASH);
                            assert((p as int) + 6 <= slash as int && (slash as int) < sl);
                        }
                    };
                };
            }
        }
        p = p.saturating_add(1);
    }
    false
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_contains_proc_task_leaf(s@, leaf@),
    )
)]
fn contains_proc_task_leaf(s: &[u8], leaf: &[u8]) -> bool {
    let n = s.len();
    let llen = leaf.len();
    if n < 14 {
        return false;
    }
    let pat_proc: [u8; 6] = [0x2F, 0x70, 0x72, 0x6F, 0x63, 0x2F];
    let pat_task: [u8; 5] = [0x74, 0x61, 0x73, 0x6B, 0x2F];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pat_proc@ =~= spec_pat_proc_prefix());
        assert(pat_task@ =~= spec_pat_task_prefix());
    }
    let max_p = n.saturating_sub(6);
    let mut p: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.len(),
            llen == leaf.len(),
            pat_proc@ == spec_pat_proc_prefix(),
            pat_task@ == spec_pat_task_prefix(),
            max_p as int == n - 6,
            p <= max_p,
            forall|p0: int, sl1: int, sl2: int|
                #![trigger spec_bytes_match_at(s@, p0, spec_pat_proc_prefix()), s@[sl1], s@[sl2]]
                0 <= p0 < p
                    && spec_bytes_match_at(s@, p0, spec_pat_proc_prefix())
                    && p0 + 6 < sl1 < n
                    && s@[sl1] == ASCII_SLASH
                    && (forall|k: int| p0 + 6 <= k < sl1 ==> s@[k] != ASCII_SLASH)
                    && spec_is_proc_pid_segment(s@, p0 + 6, sl1)
                    && spec_bytes_match_at(s@, sl1 + 1, spec_pat_task_prefix())
                    && sl1 + 6 < sl2 < n
                    && s@[sl2] == ASCII_SLASH
                    && (forall|k: int| sl1 + 6 <= k < sl2 ==> s@[k] != ASCII_SLASH)
                    ==> !(spec_is_proc_pid_segment(s@, sl1 + 6, sl2)
                        && spec_bytes_match_at(s@, sl2 + 1, leaf@)
                        && (sl2 + 1 + llen == n || !spec_is_word_byte(s@[sl2 + 1 + llen]))),
        decreases max_p - p,
    ))]
    while p < max_p {
        if bytes_match_at(s, p, &pat_proc) {
            let pid_start = p.saturating_add(6);
            let mut slash1 = pid_start;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == s.len(),
                    pid_start as int == (p as int) + 6,
                    pid_start <= slash1 <= n,
                    forall|k: int| pid_start <= k < slash1 ==> s@[k] != ASCII_SLASH,
                decreases n - slash1,
            ))]
            while slash1 < n && s[slash1] != ASCII_SLASH {
                slash1 = slash1.saturating_add(1);
            }
            if slash1 > pid_start
                && slash1 < n
                && is_proc_pid_segment(s, pid_start, slash1)
                && bytes_match_at(s, slash1.saturating_add(1), &pat_task)
            {
                let tid_start = slash1.saturating_add(6);
                let mut slash2 = tid_start;
                #[cfg_attr(verus_keep_ghost, verus_spec(
                    invariant
                        n == s.len(),
                        tid_start as int == (slash1 as int) + 6,
                        tid_start <= slash2 <= n,
                        forall|k: int| tid_start <= k < slash2 ==> s@[k] != ASCII_SLASH,
                    decreases n - slash2,
                ))]
                while slash2 < n && s[slash2] != ASCII_SLASH {
                    slash2 = slash2.saturating_add(1);
                }
                if slash2 > tid_start && slash2 < n {
                    let tail_start = slash2.saturating_add(1);
                    if is_proc_pid_segment(s, tid_start, slash2)
                        && bytes_match_at(s, tail_start, leaf)
                    {
                        let end = tail_start.saturating_add(llen);
                        if end == n || !is_word_byte(s[end]) {
                            return true;
                        }
                    }
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|sl2: int|
                        #![trigger s@[sl2]]
                        (slash1 as int) + 6 < sl2 < n
                            && s@[sl2] == ASCII_SLASH
                            && (forall|k: int| (slash1 as int) + 6 <= k < sl2 ==> s@[k] != ASCII_SLASH)
                        implies !(spec_is_proc_pid_segment(s@, (slash1 as int) + 6, sl2)
                            && spec_bytes_match_at(s@, sl2 + 1, leaf@)
                            && (sl2 + 1 + llen == n || !spec_is_word_byte(s@[sl2 + 1 + llen]))) by {
                        assert(sl2 == slash2 as int) by {
                            if sl2 < slash2 as int {
                                assert(s@[sl2] != ASCII_SLASH);
                            } else if sl2 > slash2 as int {
                                assert(slash2 < n);
                                assert(s@[slash2 as int] == ASCII_SLASH);
                                assert((slash1 as int) + 6 <= slash2 as int && (slash2 as int) < sl2);
                            }
                        };
                    };
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|sl1: int, sl2: int|
                    #![trigger s@[sl1], s@[sl2]]
                    (p as int) + 6 < sl1 < n
                        && s@[sl1] == ASCII_SLASH
                        && (forall|k: int| (p as int) + 6 <= k < sl1 ==> s@[k] != ASCII_SLASH)
                        && spec_is_proc_pid_segment(s@, (p as int) + 6, sl1)
                        && spec_bytes_match_at(s@, sl1 + 1, spec_pat_task_prefix())
                        && sl1 + 6 < sl2 < n
                        && s@[sl2] == ASCII_SLASH
                        && (forall|k: int| sl1 + 6 <= k < sl2 ==> s@[k] != ASCII_SLASH)
                    implies !(spec_is_proc_pid_segment(s@, sl1 + 6, sl2)
                        && spec_bytes_match_at(s@, sl2 + 1, leaf@)
                        && (sl2 + 1 + llen == n || !spec_is_word_byte(s@[sl2 + 1 + llen]))) by {
                    assert(sl1 == slash1 as int) by {
                        if sl1 < slash1 as int {
                            assert(s@[sl1] != ASCII_SLASH);
                        } else if sl1 > slash1 as int {
                            assert(slash1 < n);
                            assert(s@[slash1 as int] == ASCII_SLASH);
                            assert((p as int) + 6 <= slash1 as int && (slash1 as int) < sl1);
                        }
                    };
                };
            }
        }
        p = p.saturating_add(1);
    }
    false
}

/// Classifies a normalized lowercase byte slice against all sensitive host-path
/// rules (dynamic `/proc/<pid>/(environ|cmdline|maps|mem)`,
/// `/proc/<pid>/task/<tid>/(environ|cmdline|maps|mem)`, and all static paths
/// including trailing-`/`-optional directory rules).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_some() <==> spec_is_sensitive_normalized_path(norm_lower@),
    )
)]
pub fn classify_sensitive_normalized_path(norm_lower: &[u8]) -> Option<SensitivePathRule> {
    let p_environ: [u8; 7] = [0x65, 0x6E, 0x76, 0x69, 0x72, 0x6F, 0x6E];
    let p_cmdline: [u8; 7] = [0x63, 0x6D, 0x64, 0x6C, 0x69, 0x6E, 0x65];
    let p_maps: [u8; 4] = [0x6D, 0x61, 0x70, 0x73];
    let p_mem: [u8; 3] = [0x6D, 0x65, 0x6D];
    let p_etc_shadow: [u8; 11] = [0x2F, 0x65, 0x74, 0x63, 0x2F, 0x73, 0x68, 0x61, 0x64, 0x6F, 0x77];
    let p_etc_passwd: [u8; 11] = [0x2F, 0x65, 0x74, 0x63, 0x2F, 0x70, 0x61, 0x73, 0x73, 0x77, 0x64];
    let p_etc_sudoers: [u8; 12] = [0x2F, 0x65, 0x74, 0x63, 0x2F, 0x73, 0x75, 0x64, 0x6F, 0x65, 0x72, 0x73];
    let p_root: [u8; 5] = [0x2F, 0x72, 0x6F, 0x6F, 0x74];
    let p_ssh: [u8; 5] = [0x2F, 0x2E, 0x73, 0x73, 0x68];
    let p_aws: [u8; 5] = [0x2F, 0x2E, 0x61, 0x77, 0x73];
    let p_gnupg: [u8; 7] = [0x2F, 0x2E, 0x67, 0x6E, 0x75, 0x70, 0x67];
    let p_proc_self_env: [u8; 18] = [
        0x2F, 0x70, 0x72, 0x6F, 0x63, 0x2F, 0x73, 0x65, 0x6C, 0x66,
        0x2F, 0x65, 0x6E, 0x76, 0x69, 0x72, 0x6F, 0x6E,
    ];
    let p_proc_1_env: [u8; 15] = [
        0x2F, 0x70, 0x72, 0x6F, 0x63, 0x2F, 0x31, 0x2F,
        0x65, 0x6E, 0x76, 0x69, 0x72, 0x6F, 0x6E,
    ];
    let p_home: [u8; 5] = [0x2F, 0x68, 0x6F, 0x6D, 0x65];
    let p_users: [u8; 6] = [0x2F, 0x75, 0x73, 0x65, 0x72, 0x73];
    let p_var_secrets: [u8; 16] = [
        0x2F, 0x76, 0x61, 0x72, 0x2F, 0x72, 0x75, 0x6E, 0x2F,
        0x73, 0x65, 0x63, 0x72, 0x65, 0x74, 0x73,
    ];

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(p_environ@ =~= seq![0x65u8, 0x6Eu8, 0x76u8, 0x69u8, 0x72u8, 0x6Fu8, 0x6Eu8]);
        assert(p_cmdline@ =~= seq![0x63u8, 0x6Du8, 0x64u8, 0x6Cu8, 0x69u8, 0x6Eu8, 0x65u8]);
        assert(p_maps@ =~= seq![0x6Du8, 0x61u8, 0x70u8, 0x73u8]);
        assert(p_mem@ =~= seq![0x6Du8, 0x65u8, 0x6Du8]);
        assert(p_etc_shadow@ =~= seq![0x2Fu8, 0x65u8, 0x74u8, 0x63u8, 0x2Fu8, 0x73u8, 0x68u8, 0x61u8, 0x64u8, 0x6Fu8, 0x77u8]);
        assert(p_etc_passwd@ =~= seq![0x2Fu8, 0x65u8, 0x74u8, 0x63u8, 0x2Fu8, 0x70u8, 0x61u8, 0x73u8, 0x73u8, 0x77u8, 0x64u8]);
        assert(p_etc_sudoers@ =~= seq![0x2Fu8, 0x65u8, 0x74u8, 0x63u8, 0x2Fu8, 0x73u8, 0x75u8, 0x64u8, 0x6Fu8, 0x65u8, 0x72u8, 0x73u8]);
        assert(p_root@ =~= seq![0x2Fu8, 0x72u8, 0x6Fu8, 0x6Fu8, 0x74u8]);
        assert(p_ssh@ =~= seq![0x2Fu8, 0x2Eu8, 0x73u8, 0x73u8, 0x68u8]);
        assert(p_aws@ =~= seq![0x2Fu8, 0x2Eu8, 0x61u8, 0x77u8, 0x73u8]);
        assert(p_gnupg@ =~= seq![0x2Fu8, 0x2Eu8, 0x67u8, 0x6Eu8, 0x75u8, 0x70u8, 0x67u8]);
        assert(p_proc_self_env@ =~= seq![
            0x2Fu8, 0x70u8, 0x72u8, 0x6Fu8, 0x63u8, 0x2Fu8, 0x73u8, 0x65u8, 0x6Cu8, 0x66u8,
            0x2Fu8, 0x65u8, 0x6Eu8, 0x76u8, 0x69u8, 0x72u8, 0x6Fu8, 0x6Eu8
        ]);
        assert(p_proc_1_env@ =~= seq![
            0x2Fu8, 0x70u8, 0x72u8, 0x6Fu8, 0x63u8, 0x2Fu8, 0x31u8, 0x2Fu8,
            0x65u8, 0x6Eu8, 0x76u8, 0x69u8, 0x72u8, 0x6Fu8, 0x6Eu8
        ]);
        assert(p_home@ =~= seq![0x2Fu8, 0x68u8, 0x6Fu8, 0x6Du8, 0x65u8]);
        assert(p_users@ =~= seq![0x2Fu8, 0x75u8, 0x73u8, 0x65u8, 0x72u8, 0x73u8]);
        assert(p_var_secrets@ =~= seq![
            0x2Fu8, 0x76u8, 0x61u8, 0x72u8, 0x2Fu8, 0x72u8, 0x75u8, 0x6Eu8, 0x2Fu8,
            0x73u8, 0x65u8, 0x63u8, 0x72u8, 0x65u8, 0x74u8, 0x73u8
        ]);
    }

    if contains_proc_leaf(norm_lower, &p_environ) || contains_proc_task_leaf(norm_lower, &p_environ) {
        return Some(SensitivePathRule::ProcPidEnviron);
    }
    if contains_proc_leaf(norm_lower, &p_cmdline) || contains_proc_task_leaf(norm_lower, &p_cmdline) {
        return Some(SensitivePathRule::ProcPidCmdline);
    }
    if contains_proc_leaf(norm_lower, &p_maps) || contains_proc_task_leaf(norm_lower, &p_maps) {
        return Some(SensitivePathRule::ProcPidMaps);
    }
    if contains_proc_leaf(norm_lower, &p_mem) || contains_proc_task_leaf(norm_lower, &p_mem) {
        return Some(SensitivePathRule::ProcPidMem);
    }
    if contains_bytes(norm_lower, &p_etc_shadow) {
        return Some(SensitivePathRule::EtcShadow);
    }
    if contains_bytes(norm_lower, &p_etc_passwd) {
        return Some(SensitivePathRule::EtcPasswd);
    }
    if contains_bytes(norm_lower, &p_etc_sudoers) {
        return Some(SensitivePathRule::EtcSudoers);
    }
    if contains_dir_rule(norm_lower, &p_root) {
        return Some(SensitivePathRule::RootDir);
    }
    if contains_dir_rule(norm_lower, &p_ssh) {
        return Some(SensitivePathRule::SshDir);
    }
    if contains_dir_rule(norm_lower, &p_aws) {
        return Some(SensitivePathRule::AwsDir);
    }
    if contains_dir_rule(norm_lower, &p_gnupg) {
        return Some(SensitivePathRule::GnupgDir);
    }
    if contains_bytes(norm_lower, &p_proc_self_env) {
        return Some(SensitivePathRule::ProcSelfEnviron);
    }
    if contains_bytes(norm_lower, &p_proc_1_env) {
        return Some(SensitivePathRule::Proc1Environ);
    }
    if contains_dir_rule(norm_lower, &p_home) {
        return Some(SensitivePathRule::HomeDir);
    }
    if contains_dir_rule(norm_lower, &p_users) {
        return Some(SensitivePathRule::UsersDir);
    }
    if contains_dir_rule(norm_lower, &p_var_secrets) {
        return Some(SensitivePathRule::VarRunSecrets);
    }
    None
}

/// Returns `true` iff `norm_lower` matches any sensitive normalized host-local path.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_sensitive_normalized_path(norm_lower@),
    )
)]
pub fn is_sensitive_normalized_path(norm_lower: &[u8]) -> bool {
    classify_sensitive_normalized_path(norm_lower).is_some()
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_url_sep_slash(b),
    )
)]
fn is_url_sep_slash(b: u8) -> bool {
    b == ASCII_SLASH || b == ASCII_BACKSLASH
}

#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_is_authority_delim(b),
    )
)]
fn is_authority_delim(b: u8) -> bool {
    b == ASCII_SLASH
        || b == ASCII_BACKSLASH
        || b == 0x3F
        || b == 0x23
        || b == 0x20
        || b == 0x22
        || b == 0x27
}

/// Detects whether ANY `://` / `:\\` / `:\/` / `:/\` authority span in `url` contains a `@` byte,
/// unconditionally catching `https://:pass@host`, `https://token@host`, `https://user:pass@host`,
/// backslash scheme obfuscation `https:\\user:pass@host`, and tab/control-char obfuscation
/// `https://user\t:pass@host` while ignoring `@` in path/query/fragment or plain email.
///
/// Proves full biconditional:
/// `res == true <==> exists s, i: spec_in_url_authority_span(url@, s, i) && url@[i] == ASCII_AT`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_has_url_authority_at_sign(url@),
    )
)]
pub fn has_url_authority_at_sign(url: &[u8]) -> bool {
    let n = url.len();
    if n < 4 {
        return false;
    }
    let max_s = n.saturating_sub(3);
    let mut s: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == url.len(),
            max_s as int == n - 3,
            s <= max_s,
            forall|s0: int, i0: int|
                0 <= s0 < s && spec_in_url_authority_span(url@, s0, i0) ==> url@[i0] != ASCII_AT,
        decreases max_s - s,
    ))]
    while s < max_s {
        if url[s] == ASCII_COLON
            && is_url_sep_slash(url[s.saturating_add(1)])
            && is_url_sep_slash(url[s.saturating_add(2)])
        {
            let auth_start = s.saturating_add(3);
            let mut i = auth_start;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == url.len(),
                    auth_start as int == (s as int) + 3,
                    auth_start <= i <= n,
                    url@[s as int] == ASCII_COLON
                        && spec_is_url_sep_slash(url@[(s as int) + 1])
                        && spec_is_url_sep_slash(url@[(s as int) + 2]),
                    forall|k: int| auth_start <= k < i ==> !spec_is_authority_delim(#[trigger] url@[k]),
                    forall|k: int| auth_start <= k < i ==> url@[k] != ASCII_AT,
                decreases n - i,
            ))]
            while i < n && !is_authority_delim(url[i]) {
                if url[i] == ASCII_AT {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_url_authority_at_sign_catches_userinfo(url@, s as int, i as int);
                    }
                    return true;
                }
                i = i.saturating_add(1);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i0: int|
                    spec_in_url_authority_span(url@, s as int, i0) implies #[trigger] url@[i0] != ASCII_AT by {
                    if i0 >= i as int {
                        assert(i < n);
                        assert(spec_is_authority_delim(url@[i as int]));
                        assert(auth_start <= i <= i0);
                    }
                };
            }
        }
        s = s.saturating_add(1);
    }
    false
}

/// Returns the UTF-8 byte length (`2` or `3`, else `0`) of an invisible confusable
/// sequence starting at `s[idx]` (including Unicode soft hyphen `U+00AD`, CGJ, ALM,
/// zero-width joiners/spaces, bidi overrides/isolates, and BOM).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res as int == spec_invisible_utf8_len_at(s@, idx as int),
    )
)]
pub fn invisible_utf8_confusable_len_at(s: &[u8], idx: usize) -> usize {
    let n = s.len();
    if idx >= n {
        return 0;
    }
    let b0 = s[idx];
    if n.saturating_sub(idx) >= 2 {
        let b1 = s[idx.saturating_add(1)];
        if (b0 == 0xC2 && b1 == 0xAD)
            || (b0 == 0xCD && b1 == 0x8F)
            || (b0 == 0xD8 && b1 == 0x9C)
        {
            return 2;
        }
    }
    if n.saturating_sub(idx) >= 3 {
        let b1 = s[idx.saturating_add(1)];
        let b2 = s[idx.saturating_add(2)];
        if (b0 == 0xE2
            && b1 == 0x80
            && ((b2 >= 0x8B && b2 <= 0x8F) || (b2 >= 0xAA && b2 <= 0xAE)))
            || (b0 == 0xE2
                && b1 == 0x81
                && ((b2 >= 0xA0 && b2 <= 0xA4) || (b2 >= 0xA6 && b2 <= 0xA9)))
            || (b0 == 0xEF && b1 == 0xBB && b2 == 0xBF)
        {
            return 3;
        }
    }
    0
}

/// Strips Unicode soft hyphen (`U+00AD`) and invisible zero-width / bidi confusable
/// UTF-8 sequences from `raw` into `out`, proving exact functional correspondence
/// `out[0..written] == spec_strip_invisible_utf8(raw@, 0)`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            final(out).len() == old(out).len(),
            match res {
                Ok(written) => {
                    written <= final(out).len()
                        && written <= raw.len()
                        && final(out)@.subrange(0, written as int) == spec_strip_invisible_utf8(raw@, 0)
                },
                Err(_) => true,
            },
    )
)]
pub fn strip_invisible_utf8_confusables(
    raw: &[u8],
    out: &mut [u8],
) -> Result<usize, EgressCoreError> {
    let n = raw.len();
    let mut idx: usize = 0;
    let mut write_pos: usize = 0;

    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == raw.len(),
            out.len() == old(out).len(),
            idx <= n,
            write_pos <= idx,
            write_pos <= out.len(),
            spec_strip_invisible_utf8(raw@, 0)
                == out@.subrange(0, write_pos as int).add(spec_strip_invisible_utf8(raw@, idx as int)),
        decreases n - idx,
    ))]
    while idx < n {
        let skip = invisible_utf8_confusable_len_at(raw, idx);
        if skip > 0 {
            idx = idx.saturating_add(skip);
        } else {
            if write_pos >= out.len() {
                return Err(EgressCoreError::OutputBufferTooSmall);
            }
            #[cfg(verus_keep_ghost)]
            proof_decl! {
                let ghost prev_out: Seq<u8> = out@.subrange(0, write_pos as int);
            }
            out[write_pos] = raw[idx];
            write_pos = write_pos.saturating_add(1);
            idx = idx.saturating_add(1);
            #[cfg(verus_keep_ghost)]
            proof! {
                let next_out = out@.subrange(0, write_pos as int);
                assert(next_out =~= prev_out.push(raw@[(idx - 1) as int]));
                assert(next_out.add(spec_strip_invisible_utf8(raw@, idx as int))
                    =~= prev_out.add(seq![raw@[(idx - 1) as int]].add(spec_strip_invisible_utf8(raw@, idx as int))));
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(spec_strip_invisible_utf8(raw@, n as int) =~= Seq::empty());
        assert(out@.subrange(0, write_pos as int).add(Seq::empty()) =~= out@.subrange(0, write_pos as int));
    }

    Ok(write_pos)
}

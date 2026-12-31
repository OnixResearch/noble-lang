/*
 * stage0_cic.c - Freestanding Zero-Libc, Zero-Malloc, Zero-Recursion ISO C89
 *                Full CIC Typechecker over NLD1 Binary Merkle-Delta Exports
 *
 * Strictly pure ISO C89 (-std=c89 -Wall -Wextra -Werror -pedantic):
 *   - Zero libc / POSIX headers or calls (nm -u == 0 undefined symbols under
 *     -ffreestanding -nostdlib -fno-stack-protector -fno-builtin)
 *   - Zero dynamic allocation (no malloc/calloc/realloc/free)
 *   - Zero recursion (all level/expr/CIC evaluation uses explicit fixed stacks)
 *   - Explicit step, depth, and arena fuel limits failing closed
 */

#include "stage0_cic.h"

/* =========================================================================
 * 1. Freestanding Primitives (zero libc, zero struct-copy memcpy emission)
 * ========================================================================= */

static void s0_cic_memset(s0_u8 *dst, s0_u8 val, s0_usize n) {
    s0_usize i;
    for (i = 0u; i < n; i++) {
        dst[i] = val;
    }
}

static void s0_cic_memcpy(s0_u8 *dst, const s0_u8 *src, s0_usize n) {
    s0_usize i;
    for (i = 0u; i < n; i++) {
        dst[i] = src[i];
    }
}

static int s0_cic_memeq(const s0_u8 *a, const s0_u8 *b, s0_usize n) {
    s0_usize i;
    for (i = 0u; i < n; i++) {
        if (a[i] != b[i]) {
            return 0;
        }
    }
    return 1;
}

static s0_u16 s0_cic_read_u16_le(const s0_u8 *b, s0_usize off) {
    return (s0_u16)(((s0_u16)b[off]) | ((s0_u16)b[off + 1u] << 8));
}

static s0_u32 s0_cic_read_u32_le(const s0_u8 *b, s0_usize off) {
    return ((s0_u32)b[off])
         | ((s0_u32)b[off + 1u] << 8)
         | ((s0_u32)b[off + 2u] << 16)
         | ((s0_u32)b[off + 3u] << 24);
}

static s0_u32 s0_cic_mix32(s0_u32 h, s0_u32 v) {
    h ^= v;
    h *= 0x9e3779b1u;
    h ^= (h >> 16);
    return h;
}

static s0_u32 s0_cic_hash_bytes(const s0_u8 *p, s0_u32 len) {
    s0_u32 h = 0x811c9dc5u;
    s0_u32 i;
    for (i = 0u; i < len; i++) {
        h ^= (s0_u32)p[i];
        h *= 0x01000193u;
    }
    return h;
}

void s0_cic_default_limits(s0_cic_limits *out) {
    if (out == 0) {
        return;
    }
    out->max_steps = S0_CIC_DEFAULT_MAX_STEPS;
    out->max_depth = S0_CIC_DEFAULT_MAX_DEPTH;
    out->max_exprs = S0_CIC_DEFAULT_MAX_EXPRS;
    out->max_decls = S0_CIC_DEFAULT_MAX_DECLS;
    out->reject_unpinned_nested = 1;
}

const char *s0_cic_err_str(int err) {
    switch (err) {
        case S0_CIC_OK: return "OK";
        case S0_ERR_CIC_UNKNOWN_CONST: return "E_KERNEL_UNKNOWN_CONST";
        case S0_ERR_CIC_CYCLIC_DECL: return "E_KERNEL_CYCLIC_DECL";
        case S0_ERR_CIC_FORBIDDEN_AXIOM: return "E_KERNEL_FORBIDDEN_AXIOM";
        case S0_ERR_CIC_UNBOUND_LEVEL_PARAM: return "E_KERNEL_UNBOUND_LEVEL_PARAM";
        case S0_ERR_CIC_LEVEL_ARITY: return "E_KERNEL_LEVEL_ARITY_MISMATCH";
        case S0_ERR_CIC_TYPE_MISMATCH: return "E_KERNEL_TYPE_MISMATCH";
        case S0_ERR_CIC_THEOREM_NOT_PROP: return "E_KERNEL_THEOREM_NOT_PROP";
        case S0_ERR_CIC_NOT_A_TYPE: return "E_KERNEL_NOT_A_TYPE";
        case S0_ERR_CIC_NOT_A_FUNCTION: return "E_KERNEL_NOT_A_FUNCTION";
        case S0_ERR_CIC_INVALID_PROJ: return "E_KERNEL_INVALID_PROJ";
        case S0_ERR_CIC_ILLEGAL_PROP_ELIM: return "E_KERNEL_ILLEGAL_PROP_ELIM";
        case S0_ERR_CIC_INVALID_NAT_LIT: return "E_KERNEL_INVALID_NAT_LIT";
        case S0_ERR_CIC_INVALID_QUOT: return "E_KERNEL_INVALID_QUOT";
        case S0_ERR_CIC_INVALID_IND: return "E_KERNEL_INVALID_IND";
        case S0_ERR_CIC_INVALID_CTOR: return "E_KERNEL_INVALID_CTOR";
        case S0_ERR_CIC_INVALID_REC: return "E_KERNEL_INVALID_REC";
        case S0_ERR_CIC_UNBOUND_BVAR: return "E_KERNEL_UNBOUND_BVAR";
        case S0_ERR_CIC_FUEL_EXHAUSTED: return "E_KERNEL_FUEL_EXHAUSTED";
        case S0_ERR_CIC_DEPTH_EXCEEDED: return "E_KERNEL_DEPTH_EXCEEDED";
        case S0_ERR_CIC_ARENA_FULL: return "E_KERNEL_ALLOC_EXCEEDED";
        case S0_ERR_CIC_WIRE_INVALID: return "E_DELTA_INVALID_TAG";
        case S0_ERR_CIC_UNPINNED_NESTED: return "E_DELTA_UNPINNED_NESTED_INDUCTIVE";
        case S0_ERR_CIC_CODE_BINDING_MISMATCH: return "E_DELTA_CODE_BINDING_MISMATCH";
        case S0_ERR_CIC_CODE_LEN_MISMATCH: return "E_BYTEARRAY_REF_LENGTH_MISMATCH";
        case S0_ERR_CIC_CODE_DIGEST_MISMATCH: return "E_BYTEARRAY_REF_DIGEST_MISMATCH";
        case S0_ERR_CIC_CODE_ZERO_DIGEST: return "E_BYTEARRAY_REF_ZERO_DIGEST";
        case S0_ERR_CIC_CODE_REF_INVALID: return "E_BYTEARRAY_REF_INVALID_VALUE_EXPR";
        case S0_ERR_CIC_CODE_NOT_REFERENCED: return "E_DELTA_CODE_NOT_REFERENCED";
        case S0_ERR_CIC_CODE_TOO_LARGE: return "E_BYTEARRAY_REF_CODE_TOO_LARGE";
        default: return "E_CIC_UNKNOWN";
    }
}

static int s0_cic_step(s0_cic_ctx *ctx) {
    if (ctx->steps >= ctx->limits.max_steps) {
        return S0_ERR_CIC_FUEL_EXHAUSTED;
    }
    ctx->steps++;
    return S0_CIC_OK;
}

/* =========================================================================
 * 2. Wire Cursor & Canonical LEB128 Decoding
 * ========================================================================= */

typedef struct {
    const s0_u8 *bytes;
    s0_usize     len;
    s0_usize     pos;
} s0_cic_cur;

static int s0_cic_cur_u8(s0_cic_cur *c, s0_u8 *out) {
    if (c->pos >= c->len) {
        return S0_ERR_CIC_WIRE_INVALID;
    }
    *out = c->bytes[c->pos++];
    return S0_CIC_OK;
}

static int s0_cic_cur_bool(s0_cic_cur *c, int *out) {
    s0_u8 b;
    int rc = s0_cic_cur_u8(c, &b);
    if (rc != S0_CIC_OK) { return rc; }
    if (b == 0u) { *out = 0; return S0_CIC_OK; }
    if (b == 1u) { *out = 1; return S0_CIC_OK; }
    return S0_ERR_CIC_WIRE_INVALID;
}

static int s0_cic_cur_var_u32(s0_cic_cur *c, s0_u32 *out) {
    s0_u32 acc = 0u;
    unsigned int shift = 0u;
    unsigned int n = 0u;
    for (;;) {
        s0_u8 b;
        int rc = s0_cic_cur_u8(c, &b);
        if (rc != S0_CIC_OK) { return rc; }
        if (n >= 5u) { return S0_ERR_CIC_WIRE_INVALID; }
        if (shift == 28u && (b & 0xf0u) != 0u) { return S0_ERR_CIC_WIRE_INVALID; }
        if (n > 0u && b == 0u) { return S0_ERR_CIC_WIRE_INVALID; }
        acc |= ((s0_u32)(b & 0x7fu)) << shift;
        if ((b & 0x80u) == 0u) {
            *out = acc;
            return S0_CIC_OK;
        }
        shift += 7u;
        n++;
    }
}

static int s0_cic_cur_var_u64(s0_cic_cur *c, s0_u64 *out) {
    s0_u32 lo = 0u;
    s0_u32 hi = 0u;
    unsigned int shift = 0u;
    unsigned int n = 0u;
    for (;;) {
        s0_u8 b;
        s0_u32 low7;
        int rc = s0_cic_cur_u8(c, &b);
        if (rc != S0_CIC_OK) { return rc; }
        if (n >= 10u) { return S0_ERR_CIC_WIRE_INVALID; }
        if (shift == 63u && b > 1u) { return S0_ERR_CIC_WIRE_INVALID; }
        if (n > 0u && b == 0u) { return S0_ERR_CIC_WIRE_INVALID; }
        low7 = (s0_u32)(b & 0x7fu);
        if (shift < 32u) {
            lo |= (low7 << shift);
            if (shift + 7u > 32u) {
                hi |= (low7 >> (32u - shift));
            }
        } else {
            hi |= (low7 << (shift - 32u));
        }
        if ((b & 0x80u) == 0u) {
            out->lo = lo;
            out->hi = hi;
            return S0_CIC_OK;
        }
        shift += 7u;
        n++;
    }
}

static int s0_cic_u64_to_u32(s0_u64 v, s0_u32 *out) {
    if (v.hi != 0u) {
        return S0_ERR_CIC_ARENA_FULL;
    }
    *out = v.lo;
    return S0_CIC_OK;
}

static int s0_cic_is_canon_decimal(const s0_u8 *s, s0_u32 len) {
    s0_u32 i;
    if (len == 0u) { return 0; }
    if (len > 1u && s[0] == (s0_u8)'0') { return 0; }
    for (i = 0u; i < len; i++) {
        if (s[i] < (s0_u8)'0' || s[i] > (s0_u8)'9') { return 0; }
    }
    return 1;
}

/* =========================================================================
 * 3. Canonical Hierarchical Name Table & Well-Known Name Matching
 * ========================================================================= */

static int s0_cic_name_intern(
    s0_cic_ctx *ctx,
    s0_u8 tag,
    s0_u32 canon_parent,
    s0_u32 str_idx,
    s0_u64 num_val,
    s0_u32 *out_id
) {
    s0_u32 h;
    s0_u32 mask = S0_CIC_NAME_HT_CAP - 1u;
    s0_u32 slot;
    s0_u32 probes;
    const s0_u8 *sbytes = 0;
    s0_u32 slen = 0u;

    h = s0_cic_mix32((s0_u32)tag, canon_parent);
    if (tag == 1u) {
        sbytes = ctx->wire + ctx->strings[str_idx].off;
        slen = ctx->strings[str_idx].len;
        h = s0_cic_mix32(h, s0_cic_hash_bytes(sbytes, slen));
    } else {
        h = s0_cic_mix32(h, num_val.lo);
        h = s0_cic_mix32(h, num_val.hi);
    }

    slot = h & mask;
    for (probes = 0u; probes < S0_CIC_NAME_HT_CAP; probes++) {
        s0_u32 entry = ctx->name_ht[slot];
        if (entry == 0u) {
            s0_u32 new_id;
            if (ctx->name_count >= S0_CIC_MAX_NAMES) {
                return S0_ERR_CIC_ARENA_FULL;
            }
            new_id = ctx->name_count + 1u;
            ctx->names[ctx->name_count].tag = tag;
            ctx->names[ctx->name_count].parent = canon_parent;
            ctx->names[ctx->name_count].str_idx = str_idx;
            ctx->names[ctx->name_count].num_val = num_val;
            ctx->names[ctx->name_count].hash = h;
            ctx->name_count = new_id;
            ctx->name_ht[slot] = new_id;
            *out_id = new_id;
            return S0_CIC_OK;
        }
        {
            const s0_cic_name *nm = &ctx->names[entry - 1u];
            if (nm->hash == h && nm->tag == tag && nm->parent == canon_parent) {
                if (tag == 1u) {
                    const s0_u8 *eb = ctx->wire + ctx->strings[nm->str_idx].off;
                    s0_u32 el = ctx->strings[nm->str_idx].len;
                    if (el == slen && s0_cic_memeq(eb, sbytes, (s0_usize)slen)) {
                        *out_id = entry;
                        return S0_CIC_OK;
                    }
                } else {
                    if (nm->num_val.lo == num_val.lo && nm->num_val.hi == num_val.hi) {
                        *out_id = entry;
                        return S0_CIC_OK;
                    }
                }
            }
        }
        slot = (slot + 1u) & mask;
    }
    return S0_ERR_CIC_ARENA_FULL;
}

static int s0_cic_name_seg_eq(const s0_cic_ctx *ctx, s0_u32 canon_id, const char *seg, s0_u32 seg_len) {
    const s0_cic_name *nm;
    const s0_u8 *sb;
    s0_u32 sl;
    if (canon_id == 0u || canon_id > ctx->name_count) {
        return 0;
    }
    nm = &ctx->names[canon_id - 1u];
    if (nm->tag != 1u) {
        return 0;
    }
    sb = ctx->wire + ctx->strings[nm->str_idx].off;
    sl = ctx->strings[nm->str_idx].len;
    return (sl == seg_len && s0_cic_memeq(sb, (const s0_u8 *)seg, (s0_usize)seg_len)) ? 1 : 0;
}

static int s0_cic_name_eq1(const s0_cic_ctx *ctx, s0_u32 id, const char *s0, s0_u32 l0) {
    if (id == 0u || id > ctx->name_count) { return 0; }
    if (ctx->names[id - 1u].parent != 0u) { return 0; }
    return s0_cic_name_seg_eq(ctx, id, s0, l0);
}

static int s0_cic_name_eq2(const s0_cic_ctx *ctx, s0_u32 id,
                           const char *s0, s0_u32 l0, const char *s1, s0_u32 l1) {
    s0_u32 p;
    if (id == 0u || id > ctx->name_count) { return 0; }
    if (!s0_cic_name_seg_eq(ctx, id, s1, l1)) { return 0; }
    p = ctx->names[id - 1u].parent;
    return s0_cic_name_eq1(ctx, p, s0, l0);
}

static int s0_cic_name_eq3(const s0_cic_ctx *ctx, s0_u32 id,
                           const char *s0, s0_u32 l0,
                           const char *s1, s0_u32 l1,
                           const char *s2, s0_u32 l2) {
    s0_u32 p;
    if (id == 0u || id > ctx->name_count) { return 0; }
    if (!s0_cic_name_seg_eq(ctx, id, s2, l2)) { return 0; }
    p = ctx->names[id - 1u].parent;
    return s0_cic_name_eq2(ctx, p, s0, l0, s1, l1);
}

/* Check if canon_id == "<ind_canon_id>.rec" */
static int s0_cic_name_is_dot_rec(const s0_cic_ctx *ctx, s0_u32 rec_id, s0_u32 ind_id) {
    if (rec_id == 0u || rec_id > ctx->name_count) { return 0; }
    if (ctx->names[rec_id - 1u].parent != ind_id) { return 0; }
    return s0_cic_name_seg_eq(ctx, rec_id, "rec", 3u);
}

/* Find canonical name ID for "<parent_id>.rec" if it exists in table (0 if not). */
static s0_u32 s0_cic_find_dot_rec(const s0_cic_ctx *ctx, s0_u32 ind_id) {
    s0_u32 i;
    for (i = 1u; i <= ctx->name_count; i++) {
        if (ctx->names[i - 1u].parent == ind_id && s0_cic_name_seg_eq(ctx, i, "rec", 3u)) {
            return i;
        }
    }
    return 0u;
}

static s0_u32 s0_cic_lookup_decl(const s0_cic_ctx *ctx, s0_u32 canon_name) {
    if (canon_name == 0u || canon_name > ctx->name_count) {
        return S0_CIC_NONE;
    }
    return ctx->decl_by_name[canon_name];
}

/* =========================================================================
 * 4. Universe Level Arena & Exact Semantic Algebra (Zero Recursion)
 * ========================================================================= */

static int s0_cic_lvl_alloc(s0_cic_ctx *ctx, s0_u8 tag, s0_u32 a, s0_u32 b, s0_u32 *out) {
    s0_u32 h;
    s0_u32 mask = S0_CIC_LVL_HT_CAP - 1u;
    s0_u32 slot;
    s0_u32 probes;

    if (tag == S0_CIC_LVL_ZERO) {
        *out = 0u;
        return S0_CIC_OK;
    }
    h = s0_cic_mix32(s0_cic_mix32((s0_u32)tag, a), b);
    slot = h & mask;
    for (probes = 0u; probes < S0_CIC_LVL_HT_CAP; probes++) {
        s0_u32 entry = ctx->lvl_ht[slot];
        if (entry == S0_CIC_NONE) {
            s0_u32 id;
            if (ctx->level_count >= S0_CIC_MAX_LEVELS) {
                return S0_ERR_CIC_ARENA_FULL;
            }
            id = ctx->level_count++;
            ctx->levels[id].tag = tag;
            ctx->levels[id].a = a;
            ctx->levels[id].b = b;
            ctx->lvl_ht[slot] = id;
            *out = id;
            return S0_CIC_OK;
        }
        if (ctx->levels[entry].tag == tag
            && ctx->levels[entry].a == a
            && ctx->levels[entry].b == b) {
            *out = entry;
            return S0_CIC_OK;
        }
        slot = (slot + 1u) & mask;
    }
    return S0_ERR_CIC_ARENA_FULL;
}

static int s0_cic_lvl_succ(s0_cic_ctx *ctx, s0_u32 a, s0_u32 *out) {
    return s0_cic_lvl_alloc(ctx, S0_CIC_LVL_SUCC, a, 0u, out);
}

static int s0_cic_lvl_add_offset(s0_cic_ctx *ctx, s0_u32 base, s0_u32 off, s0_u32 *out) {
    s0_u32 cur = base;
    s0_u32 i;
    int rc;
    for (i = 0u; i < off; i++) {
        rc = s0_cic_lvl_succ(ctx, cur, &cur);
        if (rc != S0_CIC_OK) { return rc; }
    }
    *out = cur;
    return S0_CIC_OK;
}

static int s0_cic_lvl_to_offset(const s0_cic_ctx *ctx, s0_u32 id, s0_u32 *base_out, s0_u32 *off_out) {
    s0_u32 cur = id;
    s0_u32 off = 0u;
    s0_u32 fuel = 512u;
    while (fuel > 0u) {
        if (cur >= ctx->level_count) {
            return S0_ERR_CIC_DEPTH_EXCEEDED;
        }
        if (ctx->levels[cur].tag != S0_CIC_LVL_SUCC) {
            *base_out = cur;
            *off_out = off;
            return S0_CIC_OK;
        }
        cur = ctx->levels[cur].a;
        off++;
        fuel--;
    }
    return S0_ERR_CIC_DEPTH_EXCEEDED;
}

static int s0_cic_lvl_is_def_nonzero(const s0_cic_ctx *ctx, s0_u32 id, int *out) {
    s0_u32 st[256];
    s0_u32 sp = 0u;
    s0_u32 fuel = 512u;
    st[sp++] = id;
    while (sp > 0u) {
        s0_u32 cur;
        s0_u8 tag;
        if (fuel == 0u) {
            return S0_ERR_CIC_DEPTH_EXCEEDED;
        }
        fuel--;
        cur = st[--sp];
        if (cur >= ctx->level_count) {
            return S0_ERR_CIC_DEPTH_EXCEEDED;
        }
        tag = ctx->levels[cur].tag;
        if (tag == S0_CIC_LVL_SUCC) {
            *out = 1;
            return S0_CIC_OK;
        } else if (tag == S0_CIC_LVL_MAX) {
            if (sp + 2u > 256u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            st[sp++] = ctx->levels[cur].b;
            st[sp++] = ctx->levels[cur].a;
        } else if (tag == S0_CIC_LVL_IMAX) {
            if (sp + 1u > 256u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            st[sp++] = ctx->levels[cur].b;
        }
    }
    *out = 0;
    return S0_CIC_OK;
}

static int s0_cic_lvl_mk_max(s0_cic_ctx *ctx, s0_u32 a, s0_u32 b, s0_u32 *out) {
    s0_u32 ba, oa, bb, ob;
    s0_u32 common;
    s0_u32 a_rem, b_rem, m;
    int rc;

    if (a == b) { *out = a; return S0_CIC_OK; }
    if (a == 0u) { *out = b; return S0_CIC_OK; }
    if (b == 0u) { *out = a; return S0_CIC_OK; }

    rc = s0_cic_lvl_to_offset(ctx, a, &ba, &oa);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_lvl_to_offset(ctx, b, &bb, &ob);
    if (rc != S0_CIC_OK) { return rc; }

    if (ba == bb) {
        *out = (oa >= ob) ? a : b;
        return S0_CIC_OK;
    }
    if (oa > 0u && ob > 0u) {
        common = (oa <= ob) ? oa : ob;
        rc = s0_cic_lvl_add_offset(ctx, ba, oa - common, &a_rem);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_lvl_add_offset(ctx, bb, ob - common, &b_rem);
        if (rc != S0_CIC_OK) { return rc; }
        /* Now min(oa - common, ob - common) == 0, so no common Succ remains. */
        if (a_rem == b_rem) {
            m = a_rem;
        } else if (a_rem == 0u) {
            m = b_rem;
        } else if (b_rem == 0u) {
            m = a_rem;
        } else {
            rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_MAX, a_rem, b_rem, &m);
            if (rc != S0_CIC_OK) { return rc; }
        }
        return s0_cic_lvl_add_offset(ctx, m, common, out);
    }
    return s0_cic_lvl_alloc(ctx, S0_CIC_LVL_MAX, a, b, out);
}

static int s0_cic_lvl_mk_imax(s0_cic_ctx *ctx, s0_u32 a, s0_u32 b, s0_u32 *out) {
    int nz = 0;
    int rc;
    if (b == 0u) { *out = 0u; return S0_CIC_OK; }
    rc = s0_cic_lvl_is_def_nonzero(ctx, b, &nz);
    if (rc != S0_CIC_OK) { return rc; }
    if (nz) {
        return s0_cic_lvl_mk_max(ctx, a, b, out);
    }
    if (a == 0u || a == b) { *out = b; return S0_CIC_OK; }
    return s0_cic_lvl_alloc(ctx, S0_CIC_LVL_IMAX, a, b, out);
}

/* Iterative post-order universe parameter instantiation. */
static int s0_cic_lvl_inst_params(
    s0_cic_ctx *ctx,
    s0_u32 id,
    const s0_u32 *params,
    const s0_u32 *args,
    s0_u32 nparams,
    s0_u32 *out
) {
    s0_u32 w_id[S0_CIC_LVL_WORK_CAP];
    s0_u8  w_ph[S0_CIC_LVL_WORK_CAP];
    s0_u32 res[S0_CIC_LVL_WORK_CAP];
    s0_u32 wsp = 0u;
    s0_u32 rsp = 0u;
    int rc;

    if (nparams == 0u) {
        *out = id;
        return S0_CIC_OK;
    }
    w_id[wsp] = id;
    w_ph[wsp] = 0u;
    wsp++;

    while (wsp > 0u) {
        s0_u32 cur;
        s0_u8 ph;
        s0_u8 tag;
        wsp--;
        cur = w_id[wsp];
        ph = w_ph[wsp];
        tag = ctx->levels[cur].tag;
        if (ph == 0u) {
            if (tag == S0_CIC_LVL_ZERO) {
                if (rsp >= S0_CIC_LVL_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                res[rsp++] = 0u;
            } else if (tag == S0_CIC_LVL_PARAM) {
                s0_u32 p = ctx->levels[cur].a;
                s0_u32 k;
                s0_u32 found = cur;
                for (k = 0u; k < nparams; k++) {
                    if (params[k] == p) {
                        found = args[k];
                        break;
                    }
                }
                if (rsp >= S0_CIC_LVL_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                res[rsp++] = found;
            } else if (tag == S0_CIC_LVL_SUCC) {
                if (wsp + 2u > S0_CIC_LVL_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                w_id[wsp] = cur; w_ph[wsp] = 1u; wsp++;
                w_id[wsp] = ctx->levels[cur].a; w_ph[wsp] = 0u; wsp++;
            } else {
                if (wsp + 3u > S0_CIC_LVL_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                w_id[wsp] = cur; w_ph[wsp] = 1u; wsp++;
                w_id[wsp] = ctx->levels[cur].b; w_ph[wsp] = 0u; wsp++;
                w_id[wsp] = ctx->levels[cur].a; w_ph[wsp] = 0u; wsp++;
            }
        } else {
            s0_u32 val = 0u;
            if (tag == S0_CIC_LVL_SUCC) {
                s0_u32 na = res[--rsp];
                rc = s0_cic_lvl_succ(ctx, na, &val);
                if (rc != S0_CIC_OK) { return rc; }
            } else if (tag == S0_CIC_LVL_MAX) {
                s0_u32 nb = res[--rsp];
                s0_u32 na = res[--rsp];
                rc = s0_cic_lvl_mk_max(ctx, na, nb, &val);
                if (rc != S0_CIC_OK) { return rc; }
            } else {
                s0_u32 nb = res[--rsp];
                s0_u32 na = res[--rsp];
                rc = s0_cic_lvl_mk_imax(ctx, na, nb, &val);
                if (rc != S0_CIC_OK) { return rc; }
            }
            if (rsp >= S0_CIC_LVL_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            res[rsp++] = val;
        }
    }
    *out = res[0];
    return S0_CIC_OK;
}

static int s0_cic_lvl_find_imax_param(const s0_cic_ctx *ctx, s0_u32 id, s0_u32 *param_out) {
    s0_u32 st[256];
    s0_u32 sp = 0u;
    s0_u32 fuel = 512u;
    st[sp++] = id;
    while (sp > 0u && fuel > 0u) {
        s0_u32 cur = st[--sp];
        s0_u8 tag = ctx->levels[cur].tag;
        fuel--;
        if (tag == S0_CIC_LVL_SUCC) {
            if (sp < 256u) { st[sp++] = ctx->levels[cur].a; }
        } else if (tag == S0_CIC_LVL_MAX) {
            if (sp + 2u <= 256u) {
                st[sp++] = ctx->levels[cur].b;
                st[sp++] = ctx->levels[cur].a;
            }
        } else if (tag == S0_CIC_LVL_IMAX) {
            s0_u32 b = ctx->levels[cur].b;
            if (ctx->levels[b].tag == S0_CIC_LVL_PARAM) {
                *param_out = ctx->levels[b].a;
                return 1;
            }
            if (sp + 2u <= 256u) {
                st[sp++] = ctx->levels[cur].a;
                st[sp++] = b;
            }
        }
    }
    return 0;
}

typedef struct {
    s0_u8  mode; /* 0 = GOAL, 1 = AND_SECOND, 2 = OR_SECOND */
    s0_u32 a;
    s0_u32 b;
    long   bal;
    s0_u32 depth;
} s0_cic_leq_frame;

/* Iterative semantic universe inequality: eval(a) <= eval(b) + balance. */
static int s0_cic_lvl_leq(s0_cic_ctx *ctx, s0_u32 a_in, s0_u32 b_in, long bal_in, int *out) {
    s0_cic_leq_frame st[S0_CIC_LVL_LEQ_CAP];
    s0_u32 sp = 0u;
    int ret = 0;
    int rc;

    st[0].mode = 0u;
    st[0].a = a_in;
    st[0].b = b_in;
    st[0].bal = bal_in;
    st[0].depth = 0u;
    sp = 1u;

    while (sp > 0u) {
        s0_cic_leq_frame *f = &st[sp - 1u];
        rc = s0_cic_step(ctx);
        if (rc != S0_CIC_OK) { return rc; }

        if (f->mode == 1u) {
            /* AND_SECOND: if first branch failed, whole AND is false. */
            if (!ret) {
                sp--;
                continue;
            }
            f->mode = 0u;
            continue;
        }
        if (f->mode == 2u) {
            /* OR_SECOND: if first branch succeeded, whole OR is true. */
            if (ret) {
                sp--;
                continue;
            }
            f->mode = 0u;
            continue;
        }

        /* GOAL */
        if (f->depth > 96u) {
            return S0_ERR_CIC_DEPTH_EXCEEDED;
        }
        if (f->a == f->b && f->bal >= 0L) {
            ret = 1;
            sp--;
            continue;
        }
        {
            s0_u32 im_param = 0u;
            if (s0_cic_lvl_find_imax_param(ctx, f->a, &im_param)
                || s0_cic_lvl_find_imax_param(ctx, f->b, &im_param)) {
                s0_u32 zero_id = 0u;
                s0_u32 p_node = 0u;
                s0_u32 sp_node = 0u;
                s0_u32 a0, b0, a1, b1;
                long saved_bal = f->bal;
                s0_u32 next_d = f->depth + 1u;

                rc = s0_cic_lvl_inst_params(ctx, f->a, &im_param, &zero_id, 1u, &a0);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_lvl_inst_params(ctx, f->b, &im_param, &zero_id, 1u, &b0);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, im_param, 0u, &p_node);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_lvl_succ(ctx, p_node, &sp_node);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_lvl_inst_params(ctx, f->a, &im_param, &sp_node, 1u, &a1);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_lvl_inst_params(ctx, f->b, &im_param, &sp_node, 1u, &b1);
                if (rc != S0_CIC_OK) { return rc; }

                if (sp >= S0_CIC_LVL_LEQ_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                f->mode = 1u;
                f->a = a1; f->b = b1; f->bal = saved_bal; f->depth = next_d;
                st[sp].mode = 0u;
                st[sp].a = a0; st[sp].b = b0; st[sp].bal = saved_bal; st[sp].depth = next_d;
                sp++;
                continue;
            }
        }
        {
            s0_u32 ba, oa, bb, ob;
            long net;
            s0_cic_level na, nb;
            s0_u32 next_d = f->depth + 1u;

            rc = s0_cic_lvl_to_offset(ctx, f->a, &ba, &oa);
            if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_lvl_to_offset(ctx, f->b, &bb, &ob);
            if (rc != S0_CIC_OK) { return rc; }
            if (oa > 1000000u || ob > 1000000u
                || f->bal > 1000000L || f->bal < -1000000L) {
                return S0_ERR_CIC_DEPTH_EXCEEDED;
            }
            net = f->bal + (long)ob - (long)oa;
            na = ctx->levels[ba];
            nb = ctx->levels[bb];

            if (na.tag == S0_CIC_LVL_ZERO && net >= 0L) {
                ret = 1;
                sp--;
                continue;
            }
            if (na.tag == S0_CIC_LVL_MAX) {
                if (sp >= S0_CIC_LVL_LEQ_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                f->mode = 1u;
                f->a = na.b; f->b = bb; f->bal = net; f->depth = next_d;
                st[sp].mode = 0u;
                st[sp].a = na.a; st[sp].b = bb; st[sp].bal = net; st[sp].depth = next_d;
                sp++;
                continue;
            }
            if (nb.tag == S0_CIC_LVL_MAX) {
                if (sp >= S0_CIC_LVL_LEQ_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                f->mode = 2u;
                f->a = ba; f->b = nb.b; f->bal = net; f->depth = next_d;
                st[sp].mode = 0u;
                st[sp].a = ba; st[sp].b = nb.a; st[sp].bal = net; st[sp].depth = next_d;
                sp++;
                continue;
            }
            if (na.tag == S0_CIC_LVL_ZERO) {
                ret = (net >= 0L) ? 1 : 0;
                sp--;
                continue;
            }
            if (na.tag == S0_CIC_LVL_PARAM && nb.tag == S0_CIC_LVL_PARAM) {
                ret = (na.a == nb.a && net >= 0L) ? 1 : 0;
                sp--;
                continue;
            }
            if (na.tag == S0_CIC_LVL_IMAX) {
                if (na.b == 0u) {
                    ret = (net >= 0L) ? 1 : 0;
                    sp--;
                    continue;
                }
                if (sp >= S0_CIC_LVL_LEQ_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                f->mode = 1u;
                f->a = na.b; f->b = bb; f->bal = net; f->depth = next_d;
                st[sp].mode = 0u;
                st[sp].a = na.a; st[sp].b = bb; st[sp].bal = net; st[sp].depth = next_d;
                sp++;
                continue;
            }
            if (nb.tag == S0_CIC_LVL_IMAX) {
                int nz = 0;
                rc = s0_cic_lvl_is_def_nonzero(ctx, nb.b, &nz);
                if (rc != S0_CIC_OK) { return rc; }
                if (nz) {
                    if (sp >= S0_CIC_LVL_LEQ_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                    f->mode = 2u;
                    f->a = ba; f->b = nb.a; f->bal = net; f->depth = next_d;
                    st[sp].mode = 0u;
                    st[sp].a = ba; st[sp].b = nb.b; st[sp].bal = net; st[sp].depth = next_d;
                    sp++;
                    continue;
                }
                f->a = ba; f->b = nb.b; f->bal = net; f->depth = next_d;
                continue;
            }
            ret = 0;
            sp--;
        }
    }
    *out = ret;
    return S0_CIC_OK;
}

static int s0_cic_lvl_eq(s0_cic_ctx *ctx, s0_u32 a, s0_u32 b, int *out) {
    int le1 = 0;
    int le2 = 0;
    int rc;
    if (a == b) { *out = 1; return S0_CIC_OK; }
    rc = s0_cic_lvl_leq(ctx, a, b, 0L, &le1);
    if (rc != S0_CIC_OK) { return rc; }
    if (!le1) { *out = 0; return S0_CIC_OK; }
    rc = s0_cic_lvl_leq(ctx, b, a, 0L, &le2);
    if (rc != S0_CIC_OK) { return rc; }
    *out = le2;
    return S0_CIC_OK;
}

/* Strict Sort 0 (Prop) guard: NEVER accepts a bare universe Param. */
static int s0_cic_lvl_is_zero(s0_cic_ctx *ctx, s0_u32 a, int *out) {
    if (a == 0u) { *out = 1; return S0_CIC_OK; }
    if (ctx->levels[a].tag == S0_CIC_LVL_PARAM) { *out = 0; return S0_CIC_OK; }
    return s0_cic_lvl_eq(ctx, a, 0u, out);
}

static int s0_cic_lvl_list_eq(s0_cic_ctx *ctx, s0_u32 off1, s0_u32 off2, s0_u32 len, int *out) {
    s0_u32 i;
    int eq = 0;
    int rc;
    for (i = 0u; i < len; i++) {
        rc = s0_cic_lvl_eq(ctx, ctx->lvl_list_pool[off1 + i], ctx->lvl_list_pool[off2 + i], &eq);
        if (rc != S0_CIC_OK) { return rc; }
        if (!eq) { *out = 0; return S0_CIC_OK; }
    }
    *out = 1;
    return S0_CIC_OK;
}

/* =========================================================================
 * 5. Literal Interning & Hash-Consed Expression Arena
 * ========================================================================= */

static int s0_cic_lit_intern(s0_cic_ctx *ctx, const s0_u8 *bytes, s0_u32 len, s0_u8 is_str, s0_u32 *out) {
    s0_u32 i;
    for (i = 0u; i < ctx->lit_count; i++) {
        if (ctx->lits[i].is_str == is_str
            && ctx->lits[i].len == len
            && s0_cic_memeq(ctx->lit_buf + ctx->lits[i].off, bytes, (s0_usize)len)) {
            *out = i;
            return S0_CIC_OK;
        }
    }
    if (ctx->lit_count >= S0_CIC_MAX_LITS || len > S0_CIC_LIT_BUF_CAP - ctx->lit_buf_len) {
        return S0_ERR_CIC_ARENA_FULL;
    }
    i = ctx->lit_count++;
    ctx->lits[i].off = ctx->lit_buf_len;
    ctx->lits[i].len = len;
    ctx->lits[i].is_str = is_str;
    s0_cic_memcpy(ctx->lit_buf + ctx->lit_buf_len, bytes, (s0_usize)len);
    ctx->lit_buf_len += len;
    *out = i;
    return S0_CIC_OK;
}

static s0_u32 s0_cic_u32_max(s0_u32 a, s0_u32 b) {
    return (a > b) ? a : b;
}

static s0_u32 s0_cic_sub1_sat(s0_u32 a) {
    return (a > 0u) ? (a - 1u) : 0u;
}

static int s0_cic_expr_alloc(
    s0_cic_ctx *ctx,
    s0_u8 tag,
    s0_u16 extra,
    s0_u32 c0,
    s0_u32 c1,
    s0_u32 c2,
    s0_u32 *out
) {
    s0_u32 h;
    s0_u32 mask = S0_CIC_EXPR_HT_CAP - 1u;
    s0_u32 slot;
    s0_u32 probes;
    s0_u32 k;

    h = s0_cic_mix32((s0_u32)tag, (s0_u32)extra);
    h = s0_cic_mix32(h, c0);
    if (tag == S0_CIC_EXPR_CONST) {
        for (k = 0u; k < (s0_u32)extra; k++) {
            h = s0_cic_mix32(h, ctx->lvl_list_pool[c1 + k]);
        }
    } else {
        h = s0_cic_mix32(h, c1);
        h = s0_cic_mix32(h, c2);
    }

    slot = h & mask;
    for (probes = 0u; probes < S0_CIC_EXPR_HT_CAP; probes++) {
        s0_u32 entry = ctx->expr_ht[slot];
        if (entry == S0_CIC_NONE) {
            s0_u32 id;
            s0_u32 lbr = 0u;
            s0_u8 hfv = 0u;
            if (ctx->expr_count >= ctx->limits.max_exprs
                || ctx->expr_count >= S0_CIC_MAX_EXPRS) {
                return S0_ERR_CIC_ARENA_FULL;
            }
            if (tag == S0_CIC_EXPR_BVAR) {
                lbr = (c0 < 0xffffffffu) ? (c0 + 1u) : 0xffffffffu;
            } else if (tag == S0_CIC_EXPR_FVAR) {
                hfv = 1u;
            } else if (tag == S0_CIC_EXPR_APP) {
                lbr = s0_cic_u32_max(ctx->exprs[c0].loose_bvar, ctx->exprs[c1].loose_bvar);
                hfv = (s0_u8)(ctx->exprs[c0].has_fvar | ctx->exprs[c1].has_fvar);
            } else if (tag == S0_CIC_EXPR_LAM || tag == S0_CIC_EXPR_FORALL) {
                lbr = s0_cic_u32_max(ctx->exprs[c0].loose_bvar, s0_cic_sub1_sat(ctx->exprs[c1].loose_bvar));
                hfv = (s0_u8)(ctx->exprs[c0].has_fvar | ctx->exprs[c1].has_fvar);
            } else if (tag == S0_CIC_EXPR_LET) {
                lbr = s0_cic_u32_max(
                    s0_cic_u32_max(ctx->exprs[c0].loose_bvar, ctx->exprs[c1].loose_bvar),
                    s0_cic_sub1_sat(ctx->exprs[c2].loose_bvar)
                );
                hfv = (s0_u8)(ctx->exprs[c0].has_fvar | ctx->exprs[c1].has_fvar | ctx->exprs[c2].has_fvar);
            } else if (tag == S0_CIC_EXPR_PROJ) {
                lbr = ctx->exprs[c2].loose_bvar;
                hfv = ctx->exprs[c2].has_fvar;
            } else if (tag == S0_CIC_EXPR_MDATA) {
                lbr = ctx->exprs[c0].loose_bvar;
                hfv = ctx->exprs[c0].has_fvar;
            }
            id = ctx->expr_count++;
            ctx->exprs[id].tag = tag;
            ctx->exprs[id].has_fvar = hfv;
            ctx->exprs[id].extra = extra;
            ctx->exprs[id].loose_bvar = lbr;
            ctx->exprs[id].c0 = c0;
            ctx->exprs[id].c1 = c1;
            ctx->exprs[id].c2 = c2;
            ctx->whnf_cache[id] = S0_CIC_NONE;
            ctx->inferred_cache[id] = S0_CIC_NONE;
            ctx->checked_cache[id] = S0_CIC_NONE;
            ctx->expr_ht[slot] = id;
            *out = id;
            return S0_CIC_OK;
        }
        {
            const s0_cic_expr *e = &ctx->exprs[entry];
            if (e->tag == tag && e->extra == extra && e->c0 == c0) {
                if (tag == S0_CIC_EXPR_CONST) {
                    int same = 1;
                    for (k = 0u; k < (s0_u32)extra; k++) {
                        if (ctx->lvl_list_pool[e->c1 + k] != ctx->lvl_list_pool[c1 + k]) {
                            same = 0;
                            break;
                        }
                    }
                    if (same) {
                        *out = entry;
                        return S0_CIC_OK;
                    }
                } else if (e->c1 == c1 && e->c2 == c2) {
                    *out = entry;
                    return S0_CIC_OK;
                }
            }
        }
        slot = (slot + 1u) & mask;
    }
    return S0_ERR_CIC_ARENA_FULL;
}

static int s0_cic_mk_const(s0_cic_ctx *ctx, s0_u32 canon_name, const s0_u32 *us, s0_u32 us_len, s0_u32 *out) {
    s0_u32 saved_len = ctx->lvl_list_len;
    s0_u32 off = saved_len;
    s0_u32 i;
    int rc;

    if (us_len > 65535u || us_len > S0_CIC_MAX_LVL_LIST - ctx->lvl_list_len) {
        return S0_ERR_CIC_ARENA_FULL;
    }
    for (i = 0u; i < us_len; i++) {
        ctx->lvl_list_pool[ctx->lvl_list_len++] = us[i];
    }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_CONST, (s0_u16)us_len, canon_name, off, 0u, out);
    if (rc != S0_CIC_OK) {
        ctx->lvl_list_len = saved_len;
        return rc;
    }
    if (ctx->exprs[*out].c1 != off) {
        ctx->lvl_list_len = saved_len;
    }
    return S0_CIC_OK;
}

static int s0_cic_mk_apps(s0_cic_ctx *ctx, s0_u32 f, const s0_u32 *args, s0_u32 nargs, s0_u32 *out) {
    s0_u32 cur = f;
    s0_u32 i;
    int rc;
    for (i = 0u; i < nargs; i++) {
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, cur, args[i], 0u, &cur);
        if (rc != S0_CIC_OK) { return rc; }
    }
    *out = cur;
    return S0_CIC_OK;
}

static int s0_cic_decompose_app(s0_cic_ctx *ctx, s0_u32 e, s0_u32 *head_out,
                                s0_u32 *arg_base_out, s0_u32 *arg_len_out) {
    s0_u32 base = ctx->arg_sp;
    s0_u32 cur = e;
    s0_u32 n = 0u;
    s0_u32 i;
    while (ctx->exprs[cur].tag == S0_CIC_EXPR_APP) {
        if (ctx->arg_sp >= S0_CIC_ARG_POOL_CAP) {
            ctx->arg_sp = base;
            return S0_ERR_CIC_ARENA_FULL;
        }
        ctx->arg_pool[ctx->arg_sp++] = ctx->exprs[cur].c1;
        cur = ctx->exprs[cur].c0;
        n++;
    }
    /* Reverse collected args in place to restore left-to-right application order. */
    for (i = 0u; i < n / 2u; i++) {
        s0_u32 tmp = ctx->arg_pool[base + i];
        ctx->arg_pool[base + i] = ctx->arg_pool[base + n - 1u - i];
        ctx->arg_pool[base + n - 1u - i] = tmp;
    }
    *head_out = cur;
    *arg_base_out = base;
    *arg_len_out = n;
    return S0_CIC_OK;
}

static int s0_cic_push_local(s0_cic_ctx *ctx, s0_u32 ty, int has_val, s0_u32 val,
                             s0_u32 *fv_id_out, s0_u32 *fv_expr_out) {
    s0_u32 id;
    int rc;
    if (ctx->lctx_len >= S0_CIC_LCTX_CAP) {
        return S0_ERR_CIC_DEPTH_EXCEEDED;
    }
    id = ctx->next_fvar_id++;
    ctx->lctx[ctx->lctx_len].id = id;
    ctx->lctx[ctx->lctx_len].ty = ty;
    ctx->lctx[ctx->lctx_len].has_val = has_val;
    ctx->lctx[ctx->lctx_len].val = val;
    ctx->lctx_len++;
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FVAR, 0u, id, 0u, 0u, fv_expr_out);
    if (rc != S0_CIC_OK) {
        ctx->lctx_len--;
        return rc;
    }
    if (fv_id_out != 0) {
        *fv_id_out = id;
    }
    return S0_CIC_OK;
}

static int s0_cic_lookup_local(const s0_cic_ctx *ctx, s0_u32 fv_id, s0_cic_local *out) {
    s0_u32 i = ctx->lctx_len;
    while (i > 0u) {
        i--;
        if (ctx->lctx[i].id == fv_id) {
            out->id = ctx->lctx[i].id;
            out->ty = ctx->lctx[i].ty;
            out->has_val = ctx->lctx[i].has_val;
            out->val = ctx->lctx[i].val;
            return 1;
        }
    }
    return 0;
}

/* =========================================================================
 * 6. Iterative DAG-Shared Expression Transforms (Zero Recursion)
 * ========================================================================= */

static void s0_cic_memo_reset(s0_cic_ctx *ctx) {
    ctx->memo_gen++;
    if (ctx->memo_gen == 0u) {
        s0_u32 i;
        for (i = 0u; i < S0_CIC_MEMO_HT_CAP; i++) {
            ctx->memo_ht[i].gen = 0u;
        }
        ctx->memo_gen = 1u;
    }
}

static int s0_cic_memo_get(const s0_cic_ctx *ctx, s0_u32 key_e, s0_u32 key_off, s0_u32 *val_out) {
    s0_u32 mask = S0_CIC_MEMO_HT_CAP - 1u;
    s0_u32 slot = s0_cic_mix32(key_e, key_off) & mask;
    s0_u32 probes;
    for (probes = 0u; probes < 16u; probes++) {
        const s0_cic_memo_slot *s = &ctx->memo_ht[slot];
        if (s->gen != ctx->memo_gen) {
            return 0;
        }
        if (s->key_e == key_e && s->key_off == key_off) {
            *val_out = s->val;
            return 1;
        }
        slot = (slot + 1u) & mask;
    }
    return 0;
}

static void s0_cic_memo_put(s0_cic_ctx *ctx, s0_u32 key_e, s0_u32 key_off, s0_u32 val) {
    s0_u32 mask = S0_CIC_MEMO_HT_CAP - 1u;
    s0_u32 slot = s0_cic_mix32(key_e, key_off) & mask;
    s0_u32 probes;
    for (probes = 0u; probes < 16u; probes++) {
        s0_cic_memo_slot *s = &ctx->memo_ht[slot];
        if (s->gen != ctx->memo_gen || (s->key_e == key_e && s->key_off == key_off)) {
            s->gen = ctx->memo_gen;
            s->key_e = key_e;
            s->key_off = key_off;
            s->val = val;
            return;
        }
        slot = (slot + 1u) & mask;
    }
}

/* Iterative BVar lift: shift all BVar(idx >= cutoff) up by amount.
 * Uses local stack so it may safely be invoked from inside instantiate_rev. */
static int s0_cic_expr_lift(s0_cic_ctx *ctx, s0_u32 root, s0_u32 amount, s0_u32 cutoff, s0_u32 *out) {
    s0_u32 w_e[512];
    s0_u32 w_c[512];
    s0_u8  w_p[512];
    s0_u32 res[512];
    s0_u32 wsp = 0u;
    s0_u32 rsp = 0u;
    int rc;

    if (amount == 0u || ctx->exprs[root].loose_bvar <= cutoff) {
        *out = root;
        return S0_CIC_OK;
    }

    w_e[0] = root; w_c[0] = cutoff; w_p[0] = 0u;
    wsp = 1u;

    while (wsp > 0u) {
        s0_u32 cur;
        s0_u32 cut;
        s0_u8 ph;
        s0_cic_expr node;
        rc = s0_cic_step(ctx);
        if (rc != S0_CIC_OK) { return rc; }

        wsp--;
        cur = w_e[wsp]; cut = w_c[wsp]; ph = w_p[wsp];
        node = ctx->exprs[cur];

        if (ph == 0u) {
            if (node.loose_bvar <= cut) {
                if (rsp >= 512u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                res[rsp++] = cur;
            } else if (node.tag == S0_CIC_EXPR_BVAR) {
                s0_u32 nv = cur;
                if (node.c0 >= cut) {
                    if (node.c0 > 0xffffffffu - amount) { return S0_ERR_CIC_ARENA_FULL; }
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, node.c0 + amount, 0u, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
                if (rsp >= 512u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                res[rsp++] = nv;
            } else if (node.tag == S0_CIC_EXPR_APP) {
                if (wsp + 3u > 512u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                w_e[wsp] = cur; w_c[wsp] = cut; w_p[wsp] = 1u; wsp++;
                w_e[wsp] = node.c1; w_c[wsp] = cut; w_p[wsp] = 0u; wsp++;
                w_e[wsp] = node.c0; w_c[wsp] = cut; w_p[wsp] = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
                if (wsp + 3u > 512u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                w_e[wsp] = cur; w_c[wsp] = cut; w_p[wsp] = 1u; wsp++;
                w_e[wsp] = node.c1; w_c[wsp] = cut + 1u; w_p[wsp] = 0u; wsp++;
                w_e[wsp] = node.c0; w_c[wsp] = cut; w_p[wsp] = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_LET) {
                if (wsp + 4u > 512u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                w_e[wsp] = cur; w_c[wsp] = cut; w_p[wsp] = 1u; wsp++;
                w_e[wsp] = node.c2; w_c[wsp] = cut + 1u; w_p[wsp] = 0u; wsp++;
                w_e[wsp] = node.c1; w_c[wsp] = cut; w_p[wsp] = 0u; wsp++;
                w_e[wsp] = node.c0; w_c[wsp] = cut; w_p[wsp] = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_PROJ) {
                if (wsp + 2u > 512u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                w_e[wsp] = cur; w_c[wsp] = cut; w_p[wsp] = 1u; wsp++;
                w_e[wsp] = node.c2; w_c[wsp] = cut; w_p[wsp] = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_MDATA) {
                if (wsp + 2u > 512u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                w_e[wsp] = cur; w_c[wsp] = cut; w_p[wsp] = 1u; wsp++;
                w_e[wsp] = node.c0; w_c[wsp] = cut; w_p[wsp] = 0u; wsp++;
            } else {
                if (rsp >= 512u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                res[rsp++] = cur;
            }
        } else {
            s0_u32 nv = cur;
            if (node.tag == S0_CIC_EXPR_APP || node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
                s0_u32 r1 = res[--rsp];
                s0_u32 r0 = res[--rsp];
                if (r0 != node.c0 || r1 != node.c1) {
                    rc = s0_cic_expr_alloc(ctx, node.tag, 0u, r0, r1, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_LET) {
                s0_u32 r2 = res[--rsp];
                s0_u32 r1 = res[--rsp];
                s0_u32 r0 = res[--rsp];
                if (r0 != node.c0 || r1 != node.c1 || r2 != node.c2) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_LET, 0u, r0, r1, r2, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_PROJ) {
                s0_u32 r2 = res[--rsp];
                if (r2 != node.c2) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_PROJ, 0u, node.c0, node.c1, r2, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_MDATA) {
                s0_u32 r0 = res[--rsp];
                if (r0 != node.c0) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_MDATA, 0u, r0, 0u, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            }
            if (rsp >= 512u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            res[rsp++] = nv;
        }
    }
    *out = res[0];
    return S0_CIC_OK;
}

/* Iterative DAG-shared de Bruijn substitution: instantiate_rev(e, vals[0..nvals], offset). */
static int s0_cic_instantiate_rev(
    s0_cic_ctx *ctx,
    s0_u32 root,
    const s0_u32 *vals,
    s0_u32 nvals,
    s0_u32 init_off,
    s0_u32 *out
) {
    s0_u32 wsp = 0u;
    s0_u32 rsp = 0u;
    int rc;

    if (nvals == 0u || ctx->exprs[root].loose_bvar <= init_off) {
        *out = root;
        return S0_CIC_OK;
    }

    s0_cic_memo_reset(ctx);
    ctx->work_stack[0].expr_id = root;
    ctx->work_stack[0].offset = init_off;
    ctx->work_stack[0].phase = 0u;
    wsp = 1u;

    while (wsp > 0u) {
        s0_u32 cur;
        s0_u32 off;
        s0_u8 ph;
        s0_cic_expr node;
        s0_u32 cached;

        rc = s0_cic_step(ctx);
        if (rc != S0_CIC_OK) { return rc; }

        wsp--;
        cur = ctx->work_stack[wsp].expr_id;
        off = ctx->work_stack[wsp].offset;
        ph = ctx->work_stack[wsp].phase;
        node = ctx->exprs[cur];

        if (ph == 0u) {
            if (node.loose_bvar <= off) {
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = cur;
                continue;
            }
            if (s0_cic_memo_get(ctx, cur, off, &cached)) {
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = cached;
                continue;
            }
            if (node.tag == S0_CIC_EXPR_BVAR) {
                s0_u32 nv = cur;
                if (node.c0 < off) {
                    nv = cur;
                } else if (node.c0 - off < nvals) {
                    s0_u32 sub = vals[nvals - 1u - (node.c0 - off)];
                    rc = s0_cic_expr_lift(ctx, sub, off, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                } else {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, node.c0 - nvals, 0u, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
                s0_cic_memo_put(ctx, cur, off, nv);
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = nv;
            } else if (node.tag == S0_CIC_EXPR_APP) {
                if (wsp + 3u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c1; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
                if (wsp + 3u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c1; ctx->work_stack[wsp].offset = off + 1u; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_LET) {
                if (wsp + 4u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c2; ctx->work_stack[wsp].offset = off + 1u; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c1; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_PROJ) {
                if (wsp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c2; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_MDATA) {
                if (wsp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else {
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = cur;
            }
        } else {
            s0_u32 nv = cur;
            if (node.tag == S0_CIC_EXPR_APP || node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
                s0_u32 r1 = ctx->res_stack[--rsp];
                s0_u32 r0 = ctx->res_stack[--rsp];
                if (r0 != node.c0 || r1 != node.c1) {
                    rc = s0_cic_expr_alloc(ctx, node.tag, 0u, r0, r1, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_LET) {
                s0_u32 r2 = ctx->res_stack[--rsp];
                s0_u32 r1 = ctx->res_stack[--rsp];
                s0_u32 r0 = ctx->res_stack[--rsp];
                if (r0 != node.c0 || r1 != node.c1 || r2 != node.c2) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_LET, 0u, r0, r1, r2, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_PROJ) {
                s0_u32 r2 = ctx->res_stack[--rsp];
                if (r2 != node.c2) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_PROJ, 0u, node.c0, node.c1, r2, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_MDATA) {
                s0_u32 r0 = ctx->res_stack[--rsp];
                if (r0 != node.c0) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_MDATA, 0u, r0, 0u, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            }
            s0_cic_memo_put(ctx, cur, off, nv);
            if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[rsp++] = nv;
        }
    }
    *out = ctx->res_stack[0];
    return S0_CIC_OK;
}

static int s0_cic_instantiate1(s0_cic_ctx *ctx, s0_u32 body, s0_u32 val, s0_u32 *out) {
    return s0_cic_instantiate_rev(ctx, body, &val, 1u, 0u, out);
}

/* Iterative DAG-shared FVar abstraction (matching lean_kernel_nostd::abstract_fvar). */
static int s0_cic_abstract_fvar(s0_cic_ctx *ctx, s0_u32 root, s0_u32 fv_id, s0_u32 init_off, s0_u32 *out) {
    s0_u32 wsp = 0u;
    s0_u32 rsp = 0u;
    int rc;

    if (!ctx->exprs[root].has_fvar && ctx->exprs[root].loose_bvar <= init_off) {
        *out = root;
        return S0_CIC_OK;
    }

    s0_cic_memo_reset(ctx);
    ctx->work_stack[0].expr_id = root;
    ctx->work_stack[0].offset = init_off;
    ctx->work_stack[0].phase = 0u;
    wsp = 1u;

    while (wsp > 0u) {
        s0_u32 cur;
        s0_u32 off;
        s0_u8 ph;
        s0_cic_expr node;
        s0_u32 cached;

        rc = s0_cic_step(ctx);
        if (rc != S0_CIC_OK) { return rc; }

        wsp--;
        cur = ctx->work_stack[wsp].expr_id;
        off = ctx->work_stack[wsp].offset;
        ph = ctx->work_stack[wsp].phase;
        node = ctx->exprs[cur];

        if (ph == 0u) {
            if (!node.has_fvar && node.loose_bvar <= off) {
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = cur;
                continue;
            }
            if (s0_cic_memo_get(ctx, cur, off, &cached)) {
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = cached;
                continue;
            }
            if (node.tag == S0_CIC_EXPR_FVAR) {
                s0_u32 nv = cur;
                if (node.c0 == fv_id) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, off, 0u, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
                s0_cic_memo_put(ctx, cur, off, nv);
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = nv;
            } else if (node.tag == S0_CIC_EXPR_BVAR) {
                s0_u32 nv = cur;
                if (node.c0 >= off) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, node.c0 + 1u, 0u, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
                s0_cic_memo_put(ctx, cur, off, nv);
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = nv;
            } else if (node.tag == S0_CIC_EXPR_APP) {
                if (wsp + 3u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c1; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
                if (wsp + 3u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c1; ctx->work_stack[wsp].offset = off + 1u; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_LET) {
                if (wsp + 4u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c2; ctx->work_stack[wsp].offset = off + 1u; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c1; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_PROJ) {
                if (wsp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c2; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_MDATA) {
                if (wsp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].offset = off; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else {
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = cur;
            }
        } else {
            s0_u32 nv = cur;
            if (node.tag == S0_CIC_EXPR_APP || node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
                s0_u32 r1 = ctx->res_stack[--rsp];
                s0_u32 r0 = ctx->res_stack[--rsp];
                if (r0 != node.c0 || r1 != node.c1) {
                    rc = s0_cic_expr_alloc(ctx, node.tag, 0u, r0, r1, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_LET) {
                s0_u32 r2 = ctx->res_stack[--rsp];
                s0_u32 r1 = ctx->res_stack[--rsp];
                s0_u32 r0 = ctx->res_stack[--rsp];
                if (r0 != node.c0 || r1 != node.c1 || r2 != node.c2) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_LET, 0u, r0, r1, r2, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_PROJ) {
                s0_u32 r2 = ctx->res_stack[--rsp];
                if (r2 != node.c2) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_PROJ, 0u, node.c0, node.c1, r2, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_MDATA) {
                s0_u32 r0 = ctx->res_stack[--rsp];
                if (r0 != node.c0) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_MDATA, 0u, r0, 0u, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            }
            s0_cic_memo_put(ctx, cur, off, nv);
            if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[rsp++] = nv;
        }
    }
    *out = ctx->res_stack[0];
    return S0_CIC_OK;
}

/* Iterative DAG-shared universe level instantiation on an expression. */
static int s0_cic_inst_expr_levels(
    s0_cic_ctx *ctx,
    s0_u32 root,
    const s0_u32 *params,
    const s0_u32 *args,
    s0_u32 nparams,
    s0_u32 *out
) {
    s0_u32 wsp = 0u;
    s0_u32 rsp = 0u;
    int rc;

    if (nparams == 0u) {
        *out = root;
        return S0_CIC_OK;
    }

    s0_cic_memo_reset(ctx);
    ctx->work_stack[0].expr_id = root;
    ctx->work_stack[0].offset = 0u;
    ctx->work_stack[0].phase = 0u;
    wsp = 1u;

    while (wsp > 0u) {
        s0_u32 cur;
        s0_u8 ph;
        s0_cic_expr node;
        s0_u32 cached;

        rc = s0_cic_step(ctx);
        if (rc != S0_CIC_OK) { return rc; }

        wsp--;
        cur = ctx->work_stack[wsp].expr_id;
        ph = ctx->work_stack[wsp].phase;
        node = ctx->exprs[cur];

        if (ph == 0u) {
            if (s0_cic_memo_get(ctx, cur, 0u, &cached)) {
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = cached;
                continue;
            }
            if (node.tag == S0_CIC_EXPR_SORT) {
                s0_u32 nl = 0u;
                s0_u32 nv = cur;
                rc = s0_cic_lvl_inst_params(ctx, node.c0, params, args, nparams, &nl);
                if (rc != S0_CIC_OK) { return rc; }
                if (nl != node.c0) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, nl, 0u, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
                s0_cic_memo_put(ctx, cur, 0u, nv);
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = nv;
            } else if (node.tag == S0_CIC_EXPR_CONST) {
                s0_u32 ulen = (s0_u32)node.extra;
                s0_u32 nv = cur;
                if (ulen > 0u) {
                    s0_u32 tmp_us[64];
                    s0_u32 k;
                    int changed = 0;
                    if (ulen > 64u) { return S0_ERR_CIC_ARENA_FULL; }
                    for (k = 0u; k < ulen; k++) {
                        s0_u32 orig_u = ctx->lvl_list_pool[node.c1 + k];
                        rc = s0_cic_lvl_inst_params(ctx, orig_u, params, args, nparams, &tmp_us[k]);
                        if (rc != S0_CIC_OK) { return rc; }
                        if (tmp_us[k] != orig_u) { changed = 1; }
                    }
                    if (changed) {
                        rc = s0_cic_mk_const(ctx, node.c0, tmp_us, ulen, &nv);
                        if (rc != S0_CIC_OK) { return rc; }
                    }
                }
                s0_cic_memo_put(ctx, cur, 0u, nv);
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = nv;
            } else if (node.tag == S0_CIC_EXPR_APP || node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
                if (wsp + 3u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c1; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_LET) {
                if (wsp + 4u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c2; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c1; ctx->work_stack[wsp].phase = 0u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_PROJ) {
                if (wsp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c2; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else if (node.tag == S0_CIC_EXPR_MDATA) {
                if (wsp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->work_stack[wsp].expr_id = cur; ctx->work_stack[wsp].phase = 1u; wsp++;
                ctx->work_stack[wsp].expr_id = node.c0; ctx->work_stack[wsp].phase = 0u; wsp++;
            } else {
                if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
                ctx->res_stack[rsp++] = cur;
            }
        } else {
            s0_u32 nv = cur;
            if (node.tag == S0_CIC_EXPR_APP || node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
                s0_u32 r1 = ctx->res_stack[--rsp];
                s0_u32 r0 = ctx->res_stack[--rsp];
                if (r0 != node.c0 || r1 != node.c1) {
                    rc = s0_cic_expr_alloc(ctx, node.tag, 0u, r0, r1, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_LET) {
                s0_u32 r2 = ctx->res_stack[--rsp];
                s0_u32 r1 = ctx->res_stack[--rsp];
                s0_u32 r0 = ctx->res_stack[--rsp];
                if (r0 != node.c0 || r1 != node.c1 || r2 != node.c2) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_LET, 0u, r0, r1, r2, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_PROJ) {
                s0_u32 r2 = ctx->res_stack[--rsp];
                if (r2 != node.c2) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_PROJ, 0u, node.c0, node.c1, r2, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            } else if (node.tag == S0_CIC_EXPR_MDATA) {
                s0_u32 r0 = ctx->res_stack[--rsp];
                if (r0 != node.c0) {
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_MDATA, 0u, r0, 0u, 0u, &nv);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            }
            s0_cic_memo_put(ctx, cur, 0u, nv);
            if (rsp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[rsp++] = nv;
        }
    }
    *out = ctx->res_stack[0];
    return S0_CIC_OK;
}

static int s0_cic_name_in_slice(const s0_u32 *arr, s0_u32 len, s0_u32 nm) {
    s0_u32 i;
    for (i = 0u; i < len; i++) {
        if (arr[i] == nm) { return 1; }
    }
    return 0;
}

/* Iterative DFS checking whether expr mentions any name in targets (or any Rec of ind_all). */
static int s0_cic_expr_mentions_any(
    s0_cic_ctx *ctx,
    s0_u32 root,
    const s0_u32 *targets,
    s0_u32 target_count,
    const s0_u32 *ind_all,
    s0_u32 ind_all_count,
    int check_block_rec,
    int *out
) {
    s0_u32 sp = 0u;
    ctx->visit_gen++;
    if (ctx->visit_gen == 0u) {
        s0_u32 i;
        for (i = 0u; i < ctx->expr_count; i++) { ctx->visit_mark[i] = 0u; }
        ctx->visit_gen = 1u;
    }

    ctx->res_stack[sp++] = root;
    while (sp > 0u) {
        s0_u32 cur = ctx->res_stack[--sp];
        s0_cic_expr node;
        if (ctx->visit_mark[cur] == ctx->visit_gen) { continue; }
        ctx->visit_mark[cur] = ctx->visit_gen;
        node = ctx->exprs[cur];
        if (node.tag == S0_CIC_EXPR_CONST) {
            if (s0_cic_name_in_slice(targets, target_count, node.c0)) {
                *out = 1;
                return S0_CIC_OK;
            }
            if (check_block_rec) {
                s0_u32 di = s0_cic_lookup_decl(ctx, node.c0);
                if (di != S0_CIC_NONE && ctx->decls[di].kind == 7u) {
                    s0_u32 k;
                    for (k = 0u; k < ctx->decls[di].all_len; k++) {
                        s0_u32 rn = ctx->name_list_pool[ctx->decls[di].all_off + k];
                        if (s0_cic_name_in_slice(ind_all, ind_all_count, rn)) {
                            *out = 1;
                            return S0_CIC_OK;
                        }
                    }
                }
            }
        } else if (node.tag == S0_CIC_EXPR_PROJ) {
            if (s0_cic_name_in_slice(targets, target_count, node.c0)) {
                *out = 1;
                return S0_CIC_OK;
            }
            if (sp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = node.c2;
        } else if (node.tag == S0_CIC_EXPR_APP || node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
            if (sp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = node.c0;
            ctx->res_stack[sp++] = node.c1;
        } else if (node.tag == S0_CIC_EXPR_LET) {
            if (sp + 3u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = node.c0;
            ctx->res_stack[sp++] = node.c1;
            ctx->res_stack[sp++] = node.c2;
        } else if (node.tag == S0_CIC_EXPR_MDATA) {
            if (sp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = node.c0;
        }
    }
    *out = 0;
    return S0_CIC_OK;
}

/* Iterative structural alpha-equality (with semantic universe level equality). */
static int s0_cic_expr_alpha_eq(s0_cic_ctx *ctx, s0_u32 a_in, s0_u32 b_in, int *out) {
    s0_u32 sp = 0u;
    int rc;

    ctx->work_stack[0].expr_id = a_in;
    ctx->work_stack[0].offset = b_in;
    sp = 1u;

    while (sp > 0u) {
        s0_u32 a, b;
        s0_cic_expr na, nb;
        rc = s0_cic_step(ctx);
        if (rc != S0_CIC_OK) { return rc; }

        sp--;
        a = ctx->work_stack[sp].expr_id;
        b = ctx->work_stack[sp].offset;
        while (ctx->exprs[a].tag == S0_CIC_EXPR_MDATA) { a = ctx->exprs[a].c0; }
        while (ctx->exprs[b].tag == S0_CIC_EXPR_MDATA) { b = ctx->exprs[b].c0; }
        if (a == b) { continue; }
        na = ctx->exprs[a];
        nb = ctx->exprs[b];
        if (na.tag != nb.tag) { *out = 0; return S0_CIC_OK; }

        if (na.tag == S0_CIC_EXPR_BVAR || na.tag == S0_CIC_EXPR_FVAR
            || na.tag == S0_CIC_EXPR_NAT_LIT || na.tag == S0_CIC_EXPR_STR_LIT) {
            if (na.c0 != nb.c0) { *out = 0; return S0_CIC_OK; }
        } else if (na.tag == S0_CIC_EXPR_SORT) {
            int leq = 0;
            rc = s0_cic_lvl_eq(ctx, na.c0, nb.c0, &leq);
            if (rc != S0_CIC_OK) { return rc; }
            if (!leq) { *out = 0; return S0_CIC_OK; }
        } else if (na.tag == S0_CIC_EXPR_CONST) {
            int leq = 0;
            if (na.c0 != nb.c0 || na.extra != nb.extra) { *out = 0; return S0_CIC_OK; }
            rc = s0_cic_lvl_list_eq(ctx, na.c1, nb.c1, (s0_u32)na.extra, &leq);
            if (rc != S0_CIC_OK) { return rc; }
            if (!leq) { *out = 0; return S0_CIC_OK; }
        } else if (na.tag == S0_CIC_EXPR_APP || na.tag == S0_CIC_EXPR_LAM || na.tag == S0_CIC_EXPR_FORALL) {
            if (sp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->work_stack[sp].expr_id = na.c1; ctx->work_stack[sp].offset = nb.c1; sp++;
            ctx->work_stack[sp].expr_id = na.c0; ctx->work_stack[sp].offset = nb.c0; sp++;
        } else if (na.tag == S0_CIC_EXPR_LET) {
            if (sp + 3u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->work_stack[sp].expr_id = na.c2; ctx->work_stack[sp].offset = nb.c2; sp++;
            ctx->work_stack[sp].expr_id = na.c1; ctx->work_stack[sp].offset = nb.c1; sp++;
            ctx->work_stack[sp].expr_id = na.c0; ctx->work_stack[sp].offset = nb.c0; sp++;
        } else if (na.tag == S0_CIC_EXPR_PROJ) {
            if (na.c0 != nb.c0 || na.c1 != nb.c1) { *out = 0; return S0_CIC_OK; }
            if (sp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->work_stack[sp].expr_id = na.c2; ctx->work_stack[sp].offset = nb.c2; sp++;
        }
    }
    *out = 1;
    return S0_CIC_OK;
}

static int s0_cic_validate_lvl_params(const s0_cic_ctx *ctx, s0_u32 lid,
                                      const s0_u32 *allowed, s0_u32 nallowed) {
    s0_u32 st[256];
    s0_u32 sp = 0u;
    s0_u32 fuel = 1024u;
    st[sp++] = lid;
    while (sp > 0u) {
        s0_u32 cur;
        s0_cic_level lv;
        if (fuel == 0u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
        fuel--;
        cur = st[--sp];
        lv = ctx->levels[cur];
        if (lv.tag == S0_CIC_LVL_PARAM) {
            if (!s0_cic_name_in_slice(allowed, nallowed, lv.a)) {
                return S0_ERR_CIC_UNBOUND_LEVEL_PARAM;
            }
        } else if (lv.tag == S0_CIC_LVL_SUCC) {
            if (sp >= 256u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            st[sp++] = lv.a;
        } else if (lv.tag == S0_CIC_LVL_MAX || lv.tag == S0_CIC_LVL_IMAX) {
            if (sp + 2u > 256u) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            st[sp++] = lv.b;
            st[sp++] = lv.a;
        }
    }
    return S0_CIC_OK;
}

static int s0_cic_validate_expr_level_params(s0_cic_ctx *ctx, s0_u32 root,
                                             const s0_u32 *allowed, s0_u32 nallowed) {
    s0_u32 sp = 0u;
    int rc;

    ctx->visit_gen++;
    if (ctx->visit_gen == 0u) {
        s0_u32 i;
        for (i = 0u; i < ctx->expr_count; i++) { ctx->visit_mark[i] = 0u; }
        ctx->visit_gen = 1u;
    }

    ctx->res_stack[sp++] = root;
    while (sp > 0u) {
        s0_u32 cur = ctx->res_stack[--sp];
        s0_cic_expr node;
        if (ctx->visit_mark[cur] == ctx->visit_gen) { continue; }
        ctx->visit_mark[cur] = ctx->visit_gen;
        node = ctx->exprs[cur];
        if (node.tag == S0_CIC_EXPR_SORT) {
            rc = s0_cic_validate_lvl_params(ctx, node.c0, allowed, nallowed);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (node.tag == S0_CIC_EXPR_CONST) {
            s0_u32 k;
            for (k = 0u; k < (s0_u32)node.extra; k++) {
                rc = s0_cic_validate_lvl_params(ctx, ctx->lvl_list_pool[node.c1 + k], allowed, nallowed);
                if (rc != S0_CIC_OK) { return rc; }
            }
        } else if (node.tag == S0_CIC_EXPR_APP || node.tag == S0_CIC_EXPR_LAM || node.tag == S0_CIC_EXPR_FORALL) {
            if (sp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = node.c0;
            ctx->res_stack[sp++] = node.c1;
        } else if (node.tag == S0_CIC_EXPR_LET) {
            if (sp + 3u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = node.c0;
            ctx->res_stack[sp++] = node.c1;
            ctx->res_stack[sp++] = node.c2;
        } else if (node.tag == S0_CIC_EXPR_PROJ) {
            if (sp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = node.c2;
        } else if (node.tag == S0_CIC_EXPR_MDATA) {
            if (sp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = node.c0;
        }
    }
    return S0_CIC_OK;
}

/* =========================================================================
 * 7. Pinned Nat / String Checks, Nat Literal Expansion, Structure Predicates
 * ========================================================================= */

static int s0_cic_is_canon_nat(s0_cic_ctx *ctx) {
    s0_u32 di, dz, ds;
    const s0_cic_decl *nd, *zd, *sd;
    s0_u32 lvl1, sort1, nat_c, succ_ty;
    int eq = 0;

    if (ctx->nm_nat == 0u || ctx->nm_nat_zero == 0u || ctx->nm_nat_succ == 0u) {
        return 0;
    }
    di = s0_cic_lookup_decl(ctx, ctx->nm_nat);
    dz = s0_cic_lookup_decl(ctx, ctx->nm_nat_zero);
    ds = s0_cic_lookup_decl(ctx, ctx->nm_nat_succ);
    if (di == S0_CIC_NONE || dz == S0_CIC_NONE || ds == S0_CIC_NONE) { return 0; }
    nd = &ctx->decls[di];
    zd = &ctx->decls[dz];
    sd = &ctx->decls[ds];
    if (nd->kind != 5u || nd->lp_len != 0u || nd->num_params != 0u || nd->num_indices != 0u
        || nd->all_len != 1u || nd->ctors_len != 2u || nd->num_nested != 0u) {
        return 0;
    }
    if (ctx->name_list_pool[nd->ctors_off] != ctx->nm_nat_zero
        || ctx->name_list_pool[nd->ctors_off + 1u] != ctx->nm_nat_succ) {
        return 0;
    }
    if (zd->kind != 6u || zd->induct_name != ctx->nm_nat || zd->cidx != 0u
        || zd->num_params != 0u || zd->num_fields != 0u) {
        return 0;
    }
    if (sd->kind != 6u || sd->induct_name != ctx->nm_nat || sd->cidx != 1u
        || sd->num_params != 0u || sd->num_fields != 1u) {
        return 0;
    }
    if (s0_cic_lvl_succ(ctx, 0u, &lvl1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, lvl1, 0u, 0u, &sort1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, nd->type_k, sort1, &eq) != S0_CIC_OK || !eq) { return 0; }
    if (s0_cic_mk_const(ctx, ctx->nm_nat, 0, 0u, &nat_c) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, zd->type_k, nat_c, &eq) != S0_CIC_OK || !eq) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, nat_c, nat_c, 0u, &succ_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, sd->type_k, succ_ty, &eq) != S0_CIC_OK || !eq) { return 0; }
    return 1;
}

static int s0_cic_is_canon_eq(s0_cic_ctx *ctx) {
    s0_u32 edi, rdi;
    const s0_cic_decl *ed, *rd;
    s0_u32 prop, b0, b1;
    s0_u32 u_eq, sort_u_eq, t1, t2, exp_eq_ty;
    s0_u32 u_refl, sort_u_refl, eq_c, eq_app, r1, exp_refl_ty;
    s0_u32 a3[3];
    int eq = 0;

    if (ctx->nm_eq == 0u || ctx->nm_eq_refl == 0u) { return 0; }
    edi = s0_cic_lookup_decl(ctx, ctx->nm_eq);
    rdi = s0_cic_lookup_decl(ctx, ctx->nm_eq_refl);
    if (edi == S0_CIC_NONE || rdi == S0_CIC_NONE) { return 0; }
    ed = &ctx->decls[edi];
    rd = &ctx->decls[rdi];
    if (ed->kind != 5u || ed->lp_len != 1u || ed->num_params != 2u || ed->num_indices != 1u
        || ed->all_len != 1u || ctx->name_list_pool[ed->all_off] != ctx->nm_eq
        || ed->ctors_len != 1u || ctx->name_list_pool[ed->ctors_off] != ctx->nm_eq_refl
        || ed->num_nested != 0u || (ed->flags & 0x07u) != 0u) {
        return 0;
    }
    if (rd->kind != 6u || rd->lp_len != 1u || rd->induct_name != ctx->nm_eq
        || rd->cidx != 0u || rd->num_params != 2u || rd->num_fields != 0u
        || (rd->flags & 0x04u) != 0u) {
        return 0;
    }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, 0u, 0u, 0u, &prop) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 0u, 0u, 0u, &b0) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 1u, 0u, 0u, &b1) != S0_CIC_OK) { return 0; }

    /* Eq : ∀ {α : Sort u} (a : α), α → Prop */
    if (s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[ed->lp_off], 0u, &u_eq) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_eq, 0u, 0u, &sort_u_eq) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b1, prop, 0u, &t1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b0, t1, 0u, &t2) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u_eq, t2, 0u, &exp_eq_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, ed->type_k, exp_eq_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

    /* Eq.refl : ∀ {α : Sort u} (a : α), Eq.{u} α a a */
    if (s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[rd->lp_off], 0u, &u_refl) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_refl, 0u, 0u, &sort_u_refl) != S0_CIC_OK) { return 0; }
    if (s0_cic_mk_const(ctx, ctx->nm_eq, &u_refl, 1u, &eq_c) != S0_CIC_OK) { return 0; }
    a3[0] = b1; a3[1] = b0; a3[2] = b0;
    if (s0_cic_mk_apps(ctx, eq_c, a3, 3u, &eq_app) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b0, eq_app, 0u, &r1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u_refl, r1, 0u, &exp_refl_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, rd->type_k, exp_refl_ty, &eq) != S0_CIC_OK || !eq) { return 0; }
    return 1;
}

static int s0_cic_is_canon_iff(s0_cic_ctx *ctx) {
    s0_u32 idi, cdi;
    const s0_cic_decl *id, *cd;
    s0_u32 prop, b1, b2, b3;
    s0_u32 iff_t1, exp_iff_ty;
    s0_u32 iff_c, iff_ab, mp_ty, mpr_ty, c1, c2, c3, exp_intro_ty;
    s0_u32 a2[2];
    int eq = 0;

    if (ctx->nm_iff == 0u || ctx->nm_iff_intro == 0u) { return 0; }
    idi = s0_cic_lookup_decl(ctx, ctx->nm_iff);
    cdi = s0_cic_lookup_decl(ctx, ctx->nm_iff_intro);
    if (idi == S0_CIC_NONE || cdi == S0_CIC_NONE) { return 0; }
    id = &ctx->decls[idi];
    cd = &ctx->decls[cdi];
    if (id->kind != 5u || id->lp_len != 0u || id->num_params != 2u || id->num_indices != 0u
        || id->all_len != 1u || ctx->name_list_pool[id->all_off] != ctx->nm_iff
        || id->ctors_len != 1u || ctx->name_list_pool[id->ctors_off] != ctx->nm_iff_intro
        || id->num_nested != 0u || (id->flags & 0x07u) != 0u) {
        return 0;
    }
    if (cd->kind != 6u || cd->lp_len != 0u || cd->induct_name != ctx->nm_iff
        || cd->cidx != 0u || cd->num_params != 2u || cd->num_fields != 2u
        || (cd->flags & 0x04u) != 0u) {
        return 0;
    }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, 0u, 0u, 0u, &prop) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 1u, 0u, 0u, &b1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 2u, 0u, 0u, &b2) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 3u, 0u, 0u, &b3) != S0_CIC_OK) { return 0; }

    /* Iff : Prop → Prop → Prop */
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, prop, prop, 0u, &iff_t1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, prop, iff_t1, 0u, &exp_iff_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, id->type_k, exp_iff_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

    /* Iff.intro : ∀ (a b : Prop), (a → b) → (b → a) → Iff a b */
    if (s0_cic_mk_const(ctx, ctx->nm_iff, 0, 0u, &iff_c) != S0_CIC_OK) { return 0; }
    a2[0] = b3; a2[1] = b2;
    if (s0_cic_mk_apps(ctx, iff_c, a2, 2u, &iff_ab) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b1, b1, 0u, &mp_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b1, b3, 0u, &mpr_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, mpr_ty, iff_ab, 0u, &c1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, mp_ty, c1, 0u, &c2) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, prop, c2, 0u, &c3) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, prop, c3, 0u, &exp_intro_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, cd->type_k, exp_intro_ty, &eq) != S0_CIC_OK || !eq) { return 0; }
    return 1;
}

static int s0_cic_is_canon_nonempty(s0_cic_ctx *ctx) {
    s0_u32 ndi, cdi;
    const s0_cic_decl *nd, *cd;
    s0_u32 prop, b0, b1;
    s0_u32 u_ne, sort_u_ne, exp_ne_ty;
    s0_u32 u_in, sort_u_in, ne_c, ne_a, c1, exp_intro_ty;
    int eq = 0;

    if (ctx->nm_nonempty == 0u || ctx->nm_nonempty_intro == 0u) { return 0; }
    ndi = s0_cic_lookup_decl(ctx, ctx->nm_nonempty);
    cdi = s0_cic_lookup_decl(ctx, ctx->nm_nonempty_intro);
    if (ndi == S0_CIC_NONE || cdi == S0_CIC_NONE) { return 0; }
    nd = &ctx->decls[ndi];
    cd = &ctx->decls[cdi];
    if (nd->kind != 5u || nd->lp_len != 1u || nd->num_params != 1u || nd->num_indices != 0u
        || nd->all_len != 1u || ctx->name_list_pool[nd->all_off] != ctx->nm_nonempty
        || nd->ctors_len != 1u || ctx->name_list_pool[nd->ctors_off] != ctx->nm_nonempty_intro
        || nd->num_nested != 0u || (nd->flags & 0x07u) != 0u) {
        return 0;
    }
    if (cd->kind != 6u || cd->lp_len != 1u || cd->induct_name != ctx->nm_nonempty
        || cd->cidx != 0u || cd->num_params != 1u || cd->num_fields != 1u
        || (cd->flags & 0x04u) != 0u) {
        return 0;
    }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, 0u, 0u, 0u, &prop) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 0u, 0u, 0u, &b0) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 1u, 0u, 0u, &b1) != S0_CIC_OK) { return 0; }

    /* Nonempty : Sort u → Prop */
    if (s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[nd->lp_off], 0u, &u_ne) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_ne, 0u, 0u, &sort_u_ne) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u_ne, prop, 0u, &exp_ne_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, nd->type_k, exp_ne_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

    /* Nonempty.intro : ∀ {α : Sort u} (val : α), Nonempty.{u} α */
    if (s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[cd->lp_off], 0u, &u_in) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_in, 0u, 0u, &sort_u_in) != S0_CIC_OK) { return 0; }
    if (s0_cic_mk_const(ctx, ctx->nm_nonempty, &u_in, 1u, &ne_c) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, ne_c, b1, 0u, &ne_a) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b0, ne_a, 0u, &c1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u_in, c1, 0u, &exp_intro_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, cd->type_k, exp_intro_ty, &eq) != S0_CIC_OK || !eq) { return 0; }
    return 1;
}

static int s0_cic_is_canon_list(s0_cic_ctx *ctx) {
    s0_u32 ldi, nildi, consdi;
    const s0_cic_decl *ld, *nild, *consd;
    s0_u32 b0, b1, b2;
    s0_u32 u_l, u_ls, sort_ls, exp_list_ty;
    s0_u32 u_n, u_ns, sort_ns, list_nu, list_na, exp_nil_ty;
    s0_u32 u_c, u_cs, sort_cs, list_cu, list_c1, list_c2, c1, c2, exp_cons_ty;
    int eq = 0;

    if (ctx->nm_list == 0u || ctx->nm_list_nil == 0u || ctx->nm_list_cons == 0u) {
        return 0;
    }
    ldi = s0_cic_lookup_decl(ctx, ctx->nm_list);
    nildi = s0_cic_lookup_decl(ctx, ctx->nm_list_nil);
    consdi = s0_cic_lookup_decl(ctx, ctx->nm_list_cons);
    if (ldi == S0_CIC_NONE || nildi == S0_CIC_NONE || consdi == S0_CIC_NONE) {
        return 0;
    }
    ld = &ctx->decls[ldi];
    nild = &ctx->decls[nildi];
    consd = &ctx->decls[consdi];
    if (ld->kind != 5u || ld->lp_len != 1u || ld->num_params != 1u || ld->num_indices != 0u
        || ld->all_len != 1u || ctx->name_list_pool[ld->all_off] != ctx->nm_list
        || ld->ctors_len != 2u || ctx->name_list_pool[ld->ctors_off] != ctx->nm_list_nil
        || ctx->name_list_pool[ld->ctors_off + 1u] != ctx->nm_list_cons
        || ld->num_nested != 0u || (ld->flags & 0x06u) != 0u) {
        return 0;
    }
    if (nild->kind != 6u || nild->lp_len != 1u || nild->induct_name != ctx->nm_list
        || nild->cidx != 0u || nild->num_params != 1u || nild->num_fields != 0u
        || (nild->flags & 0x04u) != 0u) {
        return 0;
    }
    if (consd->kind != 6u || consd->lp_len != 1u || consd->induct_name != ctx->nm_list
        || consd->cidx != 1u || consd->num_params != 1u || consd->num_fields != 2u
        || (consd->flags & 0x04u) != 0u) {
        return 0;
    }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 0u, 0u, 0u, &b0) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 1u, 0u, 0u, &b1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 2u, 0u, 0u, &b2) != S0_CIC_OK) { return 0; }

    /* List.{u} : Type.{u} → Type.{u} */
    if (s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[ld->lp_off], 0u, &u_l) != S0_CIC_OK) { return 0; }
    if (s0_cic_lvl_succ(ctx, u_l, &u_ls) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_ls, 0u, 0u, &sort_ls) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_ls, sort_ls, 0u, &exp_list_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, ld->type_k, exp_list_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

    /* List.nil.{u} : ∀ (α : Type.{u}), List.{u} α */
    if (s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[nild->lp_off], 0u, &u_n) != S0_CIC_OK) { return 0; }
    if (s0_cic_lvl_succ(ctx, u_n, &u_ns) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_ns, 0u, 0u, &sort_ns) != S0_CIC_OK) { return 0; }
    if (s0_cic_mk_const(ctx, ctx->nm_list, &u_n, 1u, &list_nu) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, list_nu, b0, 0u, &list_na) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_ns, list_na, 0u, &exp_nil_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, nild->type_k, exp_nil_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

    /* List.cons.{u} : ∀ (α : Type.{u}), α → List.{u} α → List.{u} α */
    if (s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[consd->lp_off], 0u, &u_c) != S0_CIC_OK) { return 0; }
    if (s0_cic_lvl_succ(ctx, u_c, &u_cs) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_cs, 0u, 0u, &sort_cs) != S0_CIC_OK) { return 0; }
    if (s0_cic_mk_const(ctx, ctx->nm_list, &u_c, 1u, &list_cu) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, list_cu, b1, 0u, &list_c1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, list_cu, b2, 0u, &list_c2) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, list_c1, list_c2, 0u, &c1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b0, c1, 0u, &c2) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_cs, c2, 0u, &exp_cons_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, consd->type_k, exp_cons_ty, &eq) != S0_CIC_OK || !eq) { return 0; }
    return 1;
}

static int s0_cic_is_canon_array(s0_cic_ctx *ctx) {
    s0_u32 adi, amk_di;
    const s0_cic_decl *ad, *amk;
    s0_u32 b0, b1;
    s0_u32 u_a, u_as, sort_as, exp_arr_ty;
    s0_u32 u_m, u_ms, sort_ms, list_mu, list_ma, arr_mu, arr_ma, c1, exp_mk_ty;
    int eq = 0;

    if (!s0_cic_is_canon_list(ctx)) { return 0; }
    if (ctx->nm_array == 0u || ctx->nm_array_mk == 0u) { return 0; }
    adi = s0_cic_lookup_decl(ctx, ctx->nm_array);
    amk_di = s0_cic_lookup_decl(ctx, ctx->nm_array_mk);
    if (adi == S0_CIC_NONE || amk_di == S0_CIC_NONE) { return 0; }
    ad = &ctx->decls[adi];
    amk = &ctx->decls[amk_di];
    if (ad->kind != 5u || ad->lp_len != 1u || ad->num_params != 1u || ad->num_indices != 0u
        || ad->all_len != 1u || ctx->name_list_pool[ad->all_off] != ctx->nm_array
        || ad->ctors_len != 1u || ctx->name_list_pool[ad->ctors_off] != ctx->nm_array_mk
        || ad->num_nested != 0u || (ad->flags & 0x07u) != 0u) {
        return 0;
    }
    if (amk->kind != 6u || amk->lp_len != 1u || amk->induct_name != ctx->nm_array
        || amk->cidx != 0u || amk->num_params != 1u || amk->num_fields != 1u
        || (amk->flags & 0x04u) != 0u) {
        return 0;
    }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 0u, 0u, 0u, &b0) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 1u, 0u, 0u, &b1) != S0_CIC_OK) { return 0; }

    /* Array.{u} : Type.{u} → Type.{u} */
    if (s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[ad->lp_off], 0u, &u_a) != S0_CIC_OK) { return 0; }
    if (s0_cic_lvl_succ(ctx, u_a, &u_as) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_as, 0u, 0u, &sort_as) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_as, sort_as, 0u, &exp_arr_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, ad->type_k, exp_arr_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

    /* Array.mk.{u} : ∀ (α : Type.{u}), List.{u} α → Array.{u} α */
    if (s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[amk->lp_off], 0u, &u_m) != S0_CIC_OK) { return 0; }
    if (s0_cic_lvl_succ(ctx, u_m, &u_ms) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_ms, 0u, 0u, &sort_ms) != S0_CIC_OK) { return 0; }
    if (s0_cic_mk_const(ctx, ctx->nm_list, &u_m, 1u, &list_mu) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, list_mu, b0, 0u, &list_ma) != S0_CIC_OK) { return 0; }
    if (s0_cic_mk_const(ctx, ctx->nm_array, &u_m, 1u, &arr_mu) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, arr_mu, b1, 0u, &arr_ma) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, list_ma, arr_ma, 0u, &c1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_ms, c1, 0u, &exp_mk_ty) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, amk->type_k, exp_mk_ty, &eq) != S0_CIC_OK || !eq) { return 0; }
    return 1;
}

static int s0_cic_is_canon_string(s0_cic_ctx *ctx) {
    s0_u32 di, cdi;
    const s0_cic_decl *sd, *cd;
    s0_u32 lvl1, sort1, str_c;
    s0_u32 ctor_nm;
    int eq = 0;

    if (ctx->nm_string == 0u) { return 0; }
    di = s0_cic_lookup_decl(ctx, ctx->nm_string);
    if (di == S0_CIC_NONE) { return 0; }
    sd = &ctx->decls[di];
    if (sd->kind != 5u || sd->lp_len != 0u || sd->num_params != 0u
        || sd->num_indices != 0u || sd->num_nested != 0u
        || sd->all_len != 1u || ctx->name_list_pool[sd->all_off] != ctx->nm_string
        || sd->ctors_len != 1u || (sd->flags & 0x07u) != 0u) {
        return 0;
    }
    if (s0_cic_lvl_succ(ctx, 0u, &lvl1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, lvl1, 0u, 0u, &sort1) != S0_CIC_OK) { return 0; }
    if (s0_cic_expr_alpha_eq(ctx, sd->type_k, sort1, &eq) != S0_CIC_OK || !eq) { return 0; }

    ctor_nm = ctx->name_list_pool[sd->ctors_off];
    cdi = s0_cic_lookup_decl(ctx, ctor_nm);
    if (cdi == S0_CIC_NONE) { return 0; }
    cd = &ctx->decls[cdi];
    if (cd->kind != 6u || cd->lp_len != 0u || cd->induct_name != ctx->nm_string
        || cd->cidx != 0u || cd->num_params != 0u || (cd->flags & 0x04u) != 0u) {
        return 0;
    }
    if (s0_cic_mk_const(ctx, ctx->nm_string, 0, 0u, &str_c) != S0_CIC_OK) { return 0; }

    /* Shape 1 (Lean 4.26+ / Lean 4.35):
     *   String.ofByteArray : (b : ByteArray) → ByteArray.IsValidUTF8 b → String
     * Validate the ENTIRE canonical inhabitation chain:
     *   Array + List, UInt8, Char, ByteArray.mk : Array.{0} UInt8 → ByteArray,
     *   List.utf8Encode : List.{0} Char → ByteArray (Def/Opaque, NOT Axiom),
     *   Eq, and inductive ByteArray.IsValidUTF8 with ByteArray.IsValidUTF8.intro :
     *     ∀ (b : ByteArray) (m : List.{0} Char), Eq.{1} ByteArray b (List.utf8Encode m) → ByteArray.IsValidUTF8 b. */
    if (ctx->nm_string_of_byte_array != 0u && ctor_nm == ctx->nm_string_of_byte_array) {
        s0_u32 bdi, bmk_di, u8di, u8mk_di, chdi, chmk_di, utf8_di, vdi, vi_di;
        const s0_cic_decl *bd, *bmk, *u8d, *u8mk, *chd, *chmk, *utf8d, *vd, *vid;
        s0_u32 lvl0 = 0u, prop, b0, b1, b2;
        s0_u32 arr0_c, u8_c, arr_u8, ba_c, exp_bmk_ty;
        s0_u32 list0_c, char_c, list_char, exp_utf8_ty;
        s0_u32 valid_c, exp_valid_ty;
        s0_u32 eq1_c, utf8_c, utf8_m, eq_b_enc, valid_b2, vi_t1, vi_t2, exp_vi_ty;
        s0_u32 valid_b0, t1, exp_ty;
        s0_u32 a3[3];
        if (cd->num_fields != 2u || ctx->nm_byte_array == 0u || ctx->nm_byte_array_mk == 0u
            || ctx->nm_byte_array_is_valid_utf8 == 0u
            || ctx->nm_byte_array_is_valid_utf8_intro == 0u
            || ctx->nm_uint8 == 0u || ctx->nm_uint8_of_bitvec == 0u
            || ctx->nm_char == 0u || ctx->nm_char_mk == 0u
            || ctx->nm_list_utf8_encode == 0u) {
            return 0;
        }
        if (!s0_cic_is_canon_array(ctx) || !s0_cic_is_canon_eq(ctx)) { return 0; }
        bdi = s0_cic_lookup_decl(ctx, ctx->nm_byte_array);
        bmk_di = s0_cic_lookup_decl(ctx, ctx->nm_byte_array_mk);
        u8di = s0_cic_lookup_decl(ctx, ctx->nm_uint8);
        u8mk_di = s0_cic_lookup_decl(ctx, ctx->nm_uint8_of_bitvec);
        chdi = s0_cic_lookup_decl(ctx, ctx->nm_char);
        chmk_di = s0_cic_lookup_decl(ctx, ctx->nm_char_mk);
        utf8_di = s0_cic_lookup_decl(ctx, ctx->nm_list_utf8_encode);
        vdi = s0_cic_lookup_decl(ctx, ctx->nm_byte_array_is_valid_utf8);
        vi_di = s0_cic_lookup_decl(ctx, ctx->nm_byte_array_is_valid_utf8_intro);
        if (bdi == S0_CIC_NONE || bmk_di == S0_CIC_NONE
            || u8di == S0_CIC_NONE || u8mk_di == S0_CIC_NONE
            || chdi == S0_CIC_NONE || chmk_di == S0_CIC_NONE
            || utf8_di == S0_CIC_NONE || vdi == S0_CIC_NONE || vi_di == S0_CIC_NONE) {
            return 0;
        }
        bd = &ctx->decls[bdi];
        bmk = &ctx->decls[bmk_di];
        u8d = &ctx->decls[u8di];
        u8mk = &ctx->decls[u8mk_di];
        chd = &ctx->decls[chdi];
        chmk = &ctx->decls[chmk_di];
        utf8d = &ctx->decls[utf8_di];
        vd = &ctx->decls[vdi];
        vid = &ctx->decls[vi_di];

        /* UInt8 : Type, UInt8.ofBitVec (1 field) */
        if (u8d->kind != 5u || u8d->lp_len != 0u || u8d->num_params != 0u || u8d->num_indices != 0u
            || u8d->all_len != 1u || ctx->name_list_pool[u8d->all_off] != ctx->nm_uint8
            || u8d->ctors_len != 1u || ctx->name_list_pool[u8d->ctors_off] != ctx->nm_uint8_of_bitvec
            || u8d->num_nested != 0u || (u8d->flags & 0x07u) != 0u) {
            return 0;
        }
        if (s0_cic_expr_alpha_eq(ctx, u8d->type_k, sort1, &eq) != S0_CIC_OK || !eq) { return 0; }
        if (u8mk->kind != 6u || u8mk->lp_len != 0u || u8mk->induct_name != ctx->nm_uint8
            || u8mk->cidx != 0u || u8mk->num_params != 0u || u8mk->num_fields != 1u
            || (u8mk->flags & 0x04u) != 0u) {
            return 0;
        }

        /* Char : Type, Char.mk (2 fields) */
        if (chd->kind != 5u || chd->lp_len != 0u || chd->num_params != 0u || chd->num_indices != 0u
            || chd->all_len != 1u || ctx->name_list_pool[chd->all_off] != ctx->nm_char
            || chd->ctors_len != 1u || ctx->name_list_pool[chd->ctors_off] != ctx->nm_char_mk
            || chd->num_nested != 0u || (chd->flags & 0x07u) != 0u) {
            return 0;
        }
        if (s0_cic_expr_alpha_eq(ctx, chd->type_k, sort1, &eq) != S0_CIC_OK || !eq) { return 0; }
        if (chmk->kind != 6u || chmk->lp_len != 0u || chmk->induct_name != ctx->nm_char
            || chmk->cidx != 0u || chmk->num_params != 0u || chmk->num_fields != 2u
            || (chmk->flags & 0x04u) != 0u) {
            return 0;
        }

        /* ByteArray : Type, ByteArray.mk : Array.{0} UInt8 → ByteArray */
        if (bd->kind != 5u || bd->lp_len != 0u || bd->num_params != 0u || bd->num_indices != 0u
            || bd->all_len != 1u || ctx->name_list_pool[bd->all_off] != ctx->nm_byte_array
            || bd->ctors_len != 1u || ctx->name_list_pool[bd->ctors_off] != ctx->nm_byte_array_mk
            || bd->num_nested != 0u || (bd->flags & 0x07u) != 0u) {
            return 0;
        }
        if (s0_cic_expr_alpha_eq(ctx, bd->type_k, sort1, &eq) != S0_CIC_OK || !eq) { return 0; }
        if (bmk->kind != 6u || bmk->lp_len != 0u || bmk->induct_name != ctx->nm_byte_array
            || bmk->cidx != 0u || bmk->num_params != 0u || bmk->num_fields != 1u
            || (bmk->flags & 0x04u) != 0u) {
            return 0;
        }
        if (s0_cic_mk_const(ctx, ctx->nm_array, &lvl0, 1u, &arr0_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_mk_const(ctx, ctx->nm_uint8, 0, 0u, &u8_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, arr0_c, u8_c, 0u, &arr_u8) != S0_CIC_OK) { return 0; }
        if (s0_cic_mk_const(ctx, ctx->nm_byte_array, 0, 0u, &ba_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, arr_u8, ba_c, 0u, &exp_bmk_ty) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alpha_eq(ctx, bmk->type_k, exp_bmk_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

        /* List.utf8Encode : List.{0} Char → ByteArray (must be Def or Opaque with value, never Axiom) */
        if ((utf8d->kind != 1u && utf8d->kind != 3u) || utf8d->lp_len != 0u
            || (utf8d->flags & 0x04u) == 0u) {
            return 0;
        }
        if (s0_cic_mk_const(ctx, ctx->nm_list, &lvl0, 1u, &list0_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_mk_const(ctx, ctx->nm_char, 0, 0u, &char_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, list0_c, char_c, 0u, &list_char) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, list_char, ba_c, 0u, &exp_utf8_ty) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alpha_eq(ctx, utf8d->type_k, exp_utf8_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

        /* ByteArray.IsValidUTF8 : ByteArray → Prop (canonical inductive, 1 param, 0 indices, 1 ctor) */
        if (vd->kind != 5u || vd->lp_len != 0u || vd->num_params != 1u || vd->num_indices != 0u
            || vd->all_len != 1u || ctx->name_list_pool[vd->all_off] != ctx->nm_byte_array_is_valid_utf8
            || vd->ctors_len != 1u || ctx->name_list_pool[vd->ctors_off] != ctx->nm_byte_array_is_valid_utf8_intro
            || vd->num_nested != 0u || (vd->flags & 0x07u) != 0u) {
            return 0;
        }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, 0u, 0u, 0u, &prop) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, ba_c, prop, 0u, &exp_valid_ty) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alpha_eq(ctx, vd->type_k, exp_valid_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

        /* ByteArray.IsValidUTF8.intro :
         *   ∀ (b : ByteArray) (m : List.{0} Char),
         *     Eq.{1} ByteArray b (List.utf8Encode m) → ByteArray.IsValidUTF8 b */
        if (vid->kind != 6u || vid->lp_len != 0u || vid->induct_name != ctx->nm_byte_array_is_valid_utf8
            || vid->cidx != 0u || vid->num_params != 1u || vid->num_fields != 2u
            || (vid->flags & 0x04u) != 0u) {
            return 0;
        }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 0u, 0u, 0u, &b0) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 1u, 0u, 0u, &b1) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 2u, 0u, 0u, &b2) != S0_CIC_OK) { return 0; }
        if (s0_cic_mk_const(ctx, ctx->nm_eq, &lvl1, 1u, &eq1_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_mk_const(ctx, ctx->nm_list_utf8_encode, 0, 0u, &utf8_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_mk_const(ctx, ctx->nm_byte_array_is_valid_utf8, 0, 0u, &valid_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, utf8_c, b0, 0u, &utf8_m) != S0_CIC_OK) { return 0; }
        a3[0] = ba_c; a3[1] = b1; a3[2] = utf8_m;
        if (s0_cic_mk_apps(ctx, eq1_c, a3, 3u, &eq_b_enc) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, valid_c, b2, 0u, &valid_b2) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, eq_b_enc, valid_b2, 0u, &vi_t1) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, list_char, vi_t1, 0u, &vi_t2) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, ba_c, vi_t2, 0u, &exp_vi_ty) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alpha_eq(ctx, vid->type_k, exp_vi_ty, &eq) != S0_CIC_OK || !eq) { return 0; }

        /* String.ofByteArray : ∀ (b : ByteArray), ByteArray.IsValidUTF8 b → String */
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, valid_c, b0, 0u, &valid_b0) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, valid_b0, str_c, 0u, &t1) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, ba_c, t1, 0u, &exp_ty) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alpha_eq(ctx, cd->type_k, exp_ty, &eq) != S0_CIC_OK || !eq) { return 0; }
        return 1;
    }

    /* Shape 2 (classic Lean 4): String.mk : List.{0} Char → String */
    if (ctx->nm_string_mk != 0u && ctor_nm == ctx->nm_string_mk) {
        s0_u32 chdi, chmk_di;
        const s0_cic_decl *chd, *chmk;
        s0_u32 lvl0 = 0u, list0_c, char_c, list_char, exp_ty;
        if (cd->num_fields != 1u || ctx->nm_char == 0u || ctx->nm_char_mk == 0u) {
            return 0;
        }
        if (!s0_cic_is_canon_list(ctx)) { return 0; }
        chdi = s0_cic_lookup_decl(ctx, ctx->nm_char);
        chmk_di = s0_cic_lookup_decl(ctx, ctx->nm_char_mk);
        if (chdi == S0_CIC_NONE || chmk_di == S0_CIC_NONE) {
            return 0;
        }
        chd = &ctx->decls[chdi];
        chmk = &ctx->decls[chmk_di];
        if (chd->kind != 5u || chd->lp_len != 0u || chd->num_params != 0u || chd->num_indices != 0u
            || chd->all_len != 1u || ctx->name_list_pool[chd->all_off] != ctx->nm_char
            || chd->ctors_len != 1u || ctx->name_list_pool[chd->ctors_off] != ctx->nm_char_mk
            || chd->num_nested != 0u || (chd->flags & 0x07u) != 0u) {
            return 0;
        }
        if (s0_cic_expr_alpha_eq(ctx, chd->type_k, sort1, &eq) != S0_CIC_OK || !eq) { return 0; }
        if (chmk->kind != 6u || chmk->lp_len != 0u || chmk->induct_name != ctx->nm_char
            || chmk->cidx != 0u || chmk->num_params != 0u || chmk->num_fields != 2u
            || (chmk->flags & 0x04u) != 0u) {
            return 0;
        }
        if (s0_cic_mk_const(ctx, ctx->nm_list, &lvl0, 1u, &list0_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_mk_const(ctx, ctx->nm_char, 0, 0u, &char_c) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, list0_c, char_c, 0u, &list_char) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, list_char, str_c, 0u, &exp_ty) != S0_CIC_OK) { return 0; }
        if (s0_cic_expr_alpha_eq(ctx, cd->type_k, exp_ty, &eq) != S0_CIC_OK || !eq) { return 0; }
        return 1;
    }

    return 0;
}

static int s0_cic_expand_nat_lit(s0_cic_ctx *ctx, s0_u32 e, int *did_expand, s0_u32 *out) {
    s0_cic_expr node = ctx->exprs[e];
    const s0_cic_lit *lit;
    const s0_u8 *digits;
    s0_u32 dlen;
    s0_u8 dec_buf[128];
    s0_u32 i;
    s0_u32 start;
    s0_u32 pred_lit_id, pred_expr, succ_c;
    int rc;

    *did_expand = 0;
    if (node.tag != S0_CIC_EXPR_NAT_LIT) {
        return S0_CIC_OK;
    }
    if (!s0_cic_is_canon_nat(ctx)) {
        return S0_CIC_OK;
    }
    lit = &ctx->lits[node.c0];
    digits = ctx->lit_buf + lit->off;
    dlen = lit->len;
    if (dlen == 1u && digits[0] == (s0_u8)'0') {
        rc = s0_cic_mk_const(ctx, ctx->nm_nat_zero, 0, 0u, out);
        if (rc != S0_CIC_OK) { return rc; }
        *did_expand = 1;
        return S0_CIC_OK;
    }
    if (dlen == 0u || dlen > 128u) {
        return S0_ERR_CIC_INVALID_NAT_LIT;
    }
    s0_cic_memcpy(dec_buf, digits, (s0_usize)dlen);
    i = dlen;
    while (i > 0u) {
        i--;
        if (dec_buf[i] > (s0_u8)'0') {
            dec_buf[i] = (s0_u8)(dec_buf[i] - 1u);
            break;
        }
        dec_buf[i] = (s0_u8)'9';
    }
    start = 0u;
    while (start + 1u < dlen && dec_buf[start] == (s0_u8)'0') {
        start++;
    }
    rc = s0_cic_lit_intern(ctx, dec_buf + start, dlen - start, 0u, &pred_lit_id);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_NAT_LIT, 0u, pred_lit_id, 0u, 0u, &pred_expr);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_mk_const(ctx, ctx->nm_nat_succ, 0, 0u, &succ_c);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, succ_c, pred_expr, 0u, out);
    if (rc != S0_CIC_OK) { return rc; }
    *did_expand = 1;
    return S0_CIC_OK;
}

static int s0_cic_is_valid_struct_ind(const s0_cic_decl *d) {
    if (d->kind != 5u) { return 0; }
    if ((d->flags & 0x01u) != 0u) { return 0; } /* is_rec */
    if (d->num_indices != 0u) { return 0; }
    if (d->ctors_len != 1u) { return 0; }
    if (d->all_len != 1u) { return 0; }
    if (d->num_nested != 0u) { return 0; }
    return 1;
}

static int s0_cic_try_unfold_def(s0_cic_ctx *ctx, s0_u32 e, int *unfolded, s0_u32 *out) {
    s0_u32 head, arg_base, arg_len;
    s0_cic_expr hn;
    s0_u32 di;
    const s0_cic_decl *d;
    s0_u32 val_inst;
    int rc;

    *unfolded = 0;
    rc = s0_cic_decompose_app(ctx, e, &head, &arg_base, &arg_len);
    if (rc != S0_CIC_OK) { return rc; }
    hn = ctx->exprs[head];
    if (hn.tag != S0_CIC_EXPR_CONST) {
        ctx->arg_sp = arg_base;
        return S0_CIC_OK;
    }
    di = s0_cic_lookup_decl(ctx, hn.c0);
    if (di == S0_CIC_NONE) {
        ctx->arg_sp = arg_base;
        return S0_CIC_OK;
    }
    d = &ctx->decls[di];
    if (d->kind != 1u || (d->flags & 0x04u) == 0u) {
        ctx->arg_sp = arg_base;
        return S0_CIC_OK;
    }
    if ((s0_u32)hn.extra != d->lp_len) {
        ctx->arg_sp = arg_base;
        return S0_ERR_CIC_LEVEL_ARITY;
    }
    rc = s0_cic_inst_expr_levels(ctx, d->value_k,
                                 ctx->name_list_pool + d->lp_off,
                                 ctx->lvl_list_pool + hn.c1,
                                 d->lp_len, &val_inst);
    if (rc != S0_CIC_OK) {
        ctx->arg_sp = arg_base;
        return rc;
    }
    rc = s0_cic_mk_apps(ctx, val_inst, ctx->arg_pool + arg_base, arg_len, out);
    ctx->arg_sp = arg_base;
    if (rc != S0_CIC_OK) { return rc; }
    *unfolded = 1;
    return S0_CIC_OK;
}

/* Return hint rank for lazy delta comparison:
 * 0 = not a Def, 1 = Opaque, 2 = Regular(h), 3 = Abbrev. */
static int s0_cic_def_hint(const s0_cic_ctx *ctx, s0_u32 e, s0_u32 *height_out) {
    s0_u32 cur = e;
    s0_u32 di;
    const s0_cic_decl *d;
    *height_out = 0u;
    while (ctx->exprs[cur].tag == S0_CIC_EXPR_APP) {
        cur = ctx->exprs[cur].c0;
    }
    if (ctx->exprs[cur].tag != S0_CIC_EXPR_CONST) { return 0; }
    di = s0_cic_lookup_decl(ctx, ctx->exprs[cur].c0);
    if (di == S0_CIC_NONE) { return 0; }
    d = &ctx->decls[di];
    if (d->kind != 1u || (d->flags & 0x04u) == 0u) { return 0; }
    if (d->hint_tag == S0_CIC_HINT_ABBREV) { return 3; }
    if (d->hint_tag == S0_CIC_HINT_REGULAR) {
        *height_out = d->hint_height;
        return 2;
    }
    return 1;
}

/* =========================================================================
 * 8. Single Explicit-Frame Iterative CIC Evaluation Machine (Zero Recursion)
 * ========================================================================= */

#define FRM_WHNF_CORE           1u
#define FRM_WHNF                2u
#define FRM_INFER               3u
#define FRM_ENSURE_SORT         4u
#define FRM_IS_PROP             5u
#define FRM_DEF_EQ              6u
#define FRM_DEF_EQ_ARGS         7u
#define FRM_TRY_REC             8u
#define FRM_TRY_QUOT            9u
#define FRM_TRY_PROJ            10u
#define FRM_TRY_PROOF_IRREL     11u
#define FRM_TRY_ETA_STRUCT      12u
#define FRM_EXPAND_STRUCT_CTOR  13u
#define FRM_CHECK_STRICT_POS    14u

static int s0_cic_push_frame(s0_cic_ctx *ctx, s0_u8 kind, s0_cic_frame **out) {
    s0_cic_frame *f;
    if (ctx->frame_sp >= ctx->limits.max_depth || ctx->frame_sp >= S0_CIC_FRAME_CAP) {
        return S0_ERR_CIC_DEPTH_EXCEEDED;
    }
    f = &ctx->frames[ctx->frame_sp++];
    f->kind = kind;
    f->pc = 0u;
    f->flag0 = 0u;
    f->flag1 = 0u;
    f->saved_lctx = ctx->lctx_len;
    f->arg_base = ctx->arg_sp;
    f->arg_len = 0u;
    f->e0 = 0u; f->e1 = 0u; f->e2 = 0u; f->e3 = 0u;
    f->u0 = 0u; f->u1 = 0u; f->u2 = 0u; f->u3 = 0u;
    f->idx = 0u;
    *out = f;
    return S0_CIC_OK;
}

static void s0_cic_pop_frame(s0_cic_ctx *ctx, const s0_cic_frame *f) {
    ctx->lctx_len = f->saved_lctx;
    ctx->arg_sp = f->arg_base;
    ctx->frame_sp--;
}

static int s0_cic_push_whnf_core(s0_cic_ctx *ctx, s0_u32 e) {
    s0_cic_frame *nf;
    int rc = s0_cic_push_frame(ctx, FRM_WHNF_CORE, &nf);
    if (rc != S0_CIC_OK) { return rc; }
    nf->e0 = e;
    return S0_CIC_OK;
}

static int s0_cic_push_whnf(s0_cic_ctx *ctx, s0_u32 e) {
    s0_cic_frame *nf;
    int rc = s0_cic_push_frame(ctx, FRM_WHNF, &nf);
    if (rc != S0_CIC_OK) { return rc; }
    nf->e0 = e;
    nf->e1 = e;
    return S0_CIC_OK;
}

static int s0_cic_push_infer(s0_cic_ctx *ctx, s0_u32 e, s0_u8 check) {
    s0_cic_frame *nf;
    int rc = s0_cic_push_frame(ctx, FRM_INFER, &nf);
    if (rc != S0_CIC_OK) { return rc; }
    nf->e0 = e;
    nf->flag0 = check;
    return S0_CIC_OK;
}

static int s0_cic_push_ensure_sort(s0_cic_ctx *ctx, s0_u32 ty) {
    s0_cic_frame *nf;
    int rc = s0_cic_push_frame(ctx, FRM_ENSURE_SORT, &nf);
    if (rc != S0_CIC_OK) { return rc; }
    nf->e0 = ty;
    return S0_CIC_OK;
}

static int s0_cic_push_is_prop(s0_cic_ctx *ctx, s0_u32 ty) {
    s0_cic_frame *nf;
    int rc = s0_cic_push_frame(ctx, FRM_IS_PROP, &nf);
    if (rc != S0_CIC_OK) { return rc; }
    nf->e0 = ty;
    return S0_CIC_OK;
}

static int s0_cic_push_def_eq(s0_cic_ctx *ctx, s0_u32 t, s0_u32 s) {
    s0_cic_frame *nf;
    int rc = s0_cic_push_frame(ctx, FRM_DEF_EQ, &nf);
    if (rc != S0_CIC_OK) { return rc; }
    nf->e0 = t;
    nf->e1 = s;
    return S0_CIC_OK;
}

static int s0_cic_push_def_eq_args(s0_cic_ctx *ctx, s0_u32 base1, s0_u32 base2, s0_u32 len) {
    s0_cic_frame *nf;
    int rc = s0_cic_push_frame(ctx, FRM_DEF_EQ_ARGS, &nf);
    if (rc != S0_CIC_OK) { return rc; }
    nf->u0 = base1;
    nf->u1 = base2;
    nf->u2 = len;
    nf->idx = 0u;
    return S0_CIC_OK;
}

static int s0_cic_run_machine(s0_cic_ctx *ctx) {
    int rc;

    while (ctx->frame_sp > 0u) {
        s0_cic_frame *f = &ctx->frames[ctx->frame_sp - 1u];
        rc = s0_cic_step(ctx);
        if (rc != S0_CIC_OK) { return rc; }

        if (f->kind == FRM_WHNF_CORE) {
            /* e0 = current expr; u0 = head; u1 = head_w */
            if (f->pc == 0u) {
                s0_cic_expr node = ctx->exprs[f->e0];
                if (node.tag == S0_CIC_EXPR_MDATA) {
                    f->e0 = node.c0;
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_FVAR) {
                    s0_cic_local ld;
                    if (s0_cic_lookup_local(ctx, node.c0, &ld) && ld.has_val) {
                        f->e0 = ld.val;
                        continue;
                    }
                    ctx->ret_expr = f->e0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_LET) {
                    s0_u32 inst = 0u;
                    rc = s0_cic_instantiate1(ctx, node.c2, node.c1, &inst);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->e0 = inst;
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_PROJ) {
                    s0_cic_frame *nf;
                    f->pc = 1u;
                    rc = s0_cic_push_frame(ctx, FRM_TRY_PROJ, &nf);
                    if (rc != S0_CIC_OK) { return rc; }
                    nf->u0 = node.c0; /* type_name */
                    nf->u1 = node.c1; /* field idx */
                    nf->e0 = node.c2; /* struct_expr */
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_APP) {
                    s0_u32 head, abase, alen;
                    rc = s0_cic_decompose_app(ctx, f->e0, &head, &abase, &alen);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->arg_base = abase;
                    f->arg_len = alen;
                    f->u0 = head;
                    f->pc = 2u;
                    rc = s0_cic_push_whnf_core(ctx, head);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                ctx->ret_expr = f->e0;
                s0_cic_pop_frame(ctx, f);
                continue;
            }
            if (f->pc == 1u) {
                /* Returned from TRY_PROJ */
                if (ctx->ret_reduced) {
                    f->e0 = ctx->ret_expr;
                    f->pc = 0u;
                    continue;
                }
                ctx->ret_expr = f->e0;
                s0_cic_pop_frame(ctx, f);
                continue;
            }
            if (f->pc == 2u) {
                /* Returned from WHNF_CORE(head) */
                s0_u32 head_w = ctx->ret_expr;
                s0_cic_expr hwn = ctx->exprs[head_w];
                f->u1 = head_w;
                if (hwn.tag == S0_CIC_EXPR_LAM) {
                    s0_u32 chain = 0u;
                    s0_u32 body = head_w;
                    s0_u32 inst = 0u;
                    s0_u32 rebuilt = 0u;
                    while (chain < f->arg_len && ctx->exprs[body].tag == S0_CIC_EXPR_LAM) {
                        body = ctx->exprs[body].c1;
                        chain++;
                    }
                    rc = s0_cic_instantiate_rev(ctx, body, ctx->arg_pool + f->arg_base, chain, 0u, &inst);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_mk_apps(ctx, inst, ctx->arg_pool + f->arg_base + chain,
                                        f->arg_len - chain, &rebuilt);
                    if (rc != S0_CIC_OK) { return rc; }
                    ctx->arg_sp = f->arg_base;
                    f->arg_len = 0u;
                    f->e0 = rebuilt;
                    f->pc = 0u;
                    continue;
                }
                if (hwn.tag == S0_CIC_EXPR_CONST) {
                    s0_u32 di = s0_cic_lookup_decl(ctx, hwn.c0);
                    if (di != S0_CIC_NONE) {
                        s0_u8 dk = ctx->decls[di].kind;
                        if (dk == 7u) {
                            /* Rec */
                            s0_cic_frame *nf;
                            f->pc = 3u;
                            rc = s0_cic_push_frame(ctx, FRM_TRY_REC, &nf);
                            if (rc != S0_CIC_OK) { return rc; }
                            nf->u0 = di;
                            nf->u1 = hwn.c1;             /* us_off */
                            nf->u2 = (s0_u32)hwn.extra;  /* us_len */
                            nf->e0 = f->arg_base;        /* parent args base */
                            nf->e1 = f->arg_len;         /* parent args len */
                            continue;
                        }
                        if (dk == 4u) {
                            /* Quot */
                            s0_cic_frame *nf;
                            f->pc = 3u;
                            rc = s0_cic_push_frame(ctx, FRM_TRY_QUOT, &nf);
                            if (rc != S0_CIC_OK) { return rc; }
                            nf->u0 = (s0_u32)ctx->decls[di].quot_kind;
                            nf->e0 = f->arg_base;
                            nf->e1 = f->arg_len;
                            continue;
                        }
                    }
                }
                /* No reduction */
                if (head_w != f->u0) {
                    s0_u32 rebuilt = 0u;
                    rc = s0_cic_mk_apps(ctx, head_w, ctx->arg_pool + f->arg_base, f->arg_len, &rebuilt);
                    if (rc != S0_CIC_OK) { return rc; }
                    ctx->ret_expr = rebuilt;
                } else {
                    ctx->ret_expr = f->e0;
                }
                s0_cic_pop_frame(ctx, f);
                continue;
            }
            if (f->pc == 3u) {
                /* Returned from TRY_REC or TRY_QUOT */
                if (ctx->ret_reduced) {
                    ctx->arg_sp = f->arg_base;
                    f->arg_len = 0u;
                    f->e0 = ctx->ret_expr;
                    f->pc = 0u;
                    continue;
                }
                if (f->u1 != f->u0) {
                    s0_u32 rebuilt = 0u;
                    rc = s0_cic_mk_apps(ctx, f->u1, ctx->arg_pool + f->arg_base, f->arg_len, &rebuilt);
                    if (rc != S0_CIC_OK) { return rc; }
                    ctx->ret_expr = rebuilt;
                } else {
                    ctx->ret_expr = f->e0;
                }
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_WHNF) {
            /* e0 = orig, e1 = cur */
            if (f->pc == 0u) {
                if (ctx->exprs[f->e0].loose_bvar == 0u && !ctx->exprs[f->e0].has_fvar) {
                    s0_u32 cached = ctx->whnf_cache[f->e0];
                    if (cached != S0_CIC_NONE) {
                        ctx->ret_expr = cached;
                        s0_cic_pop_frame(ctx, f);
                        continue;
                    }
                }
                f->pc = 1u;
                rc = s0_cic_push_whnf_core(ctx, f->e1);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                int unfolded = 0;
                s0_u32 next_e = 0u;
                f->e1 = ctx->ret_expr;
                rc = s0_cic_try_unfold_def(ctx, f->e1, &unfolded, &next_e);
                if (rc != S0_CIC_OK) { return rc; }
                if (unfolded) {
                    f->e1 = next_e;
                    rc = s0_cic_push_whnf_core(ctx, f->e1);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                if (ctx->exprs[f->e0].loose_bvar == 0u && !ctx->exprs[f->e0].has_fvar) {
                    ctx->whnf_cache[f->e0] = f->e1;
                }
                ctx->ret_expr = f->e1;
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_TRY_PROJ) {
            /* u0 = type_name, u1 = field_idx, e0 = struct_expr */
            if (f->pc == 0u) {
                f->pc = 1u;
                rc = s0_cic_push_whnf(ctx, f->e0);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                s0_u32 head, abase, alen;
                s0_cic_expr hn;
                s0_u32 di;
                const s0_cic_decl *cd;
                rc = s0_cic_decompose_app(ctx, ctx->ret_expr, &head, &abase, &alen);
                if (rc != S0_CIC_OK) { return rc; }
                hn = ctx->exprs[head];
                ctx->ret_reduced = 0;
                if (hn.tag == S0_CIC_EXPR_CONST) {
                    di = s0_cic_lookup_decl(ctx, hn.c0);
                    if (di != S0_CIC_NONE && ctx->decls[di].kind == 6u) {
                        cd = &ctx->decls[di];
                        if (cd->induct_name == f->u0
                            && f->u1 < cd->num_fields
                            && alen == cd->num_params + cd->num_fields) {
                            ctx->ret_expr = ctx->arg_pool[abase + cd->num_params + f->u1];
                            ctx->ret_reduced = 1;
                        }
                    }
                }
                ctx->arg_sp = abase;
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_TRY_QUOT) {
            /* u0 = qkind, e0 = parent_arg_base, e1 = parent_arg_len, u1 = f_idx, u2 = tail_start */
            if (f->pc == 0u) {
                s0_u32 major_idx = 0u;
                if (f->u0 == S0_CIC_QUOT_LIFT && f->e1 >= 6u) {
                    f->u1 = 3u; major_idx = 5u; f->u2 = 6u;
                } else if (f->u0 == S0_CIC_QUOT_IND && f->e1 >= 5u) {
                    f->u1 = 3u; major_idx = 4u; f->u2 = 5u;
                } else {
                    ctx->ret_reduced = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 1u;
                rc = s0_cic_push_whnf(ctx, ctx->arg_pool[f->e0 + major_idx]);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                s0_u32 mhead, mbase, mlen;
                s0_cic_expr mhn;
                rc = s0_cic_decompose_app(ctx, ctx->ret_expr, &mhead, &mbase, &mlen);
                if (rc != S0_CIC_OK) { return rc; }
                mhn = ctx->exprs[mhead];
                ctx->ret_reduced = 0;
                if (mhn.tag == S0_CIC_EXPR_CONST && mlen == 3u) {
                    s0_u32 di = s0_cic_lookup_decl(ctx, mhn.c0);
                    if (di != S0_CIC_NONE && ctx->decls[di].kind == 4u
                        && ctx->decls[di].quot_kind == S0_CIC_QUOT_CTOR) {
                        s0_u32 app0 = 0u;
                        s0_u32 out = 0u;
                        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u,
                                               ctx->arg_pool[f->e0 + f->u1],
                                               ctx->arg_pool[mbase + 2u], 0u, &app0);
                        if (rc != S0_CIC_OK) { return rc; }
                        rc = s0_cic_mk_apps(ctx, app0, ctx->arg_pool + f->e0 + f->u2,
                                            f->e1 - f->u2, &out);
                        if (rc != S0_CIC_OK) { return rc; }
                        ctx->ret_expr = out;
                        ctx->ret_reduced = 1;
                    }
                }
                ctx->arg_sp = mbase;
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_EXPAND_STRUCT_CTOR) {
            /* u0 = ind_name, e0 = major, u1 = ctor_decl_idx, u2 = num_params, u3 = num_fields */
            if (f->pc == 0u) {
                s0_u32 idi = s0_cic_lookup_decl(ctx, f->u0);
                s0_u32 cdi;
                if (idi == S0_CIC_NONE || !s0_cic_is_valid_struct_ind(&ctx->decls[idi])) {
                    ctx->ret_reduced = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                cdi = s0_cic_lookup_decl(ctx, ctx->name_list_pool[ctx->decls[idi].ctors_off]);
                if (cdi == S0_CIC_NONE || ctx->decls[cdi].kind != 6u) {
                    ctx->ret_reduced = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->u1 = cdi;
                f->u2 = ctx->decls[idi].num_params;
                f->u3 = ctx->decls[cdi].num_fields;
                f->pc = 1u;
                rc = s0_cic_push_infer(ctx, f->e0, 0u);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                f->pc = 2u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 2u) {
                s0_u32 thead, tbase, tlen;
                s0_cic_expr thn;
                const s0_cic_decl *cd = &ctx->decls[f->u1];
                rc = s0_cic_decompose_app(ctx, ctx->ret_expr, &thead, &tbase, &tlen);
                if (rc != S0_CIC_OK) { return rc; }
                thn = ctx->exprs[thead];
                ctx->ret_reduced = 0;
                if (thn.tag == S0_CIC_EXPR_CONST && thn.c0 == f->u0
                    && tlen == f->u2 && (s0_u32)thn.extra == cd->lp_len) {
                    s0_u32 ctor_c = 0u;
                    s0_u32 res_e = 0u;
                    s0_u32 k;
                    rc = s0_cic_mk_const(ctx, cd->name, ctx->lvl_list_pool + thn.c1, (s0_u32)thn.extra, &ctor_c);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_mk_apps(ctx, ctor_c, ctx->arg_pool + tbase, tlen, &res_e);
                    if (rc != S0_CIC_OK) { return rc; }
                    for (k = 0u; k < f->u3; k++) {
                        s0_u32 proj_e = 0u;
                        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_PROJ, 0u, f->u0, k, f->e0, &proj_e);
                        if (rc != S0_CIC_OK) { return rc; }
                        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, res_e, proj_e, 0u, &res_e);
                        if (rc != S0_CIC_OK) { return rc; }
                    }
                    ctx->ret_expr = res_e;
                    ctx->ret_reduced = 1;
                }
                ctx->arg_sp = tbase;
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_TRY_REC) {
            /* u0 = rec_decl_idx, u1 = us_off, u2 = us_len, e0 = parent_args_base, e1 = parent_args_len
             * u3 = pm_end, idx = major_idx, e2 = major_ty_whnf / major, e3 = ctor_app */
            const s0_cic_decl *rd = &ctx->decls[f->u0];
            if (f->pc == 0u) {
                s0_u32 pm_end, major_idx;
                if (f->u2 != rd->lp_len) {
                    return S0_ERR_CIC_LEVEL_ARITY;
                }
                pm_end = rd->num_params + rd->num_motives + rd->num_minors;
                major_idx = pm_end + rd->num_indices;
                if (f->e1 <= major_idx) {
                    ctx->ret_reduced = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->u3 = pm_end;
                f->idx = major_idx;
                /* Check K-like reduction eligibility */
                if ((rd->flags & 0x01u) != 0u && rd->rules_len == 1u
                    && ctx->rec_rules[rd->rules_off].nfields == 0u && rd->all_len == 1u) {
                    f->pc = 1u;
                    rc = s0_cic_push_infer(ctx, ctx->arg_pool[f->e0 + major_idx], 0u);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                /* Standard iota path */
                f->pc = 5u;
                rc = s0_cic_push_whnf(ctx, ctx->arg_pool[f->e0 + major_idx]);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                f->pc = 2u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 2u) {
                s0_u32 mtw = ctx->ret_expr;
                s0_u32 th, tb, tl;
                s0_cic_expr thn;
                s0_u32 cdi;
                f->e2 = mtw;
                rc = s0_cic_decompose_app(ctx, mtw, &th, &tb, &tl);
                if (rc != S0_CIC_OK) { return rc; }
                thn = ctx->exprs[th];
                ctx->arg_sp = tb;
                cdi = s0_cic_lookup_decl(ctx, ctx->rec_rules[rd->rules_off].ctor_name);
                if (thn.tag == S0_CIC_EXPR_CONST
                    && thn.c0 == ctx->name_list_pool[rd->all_off]
                    && cdi != S0_CIC_NONE
                    && (s0_u32)thn.extra == ctx->decls[cdi].lp_len) {
                    s0_u32 ctor_c = 0u, ctor_app = 0u;
                    rc = s0_cic_mk_const(ctx, ctx->rec_rules[rd->rules_off].ctor_name,
                                         ctx->lvl_list_pool + thn.c1, (s0_u32)thn.extra, &ctor_c);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_mk_apps(ctx, ctor_c, ctx->arg_pool + f->e0, rd->num_params, &ctor_app);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->pc = 3u;
                    rc = s0_cic_push_infer(ctx, ctor_app, 0u);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                /* Fallback to standard iota */
                f->pc = 5u;
                rc = s0_cic_push_whnf(ctx, ctx->arg_pool[f->e0 + f->idx]);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 3u) {
                f->pc = 4u;
                rc = s0_cic_push_def_eq(ctx, ctx->ret_expr, f->e2);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 4u) {
                if (ctx->ret_bool) {
                    s0_u32 rhs_inst = 0u, out = 0u;
                    s0_u32 tail_start = f->idx + 1u;
                    rc = s0_cic_inst_expr_levels(ctx, ctx->rec_rules[rd->rules_off].rhs_k,
                                                 ctx->name_list_pool + rd->lp_off,
                                                 ctx->lvl_list_pool + f->u1,
                                                 rd->lp_len, &rhs_inst);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_mk_apps(ctx, rhs_inst, ctx->arg_pool + f->e0, f->u3, &out);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_mk_apps(ctx, out, ctx->arg_pool + f->e0 + tail_start,
                                        f->e1 - tail_start, &out);
                    if (rc != S0_CIC_OK) { return rc; }
                    ctx->ret_expr = out;
                    ctx->ret_reduced = 1;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 5u;
                rc = s0_cic_push_whnf(ctx, ctx->arg_pool[f->e0 + f->idx]);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 5u) {
                s0_u32 major = ctx->ret_expr;
                int did_exp = 0;
                s0_u32 exp_e = 0u;
                s0_u32 mh, mb, ml;
                s0_cic_expr mhn;
                int is_ctor = 0;
                s0_u32 r;

                rc = s0_cic_expand_nat_lit(ctx, major, &did_exp, &exp_e);
                if (rc != S0_CIC_OK) { return rc; }
                if (did_exp) { major = exp_e; }
                f->e2 = major;

                rc = s0_cic_decompose_app(ctx, major, &mh, &mb, &ml);
                if (rc != S0_CIC_OK) { return rc; }
                mhn = ctx->exprs[mh];
                ctx->arg_sp = mb;
                if (mhn.tag == S0_CIC_EXPR_CONST) {
                    for (r = 0u; r < rd->rules_len; r++) {
                        if (ctx->rec_rules[rd->rules_off + r].ctor_name == mhn.c0) {
                            is_ctor = 1;
                            break;
                        }
                    }
                }
                if (!is_ctor && rd->all_len == 1u) {
                    s0_cic_frame *nf;
                    f->pc = 6u;
                    rc = s0_cic_push_frame(ctx, FRM_EXPAND_STRUCT_CTOR, &nf);
                    if (rc != S0_CIC_OK) { return rc; }
                    nf->u0 = ctx->name_list_pool[rd->all_off];
                    nf->e0 = major;
                    continue;
                }
                f->pc = 7u;
                continue;
            }
            if (f->pc == 6u) {
                if (ctx->ret_reduced) {
                    f->e2 = ctx->ret_expr;
                }
                f->pc = 7u;
                continue;
            }
            if (f->pc == 7u) {
                s0_u32 mh, mb, ml;
                s0_cic_expr mhn;
                s0_u32 r;
                s0_u32 matched = S0_CIC_NONE;

                rc = s0_cic_decompose_app(ctx, f->e2, &mh, &mb, &ml);
                if (rc != S0_CIC_OK) { return rc; }
                mhn = ctx->exprs[mh];
                if (mhn.tag == S0_CIC_EXPR_CONST) {
                    for (r = 0u; r < rd->rules_len; r++) {
                        if (ctx->rec_rules[rd->rules_off + r].ctor_name == mhn.c0) {
                            matched = rd->rules_off + r;
                            break;
                        }
                    }
                }
                ctx->ret_reduced = 0;
                if (matched != S0_CIC_NONE) {
                    s0_u32 nfields = ctx->rec_rules[matched].nfields;
                    if (ml == rd->num_params + nfields) {
                        s0_u32 rhs_inst = 0u, out = 0u;
                        s0_u32 tail_start = f->idx + 1u;
                        rc = s0_cic_inst_expr_levels(ctx, ctx->rec_rules[matched].rhs_k,
                                                     ctx->name_list_pool + rd->lp_off,
                                                     ctx->lvl_list_pool + f->u1,
                                                     rd->lp_len, &rhs_inst);
                        if (rc != S0_CIC_OK) { return rc; }
                        rc = s0_cic_mk_apps(ctx, rhs_inst, ctx->arg_pool + f->e0, f->u3, &out);
                        if (rc != S0_CIC_OK) { return rc; }
                        rc = s0_cic_mk_apps(ctx, out, ctx->arg_pool + mb + rd->num_params, nfields, &out);
                        if (rc != S0_CIC_OK) { return rc; }
                        rc = s0_cic_mk_apps(ctx, out, ctx->arg_pool + f->e0 + tail_start,
                                            f->e1 - tail_start, &out);
                        if (rc != S0_CIC_OK) { return rc; }
                        ctx->ret_expr = out;
                        ctx->ret_reduced = 1;
                    }
                }
                ctx->arg_sp = mb;
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_ENSURE_SORT) {
            /* e0 = ty */
            if (f->pc == 0u) {
                f->pc = 1u;
                rc = s0_cic_push_infer(ctx, f->e0, 1u);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                f->pc = 2u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 2u) {
                s0_cic_expr sw = ctx->exprs[ctx->ret_expr];
                if (sw.tag != S0_CIC_EXPR_SORT) {
                    return S0_ERR_CIC_NOT_A_TYPE;
                }
                ctx->ret_lvl = sw.c0;
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_IS_PROP) {
            /* e0 = ty */
            if (f->pc == 0u) {
                f->pc = 1u;
                rc = s0_cic_push_infer(ctx, f->e0, 0u);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                f->pc = 2u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 2u) {
                s0_cic_expr sw = ctx->exprs[ctx->ret_expr];
                if (sw.tag != S0_CIC_EXPR_SORT) {
                    ctx->ret_bool = 0;
                } else {
                    int is_z = 0;
                    rc = s0_cic_lvl_is_zero(ctx, sw.c0, &is_z);
                    if (rc != S0_CIC_OK) { return rc; }
                    ctx->ret_bool = is_z;
                }
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_INFER) {
            /* e0 = expr, flag0 = check */
            s0_cic_expr node = ctx->exprs[f->e0];
            if (f->pc == 0u) {
                if (node.loose_bvar == 0u && !node.has_fvar) {
                    s0_u32 cached = f->flag0 ? ctx->checked_cache[f->e0] : ctx->inferred_cache[f->e0];
                    if (cached != S0_CIC_NONE) {
                        ctx->ret_expr = cached;
                        s0_cic_pop_frame(ctx, f);
                        continue;
                    }
                }
                if (node.tag == S0_CIC_EXPR_MDATA) {
                    f->e0 = node.c0;
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_BVAR) {
                    return S0_ERR_CIC_UNBOUND_BVAR;
                }
                if (node.tag == S0_CIC_EXPR_FVAR) {
                    s0_cic_local ld;
                    if (!s0_cic_lookup_local(ctx, node.c0, &ld)) {
                        return S0_ERR_CIC_UNBOUND_BVAR;
                    }
                    ctx->ret_expr = ld.ty;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_SORT) {
                    s0_u32 su = 0u, res_e = 0u;
                    rc = s0_cic_lvl_succ(ctx, node.c0, &su);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, su, 0u, 0u, &res_e);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->e1 = res_e;
                    f->pc = 99u;
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_NAT_LIT) {
                    const s0_cic_lit *lit = &ctx->lits[node.c0];
                    s0_u32 nat_c = 0u;
                    if (!s0_cic_is_canon_decimal(ctx->lit_buf + lit->off, lit->len)) {
                        return S0_ERR_CIC_INVALID_NAT_LIT;
                    }
                    if (ctx->nm_nat == 0u || s0_cic_lookup_decl(ctx, ctx->nm_nat) == S0_CIC_NONE) {
                        return S0_ERR_CIC_UNKNOWN_CONST;
                    }
                    if (!s0_cic_is_canon_nat(ctx)) {
                        return S0_ERR_CIC_INVALID_IND;
                    }
                    rc = s0_cic_mk_const(ctx, ctx->nm_nat, 0, 0u, &nat_c);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->e1 = nat_c;
                    f->pc = 99u;
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_STR_LIT) {
                    s0_u32 str_c = 0u;
                    if (ctx->nm_string == 0u || s0_cic_lookup_decl(ctx, ctx->nm_string) == S0_CIC_NONE) {
                        return S0_ERR_CIC_UNKNOWN_CONST;
                    }
                    if (!s0_cic_is_canon_string(ctx)) {
                        return S0_ERR_CIC_INVALID_IND;
                    }
                    rc = s0_cic_mk_const(ctx, ctx->nm_string, 0, 0u, &str_c);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->e1 = str_c;
                    f->pc = 99u;
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_CONST) {
                    s0_u32 di = s0_cic_lookup_decl(ctx, node.c0);
                    const s0_cic_decl *d;
                    s0_u32 ty_inst = 0u;
                    if (di == S0_CIC_NONE) {
                        return S0_ERR_CIC_UNKNOWN_CONST;
                    }
                    d = &ctx->decls[di];
                    if ((s0_u32)node.extra != d->lp_len) {
                        return S0_ERR_CIC_LEVEL_ARITY;
                    }
                    rc = s0_cic_inst_expr_levels(ctx, d->type_k,
                                                 ctx->name_list_pool + d->lp_off,
                                                 ctx->lvl_list_pool + node.c1,
                                                 d->lp_len, &ty_inst);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->e1 = ty_inst;
                    f->pc = 99u;
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_APP) {
                    f->pc = 10u;
                    rc = s0_cic_push_infer(ctx, node.c0, f->flag0);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_LAM) {
                    if (f->flag0) {
                        f->pc = 20u;
                        rc = s0_cic_push_ensure_sort(ctx, node.c0);
                        if (rc != S0_CIC_OK) { return rc; }
                    } else {
                        f->pc = 20u;
                    }
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_FORALL) {
                    f->pc = 30u;
                    rc = s0_cic_push_infer(ctx, node.c0, f->flag0);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_LET) {
                    if (f->flag0) {
                        f->pc = 40u;
                        rc = s0_cic_push_ensure_sort(ctx, node.c0);
                        if (rc != S0_CIC_OK) { return rc; }
                    } else {
                        f->pc = 43u;
                    }
                    continue;
                }
                if (node.tag == S0_CIC_EXPR_PROJ) {
                    f->pc = 50u;
                    rc = s0_cic_push_infer(ctx, node.c2, f->flag0);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                return S0_ERR_CIC_WIRE_INVALID;
            }

            /* --- APP states (10..13) --- */
            if (f->pc == 10u) {
                f->pc = 11u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 11u) {
                s0_cic_expr ftw = ctx->exprs[ctx->ret_expr];
                if (ftw.tag != S0_CIC_EXPR_FORALL) {
                    return S0_ERR_CIC_NOT_A_FUNCTION;
                }
                f->e2 = ftw.c0; /* dom */
                f->e3 = ftw.c1; /* cod */
                if (f->flag0) {
                    f->pc = 12u;
                    rc = s0_cic_push_infer(ctx, node.c1, 1u);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                rc = s0_cic_instantiate1(ctx, f->e3, node.c1, &f->e1);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 99u;
                continue;
            }
            if (f->pc == 12u) {
                f->pc = 13u;
                rc = s0_cic_push_def_eq(ctx, ctx->ret_expr, f->e2);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 13u) {
                if (!ctx->ret_bool) {
                    return S0_ERR_CIC_TYPE_MISMATCH;
                }
                rc = s0_cic_instantiate1(ctx, f->e3, node.c1, &f->e1);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 99u;
                continue;
            }

            /* --- LAM states (20..21) --- */
            if (f->pc == 20u) {
                s0_u32 fv_id = 0u, fv_expr = 0u, opened = 0u;
                rc = s0_cic_push_local(ctx, node.c0, 0, 0u, &fv_id, &fv_expr);
                if (rc != S0_CIC_OK) { return rc; }
                f->u0 = fv_id;
                rc = s0_cic_instantiate1(ctx, node.c1, fv_expr, &opened);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 21u;
                rc = s0_cic_push_infer(ctx, opened, f->flag0);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 21u) {
                s0_u32 abs_ty = 0u;
                ctx->lctx_len = f->saved_lctx;
                rc = s0_cic_abstract_fvar(ctx, ctx->ret_expr, f->u0, 0u, &abs_ty);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, node.c0, abs_ty, 0u, &f->e1);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 99u;
                continue;
            }

            /* --- FORALL states (30..33) --- */
            if (f->pc == 30u) {
                f->pc = 31u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 31u) {
                s0_cic_expr uw = ctx->exprs[ctx->ret_expr];
                s0_u32 fv_expr = 0u, opened = 0u;
                if (uw.tag != S0_CIC_EXPR_SORT) {
                    return S0_ERR_CIC_NOT_A_TYPE;
                }
                f->u0 = uw.c0; /* u */
                rc = s0_cic_push_local(ctx, node.c0, 0, 0u, 0, &fv_expr);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_instantiate1(ctx, node.c1, fv_expr, &opened);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 32u;
                rc = s0_cic_push_infer(ctx, opened, f->flag0);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 32u) {
                ctx->lctx_len = f->saved_lctx;
                f->pc = 33u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 33u) {
                s0_cic_expr vw = ctx->exprs[ctx->ret_expr];
                s0_u32 im = 0u;
                if (vw.tag != S0_CIC_EXPR_SORT) {
                    return S0_ERR_CIC_NOT_A_TYPE;
                }
                rc = s0_cic_lvl_mk_imax(ctx, f->u0, vw.c0, &im);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, im, 0u, 0u, &f->e1);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 99u;
                continue;
            }

            /* --- LET states (40..44) --- */
            if (f->pc == 40u) {
                f->pc = 41u;
                rc = s0_cic_push_infer(ctx, node.c1, 1u);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 41u) {
                f->pc = 42u;
                rc = s0_cic_push_def_eq(ctx, ctx->ret_expr, node.c0);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 42u) {
                if (!ctx->ret_bool) {
                    return S0_ERR_CIC_TYPE_MISMATCH;
                }
                f->pc = 43u;
                continue;
            }
            if (f->pc == 43u) {
                s0_u32 fv_id = 0u, fv_expr = 0u, opened = 0u;
                rc = s0_cic_push_local(ctx, node.c0, 1, node.c1, &fv_id, &fv_expr);
                if (rc != S0_CIC_OK) { return rc; }
                f->u0 = fv_id;
                rc = s0_cic_instantiate1(ctx, node.c2, fv_expr, &opened);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 44u;
                rc = s0_cic_push_infer(ctx, opened, f->flag0);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 44u) {
                s0_u32 abs_ty = 0u;
                ctx->lctx_len = f->saved_lctx;
                rc = s0_cic_abstract_fvar(ctx, ctx->ret_expr, f->u0, 0u, &abs_ty);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_instantiate1(ctx, abs_ty, node.c1, &f->e1);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 99u;
                continue;
            }

            /* --- PROJ states (50..57) --- */
            if (f->pc == 50u) {
                f->pc = 51u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 51u) {
                s0_u32 stw = ctx->ret_expr;
                s0_u32 head, abase, alen;
                s0_cic_expr hn;
                s0_u32 idi, cdi;
                const s0_cic_decl *id_d, *cd_d;
                s0_u32 cur_ty = 0u;

                f->e3 = stw;
                rc = s0_cic_decompose_app(ctx, stw, &head, &abase, &alen);
                if (rc != S0_CIC_OK) { return rc; }
                f->arg_base = abase;
                f->arg_len = alen;
                hn = ctx->exprs[head];
                if (hn.tag != S0_CIC_EXPR_CONST || hn.c0 != node.c0) {
                    return S0_ERR_CIC_INVALID_PROJ;
                }
                idi = s0_cic_lookup_decl(ctx, hn.c0);
                if (idi == S0_CIC_NONE || !s0_cic_is_valid_struct_ind(&ctx->decls[idi])) {
                    return S0_ERR_CIC_INVALID_PROJ;
                }
                id_d = &ctx->decls[idi];
                if (alen != id_d->num_params) {
                    return S0_ERR_CIC_INVALID_PROJ;
                }
                cdi = s0_cic_lookup_decl(ctx, ctx->name_list_pool[id_d->ctors_off]);
                if (cdi == S0_CIC_NONE || ctx->decls[cdi].kind != 6u) {
                    return S0_ERR_CIC_INVALID_PROJ;
                }
                cd_d = &ctx->decls[cdi];
                if (node.c1 >= cd_d->num_fields) {
                    return S0_ERR_CIC_INVALID_PROJ;
                }
                if ((s0_u32)hn.extra != cd_d->lp_len) {
                    return S0_ERR_CIC_LEVEL_ARITY;
                }
                rc = s0_cic_inst_expr_levels(ctx, cd_d->type_k,
                                             ctx->name_list_pool + cd_d->lp_off,
                                             ctx->lvl_list_pool + hn.c1,
                                             cd_d->lp_len, &cur_ty);
                if (rc != S0_CIC_OK) { return rc; }
                f->e2 = cur_ty;
                f->idx = 0u;
                f->pc = 52u;
                continue;
            }
            if (f->pc == 52u) {
                /* Peel parameter arguments arg_pool[arg_base..arg_base+arg_len] */
                if (f->idx < f->arg_len) {
                    f->pc = 53u;
                    rc = s0_cic_push_whnf(ctx, f->e2);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                f->pc = 54u;
                rc = s0_cic_push_is_prop(ctx, f->e3);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 53u) {
                s0_cic_expr cn = ctx->exprs[ctx->ret_expr];
                if (cn.tag != S0_CIC_EXPR_FORALL) {
                    return S0_ERR_CIC_INVALID_PROJ;
                }
                rc = s0_cic_instantiate1(ctx, cn.c1, ctx->arg_pool[f->arg_base + f->idx], &f->e2);
                if (rc != S0_CIC_OK) { return rc; }
                f->idx++;
                f->pc = 52u;
                continue;
            }
            if (f->pc == 54u) {
                f->flag1 = (s0_u8)(ctx->ret_bool ? 1u : 0u); /* struct_is_prop */
                f->idx = 0u;
                f->pc = 55u;
                continue;
            }
            if (f->pc == 55u) {
                /* Peel prior fields 0..node.c1 (inclusive for final field at idx == node.c1) */
                f->pc = 56u;
                rc = s0_cic_push_whnf(ctx, f->e2);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 56u) {
                s0_cic_expr cn = ctx->exprs[ctx->ret_expr];
                if (cn.tag != S0_CIC_EXPR_FORALL) {
                    return S0_ERR_CIC_INVALID_PROJ;
                }
                f->u1 = cn.c0; /* field_ty */
                f->u2 = cn.c1; /* body */
                if (f->flag1) {
                    f->pc = 57u;
                    rc = s0_cic_push_is_prop(ctx, f->u1);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                if (f->idx == node.c1) {
                    f->e1 = f->u1;
                    f->pc = 99u;
                    continue;
                }
                {
                    s0_u32 prev_proj = 0u;
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_PROJ, 0u, node.c0, f->idx, node.c2, &prev_proj);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_instantiate1(ctx, f->u2, prev_proj, &f->e2);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->idx++;
                    f->pc = 55u;
                    continue;
                }
            }
            if (f->pc == 57u) {
                if (!ctx->ret_bool) {
                    return S0_ERR_CIC_ILLEGAL_PROP_ELIM;
                }
                if (f->idx == node.c1) {
                    f->e1 = f->u1;
                    f->pc = 99u;
                    continue;
                }
                {
                    s0_u32 prev_proj = 0u;
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_PROJ, 0u, node.c0, f->idx, node.c2, &prev_proj);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_instantiate1(ctx, f->u2, prev_proj, &f->e2);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->idx++;
                    f->pc = 55u;
                    continue;
                }
            }

            /* --- INFER commit & cache (99) --- */
            if (f->pc == 99u) {
                if (node.loose_bvar == 0u && !node.has_fvar) {
                    ctx->inferred_cache[f->e0] = f->e1;
                    if (f->flag0) {
                        ctx->checked_cache[f->e0] = f->e1;
                    }
                }
                ctx->ret_expr = f->e1;
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_TRY_PROOF_IRREL) {
            /* e0 = t, e1 = s, e2 = t_ty */
            if (f->pc == 0u) {
                s0_u8 tt = ctx->exprs[f->e0].tag;
                s0_u8 st = ctx->exprs[f->e1].tag;
                if (tt == S0_CIC_EXPR_SORT || tt == S0_CIC_EXPR_FORALL
                    || st == S0_CIC_EXPR_SORT || st == S0_CIC_EXPR_FORALL) {
                    ctx->ret_reduced = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 1u;
                rc = s0_cic_push_infer(ctx, f->e0, 0u);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                f->e2 = ctx->ret_expr; /* t_ty */
                f->pc = 2u;
                rc = s0_cic_push_infer(ctx, f->e2, 0u);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 2u) {
                f->pc = 3u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 3u) {
                s0_cic_expr sw = ctx->exprs[ctx->ret_expr];
                int is_z = 0;
                if (sw.tag != S0_CIC_EXPR_SORT) {
                    ctx->ret_reduced = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                rc = s0_cic_lvl_is_zero(ctx, sw.c0, &is_z);
                if (rc != S0_CIC_OK) { return rc; }
                if (!is_z) {
                    ctx->ret_reduced = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 4u;
                rc = s0_cic_push_infer(ctx, f->e1, 0u);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 4u) {
                f->pc = 5u;
                rc = s0_cic_push_def_eq(ctx, f->e2, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 5u) {
                ctx->ret_reduced = 1;
                /* ctx->ret_bool already holds DEF_EQ(t_ty, s_ty) */
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_DEF_EQ_ARGS) {
            /* u0 = base1, u1 = base2, u2 = len, idx = i */
            if (f->pc == 0u) {
                if (f->idx >= f->u2) {
                    ctx->ret_bool = 1;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 1u;
                rc = s0_cic_push_def_eq(ctx, ctx->arg_pool[f->u0 + f->idx],
                                        ctx->arg_pool[f->u1 + f->idx]);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                if (!ctx->ret_bool) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->idx++;
                f->pc = 0u;
                continue;
            }
        } else if (f->kind == FRM_TRY_ETA_STRUCT) {
            /* e0 = ctor_side, e1 = other_side, u0 = induct, u1 = num_params, u2 = num_fields,
             * e2 = ty1, idx = field_i */
            if (f->pc == 0u) {
                s0_u32 head, abase, alen;
                s0_cic_expr hn;
                s0_u32 cdi, idi;
                const s0_cic_decl *cd, *id;
                rc = s0_cic_decompose_app(ctx, f->e0, &head, &abase, &alen);
                if (rc != S0_CIC_OK) { return rc; }
                f->arg_base = abase;
                f->arg_len = alen;
                hn = ctx->exprs[head];
                if (hn.tag != S0_CIC_EXPR_CONST) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                cdi = s0_cic_lookup_decl(ctx, hn.c0);
                if (cdi == S0_CIC_NONE || ctx->decls[cdi].kind != 6u) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                cd = &ctx->decls[cdi];
                idi = s0_cic_lookup_decl(ctx, cd->induct_name);
                if (idi == S0_CIC_NONE || !s0_cic_is_valid_struct_ind(&ctx->decls[idi])) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                id = &ctx->decls[idi];
                if (alen != cd->num_params + cd->num_fields || cd->num_params != id->num_params) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->u0 = cd->induct_name;
                f->u1 = cd->num_params;
                f->u2 = cd->num_fields;
                f->pc = 1u;
                rc = s0_cic_push_infer(ctx, f->e0, 0u);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                f->e2 = ctx->ret_expr;
                f->pc = 2u;
                rc = s0_cic_push_infer(ctx, f->e1, 0u);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 2u) {
                f->pc = 3u;
                rc = s0_cic_push_def_eq(ctx, f->e2, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 3u) {
                if (!ctx->ret_bool) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->idx = 0u;
                f->pc = 4u;
                continue;
            }
            if (f->pc == 4u) {
                s0_u32 proj_e = 0u;
                if (f->idx >= f->u2) {
                    ctx->ret_bool = 1;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_PROJ, 0u, f->u0, f->idx, f->e1, &proj_e);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 5u;
                rc = s0_cic_push_def_eq(ctx, ctx->arg_pool[f->arg_base + f->u1 + f->idx], proj_e);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 5u) {
                if (!ctx->ret_bool) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->idx++;
                f->pc = 4u;
                continue;
            }
        } else if (f->kind == FRM_DEF_EQ) {
            /* e0 = t, e1 = s */
            if (f->pc == 0u) {
                s0_cic_frame *nf;
                if (f->e0 == f->e1) {
                    ctx->ret_bool = 1;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 1u;
                rc = s0_cic_push_frame(ctx, FRM_TRY_PROOF_IRREL, &nf);
                if (rc != S0_CIC_OK) { return rc; }
                nf->e0 = f->e0; nf->e1 = f->e1;
                continue;
            }
            if (f->pc == 1u) {
                if (ctx->ret_reduced) {
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 2u;
                rc = s0_cic_push_whnf_core(ctx, f->e0);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 2u) {
                f->e0 = ctx->ret_expr;
                f->pc = 3u;
                rc = s0_cic_push_whnf_core(ctx, f->e1);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 3u) {
                f->e1 = ctx->ret_expr;
                f->pc = 4u;
                continue;
            }
            /* --- Main DefEq loop entry (pc == 4) --- */
            if (f->pc == 4u) {
                s0_cic_frame *nf;
                ctx->arg_sp = f->arg_base;
                if (f->e0 == f->e1) {
                    ctx->ret_bool = 1;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 5u;
                rc = s0_cic_push_frame(ctx, FRM_TRY_PROOF_IRREL, &nf);
                if (rc != S0_CIC_OK) { return rc; }
                nf->e0 = f->e0; nf->e1 = f->e1;
                continue;
            }
            if (f->pc == 5u) {
                s0_cic_expr nt, ns;
                if (ctx->ret_reduced) {
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                nt = ctx->exprs[f->e0];
                ns = ctx->exprs[f->e1];

                if (nt.tag == S0_CIC_EXPR_SORT && ns.tag == S0_CIC_EXPR_SORT) {
                    int leq = 0;
                    rc = s0_cic_lvl_eq(ctx, nt.c0, ns.c0, &leq);
                    if (rc != S0_CIC_OK) { return rc; }
                    ctx->ret_bool = leq;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                if ((nt.tag == S0_CIC_EXPR_NAT_LIT && ns.tag == S0_CIC_EXPR_NAT_LIT)
                    || (nt.tag == S0_CIC_EXPR_STR_LIT && ns.tag == S0_CIC_EXPR_STR_LIT)) {
                    ctx->ret_bool = (nt.c0 == ns.c0) ? 1 : 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                if (nt.tag == S0_CIC_EXPR_NAT_LIT) {
                    int did = 0;
                    s0_u32 exp_e = 0u;
                    rc = s0_cic_expand_nat_lit(ctx, f->e0, &did, &exp_e);
                    if (rc != S0_CIC_OK) { return rc; }
                    if (did) { f->e0 = exp_e; f->pc = 4u; continue; }
                }
                if (ns.tag == S0_CIC_EXPR_NAT_LIT) {
                    int did = 0;
                    s0_u32 exp_e = 0u;
                    rc = s0_cic_expand_nat_lit(ctx, f->e1, &did, &exp_e);
                    if (rc != S0_CIC_OK) { return rc; }
                    if (did) { f->e1 = exp_e; f->pc = 4u; continue; }
                }
                /* Lam vs Lam, or ForallE vs ForallE */
                if ((nt.tag == S0_CIC_EXPR_LAM && ns.tag == S0_CIC_EXPR_LAM)
                    || (nt.tag == S0_CIC_EXPR_FORALL && ns.tag == S0_CIC_EXPR_FORALL)) {
                    f->pc = 10u;
                    rc = s0_cic_push_def_eq(ctx, nt.c0, ns.c0);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                /* Function eta: Lam vs other */
                if (nt.tag == S0_CIC_EXPR_LAM) {
                    f->flag0 = 0u; /* left is Lam */
                    f->pc = 12u;
                    rc = s0_cic_push_infer(ctx, f->e1, 0u);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                if (ns.tag == S0_CIC_EXPR_LAM) {
                    f->flag0 = 1u; /* right is Lam */
                    f->pc = 12u;
                    rc = s0_cic_push_infer(ctx, f->e0, 0u);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }

                /* Lazy delta reduction: check identical Const head + arity + levels + args first */
                {
                    s0_u32 th, tb, tl, sh, sb, sl;
                    s0_cic_expr thn, shn;
                    rc = s0_cic_decompose_app(ctx, f->e0, &th, &tb, &tl);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_decompose_app(ctx, f->e1, &sh, &sb, &sl);
                    if (rc != S0_CIC_OK) { return rc; }
                    thn = ctx->exprs[th];
                    shn = ctx->exprs[sh];
                    if (tl == sl && thn.tag == S0_CIC_EXPR_CONST && shn.tag == S0_CIC_EXPR_CONST
                        && thn.c0 == shn.c0 && thn.extra == shn.extra) {
                        int leq = 0;
                        rc = s0_cic_lvl_list_eq(ctx, thn.c1, shn.c1, (s0_u32)thn.extra, &leq);
                        if (rc != S0_CIC_OK) { return rc; }
                        if (leq) {
                            f->pc = 16u;
                            rc = s0_cic_push_def_eq_args(ctx, tb, sb, tl);
                            if (rc != S0_CIC_OK) { return rc; }
                            continue;
                        }
                    }
                    ctx->arg_sp = tb;
                }
                f->pc = 17u;
                continue;
            }
            /* --- Binder pair (10..11) --- */
            if (f->pc == 10u) {
                s0_cic_expr nt, ns;
                s0_u32 fv_expr = 0u, ob1 = 0u, ob2 = 0u;
                if (!ctx->ret_bool) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                nt = ctx->exprs[f->e0];
                ns = ctx->exprs[f->e1];
                rc = s0_cic_push_local(ctx, nt.c0, 0, 0u, 0, &fv_expr);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_instantiate1(ctx, nt.c1, fv_expr, &ob1);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_instantiate1(ctx, ns.c1, fv_expr, &ob2);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 11u;
                rc = s0_cic_push_def_eq(ctx, ob1, ob2);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 11u) {
                s0_cic_pop_frame(ctx, f);
                continue;
            }
            /* --- Function eta (12..15) --- */
            if (f->pc == 12u) {
                f->pc = 13u;
                rc = s0_cic_push_whnf(ctx, ctx->ret_expr);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 13u) {
                s0_cic_expr otw = ctx->exprs[ctx->ret_expr];
                s0_cic_expr lam_n;
                if (otw.tag != S0_CIC_EXPR_FORALL) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                lam_n = (f->flag0 == 0u) ? ctx->exprs[f->e0] : ctx->exprs[f->e1];
                f->pc = 14u;
                if (f->flag0 == 0u) {
                    rc = s0_cic_push_def_eq(ctx, lam_n.c0, otw.c0);
                } else {
                    rc = s0_cic_push_def_eq(ctx, otw.c0, lam_n.c0);
                }
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 14u) {
                s0_cic_expr lam_n;
                s0_u32 fv_expr = 0u, ob = 0u, oapp = 0u;
                if (!ctx->ret_bool) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                lam_n = (f->flag0 == 0u) ? ctx->exprs[f->e0] : ctx->exprs[f->e1];
                rc = s0_cic_push_local(ctx, lam_n.c0, 0, 0u, 0, &fv_expr);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_instantiate1(ctx, lam_n.c1, fv_expr, &ob);
                if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u,
                                       (f->flag0 == 0u) ? f->e1 : f->e0, fv_expr, 0u, &oapp);
                if (rc != S0_CIC_OK) { return rc; }
                f->pc = 15u;
                if (f->flag0 == 0u) {
                    rc = s0_cic_push_def_eq(ctx, ob, oapp);
                } else {
                    rc = s0_cic_push_def_eq(ctx, oapp, ob);
                }
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 15u) {
                s0_cic_pop_frame(ctx, f);
                continue;
            }
            /* --- Lazy delta same-head args result (16) --- */
            if (f->pc == 16u) {
                ctx->arg_sp = f->arg_base;
                if (ctx->ret_bool) {
                    ctx->ret_bool = 1;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 17u;
                continue;
            }
            /* --- Lazy delta height-ordered unfolding (17..19) --- */
            if (f->pc == 17u) {
                s0_u32 lh = 0u, rh = 0u;
                int lr = s0_cic_def_hint(ctx, f->e0, &lh);
                int rr = s0_cic_def_hint(ctx, f->e1, &rh);
                int unfold_left = 0;
                int unfold_right = 0;

                if (lr > 0 && rr == 0) {
                    unfold_left = 1;
                } else if (rr > 0 && lr == 0) {
                    unfold_right = 1;
                } else if (lr > 0 && rr > 0) {
                    if (lr > rr) { unfold_left = 1; }
                    else if (rr > lr) { unfold_right = 1; }
                    else if (lr == 2 && lh != rh) {
                        if (lh > rh) { unfold_left = 1; } else { unfold_right = 1; }
                    } else {
                        unfold_left = 1;
                    }
                }
                if (unfold_left) {
                    int did = 0;
                    s0_u32 ut = 0u;
                    rc = s0_cic_try_unfold_def(ctx, f->e0, &did, &ut);
                    if (rc != S0_CIC_OK) { return rc; }
                    if (did) {
                        f->pc = 18u;
                        rc = s0_cic_push_whnf_core(ctx, ut);
                        if (rc != S0_CIC_OK) { return rc; }
                        continue;
                    }
                }
                if (unfold_right) {
                    int did = 0;
                    s0_u32 us_e = 0u;
                    rc = s0_cic_try_unfold_def(ctx, f->e1, &did, &us_e);
                    if (rc != S0_CIC_OK) { return rc; }
                    if (did) {
                        f->pc = 19u;
                        rc = s0_cic_push_whnf_core(ctx, us_e);
                        if (rc != S0_CIC_OK) { return rc; }
                        continue;
                    }
                }
                /* Neither unfolded: try full WHNF retry */
                f->pc = 20u;
                rc = s0_cic_push_whnf(ctx, f->e0);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 18u) {
                f->e0 = ctx->ret_expr;
                f->pc = 4u;
                continue;
            }
            if (f->pc == 19u) {
                f->e1 = ctx->ret_expr;
                f->pc = 4u;
                continue;
            }
            /* --- Full WHNF retry (20..21) --- */
            if (f->pc == 20u) {
                f->e2 = ctx->ret_expr; /* tw */
                f->pc = 21u;
                rc = s0_cic_push_whnf(ctx, f->e1);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 21u) {
                s0_u32 tw = f->e2;
                s0_u32 sw = ctx->ret_expr;
                if (tw != f->e0 || sw != f->e1) {
                    f->e0 = tw;
                    f->e1 = sw;
                    f->pc = 0u;
                    continue;
                }
                /* Neutral structural equality */
                {
                    s0_u32 th, tb, tl, sh, sb, sl;
                    s0_cic_expr thn, shn;
                    rc = s0_cic_decompose_app(ctx, f->e0, &th, &tb, &tl);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_decompose_app(ctx, f->e1, &sh, &sb, &sl);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->u0 = tb; f->u1 = sb; f->u2 = tl;
                    if (tl == sl) {
                        thn = ctx->exprs[th];
                        shn = ctx->exprs[sh];
                        if ((thn.tag == S0_CIC_EXPR_FVAR && shn.tag == S0_CIC_EXPR_FVAR && thn.c0 == shn.c0)
                            || (thn.tag == S0_CIC_EXPR_BVAR && shn.tag == S0_CIC_EXPR_BVAR && thn.c0 == shn.c0)) {
                            f->pc = 23u;
                            rc = s0_cic_push_def_eq_args(ctx, tb, sb, tl);
                            if (rc != S0_CIC_OK) { return rc; }
                            continue;
                        }
                        if (thn.tag == S0_CIC_EXPR_CONST && shn.tag == S0_CIC_EXPR_CONST
                            && thn.c0 == shn.c0 && thn.extra == shn.extra) {
                            int leq = 0;
                            rc = s0_cic_lvl_list_eq(ctx, thn.c1, shn.c1, (s0_u32)thn.extra, &leq);
                            if (rc != S0_CIC_OK) { return rc; }
                            if (leq) {
                                f->pc = 23u;
                                rc = s0_cic_push_def_eq_args(ctx, tb, sb, tl);
                                if (rc != S0_CIC_OK) { return rc; }
                                continue;
                            }
                        }
                        if (thn.tag == S0_CIC_EXPR_PROJ && shn.tag == S0_CIC_EXPR_PROJ
                            && thn.c0 == shn.c0 && thn.c1 == shn.c1) {
                            f->pc = 22u;
                            rc = s0_cic_push_def_eq(ctx, thn.c2, shn.c2);
                            if (rc != S0_CIC_OK) { return rc; }
                            continue;
                        }
                    }
                    ctx->arg_sp = tb;
                }
                /* Structure eta-conversion */
                {
                    s0_cic_frame *nf;
                    f->pc = 24u;
                    rc = s0_cic_push_frame(ctx, FRM_TRY_ETA_STRUCT, &nf);
                    if (rc != S0_CIC_OK) { return rc; }
                    nf->e0 = f->e0; nf->e1 = f->e1;
                    continue;
                }
            }
            if (f->pc == 22u) {
                if (ctx->ret_bool) {
                    f->pc = 23u;
                    rc = s0_cic_push_def_eq_args(ctx, f->u0, f->u1, f->u2);
                    if (rc != S0_CIC_OK) { return rc; }
                    continue;
                }
                ctx->arg_sp = f->arg_base;
                {
                    s0_cic_frame *nf;
                    f->pc = 24u;
                    rc = s0_cic_push_frame(ctx, FRM_TRY_ETA_STRUCT, &nf);
                    if (rc != S0_CIC_OK) { return rc; }
                    nf->e0 = f->e0; nf->e1 = f->e1;
                    continue;
                }
            }
            if (f->pc == 23u) {
                ctx->arg_sp = f->arg_base;
                if (ctx->ret_bool) {
                    ctx->ret_bool = 1;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                {
                    s0_cic_frame *nf;
                    f->pc = 24u;
                    rc = s0_cic_push_frame(ctx, FRM_TRY_ETA_STRUCT, &nf);
                    if (rc != S0_CIC_OK) { return rc; }
                    nf->e0 = f->e0; nf->e1 = f->e1;
                    continue;
                }
            }
            if (f->pc == 24u) {
                if (ctx->ret_bool) {
                    ctx->ret_bool = 1;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                {
                    s0_cic_frame *nf;
                    f->pc = 25u;
                    rc = s0_cic_push_frame(ctx, FRM_TRY_ETA_STRUCT, &nf);
                    if (rc != S0_CIC_OK) { return rc; }
                    nf->e0 = f->e1; nf->e1 = f->e0;
                    continue;
                }
            }
            if (f->pc == 25u) {
                s0_cic_pop_frame(ctx, f);
                continue;
            }
        } else if (f->kind == FRM_CHECK_STRICT_POS) {
            /* e0 = field_ty; uses ctx->block_all_names/count, spos_param_fvs/count, spos_ind_lps/count */
            if (f->pc == 0u) {
                int mentions = 0;
                rc = s0_cic_expr_mentions_any(ctx, f->e0, ctx->block_all_names, ctx->block_all_count,
                                              0, 0u, 0, &mentions);
                if (rc != S0_CIC_OK) { return rc; }
                if (!mentions) {
                    ctx->ret_bool = 0; /* non-recursive field */
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 1u;
                rc = s0_cic_push_whnf(ctx, f->e0);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 1u) {
                s0_u32 w = ctx->ret_expr;
                int mentions = 0;
                s0_cic_expr wn;
                rc = s0_cic_expr_mentions_any(ctx, w, ctx->block_all_names, ctx->block_all_count,
                                              0, 0u, 0, &mentions);
                if (rc != S0_CIC_OK) { return rc; }
                if (!mentions) {
                    ctx->ret_bool = 0;
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                wn = ctx->exprs[w];
                if (wn.tag == S0_CIC_EXPR_FORALL) {
                    s0_u32 fv_expr = 0u, opened = 0u;
                    rc = s0_cic_expr_mentions_any(ctx, wn.c0, ctx->block_all_names, ctx->block_all_count,
                                                  0, 0u, 0, &mentions);
                    if (rc != S0_CIC_OK) { return rc; }
                    if (mentions) {
                        /* Negative occurrence of inductive to the left of an arrow! */
                        return S0_ERR_CIC_INVALID_CTOR;
                    }
                    rc = s0_cic_push_local(ctx, wn.c0, 0, 0u, 0, &fv_expr);
                    if (rc != S0_CIC_OK) { return rc; }
                    rc = s0_cic_instantiate1(ctx, wn.c1, fv_expr, &opened);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->e0 = opened;
                    f->pc = 0u;
                    continue;
                }
                /* Applied head must be Const(ind_nm, ind_lps) applied to param_fvs + non-rec indices */
                {
                    s0_u32 head, abase, alen;
                    s0_cic_expr hn;
                    s0_u32 tdi;
                    const s0_cic_decl *td;
                    s0_u32 k;
                    rc = s0_cic_decompose_app(ctx, w, &head, &abase, &alen);
                    if (rc != S0_CIC_OK) { return rc; }
                    f->arg_base = abase;
                    f->arg_len = alen;
                    hn = ctx->exprs[head];
                    if (hn.tag != S0_CIC_EXPR_CONST) {
                        return S0_ERR_CIC_INVALID_CTOR;
                    }
                    if (!s0_cic_name_in_slice(ctx->block_all_names, ctx->block_all_count, hn.c0)) {
                        return S0_ERR_CIC_INVALID_CTOR;
                    }
                    tdi = s0_cic_lookup_decl(ctx, hn.c0);
                    if (tdi == S0_CIC_NONE || ctx->decls[tdi].kind != 5u) {
                        return S0_ERR_CIC_INVALID_CTOR;
                    }
                    td = &ctx->decls[tdi];
                    if ((s0_u32)hn.extra != ctx->spos_ind_lp_count) {
                        return S0_ERR_CIC_INVALID_CTOR;
                    }
                    for (k = 0u; k < ctx->spos_ind_lp_count; k++) {
                        s0_u32 exp_u = 0u;
                        int leq = 0;
                        rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->spos_ind_lps[k], 0u, &exp_u);
                        if (rc != S0_CIC_OK) { return rc; }
                        rc = s0_cic_lvl_eq(ctx, ctx->lvl_list_pool[hn.c1 + k], exp_u, &leq);
                        if (rc != S0_CIC_OK) { return rc; }
                        if (!leq) { return S0_ERR_CIC_INVALID_CTOR; }
                    }
                    if (alen != td->num_params + td->num_indices || td->num_params != ctx->spos_param_count) {
                        return S0_ERR_CIC_INVALID_CTOR;
                    }
                    for (k = ctx->spos_param_count; k < alen; k++) {
                        int m = 0;
                        rc = s0_cic_expr_mentions_any(ctx, ctx->arg_pool[abase + k],
                                                      ctx->block_all_names, ctx->block_all_count,
                                                      0, 0u, 0, &m);
                        if (rc != S0_CIC_OK) { return rc; }
                        if (m) { return S0_ERR_CIC_INVALID_CTOR; }
                    }
                    f->idx = 0u;
                    f->pc = 2u;
                    continue;
                }
            }
            if (f->pc == 2u) {
                if (f->idx >= ctx->spos_param_count) {
                    ctx->ret_bool = 1; /* valid strictly-positive recursive field */
                    s0_cic_pop_frame(ctx, f);
                    continue;
                }
                f->pc = 3u;
                rc = s0_cic_push_def_eq(ctx, ctx->arg_pool[f->arg_base + f->idx],
                                        ctx->spos_param_fvs[f->idx]);
                if (rc != S0_CIC_OK) { return rc; }
                continue;
            }
            if (f->pc == 3u) {
                if (!ctx->ret_bool) {
                    return S0_ERR_CIC_INVALID_CTOR;
                }
                f->idx++;
                f->pc = 2u;
                continue;
            }
        } else {
            return S0_ERR_CIC_WIRE_INVALID;
        }
    }
    return S0_CIC_OK;
}

/* Top-level non-recursive entry wrappers (called only when frame_sp == 0). */
static int s0_cic_whnf(s0_cic_ctx *ctx, s0_u32 e, s0_u32 *out) {
    int rc;
    ctx->frame_sp = 0u;
    rc = s0_cic_push_whnf(ctx, e);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_run_machine(ctx);
    if (rc != S0_CIC_OK) { return rc; }
    *out = ctx->ret_expr;
    return S0_CIC_OK;
}

static int s0_cic_infer(s0_cic_ctx *ctx, s0_u32 e, s0_u8 check, s0_u32 *out) {
    int rc;
    ctx->frame_sp = 0u;
    rc = s0_cic_push_infer(ctx, e, check);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_run_machine(ctx);
    if (rc != S0_CIC_OK) { return rc; }
    *out = ctx->ret_expr;
    return S0_CIC_OK;
}

static int s0_cic_ensure_sort(s0_cic_ctx *ctx, s0_u32 ty, s0_u32 *lvl_out) {
    int rc;
    ctx->frame_sp = 0u;
    rc = s0_cic_push_ensure_sort(ctx, ty);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_run_machine(ctx);
    if (rc != S0_CIC_OK) { return rc; }
    if (lvl_out != 0) { *lvl_out = ctx->ret_lvl; }
    return S0_CIC_OK;
}

static int s0_cic_is_prop(s0_cic_ctx *ctx, s0_u32 ty, int *out) {
    int rc;
    ctx->frame_sp = 0u;
    rc = s0_cic_push_is_prop(ctx, ty);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_run_machine(ctx);
    if (rc != S0_CIC_OK) { return rc; }
    *out = ctx->ret_bool;
    return S0_CIC_OK;
}

static int s0_cic_is_def_eq(s0_cic_ctx *ctx, s0_u32 t, s0_u32 s, int *out) {
    int rc;
    ctx->frame_sp = 0u;
    rc = s0_cic_push_def_eq(ctx, t, s);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_run_machine(ctx);
    if (rc != S0_CIC_OK) { return rc; }
    *out = ctx->ret_bool;
    return S0_CIC_OK;
}

static int s0_cic_check_strict_pos(s0_cic_ctx *ctx, s0_u32 field_ty, int *is_rec_out) {
    s0_cic_frame *nf;
    int rc;
    ctx->frame_sp = 0u;
    rc = s0_cic_push_frame(ctx, FRM_CHECK_STRICT_POS, &nf);
    if (rc != S0_CIC_OK) { return rc; }
    nf->e0 = field_ty;
    rc = s0_cic_run_machine(ctx);
    if (rc != S0_CIC_OK) { return rc; }
    *is_rec_out = ctx->ret_bool;
    return S0_CIC_OK;
}

/* =========================================================================
 * 9. Declaration Checkers (Axiom, Def, Thm, Opaque, Quot, Ind, Ctor, Rec)
 * ========================================================================= */

static int s0_cic_mk_forall_binders(s0_cic_ctx *ctx, const s0_cic_binder *binders,
                                    s0_u32 nb, s0_u32 body, s0_u32 *out) {
    s0_u32 cur = body;
    s0_u32 i = nb;
    int rc;
    while (i > 0u) {
        s0_u32 abs = 0u;
        i--;
        rc = s0_cic_abstract_fvar(ctx, cur, binders[i].fv_id, 0u, &abs);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, binders[i].dom_ty, abs, 0u, &cur);
        if (rc != S0_CIC_OK) { return rc; }
    }
    *out = cur;
    return S0_CIC_OK;
}

static int s0_cic_mk_lam_binders(s0_cic_ctx *ctx, const s0_cic_binder *binders,
                                 s0_u32 nb, s0_u32 body, s0_u32 *out) {
    s0_u32 cur = body;
    s0_u32 i = nb;
    int rc;
    while (i > 0u) {
        s0_u32 abs = 0u;
        i--;
        rc = s0_cic_abstract_fvar(ctx, cur, binders[i].fv_id, 0u, &abs);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_LAM, 0u, binders[i].dom_ty, abs, 0u, &cur);
        if (rc != S0_CIC_OK) { return rc; }
    }
    *out = cur;
    return S0_CIC_OK;
}

/* Exact canonical Lean 4.35 axiom verification (propext, Classical.choice, Quot.sound). */
static int s0_cic_check_axiom_decl(s0_cic_ctx *ctx, const s0_cic_decl *d) {
    s0_u32 prop, b0, b1, b2, b3, b4;
    s0_u32 expected = 0u;
    int eq = 0;
    int rc;

    if ((d->flags & 0x04u) != 0u) {
        return S0_ERR_CIC_FORBIDDEN_AXIOM;
    }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, 0u, 0u, 0u, &prop);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 0u, 0u, 0u, &b0);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 1u, 0u, 0u, &b1);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 2u, 0u, 0u, &b2);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 3u, 0u, 0u, &b3);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 4u, 0u, 0u, &b4);
    if (rc != S0_CIC_OK) { return rc; }

    if (d->name == ctx->nm_propext && ctx->nm_propext != 0u) {
        /* ∀ {a b : Prop}, Iff a b → Eq.{1} Prop a b */
        s0_u32 lvl1, iff_c, eq_c, iff_ab, eq_ab, t0, t1;
        s0_u32 a2[2], a3[3];
        if (d->lp_len != 0u || !s0_cic_is_canon_iff(ctx) || !s0_cic_is_canon_eq(ctx)) {
            return S0_ERR_CIC_FORBIDDEN_AXIOM;
        }
        rc = s0_cic_lvl_succ(ctx, 0u, &lvl1); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_mk_const(ctx, ctx->nm_iff, 0, 0u, &iff_c); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_mk_const(ctx, ctx->nm_eq, &lvl1, 1u, &eq_c); if (rc != S0_CIC_OK) { return rc; }
        a2[0] = b1; a2[1] = b0;
        rc = s0_cic_mk_apps(ctx, iff_c, a2, 2u, &iff_ab); if (rc != S0_CIC_OK) { return rc; }
        a3[0] = prop; a3[1] = b2; a3[2] = b1;
        rc = s0_cic_mk_apps(ctx, eq_c, a3, 3u, &eq_ab); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, iff_ab, eq_ab, 0u, &t0); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, prop, t0, 0u, &t1); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, prop, t1, 0u, &expected); if (rc != S0_CIC_OK) { return rc; }
    } else if (d->name == ctx->nm_classical_choice && ctx->nm_classical_choice != 0u) {
        /* ∀ {α : Sort u}, Nonempty.{u} α → α */
        s0_u32 u_lvl, sort_u, ne_c, ne_a, t0;
        if (d->lp_len != 1u || !s0_cic_is_canon_nonempty(ctx)) {
            return S0_ERR_CIC_FORBIDDEN_AXIOM;
        }
        rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[d->lp_off], 0u, &u_lvl);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_lvl, 0u, 0u, &sort_u); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_mk_const(ctx, ctx->nm_nonempty, &u_lvl, 1u, &ne_c); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, ne_c, b0, 0u, &ne_a); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, ne_a, b1, 0u, &t0); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u, t0, 0u, &expected); if (rc != S0_CIC_OK) { return rc; }
    } else if (d->name == ctx->nm_quot_sound && ctx->nm_quot_sound != 0u) {
        /* ∀ {α : Sort u} {r : α → α → Prop} {a b : α},
         *   r a b → Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b) */
        s0_u32 qdi, qmkdi;
        s0_u32 u_lvl, sort_u, r_in, r_ty, r_ab, q_c, qmk_c, eq_c;
        s0_u32 q_ar, qmk_a, qmk_b, eq_e, t0, t1, t2, t3;
        s0_u32 a2[2], a3[3];
        if (d->lp_len != 1u || ctx->nm_quot == 0u || ctx->nm_quot_mk == 0u
            || !s0_cic_is_canon_eq(ctx)) {
            return S0_ERR_CIC_FORBIDDEN_AXIOM;
        }
        qdi = s0_cic_lookup_decl(ctx, ctx->nm_quot);
        qmkdi = s0_cic_lookup_decl(ctx, ctx->nm_quot_mk);
        if (qdi == S0_CIC_NONE || ctx->decls[qdi].kind != 4u
            || ctx->decls[qdi].quot_kind != S0_CIC_QUOT_TYPE
            || qmkdi == S0_CIC_NONE || ctx->decls[qmkdi].kind != 4u
            || ctx->decls[qmkdi].quot_kind != S0_CIC_QUOT_CTOR) {
            return S0_ERR_CIC_FORBIDDEN_AXIOM;
        }
        rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[d->lp_off], 0u, &u_lvl);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_lvl, 0u, 0u, &sort_u); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b1, prop, 0u, &r_in); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b0, r_in, 0u, &r_ty); if (rc != S0_CIC_OK) { return rc; }
        a2[0] = b1; a2[1] = b0;
        rc = s0_cic_mk_apps(ctx, b2, a2, 2u, &r_ab); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_mk_const(ctx, ctx->nm_quot, &u_lvl, 1u, &q_c); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_mk_const(ctx, ctx->nm_quot_mk, &u_lvl, 1u, &qmk_c); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_mk_const(ctx, ctx->nm_eq, &u_lvl, 1u, &eq_c); if (rc != S0_CIC_OK) { return rc; }
        a2[0] = b4; a2[1] = b3;
        rc = s0_cic_mk_apps(ctx, q_c, a2, 2u, &q_ar); if (rc != S0_CIC_OK) { return rc; }
        a3[0] = b4; a3[1] = b3; a3[2] = b2;
        rc = s0_cic_mk_apps(ctx, qmk_c, a3, 3u, &qmk_a); if (rc != S0_CIC_OK) { return rc; }
        a3[0] = b4; a3[1] = b3; a3[2] = b1;
        rc = s0_cic_mk_apps(ctx, qmk_c, a3, 3u, &qmk_b); if (rc != S0_CIC_OK) { return rc; }
        a3[0] = q_ar; a3[1] = qmk_a; a3[2] = qmk_b;
        rc = s0_cic_mk_apps(ctx, eq_c, a3, 3u, &eq_e); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, r_ab, eq_e, 0u, &t0); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b2, t0, 0u, &t1); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b1, t1, 0u, &t2); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, r_ty, t2, 0u, &t3); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u, t3, 0u, &expected); if (rc != S0_CIC_OK) { return rc; }
    } else {
        return S0_ERR_CIC_FORBIDDEN_AXIOM;
    }

    rc = s0_cic_expr_alpha_eq(ctx, d->type_k, expected, &eq);
    if (rc != S0_CIC_OK) { return rc; }
    if (!eq) {
        return S0_ERR_CIC_FORBIDDEN_AXIOM;
    }
    return s0_cic_ensure_sort(ctx, d->type_k, 0);
}

/* Exact canonical Lean 4.35 Quot declaration verification. */
static int s0_cic_check_quot_decl(s0_cic_ctx *ctx, const s0_cic_decl *d) {
    s0_u32 expected_nm = 0u;
    s0_u32 expected_lps = 0u;
    s0_u32 prop, u_lvl, sort_u, b0, b1, b2, b3, b4, r_in, r_ty;
    s0_u32 expected_ty = 0u;
    int eq = 0;
    int rc;

    if ((d->flags & 0x04u) != 0u) {
        return S0_ERR_CIC_INVALID_QUOT;
    }
    if (d->quot_kind == S0_CIC_QUOT_TYPE) { expected_nm = ctx->nm_quot; expected_lps = 1u; }
    else if (d->quot_kind == S0_CIC_QUOT_CTOR) { expected_nm = ctx->nm_quot_mk; expected_lps = 1u; }
    else if (d->quot_kind == S0_CIC_QUOT_LIFT) { expected_nm = ctx->nm_quot_lift; expected_lps = 2u; }
    else if (d->quot_kind == S0_CIC_QUOT_IND) { expected_nm = ctx->nm_quot_ind; expected_lps = 1u; }
    else { return S0_ERR_CIC_INVALID_QUOT; }

    if (expected_nm == 0u || d->name != expected_nm || d->lp_len != expected_lps) {
        return S0_ERR_CIC_INVALID_QUOT;
    }
    rc = s0_cic_ensure_sort(ctx, d->type_k, 0);
    if (rc != S0_CIC_OK) { return rc; }

    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, 0u, 0u, 0u, &prop); if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[d->lp_off], 0u, &u_lvl); if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, u_lvl, 0u, 0u, &sort_u); if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 0u, 0u, 0u, &b0); if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 1u, 0u, 0u, &b1); if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 2u, 0u, 0u, &b2); if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 3u, 0u, 0u, &b3); if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, 4u, 0u, 0u, &b4); if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b1, prop, 0u, &r_in); if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b0, r_in, 0u, &r_ty); if (rc != S0_CIC_OK) { return rc; }

    if (d->quot_kind == S0_CIC_QUOT_TYPE) {
        s0_u32 body;
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, r_ty, sort_u, 0u, &body); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u, body, 0u, &expected_ty); if (rc != S0_CIC_OK) { return rc; }
    } else if (d->quot_kind == S0_CIC_QUOT_CTOR) {
        s0_u32 qdi, q_c, ret, t2, t1;
        s0_u32 a2[2];
        qdi = s0_cic_lookup_decl(ctx, ctx->nm_quot);
        if (qdi == S0_CIC_NONE || ctx->decls[qdi].kind != 4u || ctx->decls[qdi].quot_kind != S0_CIC_QUOT_TYPE) {
            return S0_ERR_CIC_INVALID_QUOT;
        }
        rc = s0_cic_mk_const(ctx, ctx->nm_quot, &u_lvl, 1u, &q_c); if (rc != S0_CIC_OK) { return rc; }
        a2[0] = b2; a2[1] = b1;
        rc = s0_cic_mk_apps(ctx, q_c, a2, 2u, &ret); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b1, ret, 0u, &t2); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, r_ty, t2, 0u, &t1); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u, t1, 0u, &expected_ty); if (rc != S0_CIC_OK) { return rc; }
    } else if (d->quot_kind == S0_CIC_QUOT_LIFT) {
        s0_u32 qdi;
        s0_u32 v_lvl, sort_v, q_c, eq_c, f_ty, r_ab, fa, fb, eq_fafb, h2, h1, h_ty, q_ty;
        s0_u32 t5, t4, t3, t2, t1;
        s0_u32 a2[2], a3[3];
        qdi = s0_cic_lookup_decl(ctx, ctx->nm_quot);
        if (qdi == S0_CIC_NONE || ctx->decls[qdi].kind != 4u || ctx->decls[qdi].quot_kind != S0_CIC_QUOT_TYPE) {
            return S0_ERR_CIC_INVALID_QUOT;
        }
        if (!s0_cic_is_canon_eq(ctx)) { return S0_ERR_CIC_INVALID_QUOT; }
        rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[d->lp_off + 1u], 0u, &v_lvl);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, v_lvl, 0u, 0u, &sort_v); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_mk_const(ctx, ctx->nm_quot, &u_lvl, 1u, &q_c); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_mk_const(ctx, ctx->nm_eq, &v_lvl, 1u, &eq_c); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b2, b1, 0u, &f_ty); if (rc != S0_CIC_OK) { return rc; }
        a2[0] = b1; a2[1] = b0;
        rc = s0_cic_mk_apps(ctx, b4, a2, 2u, &r_ab); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, b3, b2, 0u, &fa); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, b3, b1, 0u, &fb); if (rc != S0_CIC_OK) { return rc; }
        a3[0] = b4; a3[1] = fa; a3[2] = fb;
        rc = s0_cic_mk_apps(ctx, eq_c, a3, 3u, &eq_fafb); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, r_ab, eq_fafb, 0u, &h2); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b4, h2, 0u, &h1); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b3, h1, 0u, &h_ty); if (rc != S0_CIC_OK) { return rc; }
        a2[0] = b4; a2[1] = b3;
        rc = s0_cic_mk_apps(ctx, q_c, a2, 2u, &q_ty); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, q_ty, b3, 0u, &t5); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, h_ty, t5, 0u, &t4); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, f_ty, t4, 0u, &t3); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_v, t3, 0u, &t2); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, r_ty, t2, 0u, &t1); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u, t1, 0u, &expected_ty); if (rc != S0_CIC_OK) { return rc; }
    } else {
        /* Quot.ind */
        s0_u32 qdi, qmkdi, q_c, qmk_c, q10, beta_ty, qmk_app, beta_qmk, mk_ty, q32, beta_q;
        s0_u32 t4, t3, t2, t1;
        s0_u32 a2[2], a3[3];
        qdi = s0_cic_lookup_decl(ctx, ctx->nm_quot);
        qmkdi = s0_cic_lookup_decl(ctx, ctx->nm_quot_mk);
        if (qdi == S0_CIC_NONE || ctx->decls[qdi].kind != 4u || ctx->decls[qdi].quot_kind != S0_CIC_QUOT_TYPE) {
            return S0_ERR_CIC_INVALID_QUOT;
        }
        if (qmkdi == S0_CIC_NONE || ctx->decls[qmkdi].kind != 4u || ctx->decls[qmkdi].quot_kind != S0_CIC_QUOT_CTOR) {
            return S0_ERR_CIC_INVALID_QUOT;
        }
        rc = s0_cic_mk_const(ctx, ctx->nm_quot, &u_lvl, 1u, &q_c); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_mk_const(ctx, ctx->nm_quot_mk, &u_lvl, 1u, &qmk_c); if (rc != S0_CIC_OK) { return rc; }
        a2[0] = b1; a2[1] = b0;
        rc = s0_cic_mk_apps(ctx, q_c, a2, 2u, &q10); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, q10, prop, 0u, &beta_ty); if (rc != S0_CIC_OK) { return rc; }
        a3[0] = b3; a3[1] = b2; a3[2] = b0;
        rc = s0_cic_mk_apps(ctx, qmk_c, a3, 3u, &qmk_app); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, b1, qmk_app, 0u, &beta_qmk); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, b2, beta_qmk, 0u, &mk_ty); if (rc != S0_CIC_OK) { return rc; }
        a2[0] = b3; a2[1] = b2;
        rc = s0_cic_mk_apps(ctx, q_c, a2, 2u, &q32); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, b2, b0, 0u, &beta_q); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, q32, beta_q, 0u, &t4); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, mk_ty, t4, 0u, &t3); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, beta_ty, t3, 0u, &t2); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, r_ty, t2, 0u, &t1); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_FORALL, 0u, sort_u, t1, 0u, &expected_ty); if (rc != S0_CIC_OK) { return rc; }
    }

    rc = s0_cic_expr_alpha_eq(ctx, d->type_k, expected_ty, &eq);
    if (rc != S0_CIC_OK) { return rc; }
    return eq ? S0_CIC_OK : S0_ERR_CIC_INVALID_QUOT;
}

/* Open inductive params (pushed onto ctx->lctx) & peel indices to get result Sort level. */
static int s0_cic_open_ind_params_and_level(
    s0_cic_ctx *ctx,
    const s0_cic_decl *ind,
    int err_code,
    s0_cic_binder *params_out,
    s0_u32 *nparams_out,
    s0_u32 *lvl_out
) {
    s0_u32 np = ind->num_params;
    s0_u32 ni = ind->num_indices;
    s0_u32 cur = ind->type_k;
    s0_u32 i;
    s0_u32 saved_after_params;
    int rc;

    if (np > S0_CIC_BINDER_CAP || np + ni > ctx->limits.max_depth) {
        return err_code;
    }
    for (i = 0u; i < np; i++) {
        s0_cic_expr cn;
        s0_u32 fv_id = 0u, fv_e = 0u;
        rc = s0_cic_whnf(ctx, cur, &cur);
        if (rc != S0_CIC_OK) { return rc; }
        cn = ctx->exprs[cur];
        if (cn.tag != S0_CIC_EXPR_FORALL) { return err_code; }
        rc = s0_cic_ensure_sort(ctx, cn.c0, 0);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_push_local(ctx, cn.c0, 0, 0u, &fv_id, &fv_e);
        if (rc != S0_CIC_OK) { return rc; }
        params_out[i].fv_id = fv_id;
        params_out[i].fv_expr = fv_e;
        params_out[i].dom_ty = cn.c0;
        rc = s0_cic_instantiate1(ctx, cn.c1, fv_e, &cur);
        if (rc != S0_CIC_OK) { return rc; }
    }
    *nparams_out = np;
    saved_after_params = ctx->lctx_len;
    for (i = 0u; i < ni; i++) {
        s0_cic_expr cn;
        s0_u32 fv_e = 0u;
        rc = s0_cic_whnf(ctx, cur, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_after_params; return rc; }
        cn = ctx->exprs[cur];
        if (cn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_after_params; return err_code; }
        rc = s0_cic_ensure_sort(ctx, cn.c0, 0);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_after_params; return rc; }
        rc = s0_cic_push_local(ctx, cn.c0, 0, 0u, 0, &fv_e);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_after_params; return rc; }
        rc = s0_cic_instantiate1(ctx, cn.c1, fv_e, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_after_params; return rc; }
    }
    rc = s0_cic_whnf(ctx, cur, &cur);
    ctx->lctx_len = saved_after_params;
    if (rc != S0_CIC_OK) { return rc; }
    if (ctx->exprs[cur].tag != S0_CIC_EXPR_SORT) {
        return err_code;
    }
    *lvl_out = ctx->exprs[cur].c0;
    return S0_CIC_OK;
}

static int s0_cic_name_lists_eq(const s0_cic_ctx *ctx, s0_u32 o1, s0_u32 l1, s0_u32 o2, s0_u32 l2) {
    s0_u32 i;
    if (l1 != l2) { return 0; }
    for (i = 0u; i < l1; i++) {
        if (ctx->name_list_pool[o1 + i] != ctx->name_list_pool[o2 + i]) { return 0; }
    }
    return 1;
}

static int s0_cic_check_ind_decl(s0_cic_ctx *ctx, const s0_cic_decl *d) {
    s0_u32 i, j;
    int self_in_all = 0;
    int mentions = 0;
    s0_u32 saved_lctx;
    s0_cic_binder params[S0_CIC_BINDER_CAP];
    s0_u32 np = 0u;
    s0_u32 ind_lvl = 0u;
    int rc;

    if ((d->flags & 0x04u) != 0u || d->all_len == 0u || d->all_len > S0_CIC_BLOCK_CAP) {
        return S0_ERR_CIC_INVALID_IND;
    }
    if (d->num_nested != 0u && ctx->limits.reject_unpinned_nested) {
        return S0_ERR_CIC_UNPINNED_NESTED;
    }
    if (d->num_nested != 0u) {
        return S0_ERR_CIC_INVALID_IND;
    }

    ctx->target_name_count = 0u;
    ctx->block_all_count = d->all_len;
    for (i = 0u; i < d->all_len; i++) {
        s0_u32 sib = ctx->name_list_pool[d->all_off + i];
        s0_u32 sdi;
        const s0_cic_decl *sd;
        ctx->block_all_names[i] = sib;
        if (sib == d->name) { self_in_all = 1; }
        /* No duplicate entries in all */
        for (j = 0u; j < i; j++) {
            if (ctx->name_list_pool[d->all_off + j] == sib) {
                return S0_ERR_CIC_INVALID_IND;
            }
        }
        sdi = s0_cic_lookup_decl(ctx, sib);
        if (sdi == S0_CIC_NONE || ctx->decls[sdi].kind != 5u) {
            return S0_ERR_CIC_INVALID_IND;
        }
        sd = &ctx->decls[sdi];
        if (!s0_cic_name_lists_eq(ctx, sd->lp_off, sd->lp_len, d->lp_off, d->lp_len)
            || sd->num_params != d->num_params
            || !s0_cic_name_lists_eq(ctx, sd->all_off, sd->all_len, d->all_off, d->all_len)
            || sd->num_nested != d->num_nested) {
            return S0_ERR_CIC_INVALID_IND;
        }
        if (ctx->target_name_count >= S0_CIC_BLOCK_CAP) { return S0_ERR_CIC_ARENA_FULL; }
        ctx->target_names[ctx->target_name_count++] = sib;
        for (j = 0u; j < sd->ctors_len; j++) {
            if (ctx->target_name_count >= S0_CIC_BLOCK_CAP) { return S0_ERR_CIC_ARENA_FULL; }
            ctx->target_names[ctx->target_name_count++] = ctx->name_list_pool[sd->ctors_off + j];
        }
    }
    if (!self_in_all) {
        return S0_ERR_CIC_INVALID_IND;
    }

    /* Inductive formation type must not reference its own block (Ind/Ctor/Rec). */
    rc = s0_cic_expr_mentions_any(ctx, d->type_k, ctx->target_names, ctx->target_name_count,
                                  ctx->block_all_names, ctx->block_all_count, 1, &mentions);
    if (rc != S0_CIC_OK) { return rc; }
    if (mentions) { return S0_ERR_CIC_INVALID_IND; }

    rc = s0_cic_ensure_sort(ctx, d->type_k, 0);
    if (rc != S0_CIC_OK) { return rc; }

    saved_lctx = ctx->lctx_len;
    rc = s0_cic_open_ind_params_and_level(ctx, d, S0_ERR_CIC_INVALID_IND, params, &np, &ind_lvl);
    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }

    /* Verify mutual siblings agree on parameter domains and result level. */
    for (i = 0u; i < d->all_len; i++) {
        s0_u32 sib = ctx->name_list_pool[d->all_off + i];
        const s0_cic_decl *sd;
        s0_u32 scur;
        s0_u32 saved_sib = ctx->lctx_len;
        int eq = 0;
        if (sib == d->name) { continue; }
        sd = &ctx->decls[s0_cic_lookup_decl(ctx, sib)];
        scur = sd->type_k;
        for (j = 0u; j < np; j++) {
            s0_cic_expr sn;
            rc = s0_cic_whnf(ctx, scur, &scur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            sn = ctx->exprs[scur];
            if (sn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_IND; }
            rc = s0_cic_is_def_eq(ctx, sn.c0, params[j].dom_ty, &eq);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            if (!eq) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_IND; }
            rc = s0_cic_instantiate1(ctx, sn.c1, params[j].fv_expr, &scur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        }
        for (j = 0u; j < sd->num_indices; j++) {
            s0_cic_expr sn;
            s0_u32 fv_e = 0u;
            rc = s0_cic_whnf(ctx, scur, &scur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            sn = ctx->exprs[scur];
            if (sn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_IND; }
            rc = s0_cic_push_local(ctx, sn.c0, 0, 0u, 0, &fv_e);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            rc = s0_cic_instantiate1(ctx, sn.c1, fv_e, &scur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        }
        rc = s0_cic_whnf(ctx, scur, &scur);
        ctx->lctx_len = saved_sib;
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        if (ctx->exprs[scur].tag != S0_CIC_EXPR_SORT) {
            ctx->lctx_len = saved_lctx;
            return S0_ERR_CIC_INVALID_IND;
        }
        rc = s0_cic_lvl_eq(ctx, ctx->exprs[scur].c0, ind_lvl, &eq);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        if (!eq) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_IND; }
    }
    ctx->lctx_len = saved_lctx;

    /* Verify every constructor exists, is distinct, and agrees with this Ind. */
    for (i = 0u; i < d->ctors_len; i++) {
        s0_u32 cnm = ctx->name_list_pool[d->ctors_off + i];
        s0_u32 cdi;
        const s0_cic_decl *cd;
        for (j = 0u; j < i; j++) {
            if (ctx->name_list_pool[d->ctors_off + j] == cnm) {
                return S0_ERR_CIC_INVALID_IND;
            }
        }
        cdi = s0_cic_lookup_decl(ctx, cnm);
        if (cdi == S0_CIC_NONE || ctx->decls[cdi].kind != 6u) {
            return S0_ERR_CIC_INVALID_IND;
        }
        cd = &ctx->decls[cdi];
        if (cd->induct_name != d->name || cd->cidx != i || cd->num_params != d->num_params
            || !s0_cic_name_lists_eq(ctx, cd->lp_off, cd->lp_len, d->lp_off, d->lp_len)) {
            return S0_ERR_CIC_INVALID_IND;
        }
    }
    return S0_CIC_OK;
}

static int s0_cic_check_ctor_decl(s0_cic_ctx *ctx, const s0_cic_decl *d) {
    s0_u32 idi;
    const s0_cic_decl *ind;
    s0_u32 i, j;
    int mentions = 0;
    s0_u32 saved_lctx;
    s0_cic_binder params[S0_CIC_BINDER_CAP];
    s0_u32 np = 0u;
    s0_u32 ind_lvl = 0u;
    int ind_is_prop = 0;
    s0_u32 cur;
    int rc;

    if ((d->flags & 0x04u) != 0u) { return S0_ERR_CIC_INVALID_CTOR; }
    idi = s0_cic_lookup_decl(ctx, d->induct_name);
    if (idi == S0_CIC_NONE || ctx->decls[idi].kind != 5u) { return S0_ERR_CIC_INVALID_CTOR; }
    ind = &ctx->decls[idi];
    if (ind->num_nested != 0u) {
        return ctx->limits.reject_unpinned_nested ? S0_ERR_CIC_UNPINNED_NESTED : S0_ERR_CIC_INVALID_CTOR;
    }
    if (d->cidx >= ind->ctors_len || ctx->name_list_pool[ind->ctors_off + d->cidx] != d->name
        || d->num_params != ind->num_params
        || !s0_cic_name_lists_eq(ctx, d->lp_off, d->lp_len, ind->lp_off, ind->lp_len)
        || d->num_fields > ctx->limits.max_depth
        || ind->all_len > S0_CIC_BLOCK_CAP || ind->lp_len > S0_CIC_BINDER_CAP) {
        return S0_ERR_CIC_INVALID_CTOR;
    }

    /* Ctor type must not reference any own/sibling Ctor or Rec of its block. */
    ctx->block_all_count = ind->all_len;
    ctx->target_name_count = 0u;
    ctx->target_names[ctx->target_name_count++] = d->name;
    for (i = 0u; i < ind->all_len; i++) {
        s0_u32 sib = ctx->name_list_pool[ind->all_off + i];
        s0_u32 sdi = s0_cic_lookup_decl(ctx, sib);
        ctx->block_all_names[i] = sib;
        if (sdi != S0_CIC_NONE && ctx->decls[sdi].kind == 5u) {
            const s0_cic_decl *sd = &ctx->decls[sdi];
            for (j = 0u; j < sd->ctors_len; j++) {
                if (ctx->target_name_count >= S0_CIC_BLOCK_CAP) { return S0_ERR_CIC_ARENA_FULL; }
                ctx->target_names[ctx->target_name_count++] = ctx->name_list_pool[sd->ctors_off + j];
            }
        }
    }
    rc = s0_cic_expr_mentions_any(ctx, d->type_k, ctx->target_names, ctx->target_name_count,
                                  ctx->block_all_names, ctx->block_all_count, 1, &mentions);
    if (rc != S0_CIC_OK) { return rc; }
    if (mentions) { return S0_ERR_CIC_INVALID_CTOR; }

    rc = s0_cic_ensure_sort(ctx, d->type_k, 0);
    if (rc != S0_CIC_OK) { return rc; }

    saved_lctx = ctx->lctx_len;
    rc = s0_cic_open_ind_params_and_level(ctx, ind, S0_ERR_CIC_INVALID_CTOR, params, &np, &ind_lvl);
    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
    rc = s0_cic_lvl_is_zero(ctx, ind_lvl, &ind_is_prop);
    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }

    ctx->spos_param_count = np;
    for (i = 0u; i < np; i++) { ctx->spos_param_fvs[i] = params[i].fv_expr; }
    ctx->spos_ind_lp_count = ind->lp_len;
    for (i = 0u; i < ind->lp_len; i++) { ctx->spos_ind_lps[i] = ctx->name_list_pool[ind->lp_off + i]; }

    cur = d->type_k;
    /* 1. Peel num_params binders */
    for (i = 0u; i < np; i++) {
        s0_cic_expr cn;
        int eq = 0;
        rc = s0_cic_whnf(ctx, cur, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        cn = ctx->exprs[cur];
        if (cn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_CTOR; }
        rc = s0_cic_ensure_sort(ctx, cn.c0, 0);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_is_def_eq(ctx, cn.c0, params[i].dom_ty, &eq);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        if (!eq) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_CTOR; }
        rc = s0_cic_instantiate1(ctx, cn.c1, params[i].fv_expr, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
    }

    /* 2. Peel num_fields binders: Sort, universe hierarchy, strict positivity, isRec */
    for (i = 0u; i < d->num_fields; i++) {
        s0_cic_expr cn;
        s0_u32 f_sort = 0u;
        int f_rec = 0;
        s0_u32 fv_e = 0u;
        rc = s0_cic_whnf(ctx, cur, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        cn = ctx->exprs[cur];
        if (cn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_CTOR; }
        rc = s0_cic_ensure_sort(ctx, cn.c0, &f_sort);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        if (!ind_is_prop) {
            int le = 0;
            rc = s0_cic_lvl_leq(ctx, f_sort, ind_lvl, 0L, &le);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            if (!le) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_CTOR; }
        }
        rc = s0_cic_check_strict_pos(ctx, cn.c0, &f_rec);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        if (f_rec && (ind->flags & 0x01u) == 0u) {
            ctx->lctx_len = saved_lctx;
            return S0_ERR_CIC_INVALID_CTOR;
        }
        rc = s0_cic_push_local(ctx, cn.c0, 0, 0u, 0, &fv_e);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_instantiate1(ctx, cn.c1, fv_e, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
    }

    /* 3. Verify return type is Const(induct, ind.lps) applied to params + non-rec indices */
    {
        s0_u32 ret = 0u;
        s0_u32 rh, rb, rl;
        s0_cic_expr rhn;
        rc = s0_cic_whnf(ctx, cur, &ret);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_decompose_app(ctx, ret, &rh, &rb, &rl);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rhn = ctx->exprs[rh];
        if (rhn.tag != S0_CIC_EXPR_CONST || rhn.c0 != d->induct_name
            || (s0_u32)rhn.extra != ind->lp_len
            || rl != np + ind->num_indices) {
            ctx->arg_sp = rb;
            ctx->lctx_len = saved_lctx;
            return S0_ERR_CIC_INVALID_CTOR;
        }
        for (i = 0u; i < ind->lp_len; i++) {
            s0_u32 exp_u = 0u;
            int leq = 0;
            rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[ind->lp_off + i], 0u, &exp_u);
            if (rc != S0_CIC_OK) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return rc; }
            rc = s0_cic_lvl_eq(ctx, ctx->lvl_list_pool[rhn.c1 + i], exp_u, &leq);
            if (rc != S0_CIC_OK) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return rc; }
            if (!leq) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_CTOR; }
        }
        for (i = 0u; i < np; i++) {
            int eq = 0;
            rc = s0_cic_is_def_eq(ctx, ctx->arg_pool[rb + i], params[i].fv_expr, &eq);
            if (rc != S0_CIC_OK) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return rc; }
            if (!eq) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_CTOR; }
        }
        for (i = np; i < rl; i++) {
            int m = 0;
            rc = s0_cic_expr_mentions_any(ctx, ctx->arg_pool[rb + i],
                                          ctx->block_all_names, ctx->block_all_count,
                                          0, 0u, 0, &m);
            if (rc != S0_CIC_OK) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return rc; }
            if (m) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_CTOR; }
        }
        ctx->arg_sp = rb;
    }

    ctx->lctx_len = saved_lctx;
    return S0_CIC_OK;
}

static int s0_cic_ind_supports_subsingleton_elim(s0_cic_ctx *ctx, const s0_cic_decl *ind, int *out) {
    s0_u32 cdi;
    const s0_cic_decl *cd;
    s0_u32 saved_lctx;
    s0_cic_binder params[S0_CIC_BINDER_CAP];
    s0_u32 np = 0u, lvl = 0u;
    s0_u32 field_ids[S0_CIC_BINDER_CAP];
    s0_u8  field_is_prop[S0_CIC_BINDER_CAP];
    s0_u32 cur;
    s0_u32 i, j;
    s0_u32 rh, rb, rl;
    int rc;

    *out = 0;
    if (ind->all_len != 1u || ind->num_nested != 0u) { return S0_CIC_OK; }
    if (ind->ctors_len == 0u) { *out = 1; return S0_CIC_OK; }
    if (ind->ctors_len > 1u) { return S0_CIC_OK; }
    cdi = s0_cic_lookup_decl(ctx, ctx->name_list_pool[ind->ctors_off]);
    if (cdi == S0_CIC_NONE || ctx->decls[cdi].kind != 6u) { return S0_CIC_OK; }
    cd = &ctx->decls[cdi];
    if (cd->num_fields == 0u) { *out = 1; return S0_CIC_OK; }
    if (cd->num_fields > S0_CIC_BINDER_CAP) { return S0_CIC_OK; }

    saved_lctx = ctx->lctx_len;
    rc = s0_cic_open_ind_params_and_level(ctx, ind, S0_ERR_CIC_INVALID_REC, params, &np, &lvl);
    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }

    cur = cd->type_k;
    for (i = 0u; i < np; i++) {
        s0_cic_expr cn;
        rc = s0_cic_whnf(ctx, cur, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        cn = ctx->exprs[cur];
        if (cn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_CIC_OK; }
        rc = s0_cic_instantiate1(ctx, cn.c1, params[i].fv_expr, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
    }
    for (i = 0u; i < cd->num_fields; i++) {
        s0_cic_expr cn;
        int is_p = 0;
        s0_u32 fv_id = 0u, fv_e = 0u;
        rc = s0_cic_whnf(ctx, cur, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        cn = ctx->exprs[cur];
        if (cn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_CIC_OK; }
        rc = s0_cic_is_prop(ctx, cn.c0, &is_p);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_push_local(ctx, cn.c0, 0, 0u, &fv_id, &fv_e);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        field_ids[i] = fv_id;
        field_is_prop[i] = (s0_u8)(is_p ? 1u : 0u);
        rc = s0_cic_instantiate1(ctx, cn.c1, fv_e, &cur);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
    }
    rc = s0_cic_whnf(ctx, cur, &cur);
    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
    rc = s0_cic_decompose_app(ctx, cur, &rh, &rb, &rl);
    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
    for (i = 0u; i < cd->num_fields; i++) {
        int found = 0;
        if (field_is_prop[i]) { continue; }
        for (j = np; j < rl; j++) {
            s0_cic_expr an = ctx->exprs[ctx->arg_pool[rb + j]];
            if (an.tag == S0_CIC_EXPR_FVAR && an.c0 == field_ids[i]) {
                found = 1;
                break;
            }
        }
        if (!found) {
            ctx->arg_sp = rb;
            ctx->lctx_len = saved_lctx;
            *out = 0;
            return S0_CIC_OK;
        }
    }
    ctx->arg_sp = rb;
    ctx->lctx_len = saved_lctx;
    *out = 1;
    return S0_CIC_OK;
}

/* Full canonical recursor synthesis & verification (matches lean_kernel_nostd::check_rec_decl). */
static int s0_cic_check_rec_decl(s0_cic_ctx *ctx, const s0_cic_decl *d) {
    s0_u32 target_idx = S0_CIC_NONE;
    s0_u32 target_ind_nm, target_ind_di;
    const s0_cic_decl *tind;
    s0_u32 total_minors = 0u;
    s0_u32 i, j, k;
    s0_u32 saved_lctx;
    s0_cic_binder param_binders[S0_CIC_BINDER_CAP];
    s0_u32 param_fvs[S0_CIC_BINDER_CAP];
    s0_u32 np = 0u;
    s0_u32 ind_lvl = 0u;
    int ind_is_prop = 0, ind_def_nz = 0, subsingleton = 0, can_large_elim = 0;
    s0_u32 elim_lvl = 0u;
    s0_u32 ind_lps_k[64];
    s0_u32 rec_lps_k[64];
    s0_cic_binder motive_binders[S0_CIC_BLOCK_CAP];
    s0_u32 motive_fvs[S0_CIC_BLOCK_CAP];
    s0_cic_binder minor_binders[S0_CIC_BINDER_CAP];
    s0_u32 minor_fvs[S0_CIC_BINDER_CAP];
    s0_u32 n_minors_built = 0u;
    s0_u32 target_minor_fvs[S0_CIC_BINDER_CAP];
    s0_u32 target_ctor_nms[S0_CIC_BINDER_CAP];
    s0_u32 n_target_specs = 0u;
    s0_cic_binder prefix_binders[S0_CIC_BINDER_CAP];
    s0_u32 n_prefix = 0u;
    s0_u32 expected_rec_ty = 0u;
    s0_u32 expected_rhss[S0_CIC_BINDER_CAP];
    s0_u32 elim_sort = 0u;
    s0_u32 target_suffix = 0u;
    int eq = 0;
    int rc;

    if ((d->flags & 0x04u) != 0u || d->all_len == 0u || d->all_len > S0_CIC_BLOCK_CAP) {
        return S0_ERR_CIC_INVALID_REC;
    }
    for (i = 0u; i < d->all_len; i++) {
        s0_u32 inm = ctx->name_list_pool[d->all_off + i];
        if (s0_cic_name_is_dot_rec(ctx, d->name, inm)) {
            target_idx = i;
            break;
        }
    }
    if (target_idx == S0_CIC_NONE) { return S0_ERR_CIC_INVALID_REC; }
    target_ind_nm = ctx->name_list_pool[d->all_off + target_idx];
    target_ind_di = s0_cic_lookup_decl(ctx, target_ind_nm);
    if (target_ind_di == S0_CIC_NONE || ctx->decls[target_ind_di].kind != 5u) {
        return S0_ERR_CIC_INVALID_REC;
    }
    tind = &ctx->decls[target_ind_di];
    if (tind->num_nested != 0u
        || !s0_cic_name_lists_eq(ctx, tind->all_off, tind->all_len, d->all_off, d->all_len)) {
        return S0_ERR_CIC_INVALID_REC;
    }

    for (i = 0u; i < d->all_len; i++) {
        s0_u32 snm = ctx->name_list_pool[d->all_off + i];
        s0_u32 sdi = s0_cic_lookup_decl(ctx, snm);
        if (sdi == S0_CIC_NONE || ctx->decls[sdi].kind != 5u) { return S0_ERR_CIC_INVALID_REC; }
        if (ctx->decls[sdi].num_params != tind->num_params || ctx->decls[sdi].num_nested != 0u) {
            return S0_ERR_CIC_INVALID_REC;
        }
        total_minors += ctx->decls[sdi].ctors_len;
    }

    if (d->num_params != tind->num_params || d->num_indices != tind->num_indices
        || d->num_motives != d->all_len || d->num_minors != total_minors
        || d->rules_len != tind->ctors_len
        || tind->lp_len > 64u || d->lp_len > 64u
        || total_minors > S0_CIC_BINDER_CAP
        || tind->ctors_len > S0_CIC_BINDER_CAP) {
        return S0_ERR_CIC_INVALID_REC;
    }

    /* Check level_params, Prop->Type large-elim guard, and K-like guard. */
    saved_lctx = ctx->lctx_len;
    rc = s0_cic_open_ind_params_and_level(ctx, tind, S0_ERR_CIC_INVALID_REC, param_binders, &np, &ind_lvl);
    ctx->lctx_len = saved_lctx;
    if (rc != S0_CIC_OK) { return rc; }

    rc = s0_cic_lvl_is_zero(ctx, ind_lvl, &ind_is_prop);
    if (rc != S0_CIC_OK) { return rc; }
    rc = s0_cic_lvl_is_def_nonzero(ctx, ind_lvl, &ind_def_nz);
    if (rc != S0_CIC_OK) { return rc; }
    if (!ind_def_nz) {
        rc = s0_cic_ind_supports_subsingleton_elim(ctx, tind, &subsingleton);
        if (rc != S0_CIC_OK) { return rc; }
    }
    can_large_elim = (ind_def_nz || subsingleton) ? 1 : 0;

    if (d->lp_len == tind->lp_len + 1u) {
        if (!can_large_elim) {
            /* Forged Prop -> Type large elimination! */
            return S0_ERR_CIC_ILLEGAL_PROP_ELIM;
        }
        if (!s0_cic_name_lists_eq(ctx, d->lp_off + 1u, tind->lp_len, tind->lp_off, tind->lp_len)) {
            return S0_ERR_CIC_INVALID_REC;
        }
        rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[d->lp_off], 0u, &elim_lvl);
        if (rc != S0_CIC_OK) { return rc; }
    } else if (d->lp_len == tind->lp_len) {
        if (!s0_cic_name_lists_eq(ctx, d->lp_off, d->lp_len, tind->lp_off, tind->lp_len)) {
            return S0_ERR_CIC_INVALID_REC;
        }
        elim_lvl = 0u;
    } else {
        return S0_ERR_CIC_INVALID_REC;
    }

    /* K-like flag guard */
    if ((d->flags & 0x01u) != 0u) {
        s0_u32 c0di;
        if (!ind_is_prop || d->all_len != 1u || tind->ctors_len != 1u) {
            return S0_ERR_CIC_INVALID_REC;
        }
        c0di = s0_cic_lookup_decl(ctx, ctx->name_list_pool[tind->ctors_off]);
        if (c0di == S0_CIC_NONE || ctx->decls[c0di].kind != 6u || ctx->decls[c0di].num_fields != 0u) {
            return S0_ERR_CIC_INVALID_REC;
        }
    }

    /* Verify rules 1-to-1 with target_ind.ctors */
    for (i = 0u; i < d->rules_len; i++) {
        s0_u32 exp_ctor = ctx->name_list_pool[tind->ctors_off + i];
        const s0_cic_rec_rule *rr = &ctx->rec_rules[d->rules_off + i];
        s0_u32 cdi;
        if (rr->ctor_name != exp_ctor) { return S0_ERR_CIC_INVALID_REC; }
        cdi = s0_cic_lookup_decl(ctx, rr->ctor_name);
        if (cdi == S0_CIC_NONE || ctx->decls[cdi].kind != 6u
            || rr->nfields != ctx->decls[cdi].num_fields) {
            return S0_ERR_CIC_INVALID_REC;
        }
    }

    rc = s0_cic_ensure_sort(ctx, d->type_k, 0);
    if (rc != S0_CIC_OK) { return rc; }

    for (i = 0u; i < tind->lp_len; i++) {
        rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[tind->lp_off + i], 0u, &ind_lps_k[i]);
        if (rc != S0_CIC_OK) { return rc; }
    }
    for (i = 0u; i < d->lp_len; i++) {
        rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->name_list_pool[d->lp_off + i], 0u, &rec_lps_k[i]);
        if (rc != S0_CIC_OK) { return rc; }
    }
    ctx->block_all_count = d->all_len;
    for (i = 0u; i < d->all_len; i++) {
        ctx->block_all_names[i] = ctx->name_list_pool[d->all_off + i];
    }

    /* Synthesize exact canonical recursor type and expected rule RHSes. */
    saved_lctx = ctx->lctx_len;
    rc = s0_cic_open_ind_params_and_level(ctx, tind, S0_ERR_CIC_INVALID_REC, param_binders, &np, &ind_lvl);
    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
    for (i = 0u; i < np; i++) { param_fvs[i] = param_binders[i].fv_expr; }

    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, elim_lvl, 0u, 0u, &elim_sort);
    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }

    /* 2. Motives */
    for (i = 0u; i < d->all_len; i++) {
        s0_u32 snm = ctx->name_list_pool[d->all_off + i];
        const s0_cic_decl *sd = &ctx->decls[s0_cic_lookup_decl(ctx, snm)];
        s0_u32 saved_m = ctx->lctx_len;
        s0_u32 scur = sd->type_k;
        s0_cic_binder idx_binders[S0_CIC_BINDER_CAP];
        s0_u32 idx_fvs[S0_CIC_BINDER_CAP];
        s0_u32 sib_c = 0u, sib_p = 0u, maj_ty = 0u, m_fv_id = 0u, m_fv_e = 0u;
        s0_u32 motive_ty = 0u, mf_id = 0u, mf_e = 0u;

        if (sd->num_indices + 1u > S0_CIC_BINDER_CAP) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
        for (j = 0u; j < np; j++) {
            s0_cic_expr sn;
            rc = s0_cic_whnf(ctx, scur, &scur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            sn = ctx->exprs[scur];
            if (sn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
            rc = s0_cic_instantiate1(ctx, sn.c1, param_fvs[j], &scur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        }
        for (j = 0u; j < sd->num_indices; j++) {
            s0_cic_expr sn;
            s0_u32 fid = 0u, fe = 0u;
            rc = s0_cic_whnf(ctx, scur, &scur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            sn = ctx->exprs[scur];
            if (sn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
            rc = s0_cic_push_local(ctx, sn.c0, 0, 0u, &fid, &fe);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            idx_binders[j].fv_id = fid;
            idx_binders[j].fv_expr = fe;
            idx_binders[j].dom_ty = sn.c0;
            idx_fvs[j] = fe;
            rc = s0_cic_instantiate1(ctx, sn.c1, fe, &scur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        }
        rc = s0_cic_mk_const(ctx, snm, ind_lps_k, tind->lp_len, &sib_c);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_mk_apps(ctx, sib_c, param_fvs, np, &sib_p);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_mk_apps(ctx, sib_p, idx_fvs, sd->num_indices, &maj_ty);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_push_local(ctx, maj_ty, 0, 0u, &m_fv_id, &m_fv_e);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        idx_binders[sd->num_indices].fv_id = m_fv_id;
        idx_binders[sd->num_indices].fv_expr = m_fv_e;
        idx_binders[sd->num_indices].dom_ty = maj_ty;
        rc = s0_cic_mk_forall_binders(ctx, idx_binders, sd->num_indices + 1u, elim_sort, &motive_ty);
        ctx->lctx_len = saved_m;
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_push_local(ctx, motive_ty, 0, 0u, &mf_id, &mf_e);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        motive_binders[i].fv_id = mf_id;
        motive_binders[i].fv_expr = mf_e;
        motive_binders[i].dom_ty = motive_ty;
        motive_fvs[i] = mf_e;
    }

    /* 3. Minors */
    for (i = 0u; i < d->all_len; i++) {
        s0_u32 snm = ctx->name_list_pool[d->all_off + i];
        const s0_cic_decl *sd = &ctx->decls[s0_cic_lookup_decl(ctx, snm)];
        for (j = 0u; j < sd->ctors_len; j++) {
            s0_u32 cnm = ctx->name_list_pool[sd->ctors_off + j];
            const s0_cic_decl *cd = &ctx->decls[s0_cic_lookup_decl(ctx, cnm)];
            s0_u32 saved_c = ctx->lctx_len;
            s0_u32 ccur = cd->type_k;
            s0_cic_binder field_binders[S0_CIC_BINDER_CAP];
            s0_u32 field_fvs[S0_CIC_BINDER_CAP];
            s0_u32 ih_tys[S0_CIC_BINDER_CAP];
            s0_u32 n_ih = 0u;
            s0_cic_binder ih_binders[S0_CIC_BINDER_CAP];
            s0_u32 ret = 0u, rh, rb, rl;
            s0_u32 ctor_c = 0u, ctor_p = 0u, ctor_app = 0u, minor_ret = 0u, with_ihs = 0u, minor_ty = 0u;
            s0_u32 min_id = 0u, min_e = 0u;

            if (cd->num_fields > S0_CIC_BINDER_CAP) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
            for (k = 0u; k < np; k++) {
                s0_cic_expr cn;
                rc = s0_cic_whnf(ctx, ccur, &ccur);
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                cn = ctx->exprs[ccur];
                if (cn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
                rc = s0_cic_instantiate1(ctx, cn.c1, param_fvs[k], &ccur);
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            }
            for (k = 0u; k < cd->num_fields; k++) {
                s0_cic_expr cn;
                s0_u32 fid = 0u, fe = 0u;
                int mentions = 0;
                rc = s0_cic_whnf(ctx, ccur, &ccur);
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                cn = ctx->exprs[ccur];
                if (cn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
                rc = s0_cic_push_local(ctx, cn.c0, 0, 0u, &fid, &fe);
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                field_binders[k].fv_id = fid;
                field_binders[k].fv_expr = fe;
                field_binders[k].dom_ty = cn.c0;
                field_fvs[k] = fe;

                rc = s0_cic_expr_mentions_any(ctx, cn.c0, ctx->block_all_names, ctx->block_all_count,
                                              0, 0u, 0, &mentions);
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                if (mentions) {
                    s0_u32 saved_ih = ctx->lctx_len;
                    s0_u32 fcur = cn.c0;
                    s0_cic_binder extra_b[S0_CIC_BINDER_CAP];
                    s0_u32 extra_fvs[S0_CIC_BINDER_CAP];
                    s0_u32 n_extra = 0u;
                    s0_u32 fh, fb, fl;
                    s0_cic_expr fhn;
                    s0_u32 rec_m_idx = S0_CIC_NONE;
                    s0_u32 m, app_f = 0u, ih_body = 0u, ih_ty = 0u;

                    for (;;) {
                        s0_cic_expr fn;
                        rc = s0_cic_whnf(ctx, fcur, &fcur);
                        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                        fn = ctx->exprs[fcur];
                        if (fn.tag == S0_CIC_EXPR_FORALL) {
                            s0_u32 xid = 0u, xe = 0u;
                            if (n_extra >= S0_CIC_BINDER_CAP) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
                            rc = s0_cic_push_local(ctx, fn.c0, 0, 0u, &xid, &xe);
                            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                            extra_b[n_extra].fv_id = xid;
                            extra_b[n_extra].fv_expr = xe;
                            extra_b[n_extra].dom_ty = fn.c0;
                            extra_fvs[n_extra] = xe;
                            n_extra++;
                            rc = s0_cic_instantiate1(ctx, fn.c1, xe, &fcur);
                            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                        } else {
                            break;
                        }
                    }
                    rc = s0_cic_decompose_app(ctx, fcur, &fh, &fb, &fl);
                    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                    fhn = ctx->exprs[fh];
                    if (fhn.tag != S0_CIC_EXPR_CONST || fl < np) {
                        ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC;
                    }
                    for (m = 0u; m < d->all_len; m++) {
                        if (ctx->name_list_pool[d->all_off + m] == fhn.c0) { rec_m_idx = m; break; }
                    }
                    if (rec_m_idx == S0_CIC_NONE) {
                        ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC;
                    }
                    rc = s0_cic_mk_apps(ctx, fe, extra_fvs, n_extra, &app_f);
                    if (rc != S0_CIC_OK) { ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return rc; }
                    rc = s0_cic_mk_apps(ctx, motive_fvs[rec_m_idx], ctx->arg_pool + fb + np, fl - np, &ih_body);
                    ctx->arg_sp = fb;
                    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                    rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, ih_body, app_f, 0u, &ih_body);
                    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                    rc = s0_cic_mk_forall_binders(ctx, extra_b, n_extra, ih_body, &ih_ty);
                    ctx->lctx_len = saved_ih;
                    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                    if (n_ih >= S0_CIC_BINDER_CAP) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
                    ih_tys[n_ih++] = ih_ty;
                }
                rc = s0_cic_instantiate1(ctx, cn.c1, fe, &ccur);
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            }

            rc = s0_cic_whnf(ctx, ccur, &ret);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            rc = s0_cic_decompose_app(ctx, ret, &rh, &rb, &rl);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            if (rl < np) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
            rc = s0_cic_mk_const(ctx, cnm, ind_lps_k, tind->lp_len, &ctor_c);
            if (rc != S0_CIC_OK) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return rc; }
            rc = s0_cic_mk_apps(ctx, ctor_c, param_fvs, np, &ctor_p);
            if (rc != S0_CIC_OK) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return rc; }
            rc = s0_cic_mk_apps(ctx, ctor_p, field_fvs, cd->num_fields, &ctor_app);
            if (rc != S0_CIC_OK) { ctx->arg_sp = rb; ctx->lctx_len = saved_lctx; return rc; }
            rc = s0_cic_mk_apps(ctx, motive_fvs[i], ctx->arg_pool + rb + np, rl - np, &minor_ret);
            ctx->arg_sp = rb;
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, minor_ret, ctor_app, 0u, &minor_ret);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }

            for (k = 0u; k < n_ih; k++) {
                s0_u32 ihid = 0u, ihe = 0u;
                rc = s0_cic_push_local(ctx, ih_tys[k], 0, 0u, &ihid, &ihe);
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                ih_binders[k].fv_id = ihid;
                ih_binders[k].fv_expr = ihe;
                ih_binders[k].dom_ty = ih_tys[k];
            }
            rc = s0_cic_mk_forall_binders(ctx, ih_binders, n_ih, minor_ret, &with_ihs);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            rc = s0_cic_mk_forall_binders(ctx, field_binders, cd->num_fields, with_ihs, &minor_ty);
            ctx->lctx_len = saved_c;
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }

            rc = s0_cic_push_local(ctx, minor_ty, 0, 0u, &min_id, &min_e);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            minor_binders[n_minors_built].fv_id = min_id;
            minor_binders[n_minors_built].fv_expr = min_e;
            minor_binders[n_minors_built].dom_ty = minor_ty;
            minor_fvs[n_minors_built] = min_e;
            n_minors_built++;
            if (i == target_idx) {
                target_minor_fvs[n_target_specs] = min_e;
                target_ctor_nms[n_target_specs] = cnm;
                n_target_specs++;
            }
        }
    }

    /* 4. Target major indices + major premise + return type */
    {
        s0_u32 saved_t = ctx->lctx_len;
        s0_u32 tcur = tind->type_k;
        s0_cic_binder tail_b[S0_CIC_BINDER_CAP];
        s0_u32 idx_fvs[S0_CIC_BINDER_CAP];
        s0_u32 ind_c = 0u, ind_p = 0u, maj_ty = 0u, maj_id = 0u, maj_fv = 0u, ret_e = 0u;

        if (tind->num_indices + 1u > S0_CIC_BINDER_CAP) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
        for (j = 0u; j < np; j++) {
            s0_cic_expr tn;
            rc = s0_cic_whnf(ctx, tcur, &tcur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            tn = ctx->exprs[tcur];
            if (tn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
            rc = s0_cic_instantiate1(ctx, tn.c1, param_fvs[j], &tcur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        }
        for (j = 0u; j < tind->num_indices; j++) {
            s0_cic_expr tn;
            s0_u32 fid = 0u, fe = 0u;
            rc = s0_cic_whnf(ctx, tcur, &tcur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            tn = ctx->exprs[tcur];
            if (tn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
            rc = s0_cic_push_local(ctx, tn.c0, 0, 0u, &fid, &fe);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            tail_b[j].fv_id = fid; tail_b[j].fv_expr = fe; tail_b[j].dom_ty = tn.c0;
            idx_fvs[j] = fe;
            rc = s0_cic_instantiate1(ctx, tn.c1, fe, &tcur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        }
        rc = s0_cic_mk_const(ctx, target_ind_nm, ind_lps_k, tind->lp_len, &ind_c);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_mk_apps(ctx, ind_c, param_fvs, np, &ind_p);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_mk_apps(ctx, ind_p, idx_fvs, tind->num_indices, &maj_ty);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_push_local(ctx, maj_ty, 0, 0u, &maj_id, &maj_fv);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_mk_apps(ctx, motive_fvs[target_idx], idx_fvs, tind->num_indices, &ret_e);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, ret_e, maj_fv, 0u, &ret_e);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        tail_b[tind->num_indices].fv_id = maj_id;
        tail_b[tind->num_indices].fv_expr = maj_fv;
        tail_b[tind->num_indices].dom_ty = maj_ty;
        rc = s0_cic_mk_forall_binders(ctx, tail_b, tind->num_indices + 1u, ret_e, &target_suffix);
        ctx->lctx_len = saved_t;
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
    }

    if (np + d->all_len + n_minors_built > S0_CIC_BINDER_CAP) {
        ctx->lctx_len = saved_lctx;
        return S0_ERR_CIC_INVALID_REC;
    }
    for (i = 0u; i < np; i++) { prefix_binders[n_prefix++] = param_binders[i]; }
    for (i = 0u; i < d->all_len; i++) { prefix_binders[n_prefix++] = motive_binders[i]; }
    for (i = 0u; i < n_minors_built; i++) { prefix_binders[n_prefix++] = minor_binders[i]; }

    rc = s0_cic_mk_forall_binders(ctx, prefix_binders, n_prefix, target_suffix, &expected_rec_ty);
    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }

    /* 5. Expected rule RHSes */
    for (i = 0u; i < n_target_specs; i++) {
        const s0_cic_decl *cd = &ctx->decls[s0_cic_lookup_decl(ctx, target_ctor_nms[i])];
        s0_u32 saved_r = ctx->lctx_len;
        s0_u32 ccur = cd->type_k;
        s0_cic_binder field_binders[S0_CIC_BINDER_CAP];
        s0_u32 field_fvs[S0_CIC_BINDER_CAP];
        s0_u32 ih_terms[S0_CIC_BINDER_CAP];
        s0_u32 n_ih = 0u;
        s0_u32 body_app = 0u, rule_inner = 0u, rhs_full = 0u;

        for (k = 0u; k < np; k++) {
            s0_cic_expr cn;
            rc = s0_cic_whnf(ctx, ccur, &ccur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            cn = ctx->exprs[ccur];
            if (cn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
            rc = s0_cic_instantiate1(ctx, cn.c1, param_fvs[k], &ccur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        }
        for (k = 0u; k < cd->num_fields; k++) {
            s0_cic_expr cn;
            s0_u32 fid = 0u, fe = 0u;
            int mentions = 0;
            rc = s0_cic_whnf(ctx, ccur, &ccur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            cn = ctx->exprs[ccur];
            if (cn.tag != S0_CIC_EXPR_FORALL) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
            rc = s0_cic_push_local(ctx, cn.c0, 0, 0u, &fid, &fe);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            field_binders[k].fv_id = fid; field_binders[k].fv_expr = fe; field_binders[k].dom_ty = cn.c0;
            field_fvs[k] = fe;

            rc = s0_cic_expr_mentions_any(ctx, cn.c0, ctx->block_all_names, ctx->block_all_count,
                                          0, 0u, 0, &mentions);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
            if (mentions) {
                s0_u32 saved_ih = ctx->lctx_len;
                s0_u32 fcur = cn.c0;
                s0_cic_binder extra_b[S0_CIC_BINDER_CAP];
                s0_u32 extra_fvs[S0_CIC_BINDER_CAP];
                s0_u32 n_extra = 0u;
                s0_u32 fh, fb, fl;
                s0_cic_expr fhn;
                s0_u32 rec_const_nm, app_f = 0u, rec_call = 0u, ih_term = 0u;

                for (;;) {
                    s0_cic_expr fn;
                    rc = s0_cic_whnf(ctx, fcur, &fcur);
                    if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                    fn = ctx->exprs[fcur];
                    if (fn.tag == S0_CIC_EXPR_FORALL) {
                        s0_u32 xid = 0u, xe = 0u;
                        if (n_extra >= S0_CIC_BINDER_CAP) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
                        rc = s0_cic_push_local(ctx, fn.c0, 0, 0u, &xid, &xe);
                        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                        extra_b[n_extra].fv_id = xid; extra_b[n_extra].fv_expr = xe; extra_b[n_extra].dom_ty = fn.c0;
                        extra_fvs[n_extra] = xe;
                        n_extra++;
                        rc = s0_cic_instantiate1(ctx, fn.c1, xe, &fcur);
                        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                    } else {
                        break;
                    }
                }
                rc = s0_cic_decompose_app(ctx, fcur, &fh, &fb, &fl);
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                fhn = ctx->exprs[fh];
                if (fhn.tag != S0_CIC_EXPR_CONST || fl < np) {
                    ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC;
                }
                rec_const_nm = (fhn.c0 == target_ind_nm) ? d->name : s0_cic_find_dot_rec(ctx, fhn.c0);
                if (rec_const_nm == 0u) {
                    ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC;
                }
                rc = s0_cic_mk_apps(ctx, fe, extra_fvs, n_extra, &app_f);
                if (rc != S0_CIC_OK) { ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return rc; }
                rc = s0_cic_mk_const(ctx, rec_const_nm, rec_lps_k, d->lp_len, &rec_call);
                if (rc != S0_CIC_OK) { ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return rc; }
                rc = s0_cic_mk_apps(ctx, rec_call, param_fvs, np, &rec_call);
                if (rc != S0_CIC_OK) { ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return rc; }
                rc = s0_cic_mk_apps(ctx, rec_call, motive_fvs, d->all_len, &rec_call);
                if (rc != S0_CIC_OK) { ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return rc; }
                rc = s0_cic_mk_apps(ctx, rec_call, minor_fvs, n_minors_built, &rec_call);
                if (rc != S0_CIC_OK) { ctx->arg_sp = fb; ctx->lctx_len = saved_lctx; return rc; }
                rc = s0_cic_mk_apps(ctx, rec_call, ctx->arg_pool + fb + np, fl - np, &rec_call);
                ctx->arg_sp = fb;
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u, rec_call, app_f, 0u, &rec_call);
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                rc = s0_cic_mk_lam_binders(ctx, extra_b, n_extra, rec_call, &ih_term);
                ctx->lctx_len = saved_ih;
                if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
                if (n_ih >= S0_CIC_BINDER_CAP) { ctx->lctx_len = saved_lctx; return S0_ERR_CIC_INVALID_REC; }
                ih_terms[n_ih++] = ih_term;
            }
            rc = s0_cic_instantiate1(ctx, cn.c1, fe, &ccur);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        }
        rc = s0_cic_mk_apps(ctx, target_minor_fvs[i], field_fvs, cd->num_fields, &body_app);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_mk_apps(ctx, body_app, ih_terms, n_ih, &body_app);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_mk_lam_binders(ctx, field_binders, cd->num_fields, body_app, &rule_inner);
        ctx->lctx_len = saved_r;
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        rc = s0_cic_mk_lam_binders(ctx, prefix_binders, n_prefix, rule_inner, &rhs_full);
        if (rc != S0_CIC_OK) { ctx->lctx_len = saved_lctx; return rc; }
        expected_rhss[i] = rhs_full;
    }
    ctx->lctx_len = saved_lctx;

    /* Verify recursor type matches synthesized expected_rec_ty */
    rc = s0_cic_is_def_eq(ctx, d->type_k, expected_rec_ty, &eq);
    if (rc != S0_CIC_OK) { return rc; }
    if (!eq) { return S0_ERR_CIC_INVALID_REC; }

    /* Verify each rule RHS: level params, infer_type, def_eq, and strict alpha-eq body! */
    for (i = 0u; i < d->rules_len; i++) {
        const s0_cic_rec_rule *rr = &ctx->rec_rules[d->rules_off + i];
        s0_u32 rhs_ty = 0u;
        s0_u32 total_lams = d->num_params + d->num_motives + d->num_minors + rr->nfields;
        s0_u32 cur_a = rr->rhs_k;
        s0_u32 cur_e = expected_rhss[i];
        s0_u32 saved_b = ctx->lctx_len;

        rc = s0_cic_validate_expr_level_params(ctx, rr->rhs_k,
                                               ctx->name_list_pool + d->lp_off, d->lp_len);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_infer(ctx, rr->rhs_k, 1u, &rhs_ty);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_is_def_eq(ctx, rr->rhs_k, expected_rhss[i], &eq);
        if (rc != S0_CIC_OK) { return rc; }
        if (!eq) { return S0_ERR_CIC_INVALID_REC; }

        for (j = 0u; j < total_lams; j++) {
            s0_cic_expr na = ctx->exprs[cur_a];
            s0_cic_expr ne = ctx->exprs[cur_e];
            s0_u32 fv_e = 0u;
            if (na.tag != S0_CIC_EXPR_LAM || ne.tag != S0_CIC_EXPR_LAM) {
                ctx->lctx_len = saved_b;
                return S0_ERR_CIC_INVALID_REC;
            }
            rc = s0_cic_is_def_eq(ctx, na.c0, ne.c0, &eq);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_b; return rc; }
            if (!eq) { ctx->lctx_len = saved_b; return S0_ERR_CIC_INVALID_REC; }
            rc = s0_cic_push_local(ctx, na.c0, 0, 0u, 0, &fv_e);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_b; return rc; }
            rc = s0_cic_instantiate1(ctx, na.c1, fv_e, &cur_a);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_b; return rc; }
            rc = s0_cic_instantiate1(ctx, ne.c1, fv_e, &cur_e);
            if (rc != S0_CIC_OK) { ctx->lctx_len = saved_b; return rc; }
        }
        rc = s0_cic_expr_alpha_eq(ctx, cur_a, cur_e, &eq);
        ctx->lctx_len = saved_b;
        if (rc != S0_CIC_OK) { return rc; }
        if (!eq) { return S0_ERR_CIC_INVALID_REC; }
    }
    return S0_CIC_OK;
}

static int s0_cic_cycle_visit_edge(
    s0_cic_ctx *ctx,
    s0_u32 cur_rep,
    s0_u32 target_nm,
    int forbid_self_ind_block,
    s0_u32 *stack_sp_io
) {
    s0_u32 tdi;
    s0_u32 target_rep;
    if (target_nm == 0u) { return S0_CIC_OK; }
    tdi = s0_cic_lookup_decl(ctx, target_nm);
    if (tdi == S0_CIC_NONE) { return S0_CIC_OK; }
    target_rep = ctx->decl_block_rep[tdi];
    if (target_rep == cur_rep) {
        if (!ctx->decl_block_is_ind[cur_rep] || forbid_self_ind_block) {
            return S0_ERR_CIC_CYCLIC_DECL;
        }
        return S0_CIC_OK;
    }
    if (ctx->decl_color[target_rep] == 1u) {
        return S0_ERR_CIC_CYCLIC_DECL;
    }
    if (ctx->decl_color[target_rep] == 0u) {
        if (*stack_sp_io >= S0_CIC_WORK_CAP) {
            return S0_ERR_CIC_DEPTH_EXCEEDED;
        }
        ctx->work_stack[*stack_sp_io].expr_id = target_rep;
        ctx->work_stack[*stack_sp_io].offset = 0u;
        ctx->work_stack[*stack_sp_io].phase = 0u;
        (*stack_sp_io)++;
    }
    return S0_CIC_OK;
}

static int s0_cic_cycle_walk_expr(
    s0_cic_ctx *ctx,
    s0_u32 cur_rep,
    s0_u32 root_e,
    int forbid_self_ind_block,
    s0_u32 *stack_sp_io
) {
    s0_u32 sp = 0u;
    int rc;

    ctx->res_stack[sp++] = root_e;
    while (sp > 0u) {
        s0_u32 e = ctx->res_stack[--sp];
        s0_cic_expr en;
        if (ctx->visit_mark[e] == ctx->visit_gen) { continue; }
        ctx->visit_mark[e] = ctx->visit_gen;
        en = ctx->exprs[e];
        if (en.tag == S0_CIC_EXPR_CONST) {
            rc = s0_cic_cycle_visit_edge(ctx, cur_rep, en.c0, forbid_self_ind_block, stack_sp_io);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (en.tag == S0_CIC_EXPR_PROJ) {
            rc = s0_cic_cycle_visit_edge(ctx, cur_rep, en.c0, forbid_self_ind_block, stack_sp_io);
            if (rc != S0_CIC_OK) { return rc; }
            if (sp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = en.c2;
        } else if (en.tag == S0_CIC_EXPR_NAT_LIT) {
            rc = s0_cic_cycle_visit_edge(ctx, cur_rep, ctx->nm_nat, forbid_self_ind_block, stack_sp_io);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (en.tag == S0_CIC_EXPR_STR_LIT) {
            rc = s0_cic_cycle_visit_edge(ctx, cur_rep, ctx->nm_string, forbid_self_ind_block, stack_sp_io);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (en.tag == S0_CIC_EXPR_APP || en.tag == S0_CIC_EXPR_LAM || en.tag == S0_CIC_EXPR_FORALL) {
            if (sp + 2u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = en.c0;
            ctx->res_stack[sp++] = en.c1;
        } else if (en.tag == S0_CIC_EXPR_LET) {
            if (sp + 3u > S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = en.c0;
            ctx->res_stack[sp++] = en.c1;
            ctx->res_stack[sp++] = en.c2;
        } else if (en.tag == S0_CIC_EXPR_MDATA) {
            if (sp >= S0_CIC_WORK_CAP) { return S0_ERR_CIC_DEPTH_EXCEEDED; }
            ctx->res_stack[sp++] = en.c0;
        }
    }
    return S0_CIC_OK;
}

static int s0_cic_check_decl_cycles(s0_cic_ctx *ctx) {
    s0_u32 d, k, j, start_rep;
    s0_u32 stack_sp;
    int rc;

    /* 1. Partition declarations into mutual-inductive blocks (Ind + Ctors + Recs) vs singletons. */
    for (d = 0u; d < ctx->decl_count; d++) {
        ctx->decl_block_rep[d] = d;
        ctx->decl_block_head[d] = S0_CIC_NONE;
        ctx->decl_block_next[d] = S0_CIC_NONE;
        ctx->decl_block_is_ind[d] = 0u;
        ctx->decl_color[d] = 0u;
    }

    /* Group mutual `Ind` declarations whose `all` lists agree symmetrically. */
    for (d = 0u; d < ctx->decl_count; d++) {
        const s0_cic_decl *id = &ctx->decls[d];
        s0_u32 min_i = d;
        int mutual_ok = 1;
        if (id->kind != 5u) { continue; }
        if (id->all_len == 0u) {
            mutual_ok = 0;
        } else {
            for (k = 0u; k < id->all_len; k++) {
                s0_u32 anm = ctx->name_list_pool[id->all_off + k];
                s0_u32 ai = s0_cic_lookup_decl(ctx, anm);
                const s0_cic_decl *ad;
                int back = 0;
                if (ai == S0_CIC_NONE || ctx->decls[ai].kind != 5u) {
                    mutual_ok = 0;
                    break;
                }
                ad = &ctx->decls[ai];
                for (j = 0u; j < ad->all_len; j++) {
                    if (ctx->name_list_pool[ad->all_off + j] == id->name) {
                        back = 1;
                        break;
                    }
                }
                if (!back) {
                    mutual_ok = 0;
                    break;
                }
                if (ai < min_i) { min_i = ai; }
            }
        }
        if (mutual_ok) {
            ctx->decl_block_rep[d] = min_i;
            ctx->decl_block_is_ind[min_i] = 1u;
        } else {
            ctx->decl_block_rep[d] = d;
            ctx->decl_block_is_ind[d] = 1u;
        }
    }

    /* Attach each `Ctor` to its parent `Ind` block ONLY if listed in `Ind.ctors`. */
    for (d = 0u; d < ctx->decl_count; d++) {
        const s0_cic_decl *cd = &ctx->decls[d];
        s0_u32 idi;
        const s0_cic_decl *id;
        int listed = 0;
        if (cd->kind != 6u) { continue; }
        idi = s0_cic_lookup_decl(ctx, cd->induct_name);
        if (idi == S0_CIC_NONE || ctx->decls[idi].kind != 5u) { continue; }
        id = &ctx->decls[idi];
        for (k = 0u; k < id->ctors_len; k++) {
            if (ctx->name_list_pool[id->ctors_off + k] == cd->name) {
                listed = 1;
                break;
            }
        }
        if (listed) {
            ctx->decl_block_rep[d] = ctx->decl_block_rep[idi];
        }
    }

    /* Attach each `<Ind>.rec` to its parent `Ind` block if `rd->name == <all[k]>.rec`
     * for any mutual inductive member `all[k]` in `rd->all`. */
    for (d = 0u; d < ctx->decl_count; d++) {
        const s0_cic_decl *rd = &ctx->decls[d];
        if (rd->kind != 7u || rd->all_len == 0u) { continue; }
        for (k = 0u; k < rd->all_len; k++) {
            s0_u32 idi = s0_cic_lookup_decl(ctx, ctx->name_list_pool[rd->all_off + k]);
            if (idi != S0_CIC_NONE && ctx->decls[idi].kind == 5u
                && s0_cic_name_is_dot_rec(ctx, rd->name, ctx->decls[idi].name)) {
                ctx->decl_block_rep[d] = ctx->decl_block_rep[idi];
                break;
            }
        }
    }

    /* Build per-block member linked lists in ascending declaration index order. */
    d = ctx->decl_count;
    while (d > 0u) {
        s0_u32 rep;
        d--;
        rep = ctx->decl_block_rep[d];
        ctx->decl_block_next[d] = ctx->decl_block_head[rep];
        ctx->decl_block_head[rep] = d;
    }

    /* 2. Full-DAG iterative 3-color DFS across ALL declaration kinds + topological sort. */
    ctx->decl_topo_len = 0u;
    for (start_rep = 0u; start_rep < ctx->decl_count; start_rep++) {
        if (ctx->decl_block_head[start_rep] == S0_CIC_NONE || ctx->decl_color[start_rep] != 0u) {
            continue;
        }
        stack_sp = 0u;
        ctx->work_stack[stack_sp].expr_id = start_rep;
        ctx->work_stack[stack_sp].offset = 0u;
        ctx->work_stack[stack_sp].phase = 0u;
        stack_sp++;

        while (stack_sp > 0u) {
            s0_u32 cur_rep;
            s0_u8 phase;
            s0_u32 m;

            stack_sp--;
            cur_rep = ctx->work_stack[stack_sp].expr_id;
            phase = ctx->work_stack[stack_sp].phase;
            if (phase == 1u) {
                ctx->decl_color[cur_rep] = 2u;
                ctx->decl_topo_order[ctx->decl_topo_len++] = cur_rep;
                continue;
            }
            if (ctx->decl_color[cur_rep] != 0u) {
                continue;
            }
            ctx->decl_color[cur_rep] = 1u;
            if (stack_sp >= S0_CIC_WORK_CAP) {
                return S0_ERR_CIC_DEPTH_EXCEEDED;
            }
            ctx->work_stack[stack_sp].expr_id = cur_rep;
            ctx->work_stack[stack_sp].offset = 0u;
            ctx->work_stack[stack_sp].phase = 1u;
            stack_sp++;

            /* First walk all `Ind.type_k` expressions with `forbid_self_ind_block = 1`
             * so an inductive type header can NEVER reference its own block. */
            ctx->visit_gen++;
            if (ctx->visit_gen == 0u) {
                s0_u32 z;
                for (z = 0u; z < ctx->expr_count; z++) { ctx->visit_mark[z] = 0u; }
                ctx->visit_gen = 1u;
            }
            for (m = ctx->decl_block_head[cur_rep]; m != S0_CIC_NONE; m = ctx->decl_block_next[m]) {
                const s0_cic_decl *cd = &ctx->decls[m];
                if (cd->kind == 5u) {
                    rc = s0_cic_cycle_walk_expr(ctx, cur_rep, cd->type_k, 1, &stack_sp);
                    if (rc != S0_CIC_OK) { return rc; }
                }
            }

            /* Walk all remaining expressions and structural edges across every member of `cur_rep`. */
            ctx->visit_gen++;
            if (ctx->visit_gen == 0u) {
                s0_u32 z;
                for (z = 0u; z < ctx->expr_count; z++) { ctx->visit_mark[z] = 0u; }
                ctx->visit_gen = 1u;
            }
            for (m = ctx->decl_block_head[cur_rep]; m != S0_CIC_NONE; m = ctx->decl_block_next[m]) {
                const s0_cic_decl *cd = &ctx->decls[m];
                if (cd->kind != 5u) {
                    rc = s0_cic_cycle_walk_expr(ctx, cur_rep, cd->type_k, 0, &stack_sp);
                    if (rc != S0_CIC_OK) { return rc; }
                }
                if ((cd->flags & 0x04u) != 0u) {
                    rc = s0_cic_cycle_walk_expr(ctx, cur_rep, cd->value_k, 0, &stack_sp);
                    if (rc != S0_CIC_OK) { return rc; }
                }
                if (cd->kind == 5u) {
                    for (k = 0u; k < cd->all_len; k++) {
                        rc = s0_cic_cycle_visit_edge(
                            ctx, cur_rep, ctx->name_list_pool[cd->all_off + k], 0, &stack_sp);
                        if (rc != S0_CIC_OK) { return rc; }
                    }
                    for (k = 0u; k < cd->ctors_len; k++) {
                        rc = s0_cic_cycle_visit_edge(
                            ctx, cur_rep, ctx->name_list_pool[cd->ctors_off + k], 0, &stack_sp);
                        if (rc != S0_CIC_OK) { return rc; }
                    }
                } else if (cd->kind == 6u) {
                    rc = s0_cic_cycle_visit_edge(ctx, cur_rep, cd->induct_name, 0, &stack_sp);
                    if (rc != S0_CIC_OK) { return rc; }
                } else if (cd->kind == 7u) {
                    for (k = 0u; k < cd->all_len; k++) {
                        rc = s0_cic_cycle_visit_edge(
                            ctx, cur_rep, ctx->name_list_pool[cd->all_off + k], 0, &stack_sp);
                        if (rc != S0_CIC_OK) { return rc; }
                    }
                    for (k = 0u; k < cd->rules_len; k++) {
                        const s0_cic_rec_rule *rr = &ctx->rec_rules[cd->rules_off + k];
                        rc = s0_cic_cycle_visit_edge(ctx, cur_rep, rr->ctor_name, 0, &stack_sp);
                        if (rc != S0_CIC_OK) { return rc; }
                        rc = s0_cic_cycle_walk_expr(ctx, cur_rep, rr->rhs_k, 0, &stack_sp);
                        if (rc != S0_CIC_OK) { return rc; }
                    }
                }
            }
        }
    }
    return S0_CIC_OK;
}

static int s0_cic_check_one_decl(s0_cic_ctx *ctx, s0_u32 d_idx, s0_cic_report *rep) {
    const s0_cic_decl *d = &ctx->decls[d_idx];
    s0_u32 i, j;
    int rc;

    /* 1. Level param uniqueness & well-scopedness */
    for (i = 0u; i < d->lp_len; i++) {
        for (j = 0u; j < i; j++) {
            if (ctx->name_list_pool[d->lp_off + j] == ctx->name_list_pool[d->lp_off + i]) {
                return S0_ERR_CIC_UNBOUND_LEVEL_PARAM;
            }
        }
    }
    rc = s0_cic_validate_expr_level_params(ctx, d->type_k, ctx->name_list_pool + d->lp_off, d->lp_len);
    if (rc != S0_CIC_OK) { return rc; }
    if ((d->flags & 0x04u) != 0u) {
        rc = s0_cic_validate_expr_level_params(ctx, d->value_k, ctx->name_list_pool + d->lp_off, d->lp_len);
        if (rc != S0_CIC_OK) { return rc; }
    }

    ctx->lctx_len = 0u;
    ctx->arg_sp = 0u;

    if (d->kind == 0u) {
        /* Axiom */
        rc = s0_cic_check_axiom_decl(ctx, d);
        if (rc != S0_CIC_OK) { return rc; }
        rep->checked_axioms++;
    } else if (d->kind == 1u || d->kind == 3u) {
        /* Def / Opaque */
        s0_u32 val_ty = 0u;
        int eq = 0;
        if ((d->flags & 0x04u) == 0u) { return S0_ERR_CIC_TYPE_MISMATCH; }
        rc = s0_cic_ensure_sort(ctx, d->type_k, 0);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_infer(ctx, d->value_k, 1u, &val_ty);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_is_def_eq(ctx, val_ty, d->type_k, &eq);
        if (rc != S0_CIC_OK) { return rc; }
        if (!eq) { return S0_ERR_CIC_TYPE_MISMATCH; }
        rep->checked_defs++;
    } else if (d->kind == 2u) {
        /* Thm: T : Sort 0 (strict Prop), v : V, is_def_eq(V, T) */
        s0_u32 ty_lvl = 0u;
        int is_z = 0;
        s0_u32 val_ty = 0u;
        int eq = 0;
        if ((d->flags & 0x04u) == 0u) { return S0_ERR_CIC_TYPE_MISMATCH; }
        rc = s0_cic_ensure_sort(ctx, d->type_k, &ty_lvl);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_lvl_is_zero(ctx, ty_lvl, &is_z);
        if (rc != S0_CIC_OK) { return rc; }
        if (!is_z) { return S0_ERR_CIC_THEOREM_NOT_PROP; }
        rc = s0_cic_infer(ctx, d->value_k, 1u, &val_ty);
        if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_is_def_eq(ctx, val_ty, d->type_k, &eq);
        if (rc != S0_CIC_OK) { return rc; }
        if (!eq) { return S0_ERR_CIC_TYPE_MISMATCH; }
        rep->checked_theorems++;
    } else if (d->kind == 4u) {
        /* Quot */
        rc = s0_cic_check_quot_decl(ctx, d);
        if (rc != S0_CIC_OK) { return rc; }
        rep->checked_quots++;
    } else if (d->kind == 5u) {
        /* Ind */
        rc = s0_cic_check_ind_decl(ctx, d);
        if (rc != S0_CIC_OK) { return rc; }
        rep->checked_inds++;
    } else if (d->kind == 6u) {
        /* Ctor */
        rc = s0_cic_check_ctor_decl(ctx, d);
        if (rc != S0_CIC_OK) { return rc; }
        rep->checked_ctors++;
    } else if (d->kind == 7u) {
        /* Rec */
        rc = s0_cic_check_rec_decl(ctx, d);
        if (rc != S0_CIC_OK) { return rc; }
        rep->checked_recs++;
    } else {
        return S0_ERR_CIC_WIRE_INVALID;
    }

    rep->checked_decls++;
    return S0_CIC_OK;
}

/* =========================================================================
 * 10. NLD1 Wire Decoding into CIC Arena & Top-Level Entrypoint
 * ========================================================================= */

static void s0_cic_ctx_reset(s0_cic_ctx *ctx, const s0_u8 *wire, s0_usize len, const s0_cic_limits *lim) {
    s0_u32 i;
    ctx->wire = wire;
    ctx->wire_len = len;
    ctx->limits.max_steps = lim->max_steps;
    ctx->limits.max_depth = lim->max_depth;
    ctx->limits.max_exprs = lim->max_exprs;
    ctx->limits.max_decls = lim->max_decls;
    ctx->limits.reject_unpinned_nested = lim->reject_unpinned_nested;
    ctx->steps = 0u;
    ctx->string_count = 0u;
    ctx->name_count = 0u;
    ctx->wire_name_to_canon[0] = 0u;
    for (i = 0u; i < S0_CIC_NAME_HT_CAP; i++) { ctx->name_ht[i] = 0u; }
    for (i = 0u; i <= S0_CIC_MAX_NAMES; i++) { ctx->decl_by_name[i] = S0_CIC_NONE; }

    ctx->nm_nat = 0u; ctx->nm_nat_zero = 0u; ctx->nm_nat_succ = 0u;
    ctx->nm_string = 0u; ctx->nm_string_mk = 0u; ctx->nm_string_of_byte_array = 0u;
    ctx->nm_list = 0u; ctx->nm_list_nil = 0u; ctx->nm_list_cons = 0u; ctx->nm_list_utf8_encode = 0u;
    ctx->nm_array = 0u; ctx->nm_array_mk = 0u;
    ctx->nm_uint8 = 0u; ctx->nm_uint8_of_bitvec = 0u;
    ctx->nm_char = 0u; ctx->nm_char_mk = 0u;
    ctx->nm_byte_array = 0u; ctx->nm_byte_array_mk = 0u;
    ctx->nm_byte_array_is_valid_utf8 = 0u; ctx->nm_byte_array_is_valid_utf8_intro = 0u;
    ctx->nm_eq = 0u; ctx->nm_eq_refl = 0u;
    ctx->nm_iff = 0u; ctx->nm_iff_intro = 0u;
    ctx->nm_nonempty = 0u; ctx->nm_nonempty_intro = 0u;
    ctx->nm_quot = 0u; ctx->nm_quot_mk = 0u; ctx->nm_quot_lift = 0u; ctx->nm_quot_ind = 0u;
    ctx->nm_propext = 0u; ctx->nm_classical_choice = 0u; ctx->nm_quot_sound = 0u;
    ctx->nm_bytearray_ref = 0u; ctx->nm_bytearray_ref_mk = 0u;

    for (i = 0u; i < S0_CIC_LVL_HT_CAP; i++) { ctx->lvl_ht[i] = S0_CIC_NONE; }
    ctx->levels[0].tag = S0_CIC_LVL_ZERO;
    ctx->levels[0].a = 0u;
    ctx->levels[0].b = 0u;
    ctx->level_count = 1u;
    ctx->wire_lvl_to_k[0] = 0u;

    for (i = 0u; i < S0_CIC_EXPR_HT_CAP; i++) { ctx->expr_ht[i] = S0_CIC_NONE; }
    ctx->expr_count = 0u;
    ctx->lvl_list_len = 0u;
    ctx->name_list_len = 0u;
    ctx->rec_rule_count = 0u;
    ctx->lit_count = 0u;
    ctx->lit_buf_len = 0u;
    ctx->decl_count = 0u;
    ctx->lctx_len = 0u;
    ctx->next_fvar_id = 1u;
    ctx->frame_sp = 0u;
    ctx->arg_sp = 0u;
    ctx->ret_expr = 0u;
    ctx->ret_lvl = 0u;
    ctx->ret_bool = 0;
    ctx->ret_reduced = 0;
    ctx->memo_gen = 0u;
    for (i = 0u; i < S0_CIC_MEMO_HT_CAP; i++) { ctx->memo_ht[i].gen = 0u; }
    ctx->visit_gen = 0u;
    for (i = 0u; i < S0_CIC_MAX_EXPRS; i++) { ctx->visit_mark[i] = 0u; }
    ctx->target_name_count = 0u;
    ctx->block_all_count = 0u;
    ctx->spos_param_count = 0u;
    ctx->spos_ind_lp_count = 0u;
}

static void s0_cic_register_well_known_name(s0_cic_ctx *ctx, s0_u32 cid) {
    if (s0_cic_name_eq1(ctx, cid, "Nat", 3u)) { ctx->nm_nat = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Nat", 3u, "zero", 4u)) { ctx->nm_nat_zero = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Nat", 3u, "succ", 4u)) { ctx->nm_nat_succ = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "String", 6u)) { ctx->nm_string = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "String", 6u, "mk", 2u)) { ctx->nm_string_mk = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "String", 6u, "ofByteArray", 11u)) { ctx->nm_string_of_byte_array = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "List", 4u)) { ctx->nm_list = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "List", 4u, "nil", 3u)) { ctx->nm_list_nil = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "List", 4u, "cons", 4u)) { ctx->nm_list_cons = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "List", 4u, "utf8Encode", 10u)) { ctx->nm_list_utf8_encode = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "Array", 5u)) { ctx->nm_array = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Array", 5u, "mk", 2u)) { ctx->nm_array_mk = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "UInt8", 5u)) { ctx->nm_uint8 = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "UInt8", 5u, "ofBitVec", 8u)) { ctx->nm_uint8_of_bitvec = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "Char", 4u)) { ctx->nm_char = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Char", 4u, "mk", 2u)) { ctx->nm_char_mk = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "ByteArray", 9u)) { ctx->nm_byte_array = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "ByteArray", 9u, "mk", 2u)) { ctx->nm_byte_array_mk = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "ByteArray", 9u, "IsValidUTF8", 11u)) { ctx->nm_byte_array_is_valid_utf8 = cid; }
    else if (s0_cic_name_eq3(ctx, cid, "ByteArray", 9u, "IsValidUTF8", 11u, "intro", 5u)) { ctx->nm_byte_array_is_valid_utf8_intro = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "Eq", 2u)) { ctx->nm_eq = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Eq", 2u, "refl", 4u)) { ctx->nm_eq_refl = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "Iff", 3u)) { ctx->nm_iff = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Iff", 3u, "intro", 5u)) { ctx->nm_iff_intro = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "Nonempty", 8u)) { ctx->nm_nonempty = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Nonempty", 8u, "intro", 5u)) { ctx->nm_nonempty_intro = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "Quot", 4u)) { ctx->nm_quot = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Quot", 4u, "mk", 2u)) { ctx->nm_quot_mk = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Quot", 4u, "lift", 4u)) { ctx->nm_quot_lift = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Quot", 4u, "ind", 3u)) { ctx->nm_quot_ind = cid; }
    else if (s0_cic_name_eq1(ctx, cid, "propext", 7u)) { ctx->nm_propext = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Classical", 9u, "choice", 6u)) { ctx->nm_classical_choice = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "Quot", 4u, "sound", 5u)) { ctx->nm_quot_sound = cid; }
    else if (s0_cic_name_eq2(ctx, cid, "NobleByteArrayReflect", 21u, "ByteArrayRef", 12u)) {
        ctx->nm_bytearray_ref = cid;
    } else if (s0_cic_name_eq3(ctx, cid, "NobleByteArrayReflect", 21u, "ByteArrayRef", 12u, "mk", 2u)) {
        ctx->nm_bytearray_ref_mk = cid;
    }
}

static int s0_cic_decode_nld1(s0_cic_ctx *ctx, const s0_u8 *wire, s0_usize len) {
    s0_cic_cur cur;
    s0_u16 version, flags;
    s0_u32 delta_decl_count, str_len, name_len, lvl_len, expr_len;
    s0_u32 i, k;
    int rc;

    if (len < 96u) { return S0_ERR_CIC_WIRE_INVALID; }
    if (wire[0] != (s0_u8)'N' || wire[1] != (s0_u8)'L'
        || wire[2] != (s0_u8)'D' || wire[3] != (s0_u8)'1') {
        return S0_ERR_CIC_WIRE_INVALID;
    }
    version = s0_cic_read_u16_le(wire, 4u);
    flags = s0_cic_read_u16_le(wire, 6u);
    if (version != 1u || flags != 0u) { return S0_ERR_CIC_WIRE_INVALID; }

    delta_decl_count = s0_cic_read_u32_le(wire, 44u);
    str_len = s0_cic_read_u32_le(wire, 48u);
    name_len = s0_cic_read_u32_le(wire, 52u);
    lvl_len = s0_cic_read_u32_le(wire, 56u);
    expr_len = s0_cic_read_u32_le(wire, 60u);

    if (str_len > S0_CIC_MAX_STRINGS || name_len > S0_CIC_MAX_NAMES
        || lvl_len >= S0_CIC_MAX_LEVELS || expr_len > S0_CIC_MAX_EXPRS
        || expr_len > ctx->limits.max_exprs
        || delta_decl_count > S0_CIC_MAX_DECLS
        || delta_decl_count > ctx->limits.max_decls) {
        return S0_ERR_CIC_ARENA_FULL;
    }

    cur.bytes = wire;
    cur.len = len;
    cur.pos = 96u;

    /* 1. String table */
    for (i = 0u; i < str_len; i++) {
        s0_u32 slen = 0u;
        rc = s0_cic_cur_var_u32(&cur, &slen);
        if (rc != S0_CIC_OK) { return rc; }
        if ((s0_usize)slen > cur.len - cur.pos) { return S0_ERR_CIC_WIRE_INVALID; }
        ctx->strings[i].off = cur.pos;
        ctx->strings[i].len = slen;
        cur.pos += (s0_usize)slen;
    }
    ctx->string_count = str_len;

    /* 2. Name table (1-based; strict parent < i) */
    for (i = 1u; i <= name_len; i++) {
        s0_u8 tag = 0u;
        s0_u32 parent = 0u;
        s0_u32 cid = 0u;
        s0_u64 zero64;
        zero64.lo = 0u; zero64.hi = 0u;
        rc = s0_cic_cur_u8(&cur, &tag); if (rc != S0_CIC_OK) { return rc; }
        rc = s0_cic_cur_var_u32(&cur, &parent); if (rc != S0_CIC_OK) { return rc; }
        if (parent >= i) { return S0_ERR_CIC_WIRE_INVALID; }
        if (tag == 1u) {
            s0_u32 si = 0u;
            rc = s0_cic_cur_var_u32(&cur, &si); if (rc != S0_CIC_OK) { return rc; }
            if (si >= str_len) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_name_intern(ctx, 1u, ctx->wire_name_to_canon[parent], si, zero64, &cid);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 2u) {
            s0_u64 nv;
            rc = s0_cic_cur_var_u64(&cur, &nv); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_name_intern(ctx, 2u, ctx->wire_name_to_canon[parent], 0u, nv, &cid);
            if (rc != S0_CIC_OK) { return rc; }
        } else {
            return S0_ERR_CIC_WIRE_INVALID;
        }
        ctx->wire_name_to_canon[i] = cid;
        s0_cic_register_well_known_name(ctx, cid);
    }

    /* 3. Level table (1-based; strict child < i) */
    for (i = 1u; i <= lvl_len; i++) {
        s0_u8 tag = 0u;
        s0_u32 kid = 0u;
        rc = s0_cic_cur_u8(&cur, &tag); if (rc != S0_CIC_OK) { return rc; }
        if (tag == 1u) {
            s0_u32 a = 0u;
            rc = s0_cic_cur_var_u32(&cur, &a); if (rc != S0_CIC_OK) { return rc; }
            if (a >= i) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_lvl_succ(ctx, ctx->wire_lvl_to_k[a], &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 2u || tag == 3u) {
            s0_u32 a = 0u, b = 0u;
            rc = s0_cic_cur_var_u32(&cur, &a); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u32(&cur, &b); if (rc != S0_CIC_OK) { return rc; }
            if (a >= i || b >= i) { return S0_ERR_CIC_WIRE_INVALID; }
            if (tag == 2u) {
                rc = s0_cic_lvl_mk_max(ctx, ctx->wire_lvl_to_k[a], ctx->wire_lvl_to_k[b], &kid);
            } else {
                rc = s0_cic_lvl_mk_imax(ctx, ctx->wire_lvl_to_k[a], ctx->wire_lvl_to_k[b], &kid);
            }
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 4u) {
            s0_u32 nm = 0u;
            rc = s0_cic_cur_var_u32(&cur, &nm); if (rc != S0_CIC_OK) { return rc; }
            if (nm == 0u || nm > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_lvl_alloc(ctx, S0_CIC_LVL_PARAM, ctx->wire_name_to_canon[nm], 0u, &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else {
            return S0_ERR_CIC_WIRE_INVALID;
        }
        ctx->wire_lvl_to_k[i] = kid;
    }

    /* 4. Expr table (0-based; strict child < i) */
    for (i = 0u; i < expr_len; i++) {
        s0_u8 tag = 0u;
        s0_u32 kid = 0u;
        rc = s0_cic_cur_u8(&cur, &tag); if (rc != S0_CIC_OK) { return rc; }
        if (tag == 0u) {
            /* BVar */
            s0_u64 bv;
            s0_u32 idx = 0u;
            rc = s0_cic_cur_var_u64(&cur, &bv); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(bv, &idx); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_BVAR, 0u, idx, 0u, 0u, &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 1u) {
            /* Sort */
            s0_u32 lid = 0u;
            rc = s0_cic_cur_var_u32(&cur, &lid); if (rc != S0_CIC_OK) { return rc; }
            if (lid > lvl_len) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_SORT, 0u, ctx->wire_lvl_to_k[lid], 0u, 0u, &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 2u) {
            /* Const */
            s0_u32 nm = 0u, ulen = 0u;
            s0_u32 tmp_us[64];
            s0_u32 cnm;
            rc = s0_cic_cur_var_u32(&cur, &nm); if (rc != S0_CIC_OK) { return rc; }
            if (nm == 0u || nm > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_cur_var_u32(&cur, &ulen); if (rc != S0_CIC_OK) { return rc; }
            if (ulen > 64u) { return S0_ERR_CIC_ARENA_FULL; }
            for (k = 0u; k < ulen; k++) {
                s0_u32 uid = 0u;
                rc = s0_cic_cur_var_u32(&cur, &uid); if (rc != S0_CIC_OK) { return rc; }
                if (uid > lvl_len) { return S0_ERR_CIC_WIRE_INVALID; }
                tmp_us[k] = ctx->wire_lvl_to_k[uid];
            }
            cnm = ctx->wire_name_to_canon[nm];
            if (s0_cic_name_eq1(ctx, cnm, "sorryAx", 7u)
                || s0_cic_name_eq2(ctx, cnm, "Lean", 4u, "ofReduceBool", 12u)
                || s0_cic_name_eq2(ctx, cnm, "Lean", 4u, "ofReduceNat", 11u)
                || s0_cic_name_eq2(ctx, cnm, "Lean", 4u, "trustCompiler", 13u)) {
                return S0_ERR_CIC_FORBIDDEN_AXIOM;
            }
            rc = s0_cic_mk_const(ctx, cnm, tmp_us, ulen, &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 3u) {
            /* App */
            s0_u32 fe = 0u, ae = 0u;
            rc = s0_cic_cur_var_u32(&cur, &fe); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u32(&cur, &ae); if (rc != S0_CIC_OK) { return rc; }
            if (fe >= i || ae >= i) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_APP, 0u,
                                   ctx->wire_expr_to_k[fe], ctx->wire_expr_to_k[ae], 0u, &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 4u || tag == 5u) {
            /* Lam / ForallE */
            s0_u32 bname = 0u, ty = 0u, body = 0u;
            s0_u8 binfo = 0u;
            rc = s0_cic_cur_var_u32(&cur, &bname); if (rc != S0_CIC_OK) { return rc; }
            if (bname > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_cur_u8(&cur, &binfo); if (rc != S0_CIC_OK) { return rc; }
            if (binfo > 3u) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_cur_var_u32(&cur, &ty); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u32(&cur, &body); if (rc != S0_CIC_OK) { return rc; }
            if (ty >= i || body >= i) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_expr_alloc(ctx, (tag == 4u) ? S0_CIC_EXPR_LAM : S0_CIC_EXPR_FORALL, 0u,
                                   ctx->wire_expr_to_k[ty], ctx->wire_expr_to_k[body], 0u, &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 6u) {
            /* LetE */
            s0_u32 dname = 0u, ty = 0u, val = 0u, body = 0u;
            int nondep = 0;
            rc = s0_cic_cur_var_u32(&cur, &dname); if (rc != S0_CIC_OK) { return rc; }
            if (dname > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_cur_bool(&cur, &nondep); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u32(&cur, &ty); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u32(&cur, &val); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u32(&cur, &body); if (rc != S0_CIC_OK) { return rc; }
            if (ty >= i || val >= i || body >= i) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_LET, 0u,
                                   ctx->wire_expr_to_k[ty], ctx->wire_expr_to_k[val],
                                   ctx->wire_expr_to_k[body], &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 7u || tag == 8u) {
            /* NatLit / StrLit */
            s0_u32 si = 0u, lit_id = 0u;
            rc = s0_cic_cur_var_u32(&cur, &si); if (rc != S0_CIC_OK) { return rc; }
            if (si >= str_len) { return S0_ERR_CIC_WIRE_INVALID; }
            if (tag == 7u && !s0_cic_is_canon_decimal(wire + ctx->strings[si].off, ctx->strings[si].len)) {
                return S0_ERR_CIC_INVALID_NAT_LIT;
            }
            rc = s0_cic_lit_intern(ctx, wire + ctx->strings[si].off, ctx->strings[si].len,
                                   (tag == 8u) ? 1u : 0u, &lit_id);
            if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_expr_alloc(ctx, (tag == 7u) ? S0_CIC_EXPR_NAT_LIT : S0_CIC_EXPR_STR_LIT,
                                   0u, lit_id, 0u, 0u, &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else if (tag == 9u) {
            /* Proj */
            s0_u32 tname = 0u, sexpr = 0u, pidx32 = 0u;
            s0_u64 pidx;
            rc = s0_cic_cur_var_u32(&cur, &tname); if (rc != S0_CIC_OK) { return rc; }
            if (tname == 0u || tname > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_cur_var_u64(&cur, &pidx); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u32(&cur, &sexpr); if (rc != S0_CIC_OK) { return rc; }
            if (sexpr >= i) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_u64_to_u32(pidx, &pidx32); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_expr_alloc(ctx, S0_CIC_EXPR_PROJ, 0u,
                                   ctx->wire_name_to_canon[tname], pidx32,
                                   ctx->wire_expr_to_k[sexpr], &kid);
            if (rc != S0_CIC_OK) { return rc; }
        } else {
            return S0_ERR_CIC_WIRE_INVALID;
        }
        ctx->wire_expr_to_k[i] = kid;
    }

    /* 5. Declarations */
    for (i = 0u; i < delta_decl_count; i++) {
        s0_cic_decl *d = &ctx->decls[i];
        s0_u8 ktag = 0u;
        s0_u32 nm = 0u, cnm = 0u, lp_len = 0u, type_expr = 0u;

        s0_cic_memset((s0_u8 *)d, 0u, sizeof(s0_cic_decl));
        rc = s0_cic_cur_u8(&cur, &ktag); if (rc != S0_CIC_OK) { return rc; }
        if (ktag > 7u) { return S0_ERR_CIC_WIRE_INVALID; }
        rc = s0_cic_cur_var_u32(&cur, &nm); if (rc != S0_CIC_OK) { return rc; }
        if (nm == 0u || nm > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
        cnm = ctx->wire_name_to_canon[nm];
        if (ctx->decl_by_name[cnm] != S0_CIC_NONE) {
            return S0_ERR_CIC_WIRE_INVALID;
        }

        rc = s0_cic_cur_var_u32(&cur, &lp_len); if (rc != S0_CIC_OK) { return rc; }
        if (lp_len > S0_CIC_MAX_NAME_LIST - ctx->name_list_len) { return S0_ERR_CIC_ARENA_FULL; }
        d->lp_off = ctx->name_list_len;
        d->lp_len = lp_len;
        for (k = 0u; k < lp_len; k++) {
            s0_u32 lp = 0u;
            rc = s0_cic_cur_var_u32(&cur, &lp); if (rc != S0_CIC_OK) { return rc; }
            if (lp == 0u || lp > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
            ctx->name_list_pool[ctx->name_list_len++] = ctx->wire_name_to_canon[lp];
        }

        rc = s0_cic_cur_var_u32(&cur, &type_expr); if (rc != S0_CIC_OK) { return rc; }
        if (type_expr >= expr_len) { return S0_ERR_CIC_WIRE_INVALID; }

        d->kind = ktag;
        d->name = cnm;
        d->type_wire = type_expr;
        d->type_k = ctx->wire_expr_to_k[type_expr];

        if (ktag == 1u) {
            /* Def */
            s0_u32 ve = 0u;
            s0_u8 htag = 0u;
            rc = s0_cic_cur_var_u32(&cur, &ve); if (rc != S0_CIC_OK) { return rc; }
            if (ve >= expr_len) { return S0_ERR_CIC_WIRE_INVALID; }
            rc = s0_cic_cur_u8(&cur, &htag); if (rc != S0_CIC_OK) { return rc; }
            if (htag == 2u) {
                rc = s0_cic_cur_var_u32(&cur, &d->hint_height); if (rc != S0_CIC_OK) { return rc; }
            } else if (htag > 2u) {
                return S0_ERR_CIC_WIRE_INVALID;
            }
            d->hint_tag = htag;
            d->value_wire = ve;
            d->value_k = ctx->wire_expr_to_k[ve];
            d->flags |= 0x04u;
        } else if (ktag == 2u || ktag == 3u) {
            /* Thm / Opaque */
            s0_u32 ve = 0u;
            rc = s0_cic_cur_var_u32(&cur, &ve); if (rc != S0_CIC_OK) { return rc; }
            if (ve >= expr_len) { return S0_ERR_CIC_WIRE_INVALID; }
            d->value_wire = ve;
            d->value_k = ctx->wire_expr_to_k[ve];
            d->flags |= 0x04u;
        } else if (ktag == 4u) {
            /* Quot */
            rc = s0_cic_cur_u8(&cur, &d->quot_kind); if (rc != S0_CIC_OK) { return rc; }
            if (d->quot_kind > 3u) { return S0_ERR_CIC_WIRE_INVALID; }
        } else if (ktag == 5u) {
            /* Ind */
            s0_u64 np64, ni64, nn64;
            s0_u32 alen = 0u, clen = 0u;
            s0_u8 iflags = 0u;
            rc = s0_cic_cur_var_u64(&cur, &np64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u64(&cur, &ni64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(np64, &d->num_params); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(ni64, &d->num_indices); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u32(&cur, &alen); if (rc != S0_CIC_OK) { return rc; }
            if (alen > S0_CIC_MAX_NAME_LIST - ctx->name_list_len) { return S0_ERR_CIC_ARENA_FULL; }
            d->all_off = ctx->name_list_len;
            d->all_len = alen;
            for (k = 0u; k < alen; k++) {
                s0_u32 a = 0u;
                rc = s0_cic_cur_var_u32(&cur, &a); if (rc != S0_CIC_OK) { return rc; }
                if (a == 0u || a > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
                ctx->name_list_pool[ctx->name_list_len++] = ctx->wire_name_to_canon[a];
            }
            rc = s0_cic_cur_var_u32(&cur, &clen); if (rc != S0_CIC_OK) { return rc; }
            if (clen > S0_CIC_MAX_NAME_LIST - ctx->name_list_len) { return S0_ERR_CIC_ARENA_FULL; }
            d->ctors_off = ctx->name_list_len;
            d->ctors_len = clen;
            for (k = 0u; k < clen; k++) {
                s0_u32 c = 0u;
                rc = s0_cic_cur_var_u32(&cur, &c); if (rc != S0_CIC_OK) { return rc; }
                if (c == 0u || c > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
                ctx->name_list_pool[ctx->name_list_len++] = ctx->wire_name_to_canon[c];
            }
            rc = s0_cic_cur_u8(&cur, &iflags); if (rc != S0_CIC_OK) { return rc; }
            if ((iflags & ~0x03u) != 0u) { return S0_ERR_CIC_WIRE_INVALID; }
            d->flags |= iflags;
            rc = s0_cic_cur_var_u64(&cur, &nn64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(nn64, &d->num_nested); if (rc != S0_CIC_OK) { return rc; }
        } else if (ktag == 6u) {
            /* Ctor */
            s0_u32 ind_nm = 0u;
            s0_u64 cidx64, np64, nf64;
            rc = s0_cic_cur_var_u32(&cur, &ind_nm); if (rc != S0_CIC_OK) { return rc; }
            if (ind_nm == 0u || ind_nm > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
            d->induct_name = ctx->wire_name_to_canon[ind_nm];
            rc = s0_cic_cur_var_u64(&cur, &cidx64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u64(&cur, &np64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u64(&cur, &nf64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(cidx64, &d->cidx); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(np64, &d->num_params); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(nf64, &d->num_fields); if (rc != S0_CIC_OK) { return rc; }
        } else if (ktag == 7u) {
            /* Rec */
            s0_u32 alen = 0u, rlen = 0u;
            s0_u64 np64, ni64, nm64, nmin64;
            int kflag = 0;
            rc = s0_cic_cur_var_u32(&cur, &alen); if (rc != S0_CIC_OK) { return rc; }
            if (alen > S0_CIC_MAX_NAME_LIST - ctx->name_list_len) { return S0_ERR_CIC_ARENA_FULL; }
            d->all_off = ctx->name_list_len;
            d->all_len = alen;
            for (k = 0u; k < alen; k++) {
                s0_u32 a = 0u;
                rc = s0_cic_cur_var_u32(&cur, &a); if (rc != S0_CIC_OK) { return rc; }
                if (a == 0u || a > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
                ctx->name_list_pool[ctx->name_list_len++] = ctx->wire_name_to_canon[a];
            }
            rc = s0_cic_cur_var_u64(&cur, &np64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u64(&cur, &ni64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u64(&cur, &nm64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_var_u64(&cur, &nmin64); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(np64, &d->num_params); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(ni64, &d->num_indices); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(nm64, &d->num_motives); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_u64_to_u32(nmin64, &d->num_minors); if (rc != S0_CIC_OK) { return rc; }
            rc = s0_cic_cur_bool(&cur, &kflag); if (rc != S0_CIC_OK) { return rc; }
            if (kflag) { d->flags |= 0x01u; }
            rc = s0_cic_cur_var_u32(&cur, &rlen); if (rc != S0_CIC_OK) { return rc; }
            if (rlen > S0_CIC_MAX_REC_RULES - ctx->rec_rule_count) { return S0_ERR_CIC_ARENA_FULL; }
            d->rules_off = ctx->rec_rule_count;
            d->rules_len = rlen;
            for (k = 0u; k < rlen; k++) {
                s0_u32 rctor = 0u, rrhs = 0u, nf32 = 0u;
                s0_u64 nf64;
                s0_cic_rec_rule *rr = &ctx->rec_rules[ctx->rec_rule_count++];
                rc = s0_cic_cur_var_u32(&cur, &rctor); if (rc != S0_CIC_OK) { return rc; }
                if (rctor == 0u || rctor > name_len) { return S0_ERR_CIC_WIRE_INVALID; }
                rc = s0_cic_cur_var_u64(&cur, &nf64); if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_u64_to_u32(nf64, &nf32); if (rc != S0_CIC_OK) { return rc; }
                rc = s0_cic_cur_var_u32(&cur, &rrhs); if (rc != S0_CIC_OK) { return rc; }
                if (rrhs >= expr_len) { return S0_ERR_CIC_WIRE_INVALID; }
                rr->ctor_name = ctx->wire_name_to_canon[rctor];
                rr->nfields = nf32;
                rr->rhs_wire = rrhs;
                rr->rhs_k = ctx->wire_expr_to_k[rrhs];
            }
        }
        ctx->decl_by_name[cnm] = i;
    }
    ctx->decl_count = delta_decl_count;

    if (cur.pos != cur.len) {
        return S0_ERR_CIC_WIRE_INVALID;
    }
    return S0_CIC_OK;
}

int s0_cic_verify_nld1(
    const s0_u8 *wire,
    s0_usize len,
    const s0_cic_limits *limits,
    s0_cic_ctx *ctx,
    s0_cic_report *out_report
) {
    s0_cic_limits eff;
    s0_cic_report rep;
    s0_u32 d_idx;
    int pass;
    int rc;

    if (wire == 0 || ctx == 0) {
        return S0_ERR_CIC_WIRE_INVALID;
    }
    if (limits != 0) {
        eff.max_steps = limits->max_steps;
        eff.max_depth = limits->max_depth;
        eff.max_exprs = limits->max_exprs;
        eff.max_decls = limits->max_decls;
        eff.reject_unpinned_nested = limits->reject_unpinned_nested;
    } else {
        s0_cic_default_limits(&eff);
    }
    if (eff.max_steps == 0u || eff.max_depth == 0u || eff.max_exprs == 0u || eff.max_decls == 0u) {
        return S0_ERR_CIC_FUEL_EXHAUSTED;
    }

    s0_cic_memset((s0_u8 *)&rep, 0u, sizeof(rep));
    rep.failed_decl_idx = S0_CIC_NONE;

    s0_cic_ctx_reset(ctx, wire, len, &eff);
    rc = s0_cic_decode_nld1(ctx, wire, len);
    if (rc != S0_CIC_OK) {
        if (out_report != 0) {
            rep.steps_used = ctx->steps;
            rep.exprs_allocated = ctx->expr_count;
            rep.levels_allocated = ctx->level_count;
            s0_cic_memcpy((s0_u8 *)out_report, (const s0_u8 *)&rep, sizeof(rep));
        }
        return rc;
    }

    /* Check Def/Thm/Opaque declaration acyclicity before any delta unfolding. */
    rc = s0_cic_check_decl_cycles(ctx);
    if (rc != S0_CIC_OK) {
        if (out_report != 0) {
            rep.steps_used = ctx->steps;
            rep.exprs_allocated = ctx->expr_count;
            rep.levels_allocated = ctx->level_count;
            s0_cic_memcpy((s0_u8 *)out_report, (const s0_u8 *)&rep, sizeof(rep));
        }
        return rc;
    }

    /* Verify declarations in strict topological dependency block order so no
     * declaration is ever unfolded or referenced before its dependencies are verified.
     * Within each mutual inductive block: Ind (5), then Ctor (6), then Rec (7). */
    for (d_idx = 0u; d_idx < ctx->decl_topo_len; d_idx++) {
        s0_u32 blk_rep = ctx->decl_topo_order[d_idx];
        for (pass = 0; pass < 3; pass++) {
            s0_u32 m;
            for (m = ctx->decl_block_head[blk_rep]; m != S0_CIC_NONE; m = ctx->decl_block_next[m]) {
                s0_u8 k = ctx->decls[m].kind;
                int run = 0;
                if (pass == 0 && (k == 5u || k == 4u || k == 0u || k == 1u || k == 2u || k == 3u)) { run = 1; }
                else if (pass == 1 && k == 6u) { run = 1; }
                else if (pass == 2 && k == 7u) { run = 1; }
                if (!run) { continue; }
                rc = s0_cic_check_one_decl(ctx, m, &rep);
                if (rc != S0_CIC_OK) {
                    rep.failed_decl_idx = m;
                    rep.steps_used = ctx->steps;
                    rep.exprs_allocated = ctx->expr_count;
                    rep.levels_allocated = ctx->level_count;
                    if (out_report != 0) {
                        s0_cic_memcpy((s0_u8 *)out_report, (const s0_u8 *)&rep, sizeof(rep));
                    }
                    return rc;
                }
            }
        }
    }
    if (rep.checked_decls != ctx->decl_count) {
        return S0_ERR_CIC_CYCLIC_DECL;
    }

    rep.steps_used = ctx->steps;
    rep.exprs_allocated = ctx->expr_count;
    rep.levels_allocated = ctx->level_count;
    if (out_report != 0) {
        s0_cic_memcpy((s0_u8 *)out_report, (const s0_u8 *)&rep, sizeof(rep));
    }
    return S0_CIC_OK;
}

/* =========================================================================
 * 12. Freestanding BLAKE3-256 & O(1) Blake3ByteArrayRef Reflective Binding
 *     (Strictly zero-libc, zero-malloc, zero-recursion ISO C89; nm -u == 0)
 * ========================================================================= */

#define S0_CIC_B3_BLOCK_LEN    64u
#define S0_CIC_B3_CHUNK_LEN    1024u
#define S0_CIC_B3_CV_STACK_CAP 54u
#define S0_CIC_B3_CHUNK_START  1u
#define S0_CIC_B3_CHUNK_END    2u
#define S0_CIC_B3_PARENT       4u
#define S0_CIC_B3_ROOT         8u

static const s0_u32 S0_CIC_B3_IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};

typedef struct {
    s0_u32 cv[8];
    s0_u64 chunk_counter;
    s0_u8  block[S0_CIC_B3_BLOCK_LEN];
    s0_u8  block_len;
    s0_u8  blocks_compressed;
    s0_u32 flags;
} s0_cic_b3_chunk;

typedef struct {
    s0_cic_b3_chunk cs;
    s0_u32 key_words[8];
    s0_u32 cv_stack[S0_CIC_B3_CV_STACK_CAP][8];
    s0_u8  cv_stack_len;
    s0_u32 flags;
} s0_cic_b3_ctx;

static s0_u32 s0_cic_b3_rotr32(s0_u32 x, unsigned int n) {
    return (x >> n) | (x << (32u - n));
}

static void s0_cic_b3_write_u32_le(s0_u8 out[4], s0_u32 v) {
    out[0] = (s0_u8)(v & 0xffu);
    out[1] = (s0_u8)((v >> 8) & 0xffu);
    out[2] = (s0_u8)((v >> 16) & 0xffu);
    out[3] = (s0_u8)((v >> 24) & 0xffu);
}

static void s0_cic_b3_g(s0_u32 st[16], unsigned int a, unsigned int b,
                        unsigned int c, unsigned int d, s0_u32 mx, s0_u32 my) {
    st[a] = st[a] + st[b] + mx;
    st[d] = s0_cic_b3_rotr32(st[d] ^ st[a], 16u);
    st[c] = st[c] + st[d];
    st[b] = s0_cic_b3_rotr32(st[b] ^ st[c], 12u);
    st[a] = st[a] + st[b] + my;
    st[d] = s0_cic_b3_rotr32(st[d] ^ st[a], 8u);
    st[c] = st[c] + st[d];
    st[b] = s0_cic_b3_rotr32(st[b] ^ st[c], 7u);
}

static void s0_cic_b3_round(s0_u32 st[16], const s0_u32 m[16]) {
    s0_cic_b3_g(st, 0u, 4u, 8u, 12u, m[0], m[1]);
    s0_cic_b3_g(st, 1u, 5u, 9u, 13u, m[2], m[3]);
    s0_cic_b3_g(st, 2u, 6u, 10u, 14u, m[4], m[5]);
    s0_cic_b3_g(st, 3u, 7u, 11u, 15u, m[6], m[7]);
    s0_cic_b3_g(st, 0u, 5u, 10u, 15u, m[8], m[9]);
    s0_cic_b3_g(st, 1u, 6u, 11u, 12u, m[10], m[11]);
    s0_cic_b3_g(st, 2u, 7u, 8u, 13u, m[12], m[13]);
    s0_cic_b3_g(st, 3u, 4u, 9u, 14u, m[14], m[15]);
}

static void s0_cic_b3_permute(s0_u32 m[16]) {
    static const unsigned int perm[16] = {
        2u, 6u, 3u, 10u, 7u, 0u, 4u, 13u, 1u, 11u, 12u, 5u, 9u, 14u, 15u, 8u
    };
    s0_u32 tmp[16];
    unsigned int i;
    for (i = 0u; i < 16u; i++) { tmp[i] = m[perm[i]]; }
    for (i = 0u; i < 16u; i++) { m[i] = tmp[i]; }
}

static void s0_cic_b3_compress(
    const s0_u32 cv[8],
    const s0_u32 block_words[16],
    s0_u64 counter,
    s0_u32 block_len,
    s0_u32 flags,
    s0_u32 out[16]
) {
    s0_u32 st[16];
    s0_u32 m[16];
    unsigned int i;
    unsigned int r;

    for (i = 0u; i < 8u; i++) { st[i] = cv[i]; }
    st[8]  = S0_CIC_B3_IV[0];
    st[9]  = S0_CIC_B3_IV[1];
    st[10] = S0_CIC_B3_IV[2];
    st[11] = S0_CIC_B3_IV[3];
    st[12] = counter.lo;
    st[13] = counter.hi;
    st[14] = block_len;
    st[15] = flags;
    for (i = 0u; i < 16u; i++) { m[i] = block_words[i]; }
    for (r = 0u; r < 7u; r++) {
        s0_cic_b3_round(st, m);
        if (r < 6u) { s0_cic_b3_permute(m); }
    }
    for (i = 0u; i < 8u; i++) {
        out[i] = st[i] ^ st[i + 8u];
        out[i + 8u] = st[i + 8u] ^ cv[i];
    }
}

static void s0_cic_b3_words_le(const s0_u8 block[64], s0_u32 words[16]) {
    unsigned int i;
    for (i = 0u; i < 16u; i++) {
        words[i] = s0_cic_read_u32_le(block, (s0_usize)(i * 4u));
    }
}

static void s0_cic_b3_root_bytes(
    const s0_u32 cv[8],
    const s0_u32 block_words[16],
    s0_u32 block_len,
    s0_u32 flags,
    s0_u8 out[32]
) {
    s0_u32 words[16];
    s0_u64 zero64;
    unsigned int i;
    zero64.lo = 0u;
    zero64.hi = 0u;
    s0_cic_b3_compress(cv, block_words, zero64, block_len, flags | S0_CIC_B3_ROOT, words);
    for (i = 0u; i < 8u; i++) {
        s0_cic_b3_write_u32_le(out + i * 4u, words[i]);
    }
}

static void s0_cic_b3_parent_cv(
    const s0_u32 left[8],
    const s0_u32 right[8],
    const s0_u32 key_words[8],
    s0_u32 flags,
    s0_u32 out_cv[8]
) {
    s0_u32 bw[16];
    s0_u32 out16[16];
    s0_u64 zero64;
    unsigned int i;
    zero64.lo = 0u;
    zero64.hi = 0u;
    for (i = 0u; i < 8u; i++) {
        bw[i] = left[i];
        bw[8u + i] = right[i];
    }
    s0_cic_b3_compress(key_words, bw, zero64, S0_CIC_B3_BLOCK_LEN,
                       S0_CIC_B3_PARENT | flags, out16);
    for (i = 0u; i < 8u; i++) { out_cv[i] = out16[i]; }
}

static void s0_cic_b3_chunk_init(s0_cic_b3_chunk *cs, const s0_u32 key_words[8],
                                 s0_u64 cnt, s0_u32 flags) {
    unsigned int i;
    for (i = 0u; i < 8u; i++) { cs->cv[i] = key_words[i]; }
    cs->chunk_counter = cnt;
    s0_cic_memset(cs->block, 0u, S0_CIC_B3_BLOCK_LEN);
    cs->block_len = 0u;
    cs->blocks_compressed = 0u;
    cs->flags = flags;
}

static s0_usize s0_cic_b3_chunk_len(const s0_cic_b3_chunk *cs) {
    return (s0_usize)cs->blocks_compressed * (s0_usize)S0_CIC_B3_BLOCK_LEN
         + (s0_usize)cs->block_len;
}

static s0_u32 s0_cic_b3_chunk_start(const s0_cic_b3_chunk *cs) {
    return (cs->blocks_compressed == 0u) ? S0_CIC_B3_CHUNK_START : 0u;
}

static void s0_cic_b3_chunk_update(s0_cic_b3_chunk *cs, const s0_u8 *in, s0_usize len) {
    s0_usize off = 0u;
    while (off < len) {
        s0_usize want, rem, take;
        if ((s0_usize)cs->block_len == S0_CIC_B3_BLOCK_LEN) {
            s0_u32 bw[16];
            s0_u32 out16[16];
            unsigned int i;
            s0_cic_b3_words_le(cs->block, bw);
            s0_cic_b3_compress(cs->cv, bw, cs->chunk_counter, S0_CIC_B3_BLOCK_LEN,
                               cs->flags | s0_cic_b3_chunk_start(cs), out16);
            for (i = 0u; i < 8u; i++) { cs->cv[i] = out16[i]; }
            cs->blocks_compressed = (s0_u8)(cs->blocks_compressed + 1u);
            s0_cic_memset(cs->block, 0u, S0_CIC_B3_BLOCK_LEN);
            cs->block_len = 0u;
        }
        want = (s0_usize)S0_CIC_B3_BLOCK_LEN - (s0_usize)cs->block_len;
        rem = len - off;
        take = (want < rem) ? want : rem;
        s0_cic_memcpy(cs->block + cs->block_len, in + off, take);
        cs->block_len = (s0_u8)(cs->block_len + (s0_u8)take);
        off += take;
    }
}

static void s0_cic_b3_chunk_cv(const s0_cic_b3_chunk *cs, s0_u32 out_cv[8]) {
    s0_u32 bw[16];
    s0_u32 out16[16];
    unsigned int i;
    s0_cic_b3_words_le(cs->block, bw);
    s0_cic_b3_compress(cs->cv, bw, cs->chunk_counter, (s0_u32)cs->block_len,
                       cs->flags | s0_cic_b3_chunk_start(cs) | S0_CIC_B3_CHUNK_END, out16);
    for (i = 0u; i < 8u; i++) { out_cv[i] = out16[i]; }
}

static void s0_cic_b3_hash_256(const s0_u8 *data, s0_usize len, s0_u8 out[32]) {
    s0_cic_b3_ctx b3;
    s0_u64 zero64;
    s0_usize off = 0u;
    unsigned int i, j;

    zero64.lo = 0u;
    zero64.hi = 0u;
    s0_cic_b3_chunk_init(&b3.cs, S0_CIC_B3_IV, zero64, 0u);
    for (i = 0u; i < 8u; i++) { b3.key_words[i] = S0_CIC_B3_IV[i]; }
    for (i = 0u; i < S0_CIC_B3_CV_STACK_CAP; i++) {
        for (j = 0u; j < 8u; j++) { b3.cv_stack[i][j] = 0u; }
    }
    b3.cv_stack_len = 0u;
    b3.flags = 0u;

    while (off < len) {
        s0_usize want, rem, take;
        if (s0_cic_b3_chunk_len(&b3.cs) == S0_CIC_B3_CHUNK_LEN) {
            s0_u32 ccv[8];
            s0_u64 next_cnt;
            s0_u64 tc;
            unsigned int steps = 0u;
            s0_cic_b3_chunk_cv(&b3.cs, ccv);
            next_cnt.lo = b3.cs.chunk_counter.lo + 1u;
            next_cnt.hi = b3.cs.chunk_counter.hi + ((next_cnt.lo < b3.cs.chunk_counter.lo) ? 1u : 0u);
            tc = next_cnt;
            while ((tc.lo & 1u) == 0u && b3.cv_stack_len > 0u && steps < 64u) {
                s0_u32 pcv[8];
                b3.cv_stack_len = (s0_u8)(b3.cv_stack_len - 1u);
                s0_cic_b3_parent_cv(b3.cv_stack[b3.cv_stack_len], ccv, b3.key_words, b3.flags, pcv);
                for (i = 0u; i < 8u; i++) { ccv[i] = pcv[i]; }
                tc.lo = (tc.lo >> 1) | ((tc.hi & 1u) << 31);
                tc.hi = tc.hi >> 1;
                steps++;
            }
            if ((unsigned int)b3.cv_stack_len < S0_CIC_B3_CV_STACK_CAP) {
                for (i = 0u; i < 8u; i++) { b3.cv_stack[b3.cv_stack_len][i] = ccv[i]; }
                b3.cv_stack_len = (s0_u8)(b3.cv_stack_len + 1u);
            }
            s0_cic_b3_chunk_init(&b3.cs, b3.key_words, next_cnt, b3.flags);
        }
        want = (s0_usize)S0_CIC_B3_CHUNK_LEN - s0_cic_b3_chunk_len(&b3.cs);
        rem = len - off;
        take = (want < rem) ? want : rem;
        s0_cic_b3_chunk_update(&b3.cs, data + off, take);
        off += take;
    }

    if (b3.cv_stack_len == 0u) {
        s0_u32 bw[16];
        s0_cic_b3_words_le(b3.cs.block, bw);
        s0_cic_b3_root_bytes(b3.cs.cv, bw, (s0_u32)b3.cs.block_len,
                             b3.cs.flags | s0_cic_b3_chunk_start(&b3.cs) | S0_CIC_B3_CHUNK_END,
                             out);
    } else {
        unsigned int rem_cv = (unsigned int)b3.cv_stack_len;
        s0_u32 rcv[8];
        s0_u32 bw[16];
        if (rem_cv > S0_CIC_B3_CV_STACK_CAP) { rem_cv = S0_CIC_B3_CV_STACK_CAP; }
        s0_cic_b3_chunk_cv(&b3.cs, rcv);
        while (rem_cv > 1u) {
            s0_u32 ncv[8];
            rem_cv--;
            s0_cic_b3_parent_cv(b3.cv_stack[rem_cv], rcv, b3.key_words, b3.flags, ncv);
            for (i = 0u; i < 8u; i++) { rcv[i] = ncv[i]; }
        }
        for (i = 0u; i < 8u; i++) {
            bw[i] = b3.cv_stack[0][i];
            bw[8u + i] = rcv[i];
        }
        s0_cic_b3_root_bytes(b3.key_words, bw, S0_CIC_B3_BLOCK_LEN,
                             S0_CIC_B3_PARENT | b3.flags, out);
    }
}

static int s0_cic_ct_eq_32(const s0_u8 a[32], const s0_u8 b[32]) {
    s0_u8 diff = 0u;
    unsigned int i;
    for (i = 0u; i < 32u; i++) {
        diff |= (s0_u8)(a[i] ^ b[i]);
    }
    return (diff == 0u) ? 1 : 0;
}

static int s0_cic_digest32_nonzero(const s0_u8 d[32]) {
    s0_u8 acc = 0u;
    unsigned int i;
    for (i = 0u; i < 32u; i++) {
        acc |= d[i];
    }
    return (acc != 0u) ? 1 : 0;
}

static int s0_cic_parse_lower_hex32(const s0_u8 *s, s0_u32 len, s0_u8 out[32]) {
    s0_u32 i;
    if (len != 64u) {
        return 0;
    }
    for (i = 0u; i < 32u; i++) {
        s0_u8 hb = s[2u * i];
        s0_u8 lb = s[2u * i + 1u];
        s0_u8 hi, lo;
        if (hb >= (s0_u8)'0' && hb <= (s0_u8)'9') { hi = (s0_u8)(hb - (s0_u8)'0'); }
        else if (hb >= (s0_u8)'a' && hb <= (s0_u8)'f') { hi = (s0_u8)(10u + (hb - (s0_u8)'a')); }
        else { return 0; }
        if (lb >= (s0_u8)'0' && lb <= (s0_u8)'9') { lo = (s0_u8)(lb - (s0_u8)'0'); }
        else if (lb >= (s0_u8)'a' && lb <= (s0_u8)'f') { lo = (s0_u8)(10u + (lb - (s0_u8)'a')); }
        else { return 0; }
        out[i] = (s0_u8)((hi << 4) | lo);
    }
    return 1;
}

static int s0_cic_parse_canon_u32_bounded(
    const s0_u8 *s,
    s0_u32 len,
    s0_u32 max_v,
    s0_u32 *out,
    int *out_too_large
) {
    s0_u32 acc = 0u;
    s0_u32 i;
    if (out_too_large != 0) {
        *out_too_large = 0;
    }
    if (!s0_cic_is_canon_decimal(s, len) || len > 20u) {
        return 0;
    }
    for (i = 0u; i < len; i++) {
        s0_u32 d = (s0_u32)(s[i] - (s0_u8)'0');
        if (d > max_v) {
            if (out_too_large != 0) { *out_too_large = 1; }
            return 0;
        }
        if (acc > (max_v - d) / 10u) {
            if (out_too_large != 0) { *out_too_large = 1; }
            return 0;
        }
        acc = acc * 10u + d;
    }
    *out = acc;
    return 1;
}

/* Strip MData wrappers iteratively (bounded). */
static s0_u32 s0_cic_strip_mdata(const s0_cic_ctx *ctx, s0_u32 e) {
    s0_u32 cur = e;
    s0_u32 hops = 0u;
    while (hops < 256u && cur < ctx->expr_count
           && ctx->exprs[cur].tag == S0_CIC_EXPR_MDATA) {
        cur = ctx->exprs[cur].c0;
        hops++;
    }
    return cur;
}

/* Match canonical hierarchical name ID against a dotted UTF-8 string (e.g. "A.B.c"). */
static int s0_cic_name_matches_dotted(const s0_cic_ctx *ctx, s0_u32 cid, const char *dotted) {
    s0_usize dlen = 0u;
    s0_usize end;
    s0_u32 cur = cid;
    s0_u32 hops = 0u;

    if (dotted == 0 || dotted[0] == '\0' || cid == 0u || cid > ctx->name_count) {
        return 0;
    }
    while (dotted[dlen] != '\0') { dlen++; }
    end = dlen;

    while (hops < 64u) {
        s0_usize start = end;
        s0_u32 seg_len;
        if (cur == 0u || cur > ctx->name_count) {
            return 0;
        }
        while (start > 0u && dotted[start - 1u] != '.') {
            start--;
        }
        seg_len = (s0_u32)(end - start);
        if (seg_len == 0u) {
            return 0;
        }
        if (!s0_cic_name_seg_eq(ctx, cur, dotted + start, seg_len)) {
            return 0;
        }
        cur = ctx->names[cur - 1u].parent;
        if (start == 0u) {
            return (cur == 0u) ? 1 : 0;
        }
        end = start - 1u;
        hops++;
    }
    return 0;
}

static s0_u32 s0_cic_find_decl_by_dotted(const s0_cic_ctx *ctx, const char *dotted) {
    s0_u32 i;
    for (i = 0u; i < ctx->decl_count; i++) {
        if (s0_cic_name_matches_dotted(ctx, ctx->decls[i].name, dotted)) {
            return i;
        }
    }
    return S0_CIC_NONE;
}

/* Iterative DFS checking whether `target_decl_idx`'s type_k transitively references `needle_name`. */
static int s0_cic_thm_references_const(s0_cic_ctx *ctx, s0_u32 target_decl_idx, s0_u32 needle_name) {
    s0_u32 esp = 0u;
    s0_u32 fuel = 8192u;
    s0_u32 gen;

    if (target_decl_idx >= ctx->decl_count || needle_name == 0u) {
        return 0;
    }
    ctx->visit_gen++;
    if (ctx->visit_gen == 0u) {
        s0_u32 k;
        for (k = 0u; k < S0_CIC_MAX_EXPRS; k++) { ctx->visit_mark[k] = 0u; }
        ctx->visit_gen = 1u;
    }
    gen = ctx->visit_gen;

    ctx->res_stack[esp++] = ctx->decls[target_decl_idx].type_k;
    while (esp > 0u && fuel > 0u) {
        s0_u32 eid = ctx->res_stack[--esp];
        const s0_cic_expr *ex;
        fuel--;
        if (eid >= ctx->expr_count) { continue; }
        if (ctx->visit_mark[eid] == gen) { continue; }
        ctx->visit_mark[eid] = gen;
        ex = &ctx->exprs[eid];
        if (ex->tag == S0_CIC_EXPR_CONST) {
            s0_u32 cnm = ex->c0;
            s0_u32 cdecl;
            if (cnm == needle_name) {
                return 1;
            }
            cdecl = s0_cic_lookup_decl(ctx, cnm);
            if (cdecl != S0_CIC_NONE && cdecl != target_decl_idx) {
                const s0_cic_decl *dd = &ctx->decls[cdecl];
                if (esp < S0_CIC_WORK_CAP) { ctx->res_stack[esp++] = dd->type_k; }
                if (dd->kind == 1u && (dd->flags & 0x04u) != 0u && esp < S0_CIC_WORK_CAP) {
                    ctx->res_stack[esp++] = dd->value_k;
                }
            }
        } else if (ex->tag == S0_CIC_EXPR_APP || ex->tag == S0_CIC_EXPR_LAM || ex->tag == S0_CIC_EXPR_FORALL) {
            if (esp + 2u <= S0_CIC_WORK_CAP) {
                ctx->res_stack[esp++] = ex->c0;
                ctx->res_stack[esp++] = ex->c1;
            }
        } else if (ex->tag == S0_CIC_EXPR_LET) {
            if (esp + 3u <= S0_CIC_WORK_CAP) {
                ctx->res_stack[esp++] = ex->c0;
                ctx->res_stack[esp++] = ex->c1;
                ctx->res_stack[esp++] = ex->c2;
            }
        } else if (ex->tag == S0_CIC_EXPR_PROJ) {
            if (esp < S0_CIC_WORK_CAP) { ctx->res_stack[esp++] = ex->c2; }
        } else if (ex->tag == S0_CIC_EXPR_MDATA) {
            if (esp < S0_CIC_WORK_CAP) { ctx->res_stack[esp++] = ex->c0; }
        }
    }
    return 0;
}

int s0_cic_verify_bytearray_ref_bytes(
    const s0_cic_bytearray_ref *ref,
    const s0_u8 *code_bytes,
    s0_usize code_len
) {
    s0_u8 actual_digest[32];

    if (ref == 0 || (code_bytes == 0 && code_len > 0u)) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    if (!s0_cic_digest32_nonzero(ref->blake3_digest)) {
        return S0_ERR_CIC_CODE_ZERO_DIGEST;
    }
    if (ref->code_len.hi != 0u || ref->code_len.lo > S0_CIC_BYTEARRAY_REF_MAX_CODE_BYTES) {
        return S0_ERR_CIC_CODE_TOO_LARGE;
    }
    if ((s0_usize)ref->code_len.lo != code_len) {
        return S0_ERR_CIC_CODE_LEN_MISMATCH;
    }
    s0_cic_b3_hash_256(code_bytes, code_len, actual_digest);
    if (!s0_cic_ct_eq_32(actual_digest, ref->blake3_digest)) {
        return S0_ERR_CIC_CODE_DIGEST_MISMATCH;
    }
    return S0_CIC_OK;
}

int s0_cic_verify_nld1_bytearray_ref(
    const s0_u8 *wire,
    s0_usize wire_len,
    const char *code_def_name,
    const char *target_thm_name,
    const s0_u8 *code_bytes,
    s0_usize code_len,
    const s0_cic_limits *limits,
    s0_cic_ctx *ctx,
    s0_cic_report *out_report,
    s0_cic_bytearray_ref *out_ref
) {
    int rc;
    s0_u32 code_decl_idx;
    const s0_cic_decl *cd;
    s0_u32 type_ind_decl;
    s0_u32 ctor_decl_idx;
    s0_u32 ty_e, val_e, f1_e, f0_e, len_e, dig_e;
    const s0_cic_lit *len_lit;
    const s0_cic_lit *dig_lit;
    s0_u32 declared_len32 = 0u;
    int len_too_large = 0;
    s0_u32 tgt_idx;
    s0_cic_report local_rep;
    s0_cic_bytearray_ref ref;

    if (out_report != 0) {
        s0_cic_memset((s0_u8 *)out_report, 0u, sizeof(*out_report));
    }
    if (out_ref != 0) {
        s0_cic_memset((s0_u8 *)out_ref, 0u, sizeof(*out_ref));
    }
    if (wire == 0 || ctx == 0
        || code_def_name == 0 || code_def_name[0] == '\0'
        || target_thm_name == 0 || target_thm_name[0] == '\0') {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }

    /* 1. Full iterative CIC verification over the entire NLD1 delta payload. */
    s0_cic_memset((s0_u8 *)&local_rep, 0u, sizeof(local_rep));
    rc = s0_cic_verify_nld1(wire, wire_len, limits, ctx, &local_rep);
    if (rc != S0_CIC_OK) {
        return rc;
    }

    /* 2. Locate and validate the canonical `NobleByteArrayReflect.ByteArrayRef` Ind + Ctor. */
    if (ctx->nm_bytearray_ref == 0u || ctx->nm_bytearray_ref_mk == 0u) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    type_ind_decl = s0_cic_lookup_decl(ctx, ctx->nm_bytearray_ref);
    ctor_decl_idx = s0_cic_lookup_decl(ctx, ctx->nm_bytearray_ref_mk);
    if (type_ind_decl == S0_CIC_NONE || ctor_decl_idx == S0_CIC_NONE) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    if (ctx->decls[type_ind_decl].kind != 5u || ctx->decls[type_ind_decl].lp_len != 0u) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    if (ctx->decls[ctor_decl_idx].kind != 6u
        || ctx->decls[ctor_decl_idx].lp_len != 0u
        || ctx->decls[ctor_decl_idx].induct_name != ctx->nm_bytearray_ref
        || ctx->decls[ctor_decl_idx].cidx != 0u
        || ctx->decls[ctor_decl_idx].num_params != 0u
        || ctx->decls[ctor_decl_idx].num_fields != 2u) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }

    /* 3. Locate and validate `code_def_name`. */
    code_decl_idx = s0_cic_find_decl_by_dotted(ctx, code_def_name);
    if (code_decl_idx == S0_CIC_NONE) {
        return S0_ERR_CIC_CODE_BINDING_MISMATCH;
    }
    cd = &ctx->decls[code_decl_idx];
    if (cd->kind != 1u || cd->lp_len != 0u || (cd->flags & 0x04u) == 0u) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }

    /* 4. Check `cd->type_k == Const(NobleByteArrayReflect.ByteArrayRef, [])`. */
    ty_e = s0_cic_strip_mdata(ctx, cd->type_k);
    if (ty_e >= ctx->expr_count
        || ctx->exprs[ty_e].tag != S0_CIC_EXPR_CONST
        || ctx->exprs[ty_e].extra != 0u
        || ctx->exprs[ty_e].c0 != ctx->nm_bytearray_ref) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }

    /* 5. Check `cd->value_k == App(App(Const(ByteArrayRef.mk, []), NatLit), StrLit)`. */
    val_e = s0_cic_strip_mdata(ctx, cd->value_k);
    if (val_e >= ctx->expr_count || ctx->exprs[val_e].tag != S0_CIC_EXPR_APP) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    f1_e = s0_cic_strip_mdata(ctx, ctx->exprs[val_e].c0);
    dig_e = s0_cic_strip_mdata(ctx, ctx->exprs[val_e].c1);
    if (f1_e >= ctx->expr_count || ctx->exprs[f1_e].tag != S0_CIC_EXPR_APP) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    f0_e = s0_cic_strip_mdata(ctx, ctx->exprs[f1_e].c0);
    len_e = s0_cic_strip_mdata(ctx, ctx->exprs[f1_e].c1);
    if (f0_e >= ctx->expr_count
        || ctx->exprs[f0_e].tag != S0_CIC_EXPR_CONST
        || ctx->exprs[f0_e].extra != 0u
        || ctx->exprs[f0_e].c0 != ctx->nm_bytearray_ref_mk) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    if (len_e >= ctx->expr_count || ctx->exprs[len_e].tag != S0_CIC_EXPR_NAT_LIT
        || dig_e >= ctx->expr_count || ctx->exprs[dig_e].tag != S0_CIC_EXPR_STR_LIT) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    if (ctx->exprs[len_e].c0 >= ctx->lit_count || ctx->exprs[dig_e].c0 >= ctx->lit_count) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    len_lit = &ctx->lits[ctx->exprs[len_e].c0];
    dig_lit = &ctx->lits[ctx->exprs[dig_e].c0];
    if (!s0_cic_parse_canon_u32_bounded(
            ctx->lit_buf + len_lit->off, len_lit->len,
            S0_CIC_BYTEARRAY_REF_MAX_CODE_BYTES, &declared_len32, &len_too_large)) {
        return len_too_large ? S0_ERR_CIC_CODE_TOO_LARGE : S0_ERR_CIC_CODE_REF_INVALID;
    }
    if (!s0_cic_parse_lower_hex32(
            ctx->lit_buf + dig_lit->off, dig_lit->len, ref.blake3_digest)) {
        return S0_ERR_CIC_CODE_REF_INVALID;
    }
    ref.code_len.lo = declared_len32;
    ref.code_len.hi = 0u;

    /* 6. Require target theorem to be a verified Thm transitively referencing `code_def`. */
    tgt_idx = s0_cic_find_decl_by_dotted(ctx, target_thm_name);
    if (tgt_idx == S0_CIC_NONE || ctx->decls[tgt_idx].kind != 2u) {
        return S0_ERR_CIC_CODE_BINDING_MISMATCH;
    }
    if (!s0_cic_thm_references_const(ctx, tgt_idx, cd->name)) {
        return S0_ERR_CIC_CODE_NOT_REFERENCED;
    }

    /* 7. O(1) cryptographic code-binding check against actual executable bytes. */
    rc = s0_cic_verify_bytearray_ref_bytes(&ref, code_bytes, code_len);
    if (rc != S0_CIC_OK) {
        return rc;
    }
    if (out_report != 0) {
        s0_cic_memcpy((s0_u8 *)out_report, (const s0_u8 *)&local_rep, sizeof(local_rep));
    }
    if (out_ref != 0) {
        s0_cic_memcpy((s0_u8 *)out_ref, (const s0_u8 *)&ref, sizeof(ref));
    }
    return S0_CIC_OK;
}

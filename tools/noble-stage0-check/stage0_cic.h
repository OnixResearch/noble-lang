/*
 * stage0_cic.h - Freestanding Zero-Libc, Zero-Malloc, Zero-Recursion ISO C89
 *                Full CIC Typechecker over NLD1 Binary Merkle-Delta Exports
 *
 * Compatible with M2-Planet / stage0-posix hex0 bootstrap and strict ISO C89
 * (-std=c89 -Wall -Wextra -Werror -pedantic -ffreestanding -nostdlib).
 *
 * Implements full Calculus of Inductive Constructions (Lean 4.35 export CIC):
 *   1. Universe level algebra (Zero/Succ/Max/IMax/Param, normalization,
 *      parameter instantiation, exact IMax case-splitting level_leq / level_eq,
 *      strict Sort 0 Prop guard rejecting bare Param).
 *   2. Hash-consed expression arena with bottom-up loose_bvar_range & has_fvar
 *      metadata, iterative DAG-shared instantiate_rev / lift / abstract_fvar /
 *      inst_expr_levels (zero recursion).
 *   3. Single explicit-frame iterative CIC evaluation machine:
 *      - whnf_core & whnf (beta batch, zeta LetE & local FVar, lazy/full delta,
 *        iota recursor, K-like subsingleton reduction, structure eta expansion,
 *        Quot.lift / Quot.ind reduction, Proj structure projection, Nat literal
 *        expansion, MData stripping)
 *      - is_def_eq (structural + WHNF + function eta + structure eta +
 *        strict Sort 0 Prop proof irrelevance + lazy delta height ordering)
 *      - infer_type (Sort, BVar, FVar, Const, App, Lam, ForallE with IMax,
 *        LetE, NatLit/StrLit with pinned Nat/String checks, MData, Proj with
 *        Prop-structure non-Prop field guard)
 *   4. Full declaration verification (Axiom exact Lean 4.35 propext /
 *      Classical.choice / Quot.sound shapes, Def, Thm strict Prop check,
 *      Opaque, Quot Type/Ctor/Lift/Ind, Ind mutual-SCC checks, Ctor strict
 *      positivity & universe hierarchy, Rec canonical type + rule RHS synthesis
 *      + Prop->Type large-elim guard + K-like guard + strict alpha rule body).
 *   5. Explicit step, depth, and arena capacity budgets failing closed with
 *      deterministic error codes.
 */

#ifndef STAGE0_CIC_H
#define STAGE0_CIC_H

#ifndef S0_BASE_TYPES_DEFINED
#define S0_BASE_TYPES_DEFINED
typedef unsigned char  s0_u8;
typedef unsigned short s0_u16;
typedef unsigned int   s0_u32;
typedef unsigned long  s0_usize;

typedef struct {
    s0_u32 lo;
    s0_u32 hi;
} s0_u64;

typedef char s0_cic_assert_u8_size[sizeof(s0_u8) == 1 ? 1 : -1];
typedef char s0_cic_assert_u16_size[sizeof(s0_u16) == 2 ? 1 : -1];
typedef char s0_cic_assert_u32_size[sizeof(s0_u32) == 4 ? 1 : -1];
#endif

/* =========================================================================
 * 1. Deterministic CIC Kernel Error Codes (100..128)
 * ========================================================================= */

#define S0_CIC_OK                              0
#define S0_ERR_CIC_UNKNOWN_CONST               100
#define S0_ERR_CIC_CYCLIC_DECL                 101
#define S0_ERR_CIC_FORBIDDEN_AXIOM             102
#define S0_ERR_CIC_UNBOUND_LEVEL_PARAM         103
#define S0_ERR_CIC_LEVEL_ARITY                 104
#define S0_ERR_CIC_TYPE_MISMATCH               105
#define S0_ERR_CIC_THEOREM_NOT_PROP            106
#define S0_ERR_CIC_NOT_A_TYPE                  107
#define S0_ERR_CIC_NOT_A_FUNCTION              108
#define S0_ERR_CIC_INVALID_PROJ                109
#define S0_ERR_CIC_ILLEGAL_PROP_ELIM           110
#define S0_ERR_CIC_INVALID_NAT_LIT             111
#define S0_ERR_CIC_INVALID_QUOT                112
#define S0_ERR_CIC_INVALID_IND                 113
#define S0_ERR_CIC_INVALID_CTOR                114
#define S0_ERR_CIC_INVALID_REC                 115
#define S0_ERR_CIC_UNBOUND_BVAR                116
#define S0_ERR_CIC_FUEL_EXHAUSTED              117
#define S0_ERR_CIC_DEPTH_EXCEEDED              118
#define S0_ERR_CIC_ARENA_FULL                  119
#define S0_ERR_CIC_WIRE_INVALID                120
#define S0_ERR_CIC_UNPINNED_NESTED             121
#define S0_ERR_CIC_CODE_BINDING_MISMATCH       122
#define S0_ERR_CIC_CODE_LEN_MISMATCH           123
#define S0_ERR_CIC_CODE_DIGEST_MISMATCH        124
#define S0_ERR_CIC_CODE_ZERO_DIGEST            125
#define S0_ERR_CIC_CODE_REF_INVALID            126
#define S0_ERR_CIC_CODE_NOT_REFERENCED         127
#define S0_ERR_CIC_CODE_TOO_LARGE              128

#define S0_CIC_BYTEARRAY_REF_MAX_CODE_BYTES    (16u * 1024u * 1024u)

/* =========================================================================
 * 2. Static Arena Capacities & Default Budgets (Zero Malloc)
 * ========================================================================= */

#define S0_CIC_MAX_STRINGS                     16384u
#define S0_CIC_MAX_NAMES                       16384u
#define S0_CIC_NAME_HT_CAP                     32768u
#define S0_CIC_MAX_LEVELS                      16384u
#define S0_CIC_LVL_HT_CAP                      32768u
#define S0_CIC_MAX_EXPRS                       65536u
#define S0_CIC_EXPR_HT_CAP                     131072u
#define S0_CIC_MAX_LVL_LIST                    65536u
#define S0_CIC_MAX_NAME_LIST                   32768u
#define S0_CIC_MAX_DECLS                       4096u
#define S0_CIC_MAX_REC_RULES                   8192u
#define S0_CIC_MAX_LITS                        4096u
#define S0_CIC_LIT_BUF_CAP                     65536u
#define S0_CIC_FRAME_CAP                       2048u
#define S0_CIC_ARG_POOL_CAP                    32768u
#define S0_CIC_LCTX_CAP                        1024u
#define S0_CIC_WORK_CAP                        8192u
#define S0_CIC_MEMO_HT_CAP                     8192u
#define S0_CIC_LVL_WORK_CAP                    512u
#define S0_CIC_LVL_LEQ_CAP                     512u
#define S0_CIC_BINDER_CAP                      256u
#define S0_CIC_BLOCK_CAP                       256u

#define S0_CIC_NONE                            0xffffffffu

#define S0_CIC_DEFAULT_MAX_STEPS               4000000u
#define S0_CIC_DEFAULT_MAX_DEPTH               256u
#define S0_CIC_DEFAULT_MAX_EXPRS               S0_CIC_MAX_EXPRS
#define S0_CIC_DEFAULT_MAX_DECLS               S0_CIC_MAX_DECLS

/* Internal level node kinds */
#define S0_CIC_LVL_ZERO                        0u
#define S0_CIC_LVL_SUCC                        1u
#define S0_CIC_LVL_MAX                         2u
#define S0_CIC_LVL_IMAX                        3u
#define S0_CIC_LVL_PARAM                       4u

/* Internal expression node kinds */
#define S0_CIC_EXPR_BVAR                       0u
#define S0_CIC_EXPR_FVAR                       1u
#define S0_CIC_EXPR_SORT                       2u
#define S0_CIC_EXPR_CONST                      3u
#define S0_CIC_EXPR_APP                        4u
#define S0_CIC_EXPR_LAM                        5u
#define S0_CIC_EXPR_FORALL                     6u
#define S0_CIC_EXPR_LET                        7u
#define S0_CIC_EXPR_NAT_LIT                    8u
#define S0_CIC_EXPR_STR_LIT                    9u
#define S0_CIC_EXPR_PROJ                       10u
#define S0_CIC_EXPR_MDATA                      11u

/* Reducibility hints */
#define S0_CIC_HINT_OPAQUE                     0u
#define S0_CIC_HINT_ABBREV                     1u
#define S0_CIC_HINT_REGULAR                    2u

/* Quot kinds */
#define S0_CIC_QUOT_TYPE                       0u
#define S0_CIC_QUOT_CTOR                       1u
#define S0_CIC_QUOT_LIFT                       2u
#define S0_CIC_QUOT_IND                        3u

/* =========================================================================
 * 3. Public Configuration, Report & Static Context Structures
 * ========================================================================= */

typedef struct {
    s0_u32 max_steps;
    s0_u32 max_depth;
    s0_u32 max_exprs;
    s0_u32 max_decls;
    int    reject_unpinned_nested;
} s0_cic_limits;

typedef struct {
    s0_u32 checked_decls;
    s0_u32 checked_theorems;
    s0_u32 checked_defs;
    s0_u32 checked_axioms;
    s0_u32 checked_inds;
    s0_u32 checked_ctors;
    s0_u32 checked_recs;
    s0_u32 checked_quots;
    s0_u32 steps_used;
    s0_u32 exprs_allocated;
    s0_u32 levels_allocated;
    s0_u32 failed_decl_idx;
} s0_cic_report;

/* Internal table element structures (caller allocates s0_cic_ctx statically) */
typedef struct {
    s0_usize off;
    s0_u32   len;
} s0_cic_str_slice;

typedef struct {
    s0_u8  tag;         /* 1 = STR, 2 = NUM */
    s0_u32 parent;      /* canonical parent ID (0 = Anon) */
    s0_u32 str_idx;     /* wire string index for STR */
    s0_u64 num_val;     /* numeric value for NUM */
    s0_u32 hash;        /* cached FNV/mix hash */
} s0_cic_name;

typedef struct {
    s0_u8  tag;
    s0_u32 a;
    s0_u32 b;
} s0_cic_level;

typedef struct {
    s0_u8  tag;
    s0_u8  has_fvar;
    s0_u16 extra;       /* CONST: us_len */
    s0_u32 loose_bvar;  /* strict upper bound on loose BVars */
    s0_u32 c0;
    s0_u32 c1;
    s0_u32 c2;
} s0_cic_expr;

typedef struct {
    s0_u32 off;
    s0_u32 len;
    s0_u8  is_str;
} s0_cic_lit;

typedef struct {
    s0_u32 ctor_name;   /* canonical name ID */
    s0_u32 nfields;
    s0_u32 rhs_wire;    /* wire expr idx */
    s0_u32 rhs_k;       /* imported KExprId */
} s0_cic_rec_rule;

typedef struct {
    s0_u8  kind;        /* S0_NLD1_DECL_* (0..7) */
    s0_u8  hint_tag;    /* Def: 0=Opaque, 1=Abbrev, 2=Regular */
    s0_u8  quot_kind;   /* Quot: 0..3 */
    s0_u8  flags;       /* bit0: is_rec / k; bit1: is_reflexive; bit2: has_value */
    s0_u32 name;        /* canonical name ID */
    s0_u32 lp_off;      /* offset into name_list_pool */
    s0_u32 lp_len;
    s0_u32 type_wire;
    s0_u32 value_wire;
    s0_u32 type_k;
    s0_u32 value_k;
    s0_u32 hint_height;
    /* Ind / Ctor / Rec fields */
    s0_u32 induct_name; /* Ctor: parent inductive canonical name ID */
    s0_u32 cidx;        /* Ctor: constructor index */
    s0_u32 num_params;
    s0_u32 num_indices;
    s0_u32 num_fields;  /* Ctor */
    s0_u32 num_motives; /* Rec */
    s0_u32 num_minors;  /* Rec */
    s0_u32 num_nested;  /* Ind */
    s0_u32 all_off;     /* Ind/Rec: offset into name_list_pool */
    s0_u32 all_len;
    s0_u32 ctors_off;   /* Ind: offset into name_list_pool */
    s0_u32 ctors_len;
    s0_u32 rules_off;   /* Rec: offset into rec_rules */
    s0_u32 rules_len;
} s0_cic_decl;

typedef struct {
    s0_u32 id;
    s0_u32 ty;
    int    has_val;
    s0_u32 val;
} s0_cic_local;

typedef struct {
    s0_u8  kind;
    s0_u8  pc;
    s0_u8  flag0;
    s0_u8  flag1;
    s0_u32 saved_lctx;
    s0_u32 arg_base;
    s0_u32 arg_len;
    s0_u32 e0;
    s0_u32 e1;
    s0_u32 e2;
    s0_u32 e3;
    s0_u32 u0;
    s0_u32 u1;
    s0_u32 u2;
    s0_u32 u3;
    s0_u32 idx;
} s0_cic_frame;

typedef struct {
    s0_u32 expr_id;
    s0_u32 offset;
    s0_u8  phase;
} s0_cic_work_item;

typedef struct {
    s0_u32 gen;
    s0_u32 key_e;
    s0_u32 key_off;
    s0_u32 val;
} s0_cic_memo_slot;

typedef struct {
    s0_u32 fv_id;
    s0_u32 fv_expr;
    s0_u32 dom_ty;
} s0_cic_binder;

/* Caller-owned / static arena for zero-malloc, zero-recursion CIC checking. */
typedef struct s0_cic_ctx_s {
    const s0_u8     *wire;
    s0_usize         wire_len;
    s0_cic_limits    limits;
    s0_u32           steps;

    /* Wire string table */
    s0_cic_str_slice strings[S0_CIC_MAX_STRINGS];
    s0_u32           string_count;

    /* Canonicalized hierarchical name table (1-based; 0 = Anon) */
    s0_cic_name      names[S0_CIC_MAX_NAMES];
    s0_u32           name_count;
    s0_u32           wire_name_to_canon[S0_CIC_MAX_NAMES + 1u];
    s0_u32           name_ht[S0_CIC_NAME_HT_CAP];
    s0_u32           decl_by_name[S0_CIC_MAX_NAMES + 1u];

    /* Well-known canonical name IDs (0 = absent) */
    s0_u32           nm_nat;
    s0_u32           nm_nat_zero;
    s0_u32           nm_nat_succ;
    s0_u32           nm_string;
    s0_u32           nm_string_mk;
    s0_u32           nm_string_of_byte_array;
    s0_u32           nm_list;
    s0_u32           nm_list_nil;
    s0_u32           nm_list_cons;
    s0_u32           nm_list_utf8_encode;
    s0_u32           nm_array;
    s0_u32           nm_array_mk;
    s0_u32           nm_uint8;
    s0_u32           nm_uint8_of_bitvec;
    s0_u32           nm_char;
    s0_u32           nm_char_mk;
    s0_u32           nm_byte_array;
    s0_u32           nm_byte_array_mk;
    s0_u32           nm_byte_array_is_valid_utf8;
    s0_u32           nm_byte_array_is_valid_utf8_intro;
    s0_u32           nm_eq;
    s0_u32           nm_eq_refl;
    s0_u32           nm_iff;
    s0_u32           nm_iff_intro;
    s0_u32           nm_nonempty;
    s0_u32           nm_nonempty_intro;
    s0_u32           nm_quot;
    s0_u32           nm_quot_mk;
    s0_u32           nm_quot_lift;
    s0_u32           nm_quot_ind;
    s0_u32           nm_propext;
    s0_u32           nm_classical_choice;
    s0_u32           nm_quot_sound;
    s0_u32           nm_bytearray_ref;
    s0_u32           nm_bytearray_ref_mk;

    /* Hash-consed universe level arena (index 0 = Zero) */
    s0_cic_level     levels[S0_CIC_MAX_LEVELS];
    s0_u32           level_count;
    s0_u32           lvl_ht[S0_CIC_LVL_HT_CAP];
    s0_u32           wire_lvl_to_k[S0_CIC_MAX_LEVELS + 1u];

    /* Hash-consed expression arena */
    s0_cic_expr      exprs[S0_CIC_MAX_EXPRS];
    s0_u32           expr_count;
    s0_u32           expr_ht[S0_CIC_EXPR_HT_CAP];
    s0_u32           wire_expr_to_k[S0_CIC_MAX_EXPRS];

    /* Closed-term caches (indexed by KExprId; S0_CIC_NONE = miss) */
    s0_u32           whnf_cache[S0_CIC_MAX_EXPRS];
    s0_u32           inferred_cache[S0_CIC_MAX_EXPRS];
    s0_u32           checked_cache[S0_CIC_MAX_EXPRS];

    /* Flat pools for Const level args, decl lists, rec rules, literals */
    s0_u32           lvl_list_pool[S0_CIC_MAX_LVL_LIST];
    s0_u32           lvl_list_len;
    s0_u32           name_list_pool[S0_CIC_MAX_NAME_LIST];
    s0_u32           name_list_len;
    s0_cic_rec_rule  rec_rules[S0_CIC_MAX_REC_RULES];
    s0_u32           rec_rule_count;
    s0_cic_lit       lits[S0_CIC_MAX_LITS];
    s0_u32           lit_count;
    s0_u8            lit_buf[S0_CIC_LIT_BUF_CAP];
    s0_u32           lit_buf_len;

    /* Declarations */
    s0_cic_decl      decls[S0_CIC_MAX_DECLS];
    s0_u32           decl_count;

    /* Local context (FVars) */
    s0_cic_local     lctx[S0_CIC_LCTX_CAP];
    s0_u32           lctx_len;
    s0_u32           next_fvar_id;

    /* Iterative CIC machine call stack & LIFO argument pool */
    s0_cic_frame     frames[S0_CIC_FRAME_CAP];
    s0_u32           frame_sp;
    s0_u32           arg_pool[S0_CIC_ARG_POOL_CAP];
    s0_u32           arg_sp;
    s0_u32           ret_expr;
    s0_u32           ret_lvl;
    int              ret_bool;
    int              ret_reduced;

    /* Scratch worklists & generation-stamped DAG memo (zero recursion) */
    s0_cic_work_item work_stack[S0_CIC_WORK_CAP];
    s0_u32           res_stack[S0_CIC_WORK_CAP];
    s0_cic_memo_slot memo_ht[S0_CIC_MEMO_HT_CAP];
    s0_u32           memo_gen;
    s0_u32           visit_mark[S0_CIC_MAX_EXPRS];
    s0_u32           visit_gen;
    s0_u32           target_names[S0_CIC_BLOCK_CAP];
    s0_u32           target_name_count;
    s0_u32           block_all_names[S0_CIC_BLOCK_CAP];
    s0_u32           block_all_count;
    s0_u32           spos_param_fvs[S0_CIC_BINDER_CAP];
    s0_u32           spos_param_count;
    s0_u32           spos_ind_lps[S0_CIC_BINDER_CAP];
    s0_u32           spos_ind_lp_count;

    /* Full-DAG mutual-block cycle check & topological verification order */
    s0_u32           decl_block_rep[S0_CIC_MAX_DECLS];
    s0_u32           decl_block_head[S0_CIC_MAX_DECLS];
    s0_u32           decl_block_next[S0_CIC_MAX_DECLS];
    s0_u8            decl_block_is_ind[S0_CIC_MAX_DECLS];
    s0_u8            decl_color[S0_CIC_MAX_DECLS];
    s0_u32           decl_topo_order[S0_CIC_MAX_DECLS];
    s0_u32           decl_topo_len;
} s0_cic_ctx;

/* =========================================================================
 * 4. Public API
 * ========================================================================= */

void s0_cic_default_limits(s0_cic_limits *out);
const char *s0_cic_err_str(int err);

typedef struct {
    s0_u64 code_len;
    s0_u8  blake3_digest[32];
} s0_cic_bytearray_ref;

/* Decode an NLD1 wire buffer and run full iterative CIC typechecking on all
 * declarations in the payload. Returns S0_CIC_OK (0) iff every declaration
 * passes full CIC verification under the given limits. */
int s0_cic_verify_nld1(
    const s0_u8 *wire,
    s0_usize len,
    const s0_cic_limits *limits,
    s0_cic_ctx *ctx,
    s0_cic_report *out_report
);

/* Direct O(1) BLAKE3-256 ByteArrayRef code-binding verification:
 * checks non-zero 32-byte digest, length <= 16 MiB, exact code_len match,
 * and constant-time BLAKE3-256 digest equality (zero libc, zero malloc). */
int s0_cic_verify_bytearray_ref_bytes(
    const s0_cic_bytearray_ref *ref,
    const s0_u8 *code_bytes,
    s0_usize code_len
);

/* Full iterative CIC replay over an NLD1 payload + O(1) Blake3ByteArrayRef
 * code-binding verification against actual executable bytes `code_bytes`.
 * Verifies in O(1) CIC steps (<500 steps even for 64 KiB / 128 KiB binaries). */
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
);

#endif /* STAGE0_CIC_H */

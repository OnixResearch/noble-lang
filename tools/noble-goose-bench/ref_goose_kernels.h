/*
 * ref_goose_kernels.h — Shared ABI, binary layout constants, and C99 baseline
 * declarations for Wave 15 Goose-Inspired Flat-Data & `checkfree` Benchmarks.
 *
 * Strictly outside Noble's Trusted Computing Base (TCB).
 */
#ifndef REF_GOOSE_KERNELS_H
#define REF_GOOSE_KERNELS_H

#include <stddef.h>
#include <stdint.h>

/* ---- Workload A: records_var (10,000 mixed Dot 1B / Circle 9B / Rect 17B) ---- */
#define GOOSE_RECORDS_COUNT           10000u
#define GOOSE_RECORDS_STREAM_CAP      262144u
#define GOOSE_RECORDS_OUT_BYTES       64u

#define GOOSE_REC_TAG_DOT             0u
#define GOOSE_REC_TAG_CIRCLE          1u
#define GOOSE_REC_TAG_RECT            2u

typedef struct {
    uint32_t tag;
    uint32_t pad;
    uint32_t a;
    uint32_t b;
    uint32_t c;
    uint32_t d;
} PaddedRecord24;

_Static_assert(sizeof(PaddedRecord24) == 24u, "PaddedRecord24 must be exactly 24 bytes");

typedef struct {
    uint8_t tag;
} HeapDot;

typedef struct {
    uint8_t tag;
    uint32_t x;
    uint32_t r;
} HeapCircle;

typedef struct {
    uint8_t tag;
    uint32_t x;
    uint32_t y;
    uint32_t w;
    uint32_t h;
} HeapRect;

/* ---- Workload B: relptr_bst (256-node 12B relptr pool + 10,000 lookups) ---- */
#define GOOSE_BST_NODE_COUNT          256u
#define GOOSE_BST_QUERY_COUNT         10000u
#define GOOSE_BST_HEADER_BYTES        16u
#define GOOSE_BST_NODE_BYTES          12u
#define GOOSE_BST_SERIALIZED_BYTES    (GOOSE_BST_HEADER_BYTES + GOOSE_BST_NODE_COUNT * GOOSE_BST_NODE_BYTES)
#define GOOSE_BST_POOL_CAP            4096u
#define GOOSE_BST_IO_CAP              65536u
#define GOOSE_BST_IO_ACC_OFF          40960u
#define GOOSE_BST_IO_HITS_OFF         40968u
#define GOOSE_BST_MAGIC               0x47534254u

#define GOOSE_BST_OP_INSERT           1
#define GOOSE_BST_OP_FROM_BYTES       2
#define GOOSE_BST_OP_LOOKUP           3

typedef struct PtrBstNode {
    uint32_t key;
    uint32_t pad;
    struct PtrBstNode *left;
    struct PtrBstNode *right;
} PtrBstNode;

_Static_assert(sizeof(PtrBstNode) == 24u, "PtrBstNode must be exactly 24 bytes");

typedef struct {
    PtrBstNode *root;
    uint64_t node_count;
    uint64_t logical_bytes;
    uint64_t alloc_usable_bytes;
    uint64_t alloc_chunk_bytes;
} PtrBstHandle;

/* ---- Workload C: csr_bfs (1,024-node / 4,096-edge CSR graph BFS) ---- */
#define GOOSE_CSR_NUM_NODES           1024u
#define GOOSE_CSR_NUM_EDGES           4096u
#define GOOSE_CSR_HEADER_BYTES        16u
#define GOOSE_CSR_SERIALIZED_BYTES    (GOOSE_CSR_HEADER_BYTES + (GOOSE_CSR_NUM_NODES + 1u) * 4u + GOOSE_CSR_NUM_EDGES * 4u)
#define GOOSE_CSR_BUF_CAP             32768u
#define GOOSE_CSR_WORK_BYTES          8192u
#define GOOSE_CSR_MAGIC               0x43535231u
#define GOOSE_CSR_UNVISITED           0xFFFFFFFFu

/* ---- Common System V AMD64 4-arg kernel ABI ---- */
typedef int64_t (*goose_kernel_fn_t)(uint8_t *, uint8_t *, int64_t, int64_t);

int64_t ref_records_var_packed(uint8_t *stream, uint8_t *out, int64_t count, int64_t stream_len);
int64_t ref_records_var_padded(uint8_t *padded_arr, uint8_t *out, int64_t count, int64_t arr_bytes);
int64_t ref_records_var_heap(uint8_t *ptrs_buf, uint8_t *out, int64_t count, int64_t unused);

int64_t ref_relptr_bst_exec(uint8_t *pool, uint8_t *io, int64_t op, int64_t count);
int64_t ref_ptr_bst_insert(uint8_t *handle_bytes, uint8_t *io, int64_t count, int64_t unused);
int64_t ref_ptr_bst_from_bytes(uint8_t *handle_bytes, uint8_t *pool, int64_t buf_len, int64_t unused);
int64_t ref_ptr_bst_lookup(uint8_t *handle_bytes, uint8_t *io, int64_t count, int64_t unused);
int64_t ref_ptr_bst_destroy(uint8_t *handle_bytes, uint8_t *unused_io, int64_t unused0, int64_t unused1);

int64_t ref_csr_validate(uint8_t *graph, uint8_t *out, int64_t buf_len, int64_t unused);
int64_t ref_csr_bfs_checkfree(uint8_t *graph, uint8_t *work, int64_t src, int64_t unused);
int64_t ref_csr_bfs_checked(uint8_t *graph, uint8_t *work, int64_t src, int64_t buf_len);

#endif /* REF_GOOSE_KERNELS_H */

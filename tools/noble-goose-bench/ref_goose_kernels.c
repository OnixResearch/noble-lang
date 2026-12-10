/*
 * ref_goose_kernels.c — Apples-to-apples C99 baseline implementations for
 * Wave 15 Goose-Inspired Flat-Data & `checkfree` Benchmarks.
 *
 * Compiled twice per run by `noble-goose-bench`:
 *   1. `clang -std=c99 -O2 -fPIC -shared -Wall -Wextra -Werror`
 *   2. `NIX_ENFORCE_NO_NATIVE=0 clang -std=c99 -O3 -march=native -fPIC -shared -Wall -Wextra -Werror`
 *
 * Strictly outside Noble's Trusted Computing Base (TCB).
 */
#define _GNU_SOURCE
#include <malloc.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#include "ref_goose_kernels.h"

static inline uint32_t load_u32_le(const uint8_t *p, size_t off) {
    uint32_t v;
    memcpy(&v, p + off, sizeof(v));
    return v;
}

static inline void store_u32_le(uint8_t *p, size_t off, uint32_t v) {
    memcpy(p + off, &v, sizeof(v));
}

static inline void store_u64_le(uint8_t *p, size_t off, uint64_t v) {
    memcpy(p + off, &v, sizeof(v));
}

/* ============================================================================
 * Workload A: records_var (10,000 mixed Dot 1B / Circle 9B / Rect 17B records)
 * ============================================================================ */

int64_t ref_records_var_packed(uint8_t *stream, uint8_t *out, int64_t count, int64_t stream_len) {
    if (count < 0 || stream_len < 0 || (uint64_t)stream_len > GOOSE_RECORDS_STREAM_CAP) {
        store_u64_le(out, 0u, 0u);
        store_u64_le(out, 8u, 0u);
        return -22;
    }
    size_t pos = 0u;
    size_t slen = (size_t)stream_len;
    uint64_t acc = 0u;

    for (int64_t i = 0; i < count; i++) {
        if (pos >= slen) {
            store_u64_le(out, 0u, 0u);
            store_u64_le(out, 8u, 0u);
            return -22;
        }
        uint8_t tag = stream[pos];
        if (tag == GOOSE_REC_TAG_DOT) {
            acc += 1u;
            pos += 1u;
        } else if (tag == GOOSE_REC_TAG_CIRCLE) {
            if (pos + 9u > slen) {
                store_u64_le(out, 0u, 0u);
                store_u64_le(out, 8u, 0u);
                return -22;
            }
            uint64_t x = (uint64_t)load_u32_le(stream, pos + 1u);
            uint64_t r = (uint64_t)load_u32_le(stream, pos + 5u);
            acc += x + r * r;
            pos += 9u;
        } else if (tag == GOOSE_REC_TAG_RECT) {
            if (pos + 17u > slen) {
                store_u64_le(out, 0u, 0u);
                store_u64_le(out, 8u, 0u);
                return -22;
            }
            uint64_t x = (uint64_t)load_u32_le(stream, pos + 1u);
            uint64_t y = (uint64_t)load_u32_le(stream, pos + 5u);
            uint64_t w = (uint64_t)load_u32_le(stream, pos + 9u);
            uint64_t h = (uint64_t)load_u32_le(stream, pos + 13u);
            acc += (x ^ y) + w * h;
            pos += 17u;
        } else {
            store_u64_le(out, 0u, 0u);
            store_u64_le(out, 8u, 0u);
            return -22;
        }
    }

    if (pos != slen) {
        store_u64_le(out, 0u, 0u);
        store_u64_le(out, 8u, 0u);
        return -22;
    }

    store_u64_le(out, 0u, acc);
    store_u64_le(out, 8u, (uint64_t)pos);
    return 0;
}

int64_t ref_records_var_padded(uint8_t *padded_arr, uint8_t *out, int64_t count, int64_t arr_bytes) {
    if (count < 0 || arr_bytes < 0 || (uint64_t)count * sizeof(PaddedRecord24) > (uint64_t)arr_bytes) {
        store_u64_le(out, 0u, 0u);
        store_u64_le(out, 8u, 0u);
        return -22;
    }
    const PaddedRecord24 *recs = (const PaddedRecord24 *)padded_arr;
    uint64_t acc = 0u;
    for (int64_t i = 0; i < count; i++) {
        uint32_t tag = recs[i].tag;
        if (tag == GOOSE_REC_TAG_DOT) {
            acc += 1u;
        } else if (tag == GOOSE_REC_TAG_CIRCLE) {
            uint64_t x = recs[i].a;
            uint64_t r = recs[i].b;
            acc += x + r * r;
        } else if (tag == GOOSE_REC_TAG_RECT) {
            uint64_t x = recs[i].a;
            uint64_t y = recs[i].b;
            uint64_t w = recs[i].c;
            uint64_t h = recs[i].d;
            acc += (x ^ y) + w * h;
        } else {
            store_u64_le(out, 0u, 0u);
            store_u64_le(out, 8u, 0u);
            return -22;
        }
    }
    store_u64_le(out, 0u, acc);
    store_u64_le(out, 8u, (uint64_t)count * sizeof(PaddedRecord24));
    return 0;
}

int64_t ref_records_var_heap(uint8_t *ptrs_buf, uint8_t *out, int64_t count, int64_t unused) {
    (void)unused;
    if (count < 0) {
        store_u64_le(out, 0u, 0u);
        store_u64_le(out, 8u, 0u);
        return -22;
    }
    void *const *ptrs = (void *const *)ptrs_buf;
    uint64_t acc = 0u;
    for (int64_t i = 0; i < count; i++) {
        const uint8_t *p = (const uint8_t *)ptrs[i];
        if (!p) {
            store_u64_le(out, 0u, 0u);
            store_u64_le(out, 8u, 0u);
            return -22;
        }
        uint8_t tag = *p;
        if (tag == GOOSE_REC_TAG_DOT) {
            acc += 1u;
        } else if (tag == GOOSE_REC_TAG_CIRCLE) {
            const HeapCircle *c = (const HeapCircle *)p;
            uint64_t x = c->x;
            uint64_t r = c->r;
            acc += x + r * r;
        } else if (tag == GOOSE_REC_TAG_RECT) {
            const HeapRect *r = (const HeapRect *)p;
            uint64_t x = r->x;
            uint64_t y = r->y;
            uint64_t w = r->w;
            uint64_t h = r->h;
            acc += (x ^ y) + w * h;
        } else {
            store_u64_le(out, 0u, 0u);
            store_u64_le(out, 8u, 0u);
            return -22;
        }
    }
    store_u64_le(out, 0u, acc);
    store_u64_le(out, 8u, (uint64_t)count);
    return 0;
}

/* ============================================================================
 * Workload B: relptr_bst (12-byte position-independent relative-link pool)
 *             vs idiomatic 24-byte malloc pointer BST
 * ============================================================================ */

static uint32_t bst_pool_fnv_checksum(const uint8_t *pool, uint32_t node_count) {
    uint32_t h = 0x811c9dc5u;
    uint32_t w0 = load_u32_le(pool, 0u);
    uint32_t w1 = load_u32_le(pool, 4u);
    uint32_t w2 = load_u32_le(pool, 8u);
    h = (h ^ w0) * 0x01000193u;
    h = (h ^ w1) * 0x01000193u;
    h = (h ^ w2) * 0x01000193u;
    uint32_t node_words = node_count * 3u;
    for (uint32_t i = 0; i < node_words; i++) {
        uint32_t w = load_u32_le(pool, 16u + (size_t)i * 4u);
        h = (h ^ w) * 0x01000193u;
    }
    return h;
}

static int validate_relptr_pool(const uint8_t *pool, int64_t buf_len, uint32_t *out_count) {
    if (buf_len < 16 || buf_len > (int64_t)GOOSE_BST_POOL_CAP) {
        return 0;
    }
    uint32_t magic = load_u32_le(pool, 0u);
    uint32_t meta = load_u32_le(pool, 4u);
    uint32_t root_rel = load_u32_le(pool, 8u);
    uint32_t cksum = load_u32_le(pool, 12u);

    uint32_t n_cnt = meta & 0xFFFFu;
    uint32_t m_dep = meta >> 16u;
    if (magic != GOOSE_BST_MAGIC || root_rel != 16u) {
        return 0;
    }
    if (n_cnt < 1u || n_cnt > GOOSE_BST_NODE_COUNT || m_dep < 1u || m_dep > n_cnt) {
        return 0;
    }
    uint32_t exp_len = 16u + n_cnt * 12u;
    if ((int64_t)exp_len > buf_len) {
        return 0;
    }
    if (bst_pool_fnv_checksum(pool, n_cnt) != cksum) {
        return 0;
    }

    for (uint32_t i = 0; i < n_cnt; i++) {
        uint32_t noff = 16u + i * 12u;
        uint32_t nkey = load_u32_le(pool, noff);
        uint32_t lrel = load_u32_le(pool, noff + 4u);
        uint32_t rrel = load_u32_le(pool, noff + 8u);
        if (lrel != 0u) {
            if (lrel < 12u || (lrel % 12u) != 0u || lrel >= exp_len - noff) {
                return 0;
            }
            uint32_t lk = load_u32_le(pool, (size_t)noff + (size_t)lrel);
            if (!(lk < nkey)) {
                return 0;
            }
        }
        if (rrel != 0u) {
            if (rrel < 12u || (rrel % 12u) != 0u || rrel >= exp_len - noff) {
                return 0;
            }
            uint32_t rk = load_u32_le(pool, (size_t)noff + (size_t)rrel);
            if (!(rk > nkey)) {
                return 0;
            }
        }
    }

    if (out_count) {
        *out_count = n_cnt;
    }
    return 1;
}

int64_t ref_relptr_bst_exec(uint8_t *pool, uint8_t *io, int64_t op, int64_t count) {
    if (op == GOOSE_BST_OP_INSERT) {
        if (count < 1 || count > (int64_t)GOOSE_BST_NODE_COUNT) {
            return -22;
        }
        uint32_t n = (uint32_t)count;
        uint32_t k0 = load_u32_le(io, 0u);
        store_u32_le(pool, 16u, k0);
        store_u32_le(pool, 20u, 0u);
        store_u32_le(pool, 24u, 0u);

        uint32_t max_depth = 1u;
        for (uint32_t ni = 1u; ni < n; ni++) {
            uint32_t new_key = load_u32_le(io, (size_t)ni * 4u);
            uint32_t new_off = 16u + ni * 12u;
            store_u32_le(pool, new_off, new_key);
            store_u32_le(pool, new_off + 4u, 0u);
            store_u32_le(pool, new_off + 8u, 0u);

            uint32_t cur = 16u;
            uint32_t depth = 1u;
            for (;;) {
                uint32_t ck = load_u32_le(pool, cur);
                if (new_key == ck) {
                    return -22;
                }
                if (new_key < ck) {
                    uint32_t rel = load_u32_le(pool, cur + 4u);
                    if (rel == 0u) {
                        store_u32_le(pool, cur + 4u, new_off - cur);
                        depth++;
                        break;
                    }
                    cur += rel;
                    depth++;
                } else {
                    uint32_t rel = load_u32_le(pool, cur + 8u);
                    if (rel == 0u) {
                        store_u32_le(pool, cur + 8u, new_off - cur);
                        depth++;
                        break;
                    }
                    cur += rel;
                    depth++;
                }
            }
            if (depth > max_depth) {
                max_depth = depth;
            }
        }

        uint32_t meta = n | (max_depth << 16u);
        store_u32_le(pool, 0u, GOOSE_BST_MAGIC);
        store_u32_le(pool, 4u, meta);
        store_u32_le(pool, 8u, 16u);
        uint32_t h = bst_pool_fnv_checksum(pool, n);
        store_u32_le(pool, 12u, h);
        return (int64_t)(16u + n * 12u);
    }

    if (op == GOOSE_BST_OP_FROM_BYTES) {
        return validate_relptr_pool(pool, count, NULL) ? 0 : -22;
    }

    if (op == GOOSE_BST_OP_LOOKUP) {
        if (count < 1 || count > (int64_t)GOOSE_BST_QUERY_COUNT) {
            return -22;
        }
        uint32_t root_rel = load_u32_le(pool, 8u);
        uint64_t hits = 0u;
        uint64_t acc = 0u;
        for (int64_t qi = 0; qi < count; qi++) {
            uint32_t target = load_u32_le(io, (size_t)qi * 4u);
            uint32_t cur = root_rel;
            for (;;) {
                uint32_t qk = load_u32_le(pool, cur);
                if (target == qk) {
                    hits++;
                    acc += ((uint64_t)target ^ (uint64_t)(qi + 1));
                    break;
                }
                uint32_t rel = (target < qk)
                    ? load_u32_le(pool, cur + 4u)
                    : load_u32_le(pool, cur + 8u);
                if (rel == 0u) {
                    break;
                }
                cur += rel;
            }
        }
        store_u64_le(io, GOOSE_BST_IO_ACC_OFF, acc);
        store_u64_le(io, GOOSE_BST_IO_HITS_OFF, hits);
        return (int64_t)hits;
    }

    return -22;
}

static void free_ptr_bst_nodes(PtrBstNode *node) {
    if (!node) return;
    free_ptr_bst_nodes(node->left);
    free_ptr_bst_nodes(node->right);
    free(node);
}

int64_t ref_ptr_bst_destroy(uint8_t *handle_bytes, uint8_t *unused_io, int64_t unused0, int64_t unused1) {
    (void)unused_io;
    (void)unused0;
    (void)unused1;
    PtrBstHandle *h = (PtrBstHandle *)handle_bytes;
    free_ptr_bst_nodes(h->root);
    memset(h, 0, sizeof(*h));
    return 0;
}

int64_t ref_ptr_bst_insert(uint8_t *handle_bytes, uint8_t *io, int64_t count, int64_t unused) {
    (void)unused;
    if (count < 1 || count > (int64_t)GOOSE_BST_NODE_COUNT) {
        return -22;
    }
    PtrBstHandle *h = (PtrBstHandle *)handle_bytes;
    memset(h, 0, sizeof(*h));

    uint32_t n = (uint32_t)count;
    PtrBstNode *root = (PtrBstNode *)malloc(sizeof(PtrBstNode));
    if (!root) return -12;
    root->key = load_u32_le(io, 0u);
    root->pad = 0u;
    root->left = NULL;
    root->right = NULL;

    uint64_t usable_sum = (uint64_t)malloc_usable_size(root);
    uint64_t chunk_sum = usable_sum + sizeof(size_t);

    for (uint32_t ni = 1u; ni < n; ni++) {
        uint32_t key = load_u32_le(io, (size_t)ni * 4u);
        PtrBstNode *node = (PtrBstNode *)malloc(sizeof(PtrBstNode));
        if (!node) {
            free_ptr_bst_nodes(root);
            return -12;
        }
        node->key = key;
        node->pad = 0u;
        node->left = NULL;
        node->right = NULL;
        size_t u = malloc_usable_size(node);
        usable_sum += (uint64_t)u;
        chunk_sum += (uint64_t)u + sizeof(size_t);

        PtrBstNode *cur = root;
        for (;;) {
            if (key == cur->key) {
                free(node);
                free_ptr_bst_nodes(root);
                return -22;
            }
            if (key < cur->key) {
                if (!cur->left) {
                    cur->left = node;
                    break;
                }
                cur = cur->left;
            } else {
                if (!cur->right) {
                    cur->right = node;
                    break;
                }
                cur = cur->right;
            }
        }
    }

    h->root = root;
    h->node_count = n;
    h->logical_bytes = (uint64_t)n * sizeof(PtrBstNode);
    h->alloc_usable_bytes = usable_sum;
    h->alloc_chunk_bytes = chunk_sum;
    return (int64_t)h->logical_bytes;
}

int64_t ref_ptr_bst_from_bytes(uint8_t *handle_bytes, uint8_t *pool, int64_t buf_len, int64_t unused) {
    (void)unused;
    PtrBstHandle *h = (PtrBstHandle *)handle_bytes;
    memset(h, 0, sizeof(*h));

    uint32_t n_cnt = 0u;
    if (!validate_relptr_pool(pool, buf_len, &n_cnt)) {
        return -22;
    }

    /* Pointer BST cannot be used zero-copy: must allocate and link every node on heap. */
    PtrBstNode *nodes[GOOSE_BST_NODE_COUNT];
    uint64_t usable_sum = 0u;
    uint64_t chunk_sum = 0u;
    for (uint32_t i = 0; i < n_cnt; i++) {
        PtrBstNode *nd = (PtrBstNode *)malloc(sizeof(PtrBstNode));
        if (!nd) {
            for (uint32_t j = 0; j < i; j++) free(nodes[j]);
            return -12;
        }
        nd->key = load_u32_le(pool, 16u + (size_t)i * 12u);
        nd->pad = 0u;
        nd->left = NULL;
        nd->right = NULL;
        size_t u = malloc_usable_size(nd);
        usable_sum += (uint64_t)u;
        chunk_sum += (uint64_t)u + sizeof(size_t);
        nodes[i] = nd;
    }
    for (uint32_t i = 0; i < n_cnt; i++) {
        uint32_t noff = 16u + i * 12u;
        uint32_t lrel = load_u32_le(pool, noff + 4u);
        uint32_t rrel = load_u32_le(pool, noff + 8u);
        if (lrel != 0u) {
            uint32_t li = (noff + lrel - 16u) / 12u;
            nodes[i]->left = nodes[li];
        }
        if (rrel != 0u) {
            uint32_t ri = (noff + rrel - 16u) / 12u;
            nodes[i]->right = nodes[ri];
        }
    }

    h->root = nodes[0];
    h->node_count = n_cnt;
    h->logical_bytes = (uint64_t)n_cnt * sizeof(PtrBstNode);
    h->alloc_usable_bytes = usable_sum;
    h->alloc_chunk_bytes = chunk_sum;
    return 0;
}

int64_t ref_ptr_bst_lookup(uint8_t *handle_bytes, uint8_t *io, int64_t count, int64_t unused) {
    (void)unused;
    if (count < 1 || count > (int64_t)GOOSE_BST_QUERY_COUNT) {
        return -22;
    }
    const PtrBstHandle *h = (const PtrBstHandle *)handle_bytes;
    const PtrBstNode *root = h->root;
    if (!root) {
        return -22;
    }
    uint64_t hits = 0u;
    uint64_t acc = 0u;
    for (int64_t qi = 0; qi < count; qi++) {
        uint32_t target = load_u32_le(io, (size_t)qi * 4u);
        const PtrBstNode *cur = root;
        while (cur != NULL) {
            uint32_t qk = cur->key;
            if (target == qk) {
                hits++;
                acc += ((uint64_t)target ^ (uint64_t)(qi + 1));
                break;
            }
            cur = (target < qk) ? cur->left : cur->right;
        }
    }
    store_u64_le(io, GOOSE_BST_IO_ACC_OFF, acc);
    store_u64_le(io, GOOSE_BST_IO_HITS_OFF, hits);
    return (int64_t)hits;
}

/* ============================================================================
 * Workload C: csr_bfs (1,024-node / 4,096-edge CSR graph BFS: checkfree vs checked)
 * ============================================================================ */

int64_t ref_csr_validate(uint8_t *graph, uint8_t *out, int64_t buf_len, int64_t unused) {
    (void)unused;
    if (buf_len < 16 || buf_len > (int64_t)GOOSE_CSR_BUF_CAP) {
        store_u64_le(out, 0u, 0u);
        return -22;
    }
    uint32_t n = load_u32_le(graph, 0u);
    uint32_t m = load_u32_le(graph, 4u);
    uint32_t mg = load_u32_le(graph, 8u);
    uint32_t fl = load_u32_le(graph, 12u);
    if (mg != GOOSE_CSR_MAGIC || fl != 0u || n < 1u || n > GOOSE_CSR_NUM_NODES || m > GOOSE_CSR_NUM_EDGES) {
        store_u64_le(out, 0u, 0u);
        return -22;
    }
    size_t col_off = 16u + (size_t)(n + 1u) * 4u;
    size_t total_bytes = col_off + (size_t)m * 4u;
    if ((int64_t)total_bytes > buf_len) {
        store_u64_le(out, 0u, 0u);
        return -22;
    }

    uint32_t prev = load_u32_le(graph, 16u);
    if (prev != 0u) {
        store_u64_le(out, 0u, 0u);
        return -22;
    }
    for (uint32_t v = 0; v < n; v++) {
        uint32_t cur = load_u32_le(graph, 16u + (size_t)(v + 1u) * 4u);
        if (cur < prev || cur > m) {
            store_u64_le(out, 0u, 0u);
            return -22;
        }
        prev = cur;
    }
    if (prev != m) {
        store_u64_le(out, 0u, 0u);
        return -22;
    }
    for (uint32_t e = 0; e < m; e++) {
        uint32_t dst = load_u32_le(graph, col_off + (size_t)e * 4u);
        if (dst >= n) {
            store_u64_le(out, 0u, 0u);
            return -22;
        }
    }

    store_u64_le(out, 0u, (uint64_t)total_bytes);
    return 0;
}

int64_t ref_csr_bfs_checkfree(uint8_t *graph, uint8_t *work, int64_t src, int64_t unused) {
    (void)unused;
    uint32_t n = load_u32_le(graph, 0u);
    if (src < 0 || (uint64_t)src >= (uint64_t)n) {
        return -22;
    }

    const uint32_t *row_ptr = (const uint32_t *)(graph + 16u);
    const uint32_t *col_idx = (const uint32_t *)(graph + 16u + (size_t)(n + 1u) * 4u);
    uint32_t *dist = (uint32_t *)work;
    uint32_t *queue = (uint32_t *)(work + 4096u);

    for (uint32_t i = 0; i < n; i++) {
        dist[i] = GOOSE_CSR_UNVISITED;
    }
    dist[src] = 0u;
    queue[0] = (uint32_t)src;

    uint32_t qhead = 0u;
    uint32_t qtail = 1u;
    while (qhead < qtail) {
        uint32_t u = queue[qhead++];
        uint32_t du1 = dist[u] + 1u;
        uint32_t rstart = row_ptr[u];
        uint32_t rend = row_ptr[u + 1u];
        for (uint32_t e = rstart; e < rend; e++) {
            uint32_t v = col_idx[e];
            if (dist[v] == GOOSE_CSR_UNVISITED) {
                dist[v] = du1;
                queue[qtail++] = v;
            }
        }
    }

    uint64_t acc = 0u;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t d = dist[i];
        if (d != GOOSE_CSR_UNVISITED) {
            acc += (uint64_t)d * (uint64_t)(i + 1u);
        }
    }
    return (int64_t)acc;
}

int64_t ref_csr_bfs_checked(uint8_t *graph, uint8_t *work, int64_t src, int64_t buf_len) {
    if (buf_len < 16 || buf_len > (int64_t)GOOSE_CSR_BUF_CAP) {
        return -22;
    }
    uint32_t n = load_u32_le(graph, 0u);
    uint32_t m = load_u32_le(graph, 4u);
    uint32_t mg = load_u32_le(graph, 8u);
    uint32_t fl = load_u32_le(graph, 12u);
    if (mg != GOOSE_CSR_MAGIC || fl != 0u || n < 1u || n > GOOSE_CSR_NUM_NODES ||
        m > GOOSE_CSR_NUM_EDGES || src < 0 || (uint64_t)src >= (uint64_t)n) {
        return -22;
    }
    size_t col_off = 16u + (size_t)(n + 1u) * 4u;
    size_t total_bytes = col_off + (size_t)m * 4u;
    if ((int64_t)total_bytes > buf_len) {
        return -22;
    }

    uint32_t *dist = (uint32_t *)work;
    uint32_t *queue = (uint32_t *)(work + 4096u);
    for (uint32_t i = 0; i < n; i++) {
        dist[i] = GOOSE_CSR_UNVISITED;
    }
    dist[src] = 0u;
    queue[0] = (uint32_t)src;

    uint32_t qhead = 0u;
    uint32_t qtail = 1u;
    for (uint32_t step = 0; step < n; step++) {
        if (qhead >= qtail) {
            break;
        }
        if (qhead >= n) {
            return -22;
        }
        uint32_t u = queue[qhead++];
        if (u >= n) {
            return -22;
        }
        uint32_t du1 = dist[u] + 1u;
        uint32_t rstart = load_u32_le(graph, 16u + (size_t)u * 4u);
        uint32_t rend = load_u32_le(graph, 16u + (size_t)(u + 1u) * 4u);
        if (rstart > rend || rend > m) {
            return -22;
        }
        for (uint32_t e = rstart; e < rend; e++) {
            if (e >= m) {
                return -22;
            }
            size_t eoff = col_off + (size_t)e * 4u;
            if ((int64_t)(eoff + 4u) > buf_len) {
                return -22;
            }
            uint32_t v = load_u32_le(graph, eoff);
            if (v >= n) {
                return -22;
            }
            if (dist[v] == GOOSE_CSR_UNVISITED) {
                if (qtail >= n) {
                    return -22;
                }
                dist[v] = du1;
                queue[qtail++] = v;
            }
        }
    }

    uint64_t acc = 0u;
    for (uint32_t i = 0; i < n; i++) {
        uint32_t d = dist[i];
        if (d != GOOSE_CSR_UNVISITED) {
            acc += (uint64_t)d * (uint64_t)(i + 1u);
        }
    }
    return (int64_t)acc;
}

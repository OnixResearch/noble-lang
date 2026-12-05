//! Bare-Metal VirtIO 1.0 Modern PCI MMIO Block Driver (`blk:`) &
//! Crash-Safe Content-Addressed BLAKE3 Filesystem (`fs:`) for Noble OS (`OS-2` Part B).
//!
//! Exports [`NOBLE_BLK_H`] and [`NOBLE_BLK_C`] as freestanding zero-libc C11 sources
//! compiled exclusively under `-DNOBLE_OS_MODE` (keeping standard 2/4/6/7/9-kernel
//! `build-pvh-unikernel` builds 100% byte-identical).
//!
//! Layout matches Verus `crates/noble-pcc-core/src/ca_fs.rs`:
//! - Block 0 (4 KiB, sectors 0..7): `NOBLCAFS` superblock (`magic`, `version=1`,
//!   `total_blocks`, `data_start_block=8`, `next_free_block`, `entry_count`,
//!   `dir_blake3[32]`, `sb_blake3[32]`).
//! - Blocks 1..7 (28 KiB, sectors 8..63): directory of `64` entries (`active`,
//!   `name_len`, `name[48]`, `start_block`, `block_count`, `byte_len`,
//!   `content_blake3[32]`).
//! - Blocks `8..total_blocks-1`: append-only 4 KiB content-addressed file data blocks.

/// Freestanding C11 integration header (`unikernel_blk.h`).
pub const NOBLE_BLK_H: &str = r#"#ifndef NOBLE_UNIKERNEL_BLK_H
#define NOBLE_UNIKERNEL_BLK_H

#include <stdint.h>
#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

#define NOBLE_BLK_SECTOR_SIZE        512u
#define NOBLE_CAFS_MAGIC             0x4E4F424C43414653ULL /* "NOBLCAFS" */
#define NOBLE_CAFS_VERSION           1u
#define NOBLE_CAFS_BLOCK_SIZE        4096u
#define NOBLE_CAFS_DATA_START_BLOCK  8ULL
#define NOBLE_CAFS_MAX_ENTRIES       64u
#define NOBLE_CAFS_MAX_NAME_LEN      47u
#define NOBLE_CAFS_MAX_FILE_BYTES    16384u
#define NOBLE_CAFS_DIR_BLOCKS        7u
#define NOBLE_CAFS_DIR_BYTES         (NOBLE_CAFS_DIR_BLOCKS * NOBLE_CAFS_BLOCK_SIZE)

#define NOBLE_FS_ERR_NOT_MOUNTED     (-1)
#define NOBLE_FS_ERR_INVALID_ARG     (-2)
#define NOBLE_FS_ERR_NOT_FOUND       (-3)
#define NOBLE_FS_ERR_NO_SPACE        (-4)
#define NOBLE_FS_ERR_DIR_FULL        (-5)
#define NOBLE_FS_ERR_IO              (-6)
#define NOBLE_FS_ERR_CORRUPT         (-10)

typedef void (*noble_blk_log_fn)(const char *msg);
typedef int  (*noble_blk_mmio_map_fn)(uint64_t phys_addr, size_t len);
typedef void (*noble_blk_blake3_fn)(const uint8_t *data, size_t len, uint8_t out32[32]);

typedef struct {
    uint32_t ready;
    uint32_t _pad;
    uint64_t sectors;
    uint64_t reads;
    uint64_t writes;
    uint64_t errors;
} noble_blk_stats_t;

typedef struct {
    uint32_t mounted;
    uint32_t corrupt;
    uint32_t entry_count;
    uint32_t _pad;
    uint64_t total_blocks;
    uint64_t next_free_block;
} noble_fs_stats_t;

typedef struct {
    uint32_t active;
    uint32_t name_len;
    char     name[48];
    uint64_t start_block;
    uint64_t block_count;
    uint64_t byte_len;
    uint8_t  content_blake3[32];
} noble_fs_dirent_info_t;

/* Callback registration (called by unikernel.c before noble_blk_init / noble_fs_init) */
void noble_blk_register_mmio_map_cb(noble_blk_mmio_map_fn map_fn);
void noble_blk_register_blake3_fn(noble_blk_blake3_fn hash_fn);

/* VirtIO 1.0 Modern PCI MMIO Block Driver (`blk:`) */
int  noble_blk_init(noble_blk_log_fn log_fn);
int  noble_blk_read_sector(uint64_t lba, uint8_t *buf512);
int  noble_blk_write_sector(uint64_t lba, const uint8_t *buf512);
int  noble_blk_read_block_4k(uint64_t block_idx, uint8_t *buf4096);
int  noble_blk_write_block_4k(uint64_t block_idx, const uint8_t *buf4096);
void noble_blk_get_stats(noble_blk_stats_t *out);

/* Crash-Safe Content-Addressed BLAKE3 Filesystem (`fs:`) */
int     noble_fs_init(void);
int     noble_fs_mkfs(void);
int64_t noble_fs_write(const char *name, const uint8_t *data, size_t len, uint8_t out_blake3[32]);
int64_t noble_fs_read(
    const char *name,
    uint8_t *out_buf,
    size_t max_len,
    size_t *out_len,
    uint8_t out_blake3[32]);
void    noble_fs_get_stats(noble_fs_stats_t *out);
int     noble_fs_get_entry(uint32_t idx, noble_fs_dirent_info_t *out);
void    noble_fs_get_last_write_blake3(uint8_t out32[32]);

#ifdef NOBLE_BLK_HOST_TEST
typedef int (*noble_blk_host_io_fn)(uint64_t lba, uint8_t *buf512, int is_write);
void noble_blk_host_attach_mock(uint64_t sectors, noble_blk_host_io_fn io_fn);
#endif

#ifdef __cplusplus
}
#endif

#endif /* NOBLE_UNIKERNEL_BLK_H */
"#;

/// Freestanding zero-libc C11 implementation (`unikernel_blk.c`).
pub const NOBLE_BLK_C: &str = r##"#include "unikernel_blk.h"

#if defined(__clang__)
#define NOBLE_BLK_NO_BUILTIN __attribute__((no_builtin("memcpy", "memset", "memmove", "memcmp")))
#else
#define NOBLE_BLK_NO_BUILTIN
#endif

/* ============================================================================
 * Freestanding Memory & String Helpers (zero libc dependencies)
 * ============================================================================ */
static NOBLE_BLK_NO_BUILTIN void blk_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0u; i < n; i++) {
        d[i] = s[i];
        __asm__ __volatile__("" ::: "memory");
    }
}

static NOBLE_BLK_NO_BUILTIN void blk_memset(void *dst, uint8_t val, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    for (size_t i = 0u; i < n; i++) {
        d[i] = val;
        __asm__ __volatile__("" ::: "memory");
    }
}

static size_t blk_strlen(const char *s) {
    size_t n = 0u;
    if (s == NULL) {
        return 0u;
    }
    while (s[n] != '\0') {
        n++;
    }
    return n;
}

static int blk_ct_eq32(const uint8_t a[32], const uint8_t b[32]) {
    uint8_t diff = 0u;
    for (size_t i = 0u; i < 32u; i++) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    return diff == 0u;
}

/* ============================================================================
 * x86-64 Port I/O & Hardware Memory Fences
 * ============================================================================ */
#if defined(__x86_64__) || defined(__i386__)
static inline void blk_outl(uint16_t port, uint32_t val) {
    __asm__ __volatile__("outl %0, %1" : : "a"(val), "Nd"(port) : "memory");
}

static inline uint32_t blk_inl(uint16_t port) {
    uint32_t val = 0u;
    __asm__ __volatile__("inl %1, %0" : "=a"(val) : "Nd"(port) : "memory");
    return val;
}

static inline void blk_mfence(void) {
    __asm__ __volatile__("mfence" ::: "memory");
}

static inline void blk_sfence(void) {
    __asm__ __volatile__("sfence" ::: "memory");
}

static inline void blk_lfence(void) {
    __asm__ __volatile__("lfence" ::: "memory");
}

static inline void blk_pause(void) {
    __asm__ __volatile__("pause" ::: "memory");
}
#else
static inline void blk_outl(uint16_t port, uint32_t val) { (void)port; (void)val; }
static inline uint32_t blk_inl(uint16_t port) { (void)port; return 0u; }
static inline void blk_mfence(void) { __asm__ __volatile__("" ::: "memory"); }
static inline void blk_sfence(void) { __asm__ __volatile__("" ::: "memory"); }
static inline void blk_lfence(void) { __asm__ __volatile__("" ::: "memory"); }
static inline void blk_pause(void)  { __asm__ __volatile__("" ::: "memory"); }
#endif

/* ============================================================================
 * PCI Config Space (0xCF8 / 0xCFC) & VirtIO 1.0 Modern MMIO Structures
 * ============================================================================ */
#define BLK_PCI_CFG_ADDR            0x0CF8u
#define BLK_PCI_CFG_DATA            0x0CFCu

#define BLK_VIRTIO_VENDOR           0x1AF4u
#define BLK_VIRTIO_DEV_LEGACY       0x1001u
#define BLK_VIRTIO_DEV_MODERN       0x1042u

#define BLK_PCI_CAP_ID_VNDR         0x09u
#define BLK_VIRTIO_CAP_COMMON_CFG   1u
#define BLK_VIRTIO_CAP_NOTIFY_CFG   2u
#define BLK_VIRTIO_CAP_ISR_CFG      3u
#define BLK_VIRTIO_CAP_DEVICE_CFG   4u

#define BLK_VIRTIO_STATUS_ACK       0x01u
#define BLK_VIRTIO_STATUS_DRIVER    0x02u
#define BLK_VIRTIO_STATUS_DRIVER_OK 0x04u
#define BLK_VIRTIO_STATUS_FEAT_OK   0x08u
#define BLK_VIRTIO_STATUS_FAILED    0x80u

#define BLK_VIRTIO_F_VERSION_1_W1   (1u << 0) /* feature bit 32 */
#define BLK_VIRTIO_MSI_NO_VECTOR    0xFFFFu

#define BLK_VRING_DESC_F_NEXT       0x0001u
#define BLK_VRING_DESC_F_WRITE      0x0002u
#define BLK_VRING_AVAIL_F_NO_INT    0x0001u

#define BLK_VIRTIO_T_IN             0u
#define BLK_VIRTIO_T_OUT            1u
#define BLK_VIRTIO_S_OK             0u

#define BLK_QSIZE                   64u
#define BLK_POLL_TIMEOUT_SPINS      50000000u

typedef struct __attribute__((packed)) {
    uint32_t device_feature_select; /* 0x00 */
    uint32_t device_feature;        /* 0x04 */
    uint32_t driver_feature_select; /* 0x08 */
    uint32_t driver_feature;        /* 0x0C */
    uint16_t msix_config;           /* 0x10 */
    uint16_t num_queues;            /* 0x12 */
    uint8_t  device_status;         /* 0x14 */
    uint8_t  config_generation;     /* 0x15 */
    uint16_t queue_select;          /* 0x16 */
    uint16_t queue_size;            /* 0x18 */
    uint16_t queue_msix_vector;     /* 0x1A */
    uint16_t queue_enable;          /* 0x1C */
    uint16_t queue_notify_off;      /* 0x1E */
    uint32_t queue_desc_lo;         /* 0x20 */
    uint32_t queue_desc_hi;         /* 0x24 */
    uint32_t queue_driver_lo;       /* 0x28 */
    uint32_t queue_driver_hi;       /* 0x2C */
    uint32_t queue_device_lo;       /* 0x30 */
    uint32_t queue_device_hi;       /* 0x34 */
} blk_virtio_common_cfg_t;

typedef struct __attribute__((packed)) {
    uint64_t addr;
    uint32_t len;
    uint16_t flags;
    uint16_t next;
} blk_virtq_desc_t;

typedef struct __attribute__((packed)) {
    uint16_t flags;
    uint16_t idx;
    uint16_t ring[BLK_QSIZE];
    uint16_t used_event;
} blk_virtq_avail_t;

typedef struct __attribute__((packed)) {
    uint32_t id;
    uint32_t len;
} blk_virtq_used_elem_t;

typedef struct __attribute__((packed)) {
    uint16_t              flags;
    uint16_t              idx;
    blk_virtq_used_elem_t ring[BLK_QSIZE];
    uint16_t              avail_event;
} blk_virtq_used_t;

typedef struct __attribute__((packed)) {
    uint32_t type;
    uint32_t reserved;
    uint64_t sector;
} blk_virtio_req_hdr_t;

typedef char blk_assert_common_sz[(sizeof(blk_virtio_common_cfg_t) == 56u) ? 1 : -1];
typedef char blk_assert_req_hdr_sz[(sizeof(blk_virtio_req_hdr_t) == 16u) ? 1 : -1];
typedef char blk_assert_desc_sz[(sizeof(blk_virtq_desc_t) == 16u) ? 1 : -1];

/* Static 4 KiB-aligned split virtqueue rings & DMA bounce buffers in .bss */
static blk_virtq_desc_t     g_blk_desc[BLK_QSIZE] __attribute__((aligned(4096)));
static blk_virtq_avail_t    g_blk_avail           __attribute__((aligned(4096)));
static blk_virtq_used_t     g_blk_used            __attribute__((aligned(4096)));
static blk_virtio_req_hdr_t g_blk_req_hdr         __attribute__((aligned(64)));
static uint8_t              g_blk_bounce[512]     __attribute__((aligned(512)));
static volatile uint8_t     g_blk_req_status      __attribute__((aligned(64)));
static uint8_t              g_blk_owner[BLK_QSIZE]; /* 0 = CPU-owned, 1 = Device-owned */

static volatile uint16_t   *g_blk_notify_mmio     = NULL;
static uint16_t             g_blk_qsz             = 0u;
static uint16_t             g_blk_avail_idx       = 0u;
static uint16_t             g_blk_last_used_idx   = 0u;

static uint32_t             g_blk_ready           = 0u;
static uint64_t             g_blk_sectors         = 0ULL;
static uint64_t             g_blk_reads           = 0ULL;
static uint64_t             g_blk_writes          = 0ULL;
static uint64_t             g_blk_errors          = 0ULL;

static noble_blk_mmio_map_fn g_blk_mmio_map_cb    = NULL;
static noble_blk_blake3_fn   g_blk_blake3_fn      = NULL;

#ifdef NOBLE_BLK_HOST_TEST
static noble_blk_host_io_fn g_blk_host_io_fn      = NULL;

void noble_blk_host_attach_mock(uint64_t sectors, noble_blk_host_io_fn io_fn) {
    g_blk_host_io_fn = io_fn;
    g_blk_ready      = (io_fn != NULL && sectors > 0ULL) ? 1u : 0u;
    g_blk_sectors    = sectors;
    g_blk_reads      = 0ULL;
    g_blk_writes     = 0ULL;
    g_blk_errors     = 0ULL;
}
#endif

void noble_blk_register_mmio_map_cb(noble_blk_mmio_map_fn map_fn) {
    g_blk_mmio_map_cb = map_fn;
}

void noble_blk_register_blake3_fn(noble_blk_blake3_fn hash_fn) {
    g_blk_blake3_fn = hash_fn;
}

static uint32_t blk_pci_read32(uint8_t bus, uint8_t slot, uint8_t func, uint8_t offset) {
    uint32_t addr = 0x80000000u |
                    ((uint32_t)bus << 16) |
                    ((uint32_t)slot << 11) |
                    ((uint32_t)func << 8) |
                    ((uint32_t)offset & 0xFCu);
    blk_outl(BLK_PCI_CFG_ADDR, addr);
    return blk_inl(BLK_PCI_CFG_DATA);
}

static void blk_pci_write32(uint8_t bus, uint8_t slot, uint8_t func, uint8_t offset, uint32_t val) {
    uint32_t addr = 0x80000000u |
                    ((uint32_t)bus << 16) |
                    ((uint32_t)slot << 11) |
                    ((uint32_t)func << 8) |
                    ((uint32_t)offset & 0xFCu);
    blk_outl(BLK_PCI_CFG_ADDR, addr);
    blk_outl(BLK_PCI_CFG_DATA, val);
}

static uint8_t blk_pci_read8(uint8_t bus, uint8_t slot, uint8_t func, uint8_t offset) {
    uint32_t v = blk_pci_read32(bus, slot, func, (uint8_t)(offset & 0xFCu));
    return (uint8_t)((v >> ((offset & 3u) * 8u)) & 0xFFu);
}

static uint64_t blk_pci_read_mmio_bar(uint8_t bus, uint8_t slot, uint8_t func, uint8_t bar_idx) {
    if (bar_idx >= 6u) {
        return 0ULL;
    }
    uint8_t bar_reg = (uint8_t)(0x10u + bar_idx * 4u);
    uint32_t bar_lo = blk_pci_read32(bus, slot, func, bar_reg);
    if ((bar_lo & 0x1u) != 0u) {
        return 0ULL; /* I/O BAR, not MMIO */
    }
    uint32_t bar_type = (bar_lo >> 1) & 0x3u;
    uint64_t base = (uint64_t)(bar_lo & 0xFFFFFFF0u);
    if (bar_type == 0x2u && bar_idx < 5u) {
        uint32_t bar_hi = blk_pci_read32(bus, slot, func, (uint8_t)(bar_reg + 4u));
        base |= ((uint64_t)bar_hi << 32);
    }
    return base;
}

int noble_blk_init(noble_blk_log_fn log_fn) {
    g_blk_ready         = 0u;
    g_blk_sectors       = 0ULL;
    g_blk_reads         = 0ULL;
    g_blk_writes        = 0ULL;
    g_blk_errors        = 0ULL;
    g_blk_notify_mmio   = NULL;
    g_blk_qsz           = 0u;
    g_blk_avail_idx     = 0u;
    g_blk_last_used_idx = 0u;

    int found = 0;
    uint8_t found_bus = 0u;
    uint8_t found_slot = 0u;
    uint8_t found_func = 0u;

    for (uint8_t slot = 0u; slot < 32u && !found; slot++) {
        uint32_t id0 = blk_pci_read32(0u, slot, 0u, 0x00u);
        uint16_t ven0 = (uint16_t)(id0 & 0xFFFFu);
        if (ven0 == 0xFFFFu) {
            continue;
        }
        uint32_t hdr = blk_pci_read32(0u, slot, 0u, 0x0Cu);
        uint8_t max_fn = ((hdr >> 16) & 0x80u) ? 8u : 1u;
        for (uint8_t fn = 0u; fn < max_fn; fn++) {
            uint32_t id = (fn == 0u) ? id0 : blk_pci_read32(0u, slot, fn, 0x00u);
            uint16_t ven = (uint16_t)(id & 0xFFFFu);
            uint16_t dev = (uint16_t)((id >> 16) & 0xFFFFu);
            if (ven == BLK_VIRTIO_VENDOR &&
                (dev == BLK_VIRTIO_DEV_MODERN || dev == BLK_VIRTIO_DEV_LEGACY)) {
                found = 1;
                found_bus = 0u;
                found_slot = slot;
                found_func = fn;
                break;
            }
        }
    }

    if (!found) {
        if (log_fn != NULL) {
            log_fn("virtio-blk: PCI device 1af4:1042/1001 not found\n");
        }
        return -1;
    }

    /* Enable PCI I/O Space (0), Memory Space (1), Bus Master (2), Interrupt Disable (10) */
    uint32_t cmd_sts = blk_pci_read32(found_bus, found_slot, found_func, 0x04u);
    uint16_t pci_sts = (uint16_t)((cmd_sts >> 16) & 0xFFFFu);
    uint32_t new_cmd = (cmd_sts & 0xFFFFu) | 0x0001u | 0x0002u | 0x0004u | 0x0400u;
    blk_pci_write32(found_bus, found_slot, found_func, 0x04u, new_cmd);

    uint64_t common_phys = 0ULL;
    uint64_t notify_phys = 0ULL;
    uint64_t isr_phys    = 0ULL;
    uint64_t device_phys = 0ULL;
    uint32_t notify_off_mul = 0u;

    if ((pci_sts & 0x0010u) != 0u) {
        uint8_t cap_ptr = (uint8_t)(blk_pci_read8(found_bus, found_slot, found_func, 0x34u) & 0xFCu);
        for (uint32_t iter = 0u; iter < 64u && cap_ptr >= 0x40u; iter++) {
            uint8_t cap_id   = blk_pci_read8(found_bus, found_slot, found_func, cap_ptr);
            uint8_t cap_next = (uint8_t)(blk_pci_read8(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 1u)) & 0xFCu);
            uint8_t cap_len  = blk_pci_read8(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 2u));

            if (cap_id == BLK_PCI_CAP_ID_VNDR && cap_len >= 16u) {
                uint8_t  cfg_type = blk_pci_read8(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 3u));
                uint8_t  bar_idx  = blk_pci_read8(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 4u));
                uint32_t cap_off  = blk_pci_read32(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 8u));
                uint64_t bar_base = blk_pci_read_mmio_bar(found_bus, found_slot, found_func, bar_idx);
                if (bar_base != 0ULL) {
                    uint64_t phys = bar_base + (uint64_t)cap_off;
                    if (cfg_type == BLK_VIRTIO_CAP_COMMON_CFG && common_phys == 0ULL) {
                        common_phys = phys;
                    } else if (cfg_type == BLK_VIRTIO_CAP_NOTIFY_CFG && notify_phys == 0ULL) {
                        notify_phys = phys;
                        notify_off_mul = (cap_len >= 20u)
                            ? blk_pci_read32(found_bus, found_slot, found_func, (uint8_t)(cap_ptr + 16u))
                            : 0u;
                    } else if (cfg_type == BLK_VIRTIO_CAP_ISR_CFG && isr_phys == 0ULL) {
                        isr_phys = phys;
                    } else if (cfg_type == BLK_VIRTIO_CAP_DEVICE_CFG && device_phys == 0ULL) {
                        device_phys = phys;
                    }
                }
            }
            if (cap_next == cap_ptr) {
                break;
            }
            cap_ptr = cap_next;
        }
    }

    if (common_phys == 0ULL || notify_phys == 0ULL || device_phys == 0ULL) {
        if (log_fn != NULL) {
            log_fn("virtio-blk: modern PCI MMIO capabilities missing\n");
        }
        return -2;
    }

    if (g_blk_mmio_map_cb != NULL) {
        if (g_blk_mmio_map_cb(common_phys, 64u) != 0 ||
            g_blk_mmio_map_cb(notify_phys, 4u)  != 0 ||
            g_blk_mmio_map_cb(device_phys, 64u) != 0) {
            if (log_fn != NULL) {
                log_fn("virtio-blk: MMIO page-table mapping failed\n");
            }
            return -3;
        }
        if (isr_phys != 0ULL) {
            (void)g_blk_mmio_map_cb(isr_phys, 4u);
        }
    }

    volatile blk_virtio_common_cfg_t *common =
        (volatile blk_virtio_common_cfg_t *)(uintptr_t)common_phys;

    /* 1. RESET (0) */
    common->device_status = 0u;
    blk_mfence();
    for (uint32_t spin = 0u; spin < 1000000u; spin++) {
        if (common->device_status == 0u) {
            break;
        }
        blk_pause();
    }

    /* 2. ACKNOWLEDGE (1) -> DRIVER (2) */
    common->device_status = BLK_VIRTIO_STATUS_ACK;
    blk_mfence();
    common->device_status = (uint8_t)(BLK_VIRTIO_STATUS_ACK | BLK_VIRTIO_STATUS_DRIVER);
    blk_mfence();

    /* 3. Negotiate VIRTIO_F_VERSION_1 (bit 32) */
    common->device_feature_select = 0u;
    blk_mfence();
    (void)common->device_feature;

    common->device_feature_select = 1u;
    blk_mfence();
    uint32_t dev_feat1 = common->device_feature;
    if ((dev_feat1 & BLK_VIRTIO_F_VERSION_1_W1) == 0u) {
        common->device_status = BLK_VIRTIO_STATUS_FAILED;
        if (log_fn != NULL) {
            log_fn("virtio-blk: missing VIRTIO_F_VERSION_1\n");
        }
        return -4;
    }

    common->driver_feature_select = 0u;
    blk_mfence();
    common->driver_feature = 0u;
    blk_mfence();

    common->driver_feature_select = 1u;
    blk_mfence();
    common->driver_feature = BLK_VIRTIO_F_VERSION_1_W1;
    blk_mfence();

    /* 4. FEATURES_OK (8) and verify */
    uint8_t feat_ok = (uint8_t)(BLK_VIRTIO_STATUS_ACK | BLK_VIRTIO_STATUS_DRIVER | BLK_VIRTIO_STATUS_FEAT_OK);
    common->device_status = feat_ok;
    blk_mfence();
    if ((common->device_status & BLK_VIRTIO_STATUS_FEAT_OK) == 0u) {
        common->device_status = BLK_VIRTIO_STATUS_FAILED;
        if (log_fn != NULL) {
            log_fn("virtio-blk: device rejected FEATURES_OK\n");
        }
        return -5;
    }

    /* 5. Configure Queue 0 (QSIZE=64 or max pow2 <= 64, >= 4 for 3-desc chain) */
    common->msix_config = BLK_VIRTIO_MSI_NO_VECTOR;
    common->queue_select = 0u;
    blk_mfence();

    uint16_t max_qsz = common->queue_size;
    if (max_qsz < 4u) {
        common->device_status = BLK_VIRTIO_STATUS_FAILED;
        return -6;
    }
    uint16_t qsz = (max_qsz > BLK_QSIZE) ? (uint16_t)BLK_QSIZE : max_qsz;
    uint16_t p2 = 1u;
    while ((uint16_t)(p2 << 1) != 0u && (uint16_t)(p2 << 1) <= qsz) {
        p2 = (uint16_t)(p2 << 1);
    }
    qsz = p2;
    if (qsz < 4u) {
        common->device_status = BLK_VIRTIO_STATUS_FAILED;
        return -6;
    }

    blk_memset(g_blk_desc, 0u, sizeof(g_blk_desc));
    blk_memset(&g_blk_avail, 0u, sizeof(g_blk_avail));
    blk_memset(&g_blk_used, 0u, sizeof(g_blk_used));
    blk_memset(g_blk_owner, 0u, sizeof(g_blk_owner)); /* All CPU-owned (0) */

    g_blk_avail.flags = BLK_VRING_AVAIL_F_NO_INT;
    blk_mfence();

    uint64_t desc_pa  = (uint64_t)(uintptr_t)&g_blk_desc[0];
    uint64_t avail_pa = (uint64_t)(uintptr_t)&g_blk_avail;
    uint64_t used_pa  = (uint64_t)(uintptr_t)&g_blk_used;

    common->queue_size        = qsz;
    common->queue_msix_vector = BLK_VIRTIO_MSI_NO_VECTOR;
    common->queue_desc_lo     = (uint32_t)(desc_pa & 0xFFFFFFFFULL);
    common->queue_desc_hi     = (uint32_t)(desc_pa >> 32);
    common->queue_driver_lo   = (uint32_t)(avail_pa & 0xFFFFFFFFULL);
    common->queue_driver_hi   = (uint32_t)(avail_pa >> 32);
    common->queue_device_lo   = (uint32_t)(used_pa & 0xFFFFFFFFULL);
    common->queue_device_hi   = (uint32_t)(used_pa >> 32);
    blk_mfence();

    uint16_t notify_off = common->queue_notify_off;
    uint64_t notify_addr = notify_phys + (uint64_t)notify_off * (uint64_t)notify_off_mul;
    if (g_blk_mmio_map_cb != NULL) {
        if (g_blk_mmio_map_cb(notify_addr, 4u) != 0) {
            common->device_status = BLK_VIRTIO_STATUS_FAILED;
            return -7;
        }
    }
    g_blk_notify_mmio = (volatile uint16_t *)(uintptr_t)notify_addr;
    g_blk_qsz = qsz;

    common->queue_enable = 1u;
    blk_mfence();

    /* 6. DRIVER_OK (4) */
    common->device_status = (uint8_t)(feat_ok | BLK_VIRTIO_STATUS_DRIVER_OK);
    blk_mfence();

    /* 7. Read 64-bit capacity_sectors from DEVICE_CFG offset 0 */
    volatile const uint32_t *dev_cfg32 = (volatile const uint32_t *)(uintptr_t)device_phys;
    uint32_t cap_lo = dev_cfg32[0];
    uint32_t cap_hi = dev_cfg32[1];
    g_blk_sectors = ((uint64_t)cap_hi << 32) | (uint64_t)cap_lo;
    g_blk_ready = (g_blk_sectors > 0ULL) ? 1u : 0u;

    if (log_fn != NULL) {
        log_fn(g_blk_ready ? "virtio-blk: modern PCI MMIO ready\n" : "virtio-blk: zero-sector device\n");
    }
    return g_blk_ready ? 0 : -8;
}

static int blk_rw_sector_internal(uint64_t lba, uint8_t *buf512, int is_write) {
    if (!g_blk_ready || buf512 == NULL || lba >= g_blk_sectors) {
        g_blk_errors++;
        return -1;
    }

#ifdef NOBLE_BLK_HOST_TEST
    if (g_blk_host_io_fn != NULL) {
        int rc = g_blk_host_io_fn(lba, buf512, is_write);
        if (rc == 0) {
            if (is_write) {
                g_blk_writes++;
            } else {
                g_blk_reads++;
            }
        } else {
            g_blk_errors++;
        }
        return rc;
    }
#endif

    if (g_blk_notify_mmio == NULL || g_blk_qsz < 4u) {
        g_blk_errors++;
        return -2;
    }
    /* Enforce linear ownership: descriptor 0 must be CPU-owned (0) */
    if (g_blk_owner[0] != 0u) {
        g_blk_errors++;
        return -3;
    }

    g_blk_req_hdr.type     = is_write ? BLK_VIRTIO_T_OUT : BLK_VIRTIO_T_IN;
    g_blk_req_hdr.reserved = 0u;
    g_blk_req_hdr.sector   = lba;

    if (is_write) {
        blk_memcpy(g_blk_bounce, buf512, NOBLE_BLK_SECTOR_SIZE);
    } else {
        blk_memset(g_blk_bounce, 0u, NOBLE_BLK_SECTOR_SIZE);
    }
    g_blk_req_status = 0xFFu;

    /* Chain 3 descriptors: 0 (hdr) -> 1 (512B bounce) -> 2 (1B status) */
    volatile blk_virtq_desc_t *desc = g_blk_desc;
    desc[0].addr  = (uint64_t)(uintptr_t)&g_blk_req_hdr;
    desc[0].len   = (uint32_t)sizeof(blk_virtio_req_hdr_t);
    desc[0].flags = BLK_VRING_DESC_F_NEXT;
    desc[0].next  = 1u;

    desc[1].addr  = (uint64_t)(uintptr_t)&g_blk_bounce[0];
    desc[1].len   = NOBLE_BLK_SECTOR_SIZE;
    desc[1].flags = (uint16_t)(BLK_VRING_DESC_F_NEXT | (is_write ? 0u : BLK_VRING_DESC_F_WRITE));
    desc[1].next  = 2u;

    desc[2].addr  = (uint64_t)(uintptr_t)&g_blk_req_status;
    desc[2].len   = 1u;
    desc[2].flags = BLK_VRING_DESC_F_WRITE;
    desc[2].next  = 0u;

    /* Transfer ownership cpu -> device */
    g_blk_owner[0] = 1u;

    uint16_t mask = (uint16_t)(g_blk_qsz - 1u);
    uint16_t avail_slot = (uint16_t)(g_blk_avail_idx & mask);
    volatile blk_virtq_avail_t *avail = &g_blk_avail;
    avail->ring[avail_slot] = 0u;
    blk_sfence();
    g_blk_avail_idx++;
    avail->idx = g_blk_avail_idx;
    blk_mfence();

    /* Ring queue 0 doorbell via MMIO */
    *(g_blk_notify_mmio) = 0u;

    /* Bounded poll on used->idx */
    volatile blk_virtq_used_t *used = &g_blk_used;
    int completed = 0;
    for (uint32_t spin = 0u; spin < BLK_POLL_TIMEOUT_SPINS; spin++) {
        if (used->idx != g_blk_last_used_idx) {
            completed = 1;
            break;
        }
        blk_pause();
    }

    if (!completed) {
        g_blk_errors++;
        return -4;
    }

    blk_lfence();
    uint16_t used_slot = (uint16_t)(g_blk_last_used_idx & mask);
    uint32_t used_id = used->ring[used_slot].id;
    g_blk_last_used_idx++;

    if (used_id != 0u) {
        g_blk_errors++;
        return -5;
    }

    /* Transfer ownership device -> cpu */
    g_blk_owner[0] = 0u;

    uint8_t status = g_blk_req_status;
    if (status != BLK_VIRTIO_S_OK) {
        g_blk_errors++;
        return -6;
    }

    if (!is_write) {
        blk_memcpy(buf512, g_blk_bounce, NOBLE_BLK_SECTOR_SIZE);
        g_blk_reads++;
    } else {
        g_blk_writes++;
    }
    return 0;
}

int noble_blk_read_sector(uint64_t lba, uint8_t *buf512) {
    return blk_rw_sector_internal(lba, buf512, 0);
}

int noble_blk_write_sector(uint64_t lba, const uint8_t *buf512) {
    /* Safe cast: blk_rw_sector_internal never writes to buf512 when is_write == 1 */
    return blk_rw_sector_internal(lba, (uint8_t *)(uintptr_t)buf512, 1);
}

int noble_blk_read_block_4k(uint64_t block_idx, uint8_t *buf4096) {
    if (buf4096 == NULL) {
        return -1;
    }
    uint64_t lba = 0ULL;
    if (__builtin_mul_overflow(block_idx, 8ULL, &lba)) {
        return -1;
    }
    uint64_t end_lba = 0ULL;
    if (__builtin_add_overflow(lba, 8ULL, &end_lba) || end_lba > g_blk_sectors) {
        return -1;
    }
    for (uint64_t s = 0ULL; s < 8ULL; s++) {
        int rc = noble_blk_read_sector(lba + s, buf4096 + s * NOBLE_BLK_SECTOR_SIZE);
        if (rc != 0) {
            return rc;
        }
    }
    return 0;
}

int noble_blk_write_block_4k(uint64_t block_idx, const uint8_t *buf4096) {
    if (buf4096 == NULL) {
        return -1;
    }
    uint64_t lba = 0ULL;
    if (__builtin_mul_overflow(block_idx, 8ULL, &lba)) {
        return -1;
    }
    uint64_t end_lba = 0ULL;
    if (__builtin_add_overflow(lba, 8ULL, &end_lba) || end_lba > g_blk_sectors) {
        return -1;
    }
    for (uint64_t s = 0ULL; s < 8ULL; s++) {
        int rc = noble_blk_write_sector(lba + s, buf4096 + s * NOBLE_BLK_SECTOR_SIZE);
        if (rc != 0) {
            return rc;
        }
    }
    return 0;
}

void noble_blk_get_stats(noble_blk_stats_t *out) {
    if (out == NULL) {
        return;
    }
    out->ready   = g_blk_ready;
    out->_pad    = 0u;
    out->sectors = g_blk_sectors;
    out->reads   = g_blk_reads;
    out->writes  = g_blk_writes;
    out->errors  = g_blk_errors;
}

/* ============================================================================
 * Crash-Safe Content-Addressed BLAKE3 Filesystem (`fs:` on top of `blk:`)
 * ============================================================================ */
typedef struct __attribute__((packed)) {
    uint64_t magic;
    uint32_t version;
    uint32_t _pad0;
    uint64_t total_blocks;
    uint64_t data_start_block;
    uint64_t next_free_block;
    uint32_t entry_count;
    uint32_t _pad1;
    uint8_t  dir_blake3[32];
    uint8_t  sb_blake3[32];
} cafs_superblock_t;

typedef struct __attribute__((packed)) {
    uint32_t active;
    uint32_t name_len;
    char     name[48];
    uint64_t start_block;
    uint64_t block_count;
    uint64_t byte_len;
    uint8_t  content_blake3[32];
} cafs_dir_entry_t;

typedef char blk_assert_sb_sz[(sizeof(cafs_superblock_t) == 112u) ? 1 : -1];
typedef char blk_assert_de_sz[(sizeof(cafs_dir_entry_t) == 112u) ? 1 : -1];
typedef char blk_assert_dir_fit[(sizeof(cafs_dir_entry_t) * NOBLE_CAFS_MAX_ENTRIES <= NOBLE_CAFS_DIR_BYTES) ? 1 : -1];

static cafs_superblock_t g_fs_sb;
static uint8_t           g_fs_dir_blocks[NOBLE_CAFS_DIR_BYTES]    __attribute__((aligned(4096)));
static uint8_t           g_fs_staging_dir[NOBLE_CAFS_DIR_BYTES]   __attribute__((aligned(4096)));
static uint8_t           g_fs_blk_tmp[NOBLE_CAFS_BLOCK_SIZE]      __attribute__((aligned(4096)));
static uint8_t           g_fs_io_buf[NOBLE_CAFS_MAX_FILE_BYTES]   __attribute__((aligned(4096)));
static uint8_t           g_fs_last_write_b3[32];
static uint32_t          g_fs_mounted = 0u;
static uint32_t          g_fs_corrupt = 0u;

static int cafs_valid_name(const char *name, size_t *out_len) {
    if (name == NULL) {
        return 0;
    }
    size_t len = blk_strlen(name);
    if (len == 0u || len > NOBLE_CAFS_MAX_NAME_LEN) {
        return 0;
    }
    for (size_t i = 0u; i < len; i++) {
        uint8_t ch = (uint8_t)name[i];
        if (ch < 0x21u || ch > 0x7Eu || ch == (uint8_t)'/') {
            return 0;
        }
    }
    if (out_len != NULL) {
        *out_len = len;
    }
    return 1;
}

static int cafs_name_eq(const cafs_dir_entry_t *e, const char *name, size_t nlen) {
    if (e->name_len != (uint32_t)nlen) {
        return 0;
    }
    for (size_t i = 0u; i < nlen; i++) {
        if (e->name[i] != name[i]) {
            return 0;
        }
    }
    return 1;
}

static void cafs_compute_sb_blake3(const uint8_t block0[NOBLE_CAFS_BLOCK_SIZE], uint8_t out32[32]) {
    uint8_t copy[NOBLE_CAFS_BLOCK_SIZE];
    blk_memcpy(copy, block0, NOBLE_CAFS_BLOCK_SIZE);
    /* Zero sb_blake3 field (offset 80..112) before hashing the full 4 KiB Block 0 */
    blk_memset(copy + 80u, 0u, 32u);
    g_blk_blake3_fn(copy, NOBLE_CAFS_BLOCK_SIZE, out32);
}

static int cafs_validate_dir_extents(
    const uint8_t *dir_bytes,
    const cafs_superblock_t *sb) {
    const cafs_dir_entry_t *entries = (const cafs_dir_entry_t *)(const void *)dir_bytes;
    uint32_t active_seen = 0u;

    for (uint32_t i = 0u; i < NOBLE_CAFS_MAX_ENTRIES; i++) {
        const cafs_dir_entry_t *ei = &entries[i];
        if (ei->active == 0u) {
            continue;
        }
        if (ei->active != 1u) {
            return 0;
        }
        active_seen++;
        if (ei->name_len == 0u || ei->name_len > NOBLE_CAFS_MAX_NAME_LEN) {
            return 0;
        }
        for (uint32_t k = 0u; k < ei->name_len; k++) {
            uint8_t ch = (uint8_t)ei->name[k];
            if (ch < 0x21u || ch > 0x7Eu || ch == (uint8_t)'/') {
                return 0;
            }
        }
        uint64_t cap_bytes = 0ULL;
        if (__builtin_mul_overflow(ei->block_count, (uint64_t)NOBLE_CAFS_BLOCK_SIZE, &cap_bytes)) {
            return 0;
        }
        if (ei->byte_len > cap_bytes) {
            return 0;
        }
        if (ei->block_count > 0ULL) {
            uint64_t end_i = 0ULL;
            if (ei->start_block < sb->data_start_block ||
                __builtin_add_overflow(ei->start_block, ei->block_count, &end_i) ||
                end_i > sb->next_free_block) {
                return 0;
            }
            for (uint32_t j = 0u; j < i; j++) {
                const cafs_dir_entry_t *ej = &entries[j];
                if (ej->active == 0u || ej->block_count == 0ULL) {
                    continue;
                }
                uint64_t end_j = ej->start_block + ej->block_count;
                if (ei->start_block < end_j && ej->start_block < end_i) {
                    return 0; /* Overlapping extents rejected */
                }
            }
        }
    }

    return (active_seen == sb->entry_count) ? 1 : 0;
}

int noble_fs_mkfs(void) {
    if (!g_blk_ready || g_blk_sectors < 128ULL || g_blk_blake3_fn == NULL) {
        return NOBLE_FS_ERR_NOT_MOUNTED;
    }
    uint64_t total_blocks = g_blk_sectors / 8ULL;
    if (total_blocks < 16ULL) {
        return NOBLE_FS_ERR_NO_SPACE;
    }

    blk_memset(g_fs_staging_dir, 0u, NOBLE_CAFS_DIR_BYTES);
    uint8_t dir_b3[32];
    g_blk_blake3_fn(g_fs_staging_dir, NOBLE_CAFS_DIR_BYTES, dir_b3);

    /* Write directory blocks 1..7 first */
    for (uint64_t b = 0ULL; b < (uint64_t)NOBLE_CAFS_DIR_BLOCKS; b++) {
        if (noble_blk_write_block_4k(1ULL + b, g_fs_staging_dir + b * NOBLE_CAFS_BLOCK_SIZE) != 0) {
            return NOBLE_FS_ERR_IO;
        }
    }

    cafs_superblock_t sb;
    blk_memset(&sb, 0u, sizeof(sb));
    sb.magic            = NOBLE_CAFS_MAGIC;
    sb.version          = NOBLE_CAFS_VERSION;
    sb.total_blocks     = total_blocks;
    sb.data_start_block = NOBLE_CAFS_DATA_START_BLOCK;
    sb.next_free_block  = NOBLE_CAFS_DATA_START_BLOCK;
    sb.entry_count      = 0u;
    blk_memcpy(sb.dir_blake3, dir_b3, 32u);

    blk_memset(g_fs_blk_tmp, 0u, NOBLE_CAFS_BLOCK_SIZE);
    blk_memcpy(g_fs_blk_tmp, &sb, sizeof(sb));
    cafs_compute_sb_blake3(g_fs_blk_tmp, sb.sb_blake3);
    blk_memcpy(g_fs_blk_tmp, &sb, sizeof(sb));

    /* Commit Block 0 LAST */
    if (noble_blk_write_block_4k(0ULL, g_fs_blk_tmp) != 0) {
        return NOBLE_FS_ERR_IO;
    }

    blk_memcpy(&g_fs_sb, &sb, sizeof(sb));
    blk_memset(g_fs_dir_blocks, 0u, NOBLE_CAFS_DIR_BYTES);
    blk_memset(g_fs_last_write_b3, 0u, 32u);
    g_fs_mounted = 1u;
    g_fs_corrupt = 0u;
    return 0;
}

int noble_fs_init(void) {
    g_fs_mounted = 0u;
    g_fs_corrupt = 0u;
    blk_memset(&g_fs_sb, 0u, sizeof(g_fs_sb));
    blk_memset(g_fs_dir_blocks, 0u, NOBLE_CAFS_DIR_BYTES);

    if (!g_blk_ready || g_blk_sectors < 128ULL || g_blk_blake3_fn == NULL) {
        return NOBLE_FS_ERR_NOT_MOUNTED;
    }
    uint64_t disk_blocks = g_blk_sectors / 8ULL;

    if (noble_blk_read_block_4k(0ULL, g_fs_blk_tmp) != 0) {
        return NOBLE_FS_ERR_IO;
    }

    /* Check if Block 0 is completely zeroed (blank fresh disk -> auto-format) */
    int all_zero = 1;
    for (size_t i = 0u; i < NOBLE_CAFS_BLOCK_SIZE; i++) {
        if (g_fs_blk_tmp[i] != 0u) {
            all_zero = 0;
            break;
        }
    }
    if (all_zero) {
        return noble_fs_mkfs();
    }

    cafs_superblock_t sb;
    blk_memcpy(&sb, g_fs_blk_tmp, sizeof(sb));
    if (sb.magic != NOBLE_CAFS_MAGIC || sb.version != NOBLE_CAFS_VERSION) {
        g_fs_corrupt = 1u;
        return NOBLE_FS_ERR_CORRUPT;
    }
    if (sb.total_blocks < 16ULL ||
        sb.total_blocks > disk_blocks ||
        sb.data_start_block != NOBLE_CAFS_DATA_START_BLOCK ||
        sb.next_free_block < sb.data_start_block ||
        sb.next_free_block > sb.total_blocks ||
        sb.entry_count > NOBLE_CAFS_MAX_ENTRIES) {
        g_fs_corrupt = 1u;
        return NOBLE_FS_ERR_CORRUPT;
    }

    uint8_t expected_sb_b3[32];
    cafs_compute_sb_blake3(g_fs_blk_tmp, expected_sb_b3);
    if (!blk_ct_eq32(expected_sb_b3, sb.sb_blake3)) {
        g_fs_corrupt = 1u;
        return NOBLE_FS_ERR_CORRUPT;
    }

    /* Read Directory Blocks 1..7 and verify dir_blake3 */
    for (uint64_t b = 0ULL; b < (uint64_t)NOBLE_CAFS_DIR_BLOCKS; b++) {
        if (noble_blk_read_block_4k(1ULL + b, g_fs_staging_dir + b * NOBLE_CAFS_BLOCK_SIZE) != 0) {
            return NOBLE_FS_ERR_IO;
        }
    }

    uint8_t actual_dir_b3[32];
    g_blk_blake3_fn(g_fs_staging_dir, NOBLE_CAFS_DIR_BYTES, actual_dir_b3);
    if (!blk_ct_eq32(actual_dir_b3, sb.dir_blake3)) {
        g_fs_corrupt = 1u;
        return NOBLE_FS_ERR_CORRUPT;
    }

    if (!cafs_validate_dir_extents(g_fs_staging_dir, &sb)) {
        g_fs_corrupt = 1u;
        return NOBLE_FS_ERR_CORRUPT;
    }

    blk_memcpy(&g_fs_sb, &sb, sizeof(sb));
    blk_memcpy(g_fs_dir_blocks, g_fs_staging_dir, NOBLE_CAFS_DIR_BYTES);
    g_fs_mounted = 1u;
    g_fs_corrupt = 0u;
    return 0;
}

int64_t noble_fs_write(const char *name, const uint8_t *data, size_t len, uint8_t out_blake3[32]) {
    if (!g_fs_mounted || !g_blk_ready || g_blk_blake3_fn == NULL) {
        return NOBLE_FS_ERR_NOT_MOUNTED;
    }
    size_t nlen = 0u;
    if (!cafs_valid_name(name, &nlen)) {
        return NOBLE_FS_ERR_INVALID_ARG;
    }
    if (len > NOBLE_CAFS_MAX_FILE_BYTES || (len > 0u && data == NULL)) {
        return NOBLE_FS_ERR_INVALID_ARG;
    }

    uint64_t blocks_needed = (len == 0u) ? 0ULL : (((uint64_t)len + (uint64_t)(NOBLE_CAFS_BLOCK_SIZE - 1u)) / (uint64_t)NOBLE_CAFS_BLOCK_SIZE);
    uint64_t new_next_free = 0ULL;
    if (__builtin_add_overflow(g_fs_sb.next_free_block, blocks_needed, &new_next_free) ||
        new_next_free > g_fs_sb.total_blocks) {
        return NOBLE_FS_ERR_NO_SPACE;
    }

    const cafs_dir_entry_t *cur_entries = (const cafs_dir_entry_t *)(const void *)g_fs_dir_blocks;
    int existing_idx = -1;
    int free_idx = -1;
    for (uint32_t i = 0u; i < NOBLE_CAFS_MAX_ENTRIES; i++) {
        if (cur_entries[i].active) {
            if (cafs_name_eq(&cur_entries[i], name, nlen)) {
                existing_idx = (int)i;
                break;
            }
        } else if (free_idx < 0) {
            free_idx = (int)i;
        }
    }

    int target_idx = (existing_idx >= 0) ? existing_idx : free_idx;
    if (target_idx < 0) {
        return NOBLE_FS_ERR_DIR_FULL;
    }
    uint32_t new_entry_count = g_fs_sb.entry_count + ((existing_idx >= 0) ? 0u : 1u);
    if (new_entry_count > NOBLE_CAFS_MAX_ENTRIES) {
        return NOBLE_FS_ERR_DIR_FULL;
    }

    uint8_t content_b3[32];
    static const uint8_t k_empty_dummy[1] = {0u};
    g_blk_blake3_fn((len > 0u) ? data : k_empty_dummy, len, content_b3);

    /* Step 1: Write ALL new data blocks to [next_free_block .. next_free_block + blocks_needed) FIRST */
    uint64_t start_blk = g_fs_sb.next_free_block;
    for (uint64_t b = 0ULL; b < blocks_needed; b++) {
        blk_memset(g_fs_blk_tmp, 0u, NOBLE_CAFS_BLOCK_SIZE);
        size_t off = (size_t)(b * (uint64_t)NOBLE_CAFS_BLOCK_SIZE);
        size_t chunk = len - off;
        if (chunk > NOBLE_CAFS_BLOCK_SIZE) {
            chunk = NOBLE_CAFS_BLOCK_SIZE;
        }
        if (chunk > 0u) {
            blk_memcpy(g_fs_blk_tmp, data + off, chunk);
        }
        if (noble_blk_write_block_4k(start_blk + b, g_fs_blk_tmp) != 0) {
            return NOBLE_FS_ERR_IO;
        }
    }

    /* Step 2: Update staging directory and write Blocks 1..7 */
    blk_memcpy(g_fs_staging_dir, g_fs_dir_blocks, NOBLE_CAFS_DIR_BYTES);
    cafs_dir_entry_t *stg_entries = (cafs_dir_entry_t *)(void *)g_fs_staging_dir;
    cafs_dir_entry_t *slot = &stg_entries[target_idx];
    blk_memset(slot, 0u, sizeof(*slot));
    slot->active      = 1u;
    slot->name_len    = (uint32_t)nlen;
    blk_memcpy(slot->name, name, nlen);
    slot->start_block = start_blk;
    slot->block_count = blocks_needed;
    slot->byte_len    = (uint64_t)len;
    blk_memcpy(slot->content_blake3, content_b3, 32u);

    uint8_t new_dir_b3[32];
    g_blk_blake3_fn(g_fs_staging_dir, NOBLE_CAFS_DIR_BYTES, new_dir_b3);

    for (uint64_t b = 0ULL; b < (uint64_t)NOBLE_CAFS_DIR_BLOCKS; b++) {
        if (noble_blk_write_block_4k(1ULL + b, g_fs_staging_dir + b * NOBLE_CAFS_BLOCK_SIZE) != 0) {
            return NOBLE_FS_ERR_IO;
        }
    }

    /* Step 3: Commit Block 0 Superblock LAST */
    cafs_superblock_t new_sb;
    blk_memcpy(&new_sb, &g_fs_sb, sizeof(new_sb));
    new_sb.next_free_block = new_next_free;
    new_sb.entry_count     = new_entry_count;
    blk_memcpy(new_sb.dir_blake3, new_dir_b3, 32u);
    blk_memset(new_sb.sb_blake3, 0u, 32u);

    blk_memset(g_fs_blk_tmp, 0u, NOBLE_CAFS_BLOCK_SIZE);
    blk_memcpy(g_fs_blk_tmp, &new_sb, sizeof(new_sb));
    cafs_compute_sb_blake3(g_fs_blk_tmp, new_sb.sb_blake3);
    blk_memcpy(g_fs_blk_tmp, &new_sb, sizeof(new_sb));

    if (noble_blk_write_block_4k(0ULL, g_fs_blk_tmp) != 0) {
        return NOBLE_FS_ERR_IO;
    }

    /* Step 4: Commit in-memory mirror */
    blk_memcpy(&g_fs_sb, &new_sb, sizeof(new_sb));
    blk_memcpy(g_fs_dir_blocks, g_fs_staging_dir, NOBLE_CAFS_DIR_BYTES);
    blk_memcpy(g_fs_last_write_b3, content_b3, 32u);
    if (out_blake3 != NULL) {
        blk_memcpy(out_blake3, content_b3, 32u);
    }
    return (int64_t)len;
}

int64_t noble_fs_read(
    const char *name,
    uint8_t *out_buf,
    size_t max_len,
    size_t *out_len,
    uint8_t out_blake3[32]) {
    if (out_len != NULL) {
        *out_len = 0u;
    }
    if (!g_fs_mounted || !g_blk_ready || g_blk_blake3_fn == NULL) {
        return NOBLE_FS_ERR_NOT_MOUNTED;
    }
    size_t nlen = 0u;
    if (!cafs_valid_name(name, &nlen)) {
        return NOBLE_FS_ERR_INVALID_ARG;
    }

    const cafs_dir_entry_t *entries = (const cafs_dir_entry_t *)(const void *)g_fs_dir_blocks;
    const cafs_dir_entry_t *found = NULL;
    for (uint32_t i = 0u; i < NOBLE_CAFS_MAX_ENTRIES; i++) {
        if (entries[i].active && cafs_name_eq(&entries[i], name, nlen)) {
            found = &entries[i];
            break;
        }
    }
    if (found == NULL) {
        return NOBLE_FS_ERR_NOT_FOUND;
    }

    if (found->byte_len > (uint64_t)NOBLE_CAFS_MAX_FILE_BYTES) {
        return NOBLE_FS_ERR_CORRUPT;
    }
    uint64_t cap_bytes = 0ULL;
    if (__builtin_mul_overflow(found->block_count, (uint64_t)NOBLE_CAFS_BLOCK_SIZE, &cap_bytes) ||
        found->byte_len > cap_bytes) {
        return NOBLE_FS_ERR_CORRUPT;
    }

    if (found->block_count > 0ULL) {
        uint64_t end_blk = 0ULL;
        if (found->start_block < g_fs_sb.data_start_block ||
            __builtin_add_overflow(found->start_block, found->block_count, &end_blk) ||
            end_blk > g_fs_sb.next_free_block ||
            found->block_count > 4ULL) {
            return NOBLE_FS_ERR_CORRUPT;
        }
        for (uint64_t b = 0ULL; b < found->block_count; b++) {
            if (noble_blk_read_block_4k(found->start_block + b, g_fs_io_buf + b * NOBLE_CAFS_BLOCK_SIZE) != 0) {
                return NOBLE_FS_ERR_IO;
            }
        }
    }

    /* Cryptographic BLAKE3 integrity verification over full file bytes — FAIL CLOSED! */
    uint8_t actual_b3[32];
    static const uint8_t k_empty_dummy[1] = {0u};
    g_blk_blake3_fn((found->byte_len > 0ULL) ? g_fs_io_buf : k_empty_dummy, (size_t)found->byte_len, actual_b3);
    if (!blk_ct_eq32(actual_b3, found->content_blake3)) {
        return NOBLE_FS_ERR_CORRUPT;
    }

    size_t take = (size_t)found->byte_len;
    if (take > max_len) {
        take = max_len;
    }
    if (out_buf != NULL && take > 0u) {
        blk_memcpy(out_buf, g_fs_io_buf, take);
    }
    if (out_len != NULL) {
        *out_len = take;
    }
    if (out_blake3 != NULL) {
        blk_memcpy(out_blake3, actual_b3, 32u);
    }
    return (int64_t)take;
}

void noble_fs_get_stats(noble_fs_stats_t *out) {
    if (out == NULL) {
        return;
    }
    out->mounted         = g_fs_mounted;
    out->corrupt         = g_fs_corrupt;
    out->entry_count     = g_fs_mounted ? g_fs_sb.entry_count : 0u;
    out->_pad            = 0u;
    out->total_blocks    = g_fs_mounted ? g_fs_sb.total_blocks : 0ULL;
    out->next_free_block = g_fs_mounted ? g_fs_sb.next_free_block : 0ULL;
}

int noble_fs_get_entry(uint32_t idx, noble_fs_dirent_info_t *out) {
    if (!g_fs_mounted || idx >= NOBLE_CAFS_MAX_ENTRIES || out == NULL) {
        return -1;
    }
    const cafs_dir_entry_t *entries = (const cafs_dir_entry_t *)(const void *)g_fs_dir_blocks;
    const cafs_dir_entry_t *e = &entries[idx];
    blk_memset(out, 0u, sizeof(*out));
    out->active      = e->active;
    out->name_len    = e->name_len;
    blk_memcpy(out->name, e->name, 48u);
    out->start_block = e->start_block;
    out->block_count = e->block_count;
    out->byte_len    = e->byte_len;
    blk_memcpy(out->content_blake3, e->content_blake3, 32u);
    return e->active ? 1 : 0;
}

void noble_fs_get_last_write_blake3(uint8_t out32[32]) {
    if (out32 != NULL) {
        blk_memcpy(out32, g_fs_last_write_b3, 32u);
    }
}
"##;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::unikernel::UNIKERNEL_C_OPT_FLAG;
    use std::path::PathBuf;
    use std::process::Command;

    const PINNED_CLANG: &str =
        "/nix/store/0skhb15j2szcq05929gs9m1dbpiydhb7-clang-21.1.8/bin/clang";

    fn resolve_clang() -> String {
        if let Ok(p) = std::env::var("NOBLE_CLANG_BIN") {
            if !p.trim().is_empty() {
                return p;
            }
        }
        if std::path::Path::new(PINNED_CLANG).exists() {
            return PINNED_CLANG.to_string();
        }
        "clang".to_string()
    }

    fn resolve_host_clang() -> String {
        const WRAPPER: &str =
            "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang";
        if std::path::Path::new(WRAPPER).exists() {
            return WRAPPER.to_string();
        }
        resolve_clang()
    }

    fn temp_test_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "noble-unikernel-blk-test-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp test dir");
        dir
    }

    #[test]
    fn noble_blk_c_compiles_freestanding_zero_warnings_zero_libc() {
        let clang = resolve_clang();
        let dir = temp_test_dir("freestanding");
        let blk_h = dir.join("unikernel_blk.h");
        let blk_c = dir.join("unikernel_blk.c");
        let blk_o = dir.join("unikernel_blk.o");

        std::fs::write(&blk_h, NOBLE_BLK_H).expect("write unikernel_blk.h");
        std::fs::write(&blk_c, NOBLE_BLK_C).expect("write unikernel_blk.c");

        let out = Command::new(&clang)
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                UNIKERNEL_C_OPT_FLAG,
                "-std=c11",
                "-ffreestanding",
                "-nostdlib",
                "-fno-builtin",
                "-fno-stack-protector",
                "-fno-pic",
                "-fno-pie",
                "-mcmodel=small",
                "-mno-red-zone",
                "-mno-mmx",
                "-mno-sse",
                "-mno-sse2",
                "-mno-avx",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wshadow",
                "-I",
            ])
            .arg(&dir)
            .args(["-c"])
            .arg(&blk_c)
            .args(["-o"])
            .arg(&blk_o)
            .output()
            .expect("invoke clang on unikernel_blk.c");

        assert!(
            out.status.success(),
            "unikernel_blk.c compile failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            out.stderr.is_empty(),
            "expected zero warnings, got:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );

        if let Ok(nm_out) = Command::new("nm").args(["-u"]).arg(&blk_o).output() {
            if nm_out.status.success() {
                let undef = String::from_utf8_lossy(&nm_out.stdout);
                assert!(
                    undef.trim().is_empty(),
                    "unikernel_blk.o must have zero undefined external symbols, found:\n{undef}"
                );
            }
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn noble_blk_cafs_host_simulation_persistence_and_corruption_fail_closed() {
        let clang = resolve_host_clang();
        let dir = temp_test_dir("cafs-sim");
        let blk_h = dir.join("unikernel_blk.h");
        let blk_c = dir.join("unikernel_blk.c");
        let blk_o = dir.join("unikernel_blk.o");
        let harness_c = dir.join("harness.c");
        let harness_bin = dir.join("harness");

        std::fs::write(&blk_h, NOBLE_BLK_H).expect("write unikernel_blk.h");
        std::fs::write(&blk_c, NOBLE_BLK_C).expect("write unikernel_blk.c");

        let c_out = Command::new(&clang)
            .env("NIX_HARDENING_ENABLE", "")
            .args([
                UNIKERNEL_C_OPT_FLAG,
                "-std=c11",
                "-ffreestanding",
                "-nostdlib",
                "-fno-builtin",
                "-fno-stack-protector",
                "-mno-red-zone",
                "-DNOBLE_BLK_HOST_TEST",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-Wshadow",
                "-I",
            ])
            .arg(&dir)
            .args(["-c"])
            .arg(&blk_c)
            .args(["-o"])
            .arg(&blk_o)
            .output()
            .expect("compile unikernel_blk.o for host test");
        assert!(
            c_out.status.success(),
            "host test compile failed:\n{}",
            String::from_utf8_lossy(&c_out.stderr)
        );

        let harness_src = r#"
#include "unikernel_blk.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

/* 1 MiB mock raw disk = 2048 sectors = 256 4 KiB blocks */
#define MOCK_SECTORS 2048ULL
static uint8_t g_disk[MOCK_SECTORS * 512ULL];

static int mock_disk_io(uint64_t lba, uint8_t *buf512, int is_write) {
    if (lba >= MOCK_SECTORS) return -1;
    if (is_write) {
        memcpy(&g_disk[lba * 512ULL], buf512, 512u);
    } else {
        memcpy(buf512, &g_disk[lba * 512ULL], 512u);
    }
    return 0;
}

/* Exact freestanding BLAKE3 implementation (identical to unikernel.c) */
static const uint32_t IV[8] = {
    0x6A09E667u, 0xBB67AE85u, 0x3C6EF372u, 0xA54FF53Au,
    0x510E527Fu, 0x9B05688Cu, 0x1F83D9ABu, 0x5BE0CD19u
};
static const uint8_t PERM[16] = {2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8};

static inline uint32_t rotr32(uint32_t x, uint32_t n) { return (x >> n) | (x << (32u - n)); }
static inline uint32_t ld32(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8) | ((uint32_t)p[2] << 16) | ((uint32_t)p[3] << 24);
}
static inline void st32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)v; p[1] = (uint8_t)(v >> 8); p[2] = (uint8_t)(v >> 16); p[3] = (uint8_t)(v >> 24);
}
static void g_fn(uint32_t s[16], size_t a, size_t b, size_t c, size_t d, uint32_t mx, uint32_t my) {
    s[a] = s[a] + s[b] + mx; s[d] = rotr32(s[d] ^ s[a], 16u);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 12u);
    s[a] = s[a] + s[b] + my; s[d] = rotr32(s[d] ^ s[a], 8u);
    s[c] = s[c] + s[d];      s[b] = rotr32(s[b] ^ s[c], 7u);
}
static void compress(const uint32_t cv[8], const uint32_t bw[16], uint64_t ctr, uint32_t blen, uint32_t fl, uint32_t out[16]) {
    uint32_t s[16], m[16];
    for (int i = 0; i < 8; i++) s[i] = cv[i];
    s[8] = IV[0]; s[9] = IV[1]; s[10] = IV[2]; s[11] = IV[3];
    s[12] = (uint32_t)ctr; s[13] = (uint32_t)(ctr >> 32); s[14] = blen; s[15] = fl;
    memcpy(m, bw, 64u);
    for (int r = 0; r < 7; r++) {
        g_fn(s, 0, 4, 8, 12, m[0], m[1]);  g_fn(s, 1, 5, 9, 13, m[2], m[3]);
        g_fn(s, 2, 6, 10, 14, m[4], m[5]); g_fn(s, 3, 7, 11, 15, m[6], m[7]);
        g_fn(s, 0, 5, 10, 15, m[8], m[9]); g_fn(s, 1, 6, 11, 12, m[10], m[11]);
        g_fn(s, 2, 7, 8, 13, m[12], m[13]); g_fn(s, 3, 4, 9, 14, m[14], m[15]);
        if (r < 6) {
            uint32_t p[16];
            for (int i = 0; i < 16; i++) p[i] = m[PERM[i]];
            memcpy(m, p, 64u);
        }
    }
    for (int i = 0; i < 8; i++) { out[i] = s[i] ^ s[i + 8]; out[i + 8] = s[i + 8] ^ cv[i]; }
}
static void chunk_cv(const uint8_t *chunk, size_t len, uint64_t ctr, int is_root, uint32_t out_cv[8]) {
    uint32_t cv[8], out16[16];
    memcpy(cv, IV, 32u);
    if (len == 0u) {
        uint32_t w[16] = {0};
        compress(cv, w, ctr, 0u, 1u | 2u | (is_root ? 8u : 0u), out16);
        memcpy(out_cv, out16, 32u);
        return;
    }
    size_t off = 0u;
    while (off < len) {
        size_t blen = (len - off > 64u) ? 64u : (len - off);
        uint8_t blk[64] = {0};
        memcpy(blk, chunk + off, blen);
        uint32_t w[16];
        for (int i = 0; i < 16; i++) w[i] = ld32(blk + 4 * i);
        uint32_t fl = (off == 0u ? 1u : 0u) | (off + blen == len ? (2u | (is_root ? 8u : 0u)) : 0u);
        compress(cv, w, ctr, (uint32_t)blen, fl, out16);
        memcpy(cv, out16, 32u);
        off += blen;
    }
    memcpy(out_cv, cv, 32u);
}
static void host_blake3(const uint8_t *data, size_t len, uint8_t out32[32]) {
    if (len <= 1024u) {
        uint32_t cv[8];
        chunk_cv(data, len, 0ULL, 1, cv);
        for (int i = 0; i < 8; i++) st32(out32 + 4 * i, cv[i]);
        return;
    }
    uint32_t stack[16][8];
    size_t sp = 0u, pos = 0u;
    uint64_t cidx = 0ULL;
    while (pos < len) {
        size_t clen = (len - pos > 1024u) ? 1024u : (len - pos);
        uint32_t cv[8];
        chunk_cv(data + pos, clen, cidx++, 0, cv);
        pos += clen;
        uint64_t tc = cidx;
        if (pos < len) {
            while ((tc & 1ULL) == 0ULL) {
                uint32_t pw[16], out16[16];
                memcpy(pw, stack[--sp], 32u); memcpy(pw + 8, cv, 32u);
                compress(IV, pw, 0ULL, 64u, 4u, out16);
                memcpy(cv, out16, 32u);
                tc >>= 1;
            }
            memcpy(stack[sp++], cv, 32u);
        } else {
            while (sp > 1u) {
                uint32_t pw[16], out16[16];
                memcpy(pw, stack[--sp], 32u); memcpy(pw + 8, cv, 32u);
                compress(IV, pw, 0ULL, 64u, 4u, out16);
                memcpy(cv, out16, 32u);
            }
            uint32_t rw[16], out16[16];
            memcpy(rw, stack[0], 32u); memcpy(rw + 8, cv, 32u);
            compress(IV, rw, 0ULL, 64u, 4u | 8u, out16);
            for (int i = 0; i < 8; i++) st32(out32 + 4 * i, out16[i]);
            return;
        }
    }
}

int main(void) {
    memset(g_disk, 0, sizeof(g_disk));
    noble_blk_register_blake3_fn(host_blake3);
    noble_blk_host_attach_mock(MOCK_SECTORS, mock_disk_io);

    /* 1. Blank disk -> auto-format and mount */
    assert(noble_fs_init() == 0);
    noble_fs_stats_t st;
    noble_fs_get_stats(&st);
    assert(st.mounted == 1u && st.corrupt == 0u && st.entry_count == 0u);
    assert(st.total_blocks == 256ULL && st.next_free_block == 8ULL);

    /* 2. Write hello.txt -> verify BLAKE3 + read back */
    const char *msg = "noble_os_lives";
    uint8_t wb3[32], rb3[32], expected_b3[32];
    host_blake3((const uint8_t *)msg, 14u, expected_b3);
    assert(noble_fs_write("hello.txt", (const uint8_t *)msg, 14u, wb3) == 14);
    assert(memcmp(wb3, expected_b3, 32u) == 0);

    uint8_t rbuf[64] = {0};
    size_t rlen = 0u;
    assert(noble_fs_read("hello.txt", rbuf, sizeof(rbuf), &rlen, rb3) == 14);
    assert(rlen == 14u && memcmp(rbuf, msg, 14u) == 0 && memcmp(rb3, expected_b3, 32u) == 0);

    /* 3. Multi-block file (5000B -> 2 blocks) + empty file (0B -> 0 blocks) */
    uint8_t big[5000], big_out[5000];
    for (size_t i = 0; i < sizeof(big); i++) big[i] = (uint8_t)((i * 29u + 7u) & 0xFFu);
    assert(noble_fs_write("big.bin", big, sizeof(big), NULL) == 5000);
    assert(noble_fs_write("empty.txt", NULL, 0u, NULL) == 0);
    assert(noble_fs_read("big.bin", big_out, sizeof(big_out), &rlen, NULL) == 5000);
    assert(rlen == 5000u && memcmp(big, big_out, 5000u) == 0);
    assert(noble_fs_read("empty.txt", rbuf, sizeof(rbuf), &rlen, NULL) == 0 && rlen == 0u);

    /* 4. Invalid filenames rejected */
    assert(noble_fs_write("", (const uint8_t *)"x", 1u, NULL) == NOBLE_FS_ERR_INVALID_ARG);
    assert(noble_fs_write("bad/name", (const uint8_t *)"x", 1u, NULL) == NOBLE_FS_ERR_INVALID_ARG);
    assert(noble_fs_write("has space", (const uint8_t *)"x", 1u, NULL) == NOBLE_FS_ERR_INVALID_ARG);

    /* 5. Simulated reboot (remount from same disk image) -> all 3 files persist */
    assert(noble_fs_init() == 0);
    noble_fs_get_stats(&st);
    assert(st.mounted == 1u && st.entry_count == 3u && st.next_free_block == 11ULL);
    memset(rbuf, 0, sizeof(rbuf));
    assert(noble_fs_read("hello.txt", rbuf, sizeof(rbuf), &rlen, NULL) == 14);
    assert(memcmp(rbuf, msg, 14u) == 0);

    /* 6. Append-only overwrite: old Block 8 stays intact while hello.txt points to Block 11 */
    const char *msg2 = "noble_os_v2";
    assert(noble_fs_write("hello.txt", (const uint8_t *)msg2, 11u, NULL) == 11);
    assert(memcmp(&g_disk[8ULL * 4096ULL], msg, 14u) == 0); /* old block untouched! */
    noble_fs_get_stats(&st);
    assert(st.entry_count == 3u && st.next_free_block == 12ULL);
    assert(noble_fs_read("hello.txt", rbuf, sizeof(rbuf), &rlen, NULL) == 11);
    assert(memcmp(rbuf, msg2, 11u) == 0);

    /* 7. Bit-flip in data block 11 -> FAIL CLOSED with NOBLE_FS_ERR_CORRUPT (-10) */
    g_disk[11ULL * 4096ULL + 3u] ^= 0x01u;
    assert(noble_fs_read("hello.txt", rbuf, sizeof(rbuf), &rlen, NULL) == NOBLE_FS_ERR_CORRUPT);
    g_disk[11ULL * 4096ULL + 3u] ^= 0x01u;
    assert(noble_fs_read("hello.txt", rbuf, sizeof(rbuf), &rlen, NULL) == 11);

    /* 8. Bit-flip in directory block 1 -> remount fails closed */
    g_disk[1ULL * 4096ULL + 12u] ^= 0x80u;
    assert(noble_fs_init() == NOBLE_FS_ERR_CORRUPT);
    noble_fs_get_stats(&st);
    assert(st.mounted == 0u && st.corrupt == 1u);
    g_disk[1ULL * 4096ULL + 12u] ^= 0x80u;
    assert(noble_fs_init() == 0);

    /* 9. Bit-flip in superblock block 0 -> remount fails closed; mkfs recovers cleanly */
    g_disk[20u] ^= 0x01u;
    assert(noble_fs_init() == NOBLE_FS_ERR_CORRUPT);
    assert(noble_fs_mkfs() == 0);
    noble_fs_get_stats(&st);
    assert(st.mounted == 1u && st.corrupt == 0u && st.entry_count == 0u);

    return 0;
}
"#;
        std::fs::write(&harness_c, harness_src).expect("write harness.c");

        let link_out = Command::new(&clang)
            .args([
                "-std=c11",
                "-O2",
                "-DNOBLE_BLK_HOST_TEST",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-I",
            ])
            .arg(&dir)
            .arg(&harness_c)
            .arg(&blk_o)
            .args(["-o"])
            .arg(&harness_bin)
            .output()
            .expect("link host cafs test harness");
        assert!(
            link_out.status.success(),
            "host cafs link failed:\n{}",
            String::from_utf8_lossy(&link_out.stderr)
        );

        let run_out = Command::new(&harness_bin)
            .output()
            .expect("run host cafs test harness");
        assert!(
            run_out.status.success(),
            "host cafs test harness failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&run_out.stdout),
            String::from_utf8_lossy(&run_out.stderr)
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}

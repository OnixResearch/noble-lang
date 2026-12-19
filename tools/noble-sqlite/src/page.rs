//! SQLite3 format v3 100-byte database header, B-tree page headers, cell codecs, and overflow math.

use crate::varint::{decode_signed_varint, decode_varint, push_signed_varint, push_varint};
use crate::{SqliteError, SqliteResult, DEFAULT_PAGE_SIZE};

/// Exact 16-byte SQLite3 file format header magic (`"SQLite format 3\0"`).
pub const SQLITE_HEADER_MAGIC: [u8; 16] = *b"SQLite format 3\0";

/// Exact SQLite3 database file header size in bytes (stored at start of Page 1).
pub const DB_HEADER_SIZE: usize = 100;

/// SQLite3 version number stamped in headers written by NobleSQLite (3.53.3).
pub const NOBLE_SQLITE_VERSION_NUMBER: u32 = 3_053_003;

/// Maximum fragmented free bytes allowed in a valid SQLite3 B-tree page header.
pub const MAX_FRAGMENTED_FREE_BYTES: u8 = 60;

/// Validated 1-based SQLite3 page number (`1..=u32::MAX`).
///
/// Private inner field makes page number `0` unrepresentable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PageNumber(u32);

impl PageNumber {
    pub const PAGE_ONE: Self = Self(1);

    pub fn new(raw: u32) -> SqliteResult<Self> {
        if raw == 0 {
            return Err(SqliteError::PageCorrupt(
                "page number 0 is invalid in SQLite3".to_string(),
            ));
        }
        Ok(Self(raw))
    }

    pub fn get(self) -> u32 {
        self.0
    }

    pub fn as_zero_based_index(self) -> usize {
        (self.0 - 1) as usize
    }
}

/// Closed SQLite3 B-tree page type enum.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PageType {
    IndexInterior,
    TableInterior,
    IndexLeaf,
    TableLeaf,
}

impl PageType {
    pub fn from_byte(byte: u8) -> SqliteResult<Self> {
        match byte {
            0x02 => Ok(Self::IndexInterior),
            0x05 => Ok(Self::TableInterior),
            0x0A => Ok(Self::IndexLeaf),
            0x0D => Ok(Self::TableLeaf),
            other => Err(SqliteError::PageCorrupt(format!(
                "invalid B-tree page type byte 0x{:02X}",
                other
            ))),
        }
    }

    pub fn to_byte(self) -> u8 {
        match self {
            Self::IndexInterior => 0x02,
            Self::TableInterior => 0x05,
            Self::IndexLeaf => 0x0A,
            Self::TableLeaf => 0x0D,
        }
    }

    pub fn is_interior(self) -> bool {
        match self {
            Self::IndexInterior | Self::TableInterior => true,
            Self::IndexLeaf | Self::TableLeaf => false,
        }
    }

    pub fn header_size(self) -> usize {
        if self.is_interior() {
            12
        } else {
            8
        }
    }
}

/// Exact 100-byte SQLite3 format v3 database header.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DbHeader {
    pub page_size: u32,
    pub write_version: u8,
    pub read_version: u8,
    pub reserved_space: u8,
    pub max_payload_frac: u8,
    pub min_payload_frac: u8,
    pub leaf_payload_frac: u8,
    pub file_change_counter: u32,
    pub db_size_pages: u32,
    pub first_freelist_trunk_page: u32,
    pub freelist_page_count: u32,
    pub schema_cookie: u32,
    pub schema_format: u32,
    pub default_cache_size: u32,
    pub largest_root_btree_page: u32,
    pub text_encoding: u32,
    pub user_version: u32,
    pub incremental_vacuum: u32,
    pub application_id: u32,
    pub reserved_zeros: [u8; 20],
    pub version_valid_for: u32,
    pub sqlite_version: u32,
}

impl DbHeader {
    /// Construct a fresh standard SQLite3 v3 header for a 1-page UTF-8 database.
    pub fn new_default(page_size: u32) -> SqliteResult<Self> {
        validate_page_size(page_size)?;
        Ok(Self {
            page_size,
            write_version: 1,
            read_version: 1,
            reserved_space: 0,
            max_payload_frac: 64,
            min_payload_frac: 32,
            leaf_payload_frac: 32,
            file_change_counter: 1,
            db_size_pages: 1,
            first_freelist_trunk_page: 0,
            freelist_page_count: 0,
            schema_cookie: 0,
            schema_format: 4,
            default_cache_size: 0,
            largest_root_btree_page: 0,
            text_encoding: 1,
            user_version: 0,
            incremental_vacuum: 0,
            application_id: 0,
            reserved_zeros: [0u8; 20],
            version_valid_for: 1,
            sqlite_version: NOBLE_SQLITE_VERSION_NUMBER,
        })
    }

    pub fn new_4096() -> Self {
        Self {
            page_size: DEFAULT_PAGE_SIZE,
            write_version: 1,
            read_version: 1,
            reserved_space: 0,
            max_payload_frac: 64,
            min_payload_frac: 32,
            leaf_payload_frac: 32,
            file_change_counter: 1,
            db_size_pages: 1,
            first_freelist_trunk_page: 0,
            freelist_page_count: 0,
            schema_cookie: 0,
            schema_format: 4,
            default_cache_size: 0,
            largest_root_btree_page: 0,
            text_encoding: 1,
            user_version: 0,
            incremental_vacuum: 0,
            application_id: 0,
            reserved_zeros: [0u8; 20],
            version_valid_for: 1,
            sqlite_version: NOBLE_SQLITE_VERSION_NUMBER,
        }
    }

    /// Usable bytes per page (`page_size - reserved_space`).
    pub fn usable_size(&self) -> SqliteResult<usize> {
        let usable = self
            .page_size
            .checked_sub(u32::from(self.reserved_space))
            .ok_or_else(|| {
                SqliteError::PageCorrupt("reserved_space exceeds page_size".to_string())
            })?;
        if usable < 480 {
            return Err(SqliteError::PageCorrupt(format!(
                "usable page size {} is below SQLite3 minimum 480",
                usable
            )));
        }
        Ok(usable as usize)
    }

    /// Parse and strictly validate all 100 bytes of an SQLite3 database header.
    pub fn decode(bytes: &[u8]) -> SqliteResult<Self> {
        let hdr = bytes.get(0..DB_HEADER_SIZE).ok_or_else(|| {
            SqliteError::PageCorrupt(format!(
                "database header truncated: got {} bytes, need {}",
                bytes.len(),
                DB_HEADER_SIZE
            ))
        })?;

        if hdr[0..16] != SQLITE_HEADER_MAGIC {
            return Err(SqliteError::PageCorrupt(
                "invalid SQLite3 header magic".to_string(),
            ));
        }

        let raw_page_size = u16::from_be_bytes([hdr[16], hdr[17]]);
        let page_size = if raw_page_size == 1 {
            65536u32
        } else {
            u32::from(raw_page_size)
        };
        validate_page_size(page_size)?;

        let write_version = hdr[18];
        let read_version = hdr[19];
        if (write_version != 1 && write_version != 2) || (read_version != 1 && read_version != 2) {
            return Err(SqliteError::PageCorrupt(format!(
                "unsupported SQLite3 format versions write={} read={}",
                write_version, read_version
            )));
        }

        let reserved_space = hdr[20];
        if page_size.saturating_sub(u32::from(reserved_space)) < 480 {
            return Err(SqliteError::PageCorrupt(format!(
                "invalid reserved_space {} for page_size {}",
                reserved_space, page_size
            )));
        }

        let max_payload_frac = hdr[21];
        let min_payload_frac = hdr[22];
        let leaf_payload_frac = hdr[23];
        if max_payload_frac != 64 || min_payload_frac != 32 || leaf_payload_frac != 32 {
            return Err(SqliteError::PageCorrupt(format!(
                "corrupt payload fractions ({}, {}, {}); expected (64, 32, 32)",
                max_payload_frac, min_payload_frac, leaf_payload_frac
            )));
        }

        let file_change_counter = read_be_u32(hdr, 24)?;
        let db_size_pages = read_be_u32(hdr, 28)?;
        let first_freelist_trunk_page = read_be_u32(hdr, 32)?;
        let freelist_page_count = read_be_u32(hdr, 36)?;
        let schema_cookie = read_be_u32(hdr, 40)?;
        let schema_format = read_be_u32(hdr, 44)?;
        if schema_format != 0 && !(1..=4).contains(&schema_format) {
            return Err(SqliteError::PageCorrupt(format!(
                "unsupported schema format number {}",
                schema_format
            )));
        }
        let default_cache_size = read_be_u32(hdr, 48)?;
        let largest_root_btree_page = read_be_u32(hdr, 52)?;
        let text_encoding = read_be_u32(hdr, 56)?;
        if text_encoding != 0 && text_encoding != 1 {
            return Err(SqliteError::PageCorrupt(format!(
                "unsupported text encoding {} (only UTF-8 = 1 supported)",
                text_encoding
            )));
        }
        let user_version = read_be_u32(hdr, 60)?;
        let incremental_vacuum = read_be_u32(hdr, 64)?;
        let application_id = read_be_u32(hdr, 68)?;

        let mut reserved_zeros = [0u8; 20];
        reserved_zeros.copy_from_slice(&hdr[72..92]);
        if reserved_zeros.iter().any(|b| *b != 0) {
            return Err(SqliteError::PageCorrupt(
                "non-zero byte in SQLite3 reserved header region [72..92]".to_string(),
            ));
        }

        let version_valid_for = read_be_u32(hdr, 92)?;
        let sqlite_version = read_be_u32(hdr, 96)?;

        Ok(Self {
            page_size,
            write_version,
            read_version,
            reserved_space,
            max_payload_frac,
            min_payload_frac,
            leaf_payload_frac,
            file_change_counter,
            db_size_pages,
            first_freelist_trunk_page,
            freelist_page_count,
            schema_cookie,
            schema_format,
            default_cache_size,
            largest_root_btree_page,
            text_encoding,
            user_version,
            incremental_vacuum,
            application_id,
            reserved_zeros,
            version_valid_for,
            sqlite_version,
        })
    }

    /// Encode all 100 bytes explicitly without struct wildcards.
    pub fn encode(&self) -> SqliteResult<[u8; DB_HEADER_SIZE]> {
        let DbHeader {
            page_size,
            write_version,
            read_version,
            reserved_space,
            max_payload_frac,
            min_payload_frac,
            leaf_payload_frac,
            file_change_counter,
            db_size_pages,
            first_freelist_trunk_page,
            freelist_page_count,
            schema_cookie,
            schema_format,
            default_cache_size,
            largest_root_btree_page,
            text_encoding,
            user_version,
            incremental_vacuum,
            application_id,
            reserved_zeros,
            version_valid_for,
            sqlite_version,
        } = *self;

        validate_page_size(page_size)?;
        let raw_page_size: u16 = if page_size == 65536 {
            1
        } else {
            u16::try_from(page_size).map_err(|_| {
                SqliteError::PageCorrupt(format!("page_size {} exceeds u16", page_size))
            })?
        };

        let mut out = [0u8; DB_HEADER_SIZE];
        out[0..16].copy_from_slice(&SQLITE_HEADER_MAGIC);
        out[16..18].copy_from_slice(&raw_page_size.to_be_bytes());
        out[18] = write_version;
        out[19] = read_version;
        out[20] = reserved_space;
        out[21] = max_payload_frac;
        out[22] = min_payload_frac;
        out[23] = leaf_payload_frac;
        out[24..28].copy_from_slice(&file_change_counter.to_be_bytes());
        out[28..32].copy_from_slice(&db_size_pages.to_be_bytes());
        out[32..36].copy_from_slice(&first_freelist_trunk_page.to_be_bytes());
        out[36..40].copy_from_slice(&freelist_page_count.to_be_bytes());
        out[40..44].copy_from_slice(&schema_cookie.to_be_bytes());
        out[44..48].copy_from_slice(&schema_format.to_be_bytes());
        out[48..52].copy_from_slice(&default_cache_size.to_be_bytes());
        out[52..56].copy_from_slice(&largest_root_btree_page.to_be_bytes());
        out[56..60].copy_from_slice(&text_encoding.to_be_bytes());
        out[60..64].copy_from_slice(&user_version.to_be_bytes());
        out[64..68].copy_from_slice(&incremental_vacuum.to_be_bytes());
        out[68..72].copy_from_slice(&application_id.to_be_bytes());
        out[72..92].copy_from_slice(&reserved_zeros);
        out[92..96].copy_from_slice(&version_valid_for.to_be_bytes());
        out[96..100].copy_from_slice(&sqlite_version.to_be_bytes());
        Ok(out)
    }
}

/// Validate SQLite3 page size: power of two between 512 and 65536 inclusive.
pub fn validate_page_size(page_size: u32) -> SqliteResult<()> {
    if !(512..=65536).contains(&page_size) || !page_size.is_power_of_two() {
        return Err(SqliteError::PageCorrupt(format!(
            "invalid SQLite3 page size {}",
            page_size
        )));
    }
    Ok(())
}

/// Validated B-tree page header.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BTreePageHeader {
    pub page_type: PageType,
    pub first_freeblock: u16,
    pub cell_count: u16,
    pub cell_content_area: usize,
    pub fragmented_free_bytes: u8,
    pub right_most_pointer: Option<PageNumber>,
}

impl BTreePageHeader {
    /// Byte offset within a page where the B-tree header starts (100 for page 1, 0 otherwise).
    pub fn base_offset(page_no: PageNumber) -> usize {
        if page_no == PageNumber::PAGE_ONE {
            DB_HEADER_SIZE
        } else {
            0
        }
    }

    /// Decode and bounds-validate a B-tree page header and its cell pointer array.
    pub fn decode(page_no: PageNumber, page_bytes: &[u8], usable_size: usize) -> SqliteResult<Self> {
        if usable_size > page_bytes.len() || usable_size < 480 {
            return Err(SqliteError::PageCorrupt(format!(
                "invalid page buffer len {} for usable_size {}",
                page_bytes.len(),
                usable_size
            )));
        }

        let base = Self::base_offset(page_no);
        let type_byte = *page_bytes.get(base).ok_or_else(|| {
            SqliteError::PageCorrupt(format!("page {} truncated at header byte 0", page_no.get()))
        })?;
        let page_type = PageType::from_byte(type_byte)?;
        let hdr_len = page_type.header_size();
        let hdr_end = base
            .checked_add(hdr_len)
            .ok_or_else(|| SqliteError::PageCorrupt("page header offset overflow".to_string()))?;
        let hdr = page_bytes.get(base..hdr_end).ok_or_else(|| {
            SqliteError::PageCorrupt(format!("page {} header truncated", page_no.get()))
        })?;

        let first_freeblock = u16::from_be_bytes([hdr[1], hdr[2]]);
        let cell_count = u16::from_be_bytes([hdr[3], hdr[4]]);
        let raw_content_area = u16::from_be_bytes([hdr[5], hdr[6]]);
        let cell_content_area = if raw_content_area == 0 {
            if usable_size == 65536 {
                65536usize
            } else if cell_count == 0 {
                usable_size
            } else {
                return Err(SqliteError::PageCorrupt(format!(
                    "page {} has cell_content_area=0 with {} cells and usable_size={}",
                    page_no.get(),
                    cell_count,
                    usable_size
                )));
            }
        } else {
            usize::from(raw_content_area)
        };
        let fragmented_free_bytes = hdr[7];
        if fragmented_free_bytes > MAX_FRAGMENTED_FREE_BYTES {
            return Err(SqliteError::PageCorrupt(format!(
                "page {} fragmented_free_bytes {} exceeds maximum {}",
                page_no.get(),
                fragmented_free_bytes,
                MAX_FRAGMENTED_FREE_BYTES
            )));
        }

        let right_most_pointer = if page_type.is_interior() {
            let raw_ptr = u32::from_be_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]);
            Some(PageNumber::new(raw_ptr)?)
        } else {
            None
        };

        let ptr_array_bytes = usize::from(cell_count)
            .checked_mul(2)
            .ok_or_else(|| SqliteError::PageCorrupt("cell pointer array size overflow".to_string()))?;
        let ptr_array_end = hdr_end
            .checked_add(ptr_array_bytes)
            .ok_or_else(|| SqliteError::PageCorrupt("cell pointer array end overflow".to_string()))?;

        if cell_content_area > usable_size || ptr_array_end > cell_content_area {
            return Err(SqliteError::PageCorrupt(format!(
                "page {} cell pointer array end {} overlaps cell_content_area {} (usable {})",
                page_no.get(),
                ptr_array_end,
                cell_content_area,
                usable_size
            )));
        }

        if first_freeblock != 0 {
            let fb = usize::from(first_freeblock);
            if fb < cell_content_area || fb + 4 > usable_size {
                return Err(SqliteError::PageCorrupt(format!(
                    "page {} first_freeblock {} out of bounds [{}..{})",
                    page_no.get(),
                    fb,
                    cell_content_area,
                    usable_size
                )));
            }
        }

        // Validate every cell pointer lies within [cell_content_area, usable_size).
        for idx in 0..usize::from(cell_count) {
            let off = hdr_end + idx * 2;
            let ptr = usize::from(u16::from_be_bytes([page_bytes[off], page_bytes[off + 1]]));
            if ptr < cell_content_area || ptr >= usable_size {
                return Err(SqliteError::PageCorrupt(format!(
                    "page {} cell pointer {} = {} out of bounds [{}..{})",
                    page_no.get(),
                    idx,
                    ptr,
                    cell_content_area,
                    usable_size
                )));
            }
        }

        Ok(Self {
            page_type,
            first_freeblock,
            cell_count,
            cell_content_area,
            fragmented_free_bytes,
            right_most_pointer,
        })
    }

    /// Read the cell offset at index `idx` (`0..cell_count`).
    pub fn cell_pointer(
        &self,
        page_no: PageNumber,
        page_bytes: &[u8],
        idx: usize,
    ) -> SqliteResult<usize> {
        if idx >= usize::from(self.cell_count) {
            return Err(SqliteError::PageCorrupt(format!(
                "cell index {} >= cell_count {} on page {}",
                idx,
                self.cell_count,
                page_no.get()
            )));
        }
        let base = Self::base_offset(page_no) + self.page_type.header_size();
        let pos = base + idx * 2;
        let b0 = *page_bytes.get(pos).ok_or_else(|| {
            SqliteError::PageCorrupt("cell pointer low byte OOB".to_string())
        })?;
        let b1 = *page_bytes.get(pos + 1).ok_or_else(|| {
            SqliteError::PageCorrupt("cell pointer high byte OOB".to_string())
        })?;
        Ok(usize::from(u16::from_be_bytes([b0, b1])))
    }
}

/// Exact SQLite3 local payload size for a Table B-Tree Leaf (`0x0D`) cell.
pub fn table_leaf_local_size(payload_len: usize, usable_size: usize) -> usize {
    let u = usable_size;
    let x = u.saturating_sub(35);
    if payload_len <= x {
        return payload_len;
    }
    let m = ((u.saturating_sub(12)) * 32 / 255).saturating_sub(23);
    let denom = u.saturating_sub(4).max(1);
    let k = m + ((payload_len.saturating_sub(m)) % denom);
    if k <= x {
        k
    } else {
        m
    }
}

/// Exact SQLite3 local payload size for an Index B-Tree (`0x0A` / `0x02`) cell.
pub fn index_local_size(payload_len: usize, usable_size: usize) -> usize {
    let u = usable_size;
    let x = ((u.saturating_sub(12)) * 64 / 255).saturating_sub(23);
    if payload_len <= x {
        return payload_len;
    }
    let m = ((u.saturating_sub(12)) * 32 / 255).saturating_sub(23);
    let denom = u.saturating_sub(4).max(1);
    let k = m + ((payload_len.saturating_sub(m)) % denom);
    if k <= x {
        k
    } else {
        m
    }
}

/// Parsed view of a Table Leaf (`0x0D`) cell.
#[derive(Debug, Clone)]
pub struct TableLeafCell<'a> {
    pub rowid: i64,
    pub total_payload_len: usize,
    pub local_payload: &'a [u8],
    pub first_overflow_page: Option<PageNumber>,
    pub raw_cell_len: usize,
}

/// Parse a Table Leaf (`0x0D`) cell starting at `offset` within `page_bytes[..usable_size]`.
pub fn parse_table_leaf_cell(
    page_bytes: &[u8],
    offset: usize,
    usable_size: usize,
) -> SqliteResult<TableLeafCell<'_>> {
    let slice = page_bytes.get(offset..usable_size).ok_or_else(|| {
        SqliteError::PageCorrupt(format!("table leaf cell offset {} OOB", offset))
    })?;
    let (payload_u64, len1) = decode_varint(slice)?;
    let total_payload_len = usize::try_from(payload_u64).map_err(|_| {
        SqliteError::PageCorrupt("table leaf payload length exceeds usize".to_string())
    })?;
    let after_len = slice.get(len1..).ok_or_else(|| {
        SqliteError::PageCorrupt("table leaf cell truncated before rowid".to_string())
    })?;
    let (rowid, len2) = decode_signed_varint(after_len)?;

    let local_len = table_leaf_local_size(total_payload_len, usable_size);
    let payload_start = len1
        .checked_add(len2)
        .ok_or_else(|| SqliteError::PageCorrupt("table leaf cell offset overflow".to_string()))?;
    let payload_end = payload_start
        .checked_add(local_len)
        .ok_or_else(|| SqliteError::PageCorrupt("table leaf local payload overflow".to_string()))?;
    let local_payload = slice.get(payload_start..payload_end).ok_or_else(|| {
        SqliteError::PageCorrupt(format!(
            "table leaf local payload truncated: need {}..{}, avail {}",
            payload_start,
            payload_end,
            slice.len()
        ))
    })?;

    let (first_overflow_page, raw_cell_len) = if local_len < total_payload_len {
        let ovf_end = payload_end
            .checked_add(4)
            .ok_or_else(|| SqliteError::PageCorrupt("overflow pointer offset overflow".to_string()))?;
        let ovf_bytes = slice.get(payload_end..ovf_end).ok_or_else(|| {
            SqliteError::PageCorrupt("table leaf cell truncated before overflow page".to_string())
        })?;
        let ovf_raw = u32::from_be_bytes([ovf_bytes[0], ovf_bytes[1], ovf_bytes[2], ovf_bytes[3]]);
        (Some(PageNumber::new(ovf_raw)?), ovf_end)
    } else {
        (None, payload_end)
    };

    Ok(TableLeafCell {
        rowid,
        total_payload_len,
        local_payload,
        first_overflow_page,
        raw_cell_len,
    })
}

/// Encode a Table Leaf (`0x0D`) cell from its rowid, total payload length, local slice, and optional overflow page.
pub fn encode_table_leaf_cell(
    rowid: i64,
    total_payload_len: usize,
    local_payload: &[u8],
    first_overflow_page: Option<PageNumber>,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(18 + local_payload.len() + 4);
    push_varint(&mut out, total_payload_len as u64);
    push_signed_varint(&mut out, rowid);
    out.extend_from_slice(local_payload);
    if let Some(ovf) = first_overflow_page {
        out.extend_from_slice(&ovf.get().to_be_bytes());
    }
    out
}

/// Parsed Table Interior (`0x05`) cell.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TableInteriorCell {
    pub left_child: PageNumber,
    pub key: i64,
}

/// Parse a Table Interior (`0x05`) cell at `offset`.
pub fn parse_table_interior_cell(
    page_bytes: &[u8],
    offset: usize,
    usable_size: usize,
) -> SqliteResult<TableInteriorCell> {
    let slice = page_bytes.get(offset..usable_size).ok_or_else(|| {
        SqliteError::PageCorrupt(format!("table interior cell offset {} OOB", offset))
    })?;
    let ptr_bytes = slice.get(0..4).ok_or_else(|| {
        SqliteError::PageCorrupt("table interior cell truncated before child pointer".to_string())
    })?;
    let left_child = PageNumber::new(u32::from_be_bytes([
        ptr_bytes[0],
        ptr_bytes[1],
        ptr_bytes[2],
        ptr_bytes[3],
    ]))?;
    let (key, _) = decode_signed_varint(&slice[4..])?;
    Ok(TableInteriorCell { left_child, key })
}

/// Encode a Table Interior (`0x05`) cell.
pub fn encode_table_interior_cell(cell: TableInteriorCell) -> Vec<u8> {
    let TableInteriorCell { left_child, key } = cell;
    let mut out = Vec::with_capacity(13);
    out.extend_from_slice(&left_child.get().to_be_bytes());
    push_signed_varint(&mut out, key);
    out
}

/// Parsed Index Leaf (`0x0A`) or Index Interior (`0x02`) cell.
#[derive(Debug, Clone)]
pub struct IndexCell<'a> {
    pub left_child: Option<PageNumber>,
    pub total_payload_len: usize,
    pub local_payload: &'a [u8],
    pub first_overflow_page: Option<PageNumber>,
    pub raw_cell_len: usize,
}

/// Parse an Index Leaf (`0x0A`) or Index Interior (`0x02`) cell at `offset`.
pub fn parse_index_cell(
    page_bytes: &[u8],
    offset: usize,
    usable_size: usize,
    is_interior: bool,
) -> SqliteResult<IndexCell<'_>> {
    let slice = page_bytes.get(offset..usable_size).ok_or_else(|| {
        SqliteError::PageCorrupt(format!("index cell offset {} OOB", offset))
    })?;
    let (left_child, payload_varint_off) = if is_interior {
        let p = slice.get(0..4).ok_or_else(|| {
            SqliteError::PageCorrupt("index interior cell truncated before child ptr".to_string())
        })?;
        let child = PageNumber::new(u32::from_be_bytes([p[0], p[1], p[2], p[3]]))?;
        (Some(child), 4usize)
    } else {
        (None, 0usize)
    };

    let (payload_u64, vlen) = decode_varint(&slice[payload_varint_off..])?;
    let total_payload_len = usize::try_from(payload_u64).map_err(|_| {
        SqliteError::PageCorrupt("index cell payload length exceeds usize".to_string())
    })?;
    let local_len = index_local_size(total_payload_len, usable_size);
    let payload_start = payload_varint_off
        .checked_add(vlen)
        .ok_or_else(|| SqliteError::PageCorrupt("index cell payload start overflow".to_string()))?;
    let payload_end = payload_start
        .checked_add(local_len)
        .ok_or_else(|| SqliteError::PageCorrupt("index cell payload end overflow".to_string()))?;
    let local_payload = slice.get(payload_start..payload_end).ok_or_else(|| {
        SqliteError::PageCorrupt("index cell local payload truncated".to_string())
    })?;

    let (first_overflow_page, raw_cell_len) = if local_len < total_payload_len {
        let ovf_end = payload_end
            .checked_add(4)
            .ok_or_else(|| SqliteError::PageCorrupt("index overflow ptr offset overflow".to_string()))?;
        let ovf_bytes = slice.get(payload_end..ovf_end).ok_or_else(|| {
            SqliteError::PageCorrupt("index cell truncated before overflow ptr".to_string())
        })?;
        let ovf_raw = u32::from_be_bytes([ovf_bytes[0], ovf_bytes[1], ovf_bytes[2], ovf_bytes[3]]);
        (Some(PageNumber::new(ovf_raw)?), ovf_end)
    } else {
        (None, payload_end)
    };

    Ok(IndexCell {
        left_child,
        total_payload_len,
        local_payload,
        first_overflow_page,
        raw_cell_len,
    })
}

/// Encode an Index Leaf (`0x0A`) or Index Interior (`0x02`) cell.
pub fn encode_index_cell(
    left_child: Option<PageNumber>,
    total_payload_len: usize,
    local_payload: &[u8],
    first_overflow_page: Option<PageNumber>,
) -> Vec<u8> {
    let mut out = Vec::with_capacity(14 + local_payload.len() + 4);
    if let Some(child) = left_child {
        out.extend_from_slice(&child.get().to_be_bytes());
    }
    push_varint(&mut out, total_payload_len as u64);
    out.extend_from_slice(local_payload);
    if let Some(ovf) = first_overflow_page {
        out.extend_from_slice(&ovf.get().to_be_bytes());
    }
    out
}

/// Build a freshly compacted B-tree page with zero freeblocks and zero fragmentation.
///
/// Returns `Ok(None)` if the provided cells do not fit on a single page (signaling a split).
pub fn build_compacted_page(
    page_no: PageNumber,
    page1_db_header: Option<&[u8; DB_HEADER_SIZE]>,
    page_type: PageType,
    right_most_pointer: Option<PageNumber>,
    cells: &[Vec<u8>],
    page_size: usize,
    usable_size: usize,
) -> SqliteResult<Option<Vec<u8>>> {
    if page_type.is_interior() != right_most_pointer.is_some() {
        return Err(SqliteError::PageCorrupt(
            "interior page requires right_most_pointer and leaf forbids it".to_string(),
        ));
    }
    if cells.len() > usize::from(u16::MAX) {
        return Ok(None);
    }

    let base = BTreePageHeader::base_offset(page_no);
    let hdr_len = page_type.header_size();
    let ptr_array_start = base + hdr_len;
    let ptr_array_end = ptr_array_start + cells.len() * 2;
    let total_cell_bytes: usize = cells.iter().map(Vec::len).sum();

    if ptr_array_end + total_cell_bytes > usable_size {
        return Ok(None);
    }

    let mut page = vec![0u8; page_size];
    if page_no == PageNumber::PAGE_ONE {
        let db_hdr = page1_db_header.ok_or_else(|| {
            SqliteError::PageCorrupt("page 1 requires 100-byte DbHeader".to_string())
        })?;
        page[0..DB_HEADER_SIZE].copy_from_slice(db_hdr);
    }

    let mut cursor = usable_size;
    for (idx, cell) in cells.iter().enumerate() {
        cursor -= cell.len();
        page[cursor..cursor + cell.len()].copy_from_slice(cell);
        let ptr_u16 = u16::try_from(cursor).map_err(|_| {
            SqliteError::PageCorrupt("cell pointer exceeds u16".to_string())
        })?;
        let ptr_pos = ptr_array_start + idx * 2;
        page[ptr_pos..ptr_pos + 2].copy_from_slice(&ptr_u16.to_be_bytes());
    }

    let cell_content_u16: u16 = if cursor == 65536 {
        0
    } else {
        u16::try_from(cursor).map_err(|_| {
            SqliteError::PageCorrupt("cell_content_area exceeds u16".to_string())
        })?
    };

    page[base] = page_type.to_byte();
    page[base + 1..base + 3].copy_from_slice(&0u16.to_be_bytes()); // first_freeblock = 0
    page[base + 3..base + 5].copy_from_slice(&(cells.len() as u16).to_be_bytes());
    page[base + 5..base + 7].copy_from_slice(&cell_content_u16.to_be_bytes());
    page[base + 7] = 0u8; // fragmented_free_bytes = 0
    if let Some(rmp) = right_most_pointer {
        page[base + 8..base + 12].copy_from_slice(&rmp.get().to_be_bytes());
    }

    Ok(Some(page))
}

fn read_be_u32(buf: &[u8], offset: usize) -> SqliteResult<u32> {
    let slice = buf.get(offset..offset + 4).ok_or_else(|| {
        SqliteError::PageCorrupt(format!("u32 read OOB at offset {}", offset))
    })?;
    Ok(u32::from_be_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

//! Real SQLite3 B-tree storage engine (Table B+Trees `0x0D`/`0x05`, Index B-Trees `0x0A`/`0x02`,
//! overflow chains, and SQLite3 freelist trunk/leaf page management).

use std::cmp::Ordering;
use std::collections::{BTreeSet, HashSet};

use crate::page::{
    build_compacted_page, encode_index_cell, encode_table_interior_cell, encode_table_leaf_cell,
    index_local_size, parse_index_cell, parse_table_interior_cell, parse_table_leaf_cell,
    table_leaf_local_size, BTreePageHeader, DbHeader, PageNumber, PageType, TableInteriorCell,
    DB_HEADER_SIZE,
};
use crate::varint::decode_record;
use crate::{SqliteError, SqliteResult, Value};

/// Maximum B-tree depth allowed before treating a tree as cyclic/corrupt.
const MAX_BTREE_DEPTH: usize = 64;

/// Maximum overflow chain length guard against cyclic corruption.
const MAX_OVERFLOW_PAGES: usize = 65_536;

/// In-memory page cache & pager backed by exact SQLite3 format v3 pages.
#[derive(Debug, Clone)]
pub struct PageStore {
    pub header: DbHeader,
    pages: Vec<Vec<u8>>,
    dirty_pages: BTreeSet<u32>,
}

impl PageStore {
    /// Create a brand-new 1-page SQLite3 v3 database with an empty `sqlite_master` on page 1.
    pub fn new_empty(page_size: u32) -> SqliteResult<Self> {
        let header = DbHeader::new_default(page_size)?;
        let usable = header.usable_size()?;
        let db_hdr_bytes = header.encode()?;
        let page1 = build_compacted_page(
            PageNumber::PAGE_ONE,
            Some(&db_hdr_bytes),
            PageType::TableLeaf,
            None,
            &[],
            page_size as usize,
            usable,
        )?
        .ok_or_else(|| SqliteError::PageCorrupt("failed to build empty page 1".to_string()))?;

        let mut dirty_pages = BTreeSet::new();
        dirty_pages.insert(1);
        Ok(Self {
            header,
            pages: vec![page1],
            dirty_pages,
        })
    }

    /// Decode and validate a complete `.db` byte image.
    pub fn from_bytes(bytes: &[u8]) -> SqliteResult<Self> {
        let header = DbHeader::decode(bytes)?;
        let page_size = header.page_size as usize;
        if bytes.len() < page_size || !bytes.len().is_multiple_of(page_size) {
            return Err(SqliteError::PageCorrupt(format!(
                "database file length {} is not a positive multiple of page_size {}",
                bytes.len(),
                page_size
            )));
        }
        let num_pages = bytes.len() / page_size;
        let num_pages_u32 = u32::try_from(num_pages).map_err(|_| {
            SqliteError::PageCorrupt("database page count exceeds u32".to_string())
        })?;
        if header.db_size_pages != 0 && header.db_size_pages != num_pages_u32 {
            return Err(SqliteError::PageCorrupt(format!(
                "header db_size_pages {} mismatches file page count {}",
                header.db_size_pages, num_pages_u32
            )));
        }

        let mut pages = Vec::with_capacity(num_pages);
        for i in 0..num_pages {
            let start = i * page_size;
            pages.push(bytes[start..start + page_size].to_vec());
        }

        let mut synced_header = header;
        synced_header.db_size_pages = num_pages_u32;

        // Strictly validate Page 1's B-tree header immediately on open.
        let usable = synced_header.usable_size()?;
        let _ = BTreePageHeader::decode(PageNumber::PAGE_ONE, &pages[0], usable)?;

        Ok(Self {
            header: synced_header,
            pages,
            dirty_pages: BTreeSet::new(),
        })
    }

    /// Serialize the entire database (updating Page 1's 100-byte header) into bytes.
    pub fn to_bytes(&mut self) -> SqliteResult<Vec<u8>> {
        self.sync_header_to_page1()?;
        let page_size = self.header.page_size as usize;
        let mut out = Vec::with_capacity(self.pages.len().saturating_mul(page_size));
        for page in &self.pages {
            out.extend_from_slice(page);
        }
        Ok(out)
    }

    /// Synchronize `self.header` fields into bytes `0..100` of Page 1.
    pub fn sync_header_to_page1(&mut self) -> SqliteResult<()> {
        let num_pages = u32::try_from(self.pages.len()).map_err(|_| {
            SqliteError::Overflow("database page count exceeds u32".to_string())
        })?;
        self.header.db_size_pages = num_pages;
        self.header.version_valid_for = self.header.file_change_counter;
        let encoded = self.header.encode()?;
        let page1 = self.pages.get_mut(0).ok_or_else(|| {
            SqliteError::PageCorrupt("missing page 1 in PageStore".to_string())
        })?;
        page1[0..DB_HEADER_SIZE].copy_from_slice(&encoded);
        Ok(())
    }

    pub fn page_size(&self) -> usize {
        self.header.page_size as usize
    }

    pub fn usable_size(&self) -> SqliteResult<usize> {
        self.header.usable_size()
    }

    pub fn page_count(&self) -> u32 {
        self.pages.len() as u32
    }

    pub fn dirty_pages(&self) -> &BTreeSet<u32> {
        &self.dirty_pages
    }

    pub fn clear_dirty_pages(&mut self) {
        self.dirty_pages.clear();
    }

    pub fn mark_dirty(&mut self, page_no: PageNumber) {
        self.dirty_pages.insert(page_no.get());
    }

    pub fn get_page(&self, page_no: PageNumber) -> SqliteResult<&[u8]> {
        self.pages
            .get(page_no.as_zero_based_index())
            .map(Vec::as_slice)
            .ok_or_else(|| {
                SqliteError::PageCorrupt(format!(
                    "page {} out of range (db has {} pages)",
                    page_no.get(),
                    self.pages.len()
                ))
            })
    }

    pub fn write_page(&mut self, page_no: PageNumber, data: Vec<u8>) -> SqliteResult<()> {
        if data.len() != self.page_size() {
            return Err(SqliteError::PageCorrupt(format!(
                "write_page {} length {} != page_size {}",
                page_no.get(),
                data.len(),
                self.page_size()
            )));
        }
        let idx = page_no.as_zero_based_index();
        if idx >= self.pages.len() {
            return Err(SqliteError::PageCorrupt(format!(
                "write_page {} out of range (db has {} pages)",
                page_no.get(),
                self.pages.len()
            )));
        }
        self.pages[idx] = data;
        self.dirty_pages.insert(page_no.get());
        Ok(())
    }

    /// Apply a WAL-recovered page overlay, growing `pages` if necessary and refreshing `header` on page 1.
    pub fn apply_wal_page(&mut self, page_no: PageNumber, data: Vec<u8>) -> SqliteResult<()> {
        let page_size = self.page_size();
        if data.len() != page_size {
            return Err(SqliteError::WalCorrupt(format!(
                "WAL page {} length {} != page_size {}",
                page_no.get(),
                data.len(),
                page_size
            )));
        }
        let idx = page_no.as_zero_based_index();
        if idx >= self.pages.len() {
            let new_len = idx + 1;
            self.pages.resize_with(new_len, || vec![0u8; page_size]);
        }
        if page_no == PageNumber::PAGE_ONE {
            let hdr = DbHeader::decode(&data)?;
            if hdr.page_size != self.header.page_size {
                return Err(SqliteError::WalCorrupt(format!(
                    "WAL page 1 changed page_size {} -> {}",
                    self.header.page_size, hdr.page_size
                )));
            }
            self.header = hdr;
        }
        self.pages[idx] = data;
        Ok(())
    }

    /// Truncate page array after WAL recovery reports a smaller committed `db_size_after_commit`.
    pub fn truncate_pages(&mut self, committed_db_size: u32) -> SqliteResult<()> {
        if committed_db_size == 0 {
            return Err(SqliteError::WalCorrupt(
                "committed db_size_after_commit cannot be 0".to_string(),
            ));
        }
        let page_size = self.page_size();
        let target = committed_db_size as usize;
        if target < self.pages.len() {
            self.pages.truncate(target);
        } else if target > self.pages.len() {
            self.pages.resize_with(target, || vec![0u8; page_size]);
        }
        self.header.db_size_pages = committed_db_size;
        Ok(())
    }

    /// Allocate a fresh zeroed page, reusing from the SQLite3 freelist if non-empty.
    pub fn alloc_page(&mut self) -> SqliteResult<PageNumber> {
        let usable = self.usable_size()?;
        if self.header.first_freelist_trunk_page != 0 {
            let trunk_no = PageNumber::new(self.header.first_freelist_trunk_page)?;
            let trunk = self.get_page(trunk_no)?.to_vec();
            let next_trunk = u32::from_be_bytes([trunk[0], trunk[1], trunk[2], trunk[3]]);
            let leaf_count = u32::from_be_bytes([trunk[4], trunk[5], trunk[6], trunk[7]]);
            let max_leaves = ((usable / 4).saturating_sub(2)) as u32;
            if leaf_count > max_leaves {
                return Err(SqliteError::PageCorrupt(format!(
                    "freelist trunk page {} leaf_count {} exceeds max {}",
                    trunk_no.get(),
                    leaf_count,
                    max_leaves
                )));
            }
            if leaf_count > 0 {
                let last_idx = (leaf_count - 1) as usize;
                let off = 8 + last_idx * 4;
                let leaf_raw = u32::from_be_bytes([
                    trunk[off],
                    trunk[off + 1],
                    trunk[off + 2],
                    trunk[off + 3],
                ]);
                let leaf_no = PageNumber::new(leaf_raw)?;
                let mut updated_trunk = trunk;
                updated_trunk[4..8].copy_from_slice(&(leaf_count - 1).to_be_bytes());
                updated_trunk[off..off + 4].copy_from_slice(&0u32.to_be_bytes());
                self.write_page(trunk_no, updated_trunk)?;
                self.header.freelist_page_count =
                    self.header.freelist_page_count.saturating_sub(1);
                self.sync_header_to_page1()?;
                self.dirty_pages.insert(1);
                self.write_page(leaf_no, vec![0u8; self.page_size()])?;
                return Ok(leaf_no);
            } else {
                // Trunk has no leaves; reuse the trunk page itself.
                self.header.first_freelist_trunk_page = next_trunk;
                self.header.freelist_page_count =
                    self.header.freelist_page_count.saturating_sub(1);
                self.sync_header_to_page1()?;
                self.dirty_pages.insert(1);
                self.write_page(trunk_no, vec![0u8; self.page_size()])?;
                return Ok(trunk_no);
            }
        }

        let new_page_num_u32 = u32::try_from(self.pages.len() + 1).map_err(|_| {
            SqliteError::Overflow("page count exceeds u32::MAX".to_string())
        })?;
        let page_no = PageNumber::new(new_page_num_u32)?;
        self.pages.push(vec![0u8; self.page_size()]);
        self.header.db_size_pages = new_page_num_u32;
        self.sync_header_to_page1()?;
        self.dirty_pages.insert(1);
        self.dirty_pages.insert(page_no.get());
        Ok(page_no)
    }

    /// Return an unused page to the SQLite3 freelist so zero orphan pages exist.
    pub fn free_page(&mut self, page_no: PageNumber) -> SqliteResult<()> {
        if page_no == PageNumber::PAGE_ONE {
            return Err(SqliteError::PageCorrupt(
                "cannot free database page 1".to_string(),
            ));
        }
        let usable = self.usable_size()?;
        let max_leaves = ((usable / 4).saturating_sub(2)) as u32;

        if self.header.first_freelist_trunk_page == 0 {
            let new_trunk = vec![0u8; self.page_size()];
            self.write_page(page_no, new_trunk)?;
            self.header.first_freelist_trunk_page = page_no.get();
            self.header.freelist_page_count = 1;
            self.sync_header_to_page1()?;
            self.dirty_pages.insert(1);
            return Ok(());
        }

        let trunk_no = PageNumber::new(self.header.first_freelist_trunk_page)?;
        let mut trunk = self.get_page(trunk_no)?.to_vec();
        let leaf_count = u32::from_be_bytes([trunk[4], trunk[5], trunk[6], trunk[7]]);
        if leaf_count < max_leaves {
            let off = 8 + (leaf_count as usize) * 4;
            trunk[off..off + 4].copy_from_slice(&page_no.get().to_be_bytes());
            trunk[4..8].copy_from_slice(&(leaf_count + 1).to_be_bytes());
            self.write_page(trunk_no, trunk)?;
            self.write_page(page_no, vec![0u8; self.page_size()])?;
            self.header.freelist_page_count = self
                .header
                .freelist_page_count
                .checked_add(1)
                .ok_or_else(|| SqliteError::Overflow("freelist count overflow".to_string()))?;
            self.sync_header_to_page1()?;
            self.dirty_pages.insert(1);
        } else {
            // Current trunk is full; push `page_no` as the new head trunk page.
            let mut new_trunk = vec![0u8; self.page_size()];
            new_trunk[0..4].copy_from_slice(&trunk_no.get().to_be_bytes());
            new_trunk[4..8].copy_from_slice(&0u32.to_be_bytes());
            self.write_page(page_no, new_trunk)?;
            self.header.first_freelist_trunk_page = page_no.get();
            self.header.freelist_page_count = self
                .header
                .freelist_page_count
                .checked_add(1)
                .ok_or_else(|| SqliteError::Overflow("freelist count overflow".to_string()))?;
            self.sync_header_to_page1()?;
            self.dirty_pages.insert(1);
        }
        Ok(())
    }

    /// Reassemble a cell payload across its local prefix and any SQLite3 overflow chain.
    pub fn read_full_payload(
        &self,
        local_payload: &[u8],
        total_len: usize,
        first_overflow: Option<PageNumber>,
    ) -> SqliteResult<Vec<u8>> {
        if local_payload.len() == total_len {
            return Ok(local_payload.to_vec());
        }
        if local_payload.len() > total_len {
            return Err(SqliteError::PageCorrupt(
                "local payload length exceeds total payload length".to_string(),
            ));
        }

        let usable = self.usable_size()?;
        let chunk_cap = usable.saturating_sub(4);
        if chunk_cap == 0 {
            return Err(SqliteError::PageCorrupt(
                "usable page size too small for overflow chain".to_string(),
            ));
        }

        let mut out = Vec::with_capacity(total_len);
        out.extend_from_slice(local_payload);
        let mut current = first_overflow;
        let mut visited = HashSet::new();

        while out.len() < total_len {
            let ovf_no = current.ok_or_else(|| {
                SqliteError::PageCorrupt(format!(
                    "overflow chain terminated early: got {} of {} bytes",
                    out.len(),
                    total_len
                ))
            })?;
            if visited.len() >= MAX_OVERFLOW_PAGES || !visited.insert(ovf_no.get()) {
                return Err(SqliteError::PageCorrupt(format!(
                    "cyclic or excessively long overflow chain at page {}",
                    ovf_no.get()
                )));
            }
            let page = self.get_page(ovf_no)?;
            let next_raw = u32::from_be_bytes([page[0], page[1], page[2], page[3]]);
            current = if next_raw == 0 {
                None
            } else {
                Some(PageNumber::new(next_raw)?)
            };
            let need = total_len - out.len();
            let take = need.min(chunk_cap);
            out.extend_from_slice(&page[4..4 + take]);
        }

        if current.is_some() {
            return Err(SqliteError::PageCorrupt(
                "extra trailing overflow page beyond total payload length".to_string(),
            ));
        }

        Ok(out)
    }

    /// Split a payload into `(local_payload, first_overflow_page)`, allocating overflow pages if needed.
    pub fn store_payload_with_overflow(
        &mut self,
        payload: &[u8],
        local_len: usize,
    ) -> SqliteResult<(Vec<u8>, Option<PageNumber>)> {
        if local_len >= payload.len() {
            return Ok((payload.to_vec(), None));
        }
        let usable = self.usable_size()?;
        let chunk_cap = usable.saturating_sub(4);
        let remaining = &payload[local_len..];
        let mut chunks: Vec<&[u8]> = remaining.chunks(chunk_cap).collect();
        let mut next_page: Option<PageNumber> = None;

        while let Some(chunk) = chunks.pop() {
            let page_no = self.alloc_page()?;
            let mut buf = vec![0u8; self.page_size()];
            let next_u32 = next_page.map_or(0u32, PageNumber::get);
            buf[0..4].copy_from_slice(&next_u32.to_be_bytes());
            buf[4..4 + chunk.len()].copy_from_slice(chunk);
            self.write_page(page_no, buf)?;
            next_page = Some(page_no);
        }

        Ok((payload[..local_len].to_vec(), next_page))
    }

    /// Free all pages in an overflow chain back to the SQLite3 freelist.
    pub fn free_overflow_chain(&mut self, first_overflow: Option<PageNumber>) -> SqliteResult<()> {
        let mut current = first_overflow;
        let mut visited = HashSet::new();
        while let Some(ovf_no) = current {
            if visited.len() >= MAX_OVERFLOW_PAGES || !visited.insert(ovf_no.get()) {
                return Err(SqliteError::PageCorrupt(format!(
                    "cyclic overflow chain while freeing page {}",
                    ovf_no.get()
                )));
            }
            let page = self.get_page(ovf_no)?;
            let next_raw = u32::from_be_bytes([page[0], page[1], page[2], page[3]]);
            current = if next_raw == 0 {
                None
            } else {
                Some(PageNumber::new(next_raw)?)
            };
            self.free_page(ovf_no)?;
        }
        Ok(())
    }

    fn page1_header_bytes(&mut self) -> SqliteResult<[u8; DB_HEADER_SIZE]> {
        self.sync_header_to_page1()?;
        self.header.encode()
    }
}

/// Real SQLite3 Table B+Tree (`0x0D` Leaf / `0x05` Interior).
pub struct TableBTree;

impl TableBTree {
    /// Allocate and initialize an empty Table Leaf (`0x0D`) root page.
    pub fn create_empty(store: &mut PageStore) -> SqliteResult<PageNumber> {
        let page_no = store.alloc_page()?;
        let usable = store.usable_size()?;
        let page_size = store.page_size();
        let page = build_compacted_page(
            page_no,
            None,
            PageType::TableLeaf,
            None,
            &[],
            page_size,
            usable,
        )?
        .ok_or_else(|| SqliteError::BTreeCorrupt("empty table leaf did not fit".to_string()))?;
        store.write_page(page_no, page)?;
        Ok(page_no)
    }

    /// Point lookup by `rowid` using O(log N) binary search across interior and leaf pages.
    pub fn get(
        store: &PageStore,
        root_page: PageNumber,
        target_rowid: i64,
    ) -> SqliteResult<Option<Vec<u8>>> {
        let usable = store.usable_size()?;
        let mut current = root_page;
        let mut depth = 0usize;

        loop {
            if depth >= MAX_BTREE_DEPTH {
                return Err(SqliteError::PageCorrupt(
                    "table B-tree depth exceeded maximum (possible cycle)".to_string(),
                ));
            }
            depth += 1;

            let page = store.get_page(current)?;
            let hdr = BTreePageHeader::decode(current, page, usable)?;
            match hdr.page_type {
                PageType::TableInterior => {
                    let count = usize::from(hdr.cell_count);
                    let mut lo = 0usize;
                    let mut hi = count;
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        let off = hdr.cell_pointer(current, page, mid)?;
                        let cell = parse_table_interior_cell(page, off, usable)?;
                        if target_rowid <= cell.key {
                            hi = mid;
                        } else {
                            lo = mid + 1;
                        }
                    }
                    if lo < count {
                        let off = hdr.cell_pointer(current, page, lo)?;
                        let cell = parse_table_interior_cell(page, off, usable)?;
                        current = cell.left_child;
                    } else {
                        current = hdr.right_most_pointer.ok_or_else(|| {
                            SqliteError::PageCorrupt("interior page missing right_most".to_string())
                        })?;
                    }
                }
                PageType::TableLeaf => {
                    let count = usize::from(hdr.cell_count);
                    let mut lo = 0usize;
                    let mut hi = count;
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        let off = hdr.cell_pointer(current, page, mid)?;
                        let cell = parse_table_leaf_cell(page, off, usable)?;
                        match cell.rowid.cmp(&target_rowid) {
                            Ordering::Equal => {
                                let payload = store.read_full_payload(
                                    cell.local_payload,
                                    cell.total_payload_len,
                                    cell.first_overflow_page,
                                )?;
                                return Ok(Some(payload));
                            }
                            Ordering::Less => lo = mid + 1,
                            Ordering::Greater => hi = mid,
                        }
                    }
                    return Ok(None);
                }
                PageType::IndexInterior | PageType::IndexLeaf => {
                    return Err(SqliteError::PageCorrupt(format!(
                        "expected table B-tree page at {}, got {:?}",
                        current.get(),
                        hdr.page_type
                    )));
                }
            }
        }
    }

    /// Return the maximum `rowid` currently stored in the table, or `None` if empty.
    pub fn max_rowid(store: &PageStore, root_page: PageNumber) -> SqliteResult<Option<i64>> {
        let usable = store.usable_size()?;
        let mut visited = HashSet::new();
        Self::max_rowid_recursive(store, root_page, usable, 0, &mut visited)
    }

    fn max_rowid_recursive(
        store: &PageStore,
        page_no: PageNumber,
        usable: usize,
        depth: usize,
        visited: &mut HashSet<u32>,
    ) -> SqliteResult<Option<i64>> {
        if depth >= MAX_BTREE_DEPTH || !visited.insert(page_no.get()) {
            return Err(SqliteError::PageCorrupt(
                "cyclic or overly deep table B-tree in max_rowid".to_string(),
            ));
        }
        let page = store.get_page(page_no)?;
        let hdr = BTreePageHeader::decode(page_no, page, usable)?;
        match hdr.page_type {
            PageType::TableLeaf => {
                let count = usize::from(hdr.cell_count);
                if count == 0 {
                    return Ok(None);
                }
                let off = hdr.cell_pointer(page_no, page, count - 1)?;
                let cell = parse_table_leaf_cell(page, off, usable)?;
                Ok(Some(cell.rowid))
            }
            PageType::TableInterior => {
                let rmp = hdr.right_most_pointer.ok_or_else(|| {
                    SqliteError::PageCorrupt("interior page missing right_most".to_string())
                })?;
                if let Some(id) = Self::max_rowid_recursive(store, rmp, usable, depth + 1, visited)?
                {
                    return Ok(Some(id));
                }
                let count = usize::from(hdr.cell_count);
                let mut idx = count;
                while idx > 0 {
                    idx -= 1;
                    let off = hdr.cell_pointer(page_no, page, idx)?;
                    let cell = parse_table_interior_cell(page, off, usable)?;
                    if let Some(id) = Self::max_rowid_recursive(
                        store,
                        cell.left_child,
                        usable,
                        depth + 1,
                        visited,
                    )? {
                        return Ok(Some(id));
                    }
                }
                Ok(None)
            }
            PageType::IndexInterior | PageType::IndexLeaf => Err(SqliteError::PageCorrupt(
                "unexpected index page in table B-tree".to_string(),
            )),
        }
    }

    /// Full in-order scan returning all `(rowid, payload)` pairs in ascending `rowid` order.
    pub fn scan_all(
        store: &PageStore,
        root_page: PageNumber,
    ) -> SqliteResult<Vec<(i64, Vec<u8>)>> {
        Self::scan_range(store, root_page, None, None)
    }

    /// Range scan returning all `(rowid, payload)` pairs with `min_rowid <= rowid <= max_rowid`.
    pub fn scan_range(
        store: &PageStore,
        root_page: PageNumber,
        min_rowid: Option<i64>,
        max_rowid: Option<i64>,
    ) -> SqliteResult<Vec<(i64, Vec<u8>)>> {
        let usable = store.usable_size()?;
        let mut state = TableScanState {
            usable,
            min_rowid,
            max_rowid,
            visited: HashSet::new(),
            out: Vec::new(),
        };
        Self::scan_recursive(store, root_page, 0, &mut state)?;
        Ok(state.out)
    }

    fn scan_recursive(
        store: &PageStore,
        page_no: PageNumber,
        depth: usize,
        state: &mut TableScanState,
    ) -> SqliteResult<()> {
        if depth >= MAX_BTREE_DEPTH || !state.visited.insert(page_no.get()) {
            return Err(SqliteError::PageCorrupt(format!(
                "cyclic or overly deep table B-tree at page {}",
                page_no.get()
            )));
        }

        let usable = state.usable;
        let page = store.get_page(page_no)?;
        let hdr = BTreePageHeader::decode(page_no, page, usable)?;
        let count = usize::from(hdr.cell_count);

        match hdr.page_type {
            PageType::TableLeaf => {
                let mut prev_rowid: Option<i64> = None;
                for i in 0..count {
                    let off = hdr.cell_pointer(page_no, page, i)?;
                    let cell = parse_table_leaf_cell(page, off, usable)?;
                    if let Some(prev) = prev_rowid {
                        if cell.rowid <= prev {
                            return Err(SqliteError::PageCorrupt(format!(
                                "unsorted table leaf rowids on page {}: {} after {}",
                                page_no.get(),
                                cell.rowid,
                                prev
                            )));
                        }
                    }
                    prev_rowid = Some(cell.rowid);

                    if let Some(lo) = state.min_rowid {
                        if cell.rowid < lo {
                            continue;
                        }
                    }
                    if let Some(hi) = state.max_rowid {
                        if cell.rowid > hi {
                            break;
                        }
                    }
                    let payload = store.read_full_payload(
                        cell.local_payload,
                        cell.total_payload_len,
                        cell.first_overflow_page,
                    )?;
                    state.out.push((cell.rowid, payload));
                }
                Ok(())
            }
            PageType::TableInterior => {
                let mut prev_key: Option<i64> = None;
                for i in 0..count {
                    let off = hdr.cell_pointer(page_no, page, i)?;
                    let cell = parse_table_interior_cell(page, off, usable)?;
                    if let Some(prev) = prev_key {
                        if cell.key <= prev {
                            return Err(SqliteError::PageCorrupt(format!(
                                "unsorted table interior keys on page {}",
                                page_no.get()
                            )));
                        }
                    }
                    let skip_left = state.min_rowid.is_some_and(|lo| cell.key < lo);
                    if !skip_left {
                        Self::scan_recursive(store, cell.left_child, depth + 1, state)?;
                    }
                    prev_key = Some(cell.key);
                    if state.max_rowid.is_some_and(|hi| cell.key >= hi) {
                        return Ok(());
                    }
                }
                let rmp = hdr.right_most_pointer.ok_or_else(|| {
                    SqliteError::PageCorrupt("table interior missing right_most".to_string())
                })?;
                Self::scan_recursive(store, rmp, depth + 1, state)
            }
            PageType::IndexInterior | PageType::IndexLeaf => Err(SqliteError::PageCorrupt(
                "unexpected index page inside table B-tree".to_string(),
            )),
        }
    }

    /// Insert or replace `(rowid, payload)` into the Table B+Tree rooted at `root_page`.
    pub fn insert(
        store: &mut PageStore,
        root_page: PageNumber,
        rowid: i64,
        payload: &[u8],
        replace: bool,
    ) -> SqliteResult<()> {
        let usable = store.usable_size()?;
        let mut path: Vec<(PageNumber, usize)> = Vec::new();
        let mut current = root_page;

        loop {
            if path.len() >= MAX_BTREE_DEPTH {
                return Err(SqliteError::PageCorrupt(
                    "table B-tree depth exceeded maximum during insert".to_string(),
                ));
            }
            let page = store.get_page(current)?;
            let hdr = BTreePageHeader::decode(current, page, usable)?;
            match hdr.page_type {
                PageType::TableInterior => {
                    let count = usize::from(hdr.cell_count);
                    let mut lo = 0usize;
                    let mut hi = count;
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        let off = hdr.cell_pointer(current, page, mid)?;
                        let cell = parse_table_interior_cell(page, off, usable)?;
                        if rowid <= cell.key {
                            hi = mid;
                        } else {
                            lo = mid + 1;
                        }
                    }
                    let next_child = if lo < count {
                        let off = hdr.cell_pointer(current, page, lo)?;
                        parse_table_interior_cell(page, off, usable)?.left_child
                    } else {
                        hdr.right_most_pointer.ok_or_else(|| {
                            SqliteError::PageCorrupt("interior missing right_most".to_string())
                        })?
                    };
                    path.push((current, lo));
                    current = next_child;
                }
                PageType::TableLeaf => break,
                PageType::IndexInterior | PageType::IndexLeaf => {
                    return Err(SqliteError::PageCorrupt(
                        "unexpected index page in table B-tree insert".to_string(),
                    ));
                }
            }
        }

        // Read existing leaf cells.
        let mut leaf_entries: Vec<(i64, Vec<u8>, Option<PageNumber>)> = {
            let page = store.get_page(current)?;
            let hdr = BTreePageHeader::decode(current, page, usable)?;
            let count = usize::from(hdr.cell_count);
            let mut entries = Vec::with_capacity(count + 1);
            for i in 0..count {
                let off = hdr.cell_pointer(current, page, i)?;
                let cell = parse_table_leaf_cell(page, off, usable)?;
                let raw = page[off..off + cell.raw_cell_len].to_vec();
                entries.push((cell.rowid, raw, cell.first_overflow_page));
            }
            entries
        };

        // Check if rowid already exists.
        let pos = leaf_entries.binary_search_by_key(&rowid, |(k, _, _)| *k);
        let old_overflow = match pos {
            Ok(idx) => {
                if !replace {
                    return Err(SqliteError::ConstraintViolation(format!(
                        "UNIQUE constraint failed: rowid {}",
                        rowid
                    )));
                }
                let (_, _, ovf) = leaf_entries.remove(idx);
                ovf
            }
            Err(_) => None,
        };

        if let Some(ovf) = old_overflow {
            store.free_overflow_chain(Some(ovf))?;
        }

        // Encode new cell (with overflow pages if needed).
        let local_len = table_leaf_local_size(payload.len(), usable);
        let (local_bytes, first_ovf) = store.store_payload_with_overflow(payload, local_len)?;
        let new_cell = encode_table_leaf_cell(rowid, payload.len(), &local_bytes, first_ovf);

        let insert_idx = match leaf_entries.binary_search_by_key(&rowid, |(k, _, _)| *k) {
            Ok(i) | Err(i) => i,
        };
        leaf_entries.insert(insert_idx, (rowid, new_cell, first_ovf));

        let raw_cells: Vec<Vec<u8>> = leaf_entries.iter().map(|(_, c, _)| c.clone()).collect();
        let page_size = store.page_size();
        let p1_hdr = if current == PageNumber::PAGE_ONE {
            Some(store.page1_header_bytes()?)
        } else {
            None
        };

        if let Some(new_page) = build_compacted_page(
            current,
            p1_hdr.as_ref(),
            PageType::TableLeaf,
            None,
            &raw_cells,
            page_size,
            usable,
        )? {
            store.write_page(current, new_page)?;
            return Ok(());
        }

        // Leaf split required! Partition into byte-fitting contiguous chunks (2-way when possible,
        // multi-way e.g. 3-way when heterogeneous cell sizes like [1500, 3000, 1500] require it).
        let max_leaf_bytes = usable.saturating_sub(PageType::TableLeaf.header_size());
        let chunks = partition_contiguous_byte_fitting(&raw_cells, max_leaf_bytes)?;

        if path.is_empty() {
            // Splitting the root leaf page: move every chunk into a newly allocated child leaf,
            // and turn `current` (root_page) into a TableInterior (0x05) page.
            let mut child_pages = Vec::with_capacity(chunks.len());
            for &(start, end) in &chunks {
                let child_no = store.alloc_page()?;
                let child_buf = build_compacted_page(
                    child_no,
                    None,
                    PageType::TableLeaf,
                    None,
                    &raw_cells[start..end],
                    page_size,
                    usable,
                )?
                .ok_or_else(|| SqliteError::BTreeCorrupt("root split child leaf overflow".to_string()))?;
                store.write_page(child_no, child_buf)?;
                child_pages.push(child_no);
            }

            let root_p1_hdr = if current == PageNumber::PAGE_ONE {
                Some(store.page1_header_bytes()?)
            } else {
                None
            };
            let mut sep_cells = Vec::with_capacity(chunks.len() - 1);
            for j in 0..(chunks.len() - 1) {
                let split_key = leaf_entries[chunks[j].1 - 1].0;
                sep_cells.push(encode_table_interior_cell(TableInteriorCell {
                    left_child: child_pages[j],
                    key: split_key,
                }));
            }
            let final_right = child_pages[chunks.len() - 1];
            let root_buf = build_compacted_page(
                current,
                root_p1_hdr.as_ref(),
                PageType::TableInterior,
                Some(final_right),
                &sep_cells,
                page_size,
                usable,
            )?
            .ok_or_else(|| SqliteError::BTreeCorrupt("root interior page overflow".to_string()))?;
            store.write_page(current, root_buf)?;
            return Ok(());
        }

        // Non-root leaf split: reuse `current` for chunk 0, allocate new leaf pages for chunks 1..k.
        let mut child_pages = Vec::with_capacity(chunks.len());
        child_pages.push(current);
        for _ in 1..chunks.len() {
            child_pages.push(store.alloc_page()?);
        }
        for (j, &(start, end)) in chunks.iter().enumerate() {
            let buf = build_compacted_page(
                child_pages[j],
                None,
                PageType::TableLeaf,
                None,
                &raw_cells[start..end],
                page_size,
                usable,
            )?
            .ok_or_else(|| SqliteError::BTreeCorrupt("non-root split leaf overflow".to_string()))?;
            store.write_page(child_pages[j], buf)?;
        }

        let mut promoted = Vec::with_capacity(chunks.len() - 1);
        for j in 0..(chunks.len() - 1) {
            let split_key = leaf_entries[chunks[j].1 - 1].0;
            promoted.push(TableInteriorCell {
                left_child: child_pages[j],
                key: split_key,
            });
        }
        let final_right = child_pages[chunks.len() - 1];

        Self::propagate_split_upward(store, &mut path, promoted, final_right)
    }

    fn propagate_split_upward(
        store: &mut PageStore,
        path: &mut Vec<(PageNumber, usize)>,
        mut promoted_entries: Vec<TableInteriorCell>,
        mut right_child: PageNumber,
    ) -> SqliteResult<()> {
        let usable = store.usable_size()?;
        let page_size = store.page_size();
        let max_interior_bytes = usable.saturating_sub(PageType::TableInterior.header_size());

        while let Some((parent_no, child_slot)) = path.pop() {
            let (mut entries, mut right_most) = {
                let page = store.get_page(parent_no)?;
                let hdr = BTreePageHeader::decode(parent_no, page, usable)?;
                if hdr.page_type != PageType::TableInterior {
                    return Err(SqliteError::PageCorrupt(
                        "ancestor in table B-tree path is not TableInterior".to_string(),
                    ));
                }
                let count = usize::from(hdr.cell_count);
                let mut list = Vec::with_capacity(count + promoted_entries.len());
                for i in 0..count {
                    let off = hdr.cell_pointer(parent_no, page, i)?;
                    list.push(parse_table_interior_cell(page, off, usable)?);
                }
                let rmp = hdr.right_most_pointer.ok_or_else(|| {
                    SqliteError::PageCorrupt("interior missing right_most".to_string())
                })?;
                (list, rmp)
            };

            if child_slot < entries.len() {
                entries[child_slot].left_child = right_child;
                entries.splice(child_slot..child_slot, promoted_entries);
            } else {
                entries.extend(promoted_entries);
                right_most = right_child;
            }

            let raw_cells: Vec<Vec<u8>> = entries
                .iter()
                .map(|c| encode_table_interior_cell(*c))
                .collect();
            let p1_hdr = if parent_no == PageNumber::PAGE_ONE {
                Some(store.page1_header_bytes()?)
            } else {
                None
            };

            if let Some(buf) = build_compacted_page(
                parent_no,
                p1_hdr.as_ref(),
                PageType::TableInterior,
                Some(right_most),
                &raw_cells,
                page_size,
                usable,
            )? {
                store.write_page(parent_no, buf)?;
                return Ok(());
            }

            // Parent interior page overflowed -> byte-fitting 2-way or multi-way split!
            let PromotedPartition { chunks, seps } =
                partition_promoted_byte_fitting(&raw_cells, max_interior_bytes)?;

            if path.is_empty() {
                let mut child_pages = Vec::with_capacity(chunks.len());
                for (j, &(start, end)) in chunks.iter().enumerate() {
                    let child_no = store.alloc_page()?;
                    let chunk_rmp = if j < seps.len() {
                        entries[seps[j]].left_child
                    } else {
                        right_most
                    };
                    let buf = build_compacted_page(
                        child_no,
                        None,
                        PageType::TableInterior,
                        Some(chunk_rmp),
                        &raw_cells[start..end],
                        page_size,
                        usable,
                    )?
                    .ok_or_else(|| {
                        SqliteError::BTreeCorrupt("split root child interior overflow".to_string())
                    })?;
                    store.write_page(child_no, buf)?;
                    child_pages.push(child_no);
                }

                let root_p1 = if parent_no == PageNumber::PAGE_ONE {
                    Some(store.page1_header_bytes()?)
                } else {
                    None
                };
                let mut root_cells = Vec::with_capacity(seps.len());
                for (j, &sep_idx) in seps.iter().enumerate() {
                    root_cells.push(encode_table_interior_cell(TableInteriorCell {
                        left_child: child_pages[j],
                        key: entries[sep_idx].key,
                    }));
                }
                let final_right = child_pages[chunks.len() - 1];
                let root_buf = build_compacted_page(
                    parent_no,
                    root_p1.as_ref(),
                    PageType::TableInterior,
                    Some(final_right),
                    &root_cells,
                    page_size,
                    usable,
                )?
                .ok_or_else(|| SqliteError::BTreeCorrupt("new root interior overflow".to_string()))?;
                store.write_page(parent_no, root_buf)?;
                return Ok(());
            }

            // Non-root interior split: reuse `parent_no` as chunk 0, allocate new pages for 1..k.
            let mut child_pages = Vec::with_capacity(chunks.len());
            child_pages.push(parent_no);
            for _ in 1..chunks.len() {
                child_pages.push(store.alloc_page()?);
            }
            for (j, &(start, end)) in chunks.iter().enumerate() {
                let chunk_rmp = if j < seps.len() {
                    entries[seps[j]].left_child
                } else {
                    right_most
                };
                let buf = build_compacted_page(
                    child_pages[j],
                    None,
                    PageType::TableInterior,
                    Some(chunk_rmp),
                    &raw_cells[start..end],
                    page_size,
                    usable,
                )?
                .ok_or_else(|| {
                    SqliteError::BTreeCorrupt("non-root split interior overflow".to_string())
                })?;
                store.write_page(child_pages[j], buf)?;
            }

            promoted_entries = seps
                .iter()
                .enumerate()
                .map(|(j, &sep_idx)| TableInteriorCell {
                    left_child: child_pages[j],
                    key: entries[sep_idx].key,
                })
                .collect();
            right_child = child_pages[chunks.len() - 1];
        }
        Ok(())
    }

    /// Delete `rowid` from the Table B+Tree rooted at `root_page`, freeing overflow & empty non-root pages.
    pub fn delete(
        store: &mut PageStore,
        root_page: PageNumber,
        target_rowid: i64,
    ) -> SqliteResult<bool> {
        let usable = store.usable_size()?;
        let page_size = store.page_size();
        let mut path: Vec<(PageNumber, usize)> = Vec::new();
        let mut current = root_page;

        loop {
            if path.len() >= MAX_BTREE_DEPTH {
                return Err(SqliteError::PageCorrupt(
                    "table B-tree depth exceeded maximum during delete".to_string(),
                ));
            }
            let page = store.get_page(current)?;
            let hdr = BTreePageHeader::decode(current, page, usable)?;
            match hdr.page_type {
                PageType::TableInterior => {
                    let count = usize::from(hdr.cell_count);
                    let mut lo = 0usize;
                    let mut hi = count;
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        let off = hdr.cell_pointer(current, page, mid)?;
                        let cell = parse_table_interior_cell(page, off, usable)?;
                        if target_rowid <= cell.key {
                            hi = mid;
                        } else {
                            lo = mid + 1;
                        }
                    }
                    let next_child = if lo < count {
                        let off = hdr.cell_pointer(current, page, lo)?;
                        parse_table_interior_cell(page, off, usable)?.left_child
                    } else {
                        hdr.right_most_pointer.ok_or_else(|| {
                            SqliteError::PageCorrupt("interior missing right_most".to_string())
                        })?
                    };
                    path.push((current, lo));
                    current = next_child;
                }
                PageType::TableLeaf => break,
                PageType::IndexInterior | PageType::IndexLeaf => {
                    return Err(SqliteError::PageCorrupt(
                        "unexpected index page in table B-tree delete".to_string(),
                    ));
                }
            }
        }

        let (mut cells, found_idx, old_overflow) = {
            let page = store.get_page(current)?;
            let hdr = BTreePageHeader::decode(current, page, usable)?;
            let count = usize::from(hdr.cell_count);
            let mut list = Vec::with_capacity(count);
            let mut found = None;
            let mut ovf = None;
            for i in 0..count {
                let off = hdr.cell_pointer(current, page, i)?;
                let cell = parse_table_leaf_cell(page, off, usable)?;
                if cell.rowid == target_rowid {
                    found = Some(i);
                    ovf = cell.first_overflow_page;
                }
                list.push(page[off..off + cell.raw_cell_len].to_vec());
            }
            (list, found, ovf)
        };

        let Some(idx) = found_idx else {
            return Ok(false);
        };
        cells.remove(idx);
        if let Some(ovf) = old_overflow {
            store.free_overflow_chain(Some(ovf))?;
        }

        if !cells.is_empty() || path.is_empty() {
            let p1_hdr = if current == PageNumber::PAGE_ONE {
                Some(store.page1_header_bytes()?)
            } else {
                None
            };
            let buf = build_compacted_page(
                current,
                p1_hdr.as_ref(),
                PageType::TableLeaf,
                None,
                &cells,
                page_size,
                usable,
            )?
            .ok_or_else(|| SqliteError::BTreeCorrupt("compacted leaf after delete overflow".to_string()))?;
            store.write_page(current, buf)?;
            return Ok(true);
        }

        // Non-root leaf became completely empty: detach from parent and free onto SQLite3 freelist.
        store.free_page(current)?;
        Self::prune_empty_child(store, &mut path)?;
        Ok(true)
    }

    fn prune_empty_child(
        store: &mut PageStore,
        path: &mut Vec<(PageNumber, usize)>,
    ) -> SqliteResult<()> {
        let usable = store.usable_size()?;
        let page_size = store.page_size();

        while let Some((parent_no, child_slot)) = path.pop() {
            let (mut entries, mut right_most) = {
                let page = store.get_page(parent_no)?;
                let hdr = BTreePageHeader::decode(parent_no, page, usable)?;
                let count = usize::from(hdr.cell_count);
                let mut list = Vec::with_capacity(count);
                for i in 0..count {
                    let off = hdr.cell_pointer(parent_no, page, i)?;
                    list.push(parse_table_interior_cell(page, off, usable)?);
                }
                let rmp = hdr.right_most_pointer.ok_or_else(|| {
                    SqliteError::PageCorrupt("interior missing right_most".to_string())
                })?;
                (list, rmp)
            };

            if child_slot < entries.len() {
                entries.remove(child_slot);
            } else if let Some(last) = entries.pop() {
                right_most = last.left_child;
            } else {
                // Interior node had no remaining children at all; free if non-root.
                if path.is_empty() {
                    let p1_hdr = if parent_no == PageNumber::PAGE_ONE {
                        Some(store.page1_header_bytes()?)
                    } else {
                        None
                    };
                    let empty_leaf = build_compacted_page(
                        parent_no,
                        p1_hdr.as_ref(),
                        PageType::TableLeaf,
                        None,
                        &[],
                        page_size,
                        usable,
                    )?
                    .ok_or_else(|| SqliteError::BTreeCorrupt("empty root failed".to_string()))?;
                    store.write_page(parent_no, empty_leaf)?;
                    return Ok(());
                }
                store.free_page(parent_no)?;
                continue;
            }

            if !entries.is_empty() {
                let raw_cells: Vec<Vec<u8>> = entries
                    .iter()
                    .map(|c| encode_table_interior_cell(*c))
                    .collect();
                let p1_hdr = if parent_no == PageNumber::PAGE_ONE {
                    Some(store.page1_header_bytes()?)
                } else {
                    None
                };
                let buf = build_compacted_page(
                    parent_no,
                    p1_hdr.as_ref(),
                    PageType::TableInterior,
                    Some(right_most),
                    &raw_cells,
                    page_size,
                    usable,
                )?
                .ok_or_else(|| SqliteError::BTreeCorrupt("pruned interior overflow".to_string()))?;
                store.write_page(parent_no, buf)?;
                return Ok(());
            }

            // Only `right_most` remains under `parent_no` (0 separator cells).
            if path.is_empty() {
                // Collapse single-child root if the sole child fits into `parent_no`.
                let collapsed = Self::try_copy_page_into(store, right_most, parent_no)?;
                if collapsed {
                    store.free_page(right_most)?;
                } else {
                    // Edge case: page 1 has 100 fewer bytes than child page; keep interior root?
                    // SQLite3 forbids 0-cell interior pages! Re-split or keep as-is is impossible
                    // for 0-cell interior, so only occurs on page 1 with >3996B child (rare).
                    return Err(SqliteError::BTreeCorrupt(
                        "unable to collapse single-child page 1 root".to_string(),
                    ));
                }
                return Ok(());
            }

            // Non-root parent has 1 remaining child `right_most`: re-point grandparent to `right_most`
            // and free `parent_no`.
            let (gp_no, gp_slot) = path[path.len() - 1];
            Self::replace_interior_child_pointer(store, gp_no, gp_slot, right_most)?;
            store.free_page(parent_no)?;
            return Ok(());
        }
        Ok(())
    }

    fn try_copy_page_into(
        store: &mut PageStore,
        src: PageNumber,
        dst: PageNumber,
    ) -> SqliteResult<bool> {
        let usable = store.usable_size()?;
        let page_size = store.page_size();
        if dst != PageNumber::PAGE_ONE {
            let bytes = store.get_page(src)?.to_vec();
            store.write_page(dst, bytes)?;
            return Ok(true);
        }
        // Copying into page 1: must preserve 100-byte DbHeader.
        let (page_type, rmp, raw_cells) = {
            let page = store.get_page(src)?;
            let hdr = BTreePageHeader::decode(src, page, usable)?;
            let count = usize::from(hdr.cell_count);
            let mut cells = Vec::with_capacity(count);
            for i in 0..count {
                let off = hdr.cell_pointer(src, page, i)?;
                match hdr.page_type {
                    PageType::TableLeaf => {
                        let c = parse_table_leaf_cell(page, off, usable)?;
                        cells.push(page[off..off + c.raw_cell_len].to_vec());
                    }
                    PageType::TableInterior => {
                        let c = parse_table_interior_cell(page, off, usable)?;
                        cells.push(encode_table_interior_cell(c));
                    }
                    PageType::IndexInterior | PageType::IndexLeaf => {
                        return Err(SqliteError::PageCorrupt(
                            "unexpected index page when collapsing table root".to_string(),
                        ));
                    }
                }
            }
            (hdr.page_type, hdr.right_most_pointer, cells)
        };
        let p1_hdr = store.page1_header_bytes()?;
        if let Some(buf) = build_compacted_page(
            dst,
            Some(&p1_hdr),
            page_type,
            rmp,
            &raw_cells,
            page_size,
            usable,
        )? {
            store.write_page(dst, buf)?;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    fn replace_interior_child_pointer(
        store: &mut PageStore,
        interior_no: PageNumber,
        slot: usize,
        new_child: PageNumber,
    ) -> SqliteResult<()> {
        let usable = store.usable_size()?;
        let page_size = store.page_size();
        let (mut entries, mut right_most) = {
            let page = store.get_page(interior_no)?;
            let hdr = BTreePageHeader::decode(interior_no, page, usable)?;
            let count = usize::from(hdr.cell_count);
            let mut list = Vec::with_capacity(count);
            for i in 0..count {
                let off = hdr.cell_pointer(interior_no, page, i)?;
                list.push(parse_table_interior_cell(page, off, usable)?);
            }
            let rmp = hdr.right_most_pointer.ok_or_else(|| {
                SqliteError::PageCorrupt("interior missing right_most".to_string())
            })?;
            (list, rmp)
        };
        if slot < entries.len() {
            entries[slot].left_child = new_child;
        } else {
            right_most = new_child;
        }
        let raw_cells: Vec<Vec<u8>> = entries
            .iter()
            .map(|c| encode_table_interior_cell(*c))
            .collect();
        let p1_hdr = if interior_no == PageNumber::PAGE_ONE {
            Some(store.page1_header_bytes()?)
        } else {
            None
        };
        let buf = build_compacted_page(
            interior_no,
            p1_hdr.as_ref(),
            PageType::TableInterior,
            Some(right_most),
            &raw_cells,
            page_size,
            usable,
        )?
        .ok_or_else(|| SqliteError::BTreeCorrupt("replace child ptr overflow".to_string()))?;
        store.write_page(interior_no, buf)
    }

    /// Free every page belonging to a Table B-tree (used when dropping/rebuilding).
    pub fn free_tree(store: &mut PageStore, root_page: PageNumber) -> SqliteResult<()> {
        let usable = store.usable_size()?;
        let mut visited = HashSet::new();
        Self::free_recursive(store, root_page, usable, 0, &mut visited)
    }

    fn free_recursive(
        store: &mut PageStore,
        page_no: PageNumber,
        usable: usize,
        depth: usize,
        visited: &mut HashSet<u32>,
    ) -> SqliteResult<()> {
        if depth >= MAX_BTREE_DEPTH || !visited.insert(page_no.get()) {
            return Err(SqliteError::PageCorrupt(
                "cyclic B-tree during free_tree".to_string(),
            ));
        }
        let (children, overflows) = {
            let page = store.get_page(page_no)?;
            let hdr = BTreePageHeader::decode(page_no, page, usable)?;
            let count = usize::from(hdr.cell_count);
            let mut ch = Vec::new();
            let mut ov = Vec::new();
            match hdr.page_type {
                PageType::TableLeaf => {
                    for i in 0..count {
                        let off = hdr.cell_pointer(page_no, page, i)?;
                        let c = parse_table_leaf_cell(page, off, usable)?;
                        if let Some(o) = c.first_overflow_page {
                            ov.push(o);
                        }
                    }
                }
                PageType::TableInterior => {
                    for i in 0..count {
                        let off = hdr.cell_pointer(page_no, page, i)?;
                        let c = parse_table_interior_cell(page, off, usable)?;
                        ch.push(c.left_child);
                    }
                    if let Some(rmp) = hdr.right_most_pointer {
                        ch.push(rmp);
                    }
                }
                PageType::IndexLeaf | PageType::IndexInterior => {
                    return Err(SqliteError::PageCorrupt(
                        "unexpected index page in table free_tree".to_string(),
                    ));
                }
            }
            (ch, ov)
        };
        for ov in overflows {
            store.free_overflow_chain(Some(ov))?;
        }
        for child in children {
            Self::free_recursive(store, child, usable, depth + 1, visited)?;
        }
        if page_no != PageNumber::PAGE_ONE {
            store.free_page(page_no)?;
        }
        Ok(())
    }
}

/// Compare two decoded SQLite3 index records element-by-element using SQLite3 ordering.
pub fn cmp_index_records(a: &[Value], b: &[Value]) -> Ordering {
    let min_len = a.len().min(b.len());
    for i in 0..min_len {
        let ord = a[i].cmp_sqlite(&b[i]);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    a.len().cmp(&b.len())
}

/// Real SQLite3 Index B-Tree (`0x0A` Leaf / `0x02` Interior) with exact classic B-tree semantics
/// (separator keys live in interior nodes and are not duplicated in leaves).
pub struct IndexBTree;

impl IndexBTree {
    /// Allocate and initialize an empty Index Leaf (`0x0A`) root page.
    pub fn create_empty(store: &mut PageStore) -> SqliteResult<PageNumber> {
        let page_no = store.alloc_page()?;
        let usable = store.usable_size()?;
        let page_size = store.page_size();
        let page = build_compacted_page(
            page_no,
            None,
            PageType::IndexLeaf,
            None,
            &[],
            page_size,
            usable,
        )?
        .ok_or_else(|| SqliteError::BTreeCorrupt("empty index leaf failed".to_string()))?;
        store.write_page(page_no, page)?;
        Ok(page_no)
    }

    /// Free all child/overflow pages of an Index B-tree and re-initialize `root_page` as an empty leaf.
    pub fn reset_empty(store: &mut PageStore, root_page: PageNumber) -> SqliteResult<()> {
        let usable = store.usable_size()?;
        let page_size = store.page_size();
        let mut visited = HashSet::new();
        Self::free_children_recursive(store, root_page, usable, 0, &mut visited, true)?;
        let empty = build_compacted_page(
            root_page,
            None,
            PageType::IndexLeaf,
            None,
            &[],
            page_size,
            usable,
        )?
        .ok_or_else(|| SqliteError::BTreeCorrupt("reset empty index leaf failed".to_string()))?;
        store.write_page(root_page, empty)
    }

    fn free_children_recursive(
        store: &mut PageStore,
        page_no: PageNumber,
        usable: usize,
        depth: usize,
        visited: &mut HashSet<u32>,
        keep_this_page: bool,
    ) -> SqliteResult<()> {
        if depth >= MAX_BTREE_DEPTH || !visited.insert(page_no.get()) {
            return Err(SqliteError::PageCorrupt(
                "cyclic index B-tree during reset".to_string(),
            ));
        }
        let (children, overflows) = {
            let page = store.get_page(page_no)?;
            let hdr = BTreePageHeader::decode(page_no, page, usable)?;
            let count = usize::from(hdr.cell_count);
            let is_interior = match hdr.page_type {
                PageType::IndexInterior => true,
                PageType::IndexLeaf => false,
                PageType::TableInterior | PageType::TableLeaf => {
                    return Err(SqliteError::PageCorrupt(
                        "unexpected table page in index B-tree".to_string(),
                    ));
                }
            };
            let mut ch = Vec::new();
            let mut ov = Vec::new();
            for i in 0..count {
                let off = hdr.cell_pointer(page_no, page, i)?;
                let cell = parse_index_cell(page, off, usable, is_interior)?;
                if let Some(left) = cell.left_child {
                    ch.push(left);
                }
                if let Some(o) = cell.first_overflow_page {
                    ov.push(o);
                }
            }
            if let Some(rmp) = hdr.right_most_pointer {
                ch.push(rmp);
            }
            (ch, ov)
        };
        for ov in overflows {
            store.free_overflow_chain(Some(ov))?;
        }
        for child in children {
            Self::free_children_recursive(store, child, usable, depth + 1, visited, false)?;
        }
        if !keep_this_page {
            store.free_page(page_no)?;
        }
        Ok(())
    }

    /// Insert a full SQLite3 index record `(indexed_cols..., rowid)` into the Index B-tree.
    pub fn insert(
        store: &mut PageStore,
        root_page: PageNumber,
        record_bytes: &[u8],
    ) -> SqliteResult<()> {
        let usable = store.usable_size()?;
        let page_size = store.page_size();
        let target_vals = decode_record(record_bytes)?;

        let mut path: Vec<(PageNumber, usize)> = Vec::new();
        let mut current = root_page;

        loop {
            if path.len() >= MAX_BTREE_DEPTH {
                return Err(SqliteError::PageCorrupt(
                    "index B-tree depth exceeded maximum during insert".to_string(),
                ));
            }
            let page = store.get_page(current)?;
            let hdr = BTreePageHeader::decode(current, page, usable)?;
            match hdr.page_type {
                PageType::IndexInterior => {
                    let count = usize::from(hdr.cell_count);
                    let mut chosen = count;
                    for i in 0..count {
                        let off = hdr.cell_pointer(current, page, i)?;
                        let cell = parse_index_cell(page, off, usable, true)?;
                        let payload = store.read_full_payload(
                            cell.local_payload,
                            cell.total_payload_len,
                            cell.first_overflow_page,
                        )?;
                        let vals = decode_record(&payload)?;
                        match cmp_index_records(&target_vals, &vals) {
                            Ordering::Equal => return Ok(()),
                            Ordering::Less => {
                                chosen = i;
                                break;
                            }
                            Ordering::Greater => {}
                        }
                    }
                    let next_child = if chosen < count {
                        let off = hdr.cell_pointer(current, page, chosen)?;
                        let cell = parse_index_cell(page, off, usable, true)?;
                        cell.left_child.ok_or_else(|| {
                            SqliteError::PageCorrupt("index interior missing left_child".to_string())
                        })?
                    } else {
                        hdr.right_most_pointer.ok_or_else(|| {
                            SqliteError::PageCorrupt("index interior missing right_most".to_string())
                        })?
                    };
                    path.push((current, chosen));
                    current = next_child;
                }
                PageType::IndexLeaf => break,
                PageType::TableInterior | PageType::TableLeaf => {
                    return Err(SqliteError::PageCorrupt(
                        "unexpected table page in index B-tree insert".to_string(),
                    ));
                }
            }
        }

        // Read existing leaf entries as `(decoded_values, leaf_cell_bytes_without_left_ptr)`.
        let mut entries: Vec<(Vec<Value>, Vec<u8>)> = {
            let page = store.get_page(current)?;
            let hdr = BTreePageHeader::decode(current, page, usable)?;
            let count = usize::from(hdr.cell_count);
            let mut list = Vec::with_capacity(count + 1);
            for i in 0..count {
                let off = hdr.cell_pointer(current, page, i)?;
                let cell = parse_index_cell(page, off, usable, false)?;
                let payload = store.read_full_payload(
                    cell.local_payload,
                    cell.total_payload_len,
                    cell.first_overflow_page,
                )?;
                let vals = decode_record(&payload)?;
                let raw = page[off..off + cell.raw_cell_len].to_vec();
                list.push((vals, raw));
            }
            list
        };

        let insert_idx = match entries.binary_search_by(|(v, _)| cmp_index_records(v, &target_vals)) {
            Ok(_) => return Ok(()),
            Err(idx) => idx,
        };

        let local_len = index_local_size(record_bytes.len(), usable);
        let (local_bytes, first_ovf) = store.store_payload_with_overflow(record_bytes, local_len)?;
        let new_leaf_cell = encode_index_cell(None, record_bytes.len(), &local_bytes, first_ovf);
        entries.insert(insert_idx, (target_vals, new_leaf_cell));

        let raw_cells: Vec<Vec<u8>> = entries.iter().map(|(_, c)| c.clone()).collect();
        if let Some(buf) = build_compacted_page(
            current,
            None,
            PageType::IndexLeaf,
            None,
            &raw_cells,
            page_size,
            usable,
        )? {
            store.write_page(current, buf)?;
            return Ok(());
        }

        // Classic B-tree leaf split: byte-fitting 2-way or multi-way partition promoting
        // separator entry/entries into the parent interior node (NOT duplicated in leaves).
        let max_idx_leaf_bytes = usable.saturating_sub(PageType::IndexLeaf.header_size());
        let PromotedPartition { chunks, seps } =
            partition_promoted_byte_fitting(&raw_cells, max_idx_leaf_bytes)?;

        if path.is_empty() {
            let mut child_pages = Vec::with_capacity(chunks.len());
            for &(start, end) in &chunks {
                let child_no = store.alloc_page()?;
                let buf = build_compacted_page(
                    child_no,
                    None,
                    PageType::IndexLeaf,
                    None,
                    &raw_cells[start..end],
                    page_size,
                    usable,
                )?
                .ok_or_else(|| SqliteError::BTreeCorrupt("index root split leaf overflow".to_string()))?;
                store.write_page(child_no, buf)?;
                child_pages.push(child_no);
            }

            let sep_cells: Vec<Vec<u8>> = seps
                .iter()
                .enumerate()
                .map(|(j, &sep_idx)| prepend_left_child(child_pages[j], &raw_cells[sep_idx]))
                .collect();
            let final_right = child_pages[chunks.len() - 1];
            let root_buf = build_compacted_page(
                current,
                None,
                PageType::IndexInterior,
                Some(final_right),
                &sep_cells,
                page_size,
                usable,
            )?
            .ok_or_else(|| SqliteError::BTreeCorrupt("index root interior overflow".to_string()))?;
            store.write_page(current, root_buf)?;
            return Ok(());
        }

        let mut child_pages = Vec::with_capacity(chunks.len());
        child_pages.push(current);
        for _ in 1..chunks.len() {
            child_pages.push(store.alloc_page()?);
        }
        for (j, &(start, end)) in chunks.iter().enumerate() {
            let buf = build_compacted_page(
                child_pages[j],
                None,
                PageType::IndexLeaf,
                None,
                &raw_cells[start..end],
                page_size,
                usable,
            )?
            .ok_or_else(|| SqliteError::BTreeCorrupt("index non-root split leaf overflow".to_string()))?;
            store.write_page(child_pages[j], buf)?;
        }

        let promoted: Vec<(PageNumber, Vec<u8>)> = seps
            .iter()
            .enumerate()
            .map(|(j, &sep_idx)| (child_pages[j], raw_cells[sep_idx].clone()))
            .collect();
        let final_right = child_pages[chunks.len() - 1];

        Self::propagate_index_split(store, &mut path, promoted, final_right)
    }

    fn propagate_index_split(
        store: &mut PageStore,
        path: &mut Vec<(PageNumber, usize)>,
        mut promoted_entries: Vec<(PageNumber, Vec<u8>)>,
        mut right_child: PageNumber,
    ) -> SqliteResult<()> {
        let usable = store.usable_size()?;
        let page_size = store.page_size();
        let max_idx_interior_bytes = usable.saturating_sub(PageType::IndexInterior.header_size());

        while let Some((parent_no, slot)) = path.pop() {
            // Read existing interior entries as `(left_child, body_without_left_child)`.
            let (mut entries, mut right_most) = {
                let page = store.get_page(parent_no)?;
                let hdr = BTreePageHeader::decode(parent_no, page, usable)?;
                let count = usize::from(hdr.cell_count);
                let mut list = Vec::with_capacity(count + promoted_entries.len());
                for i in 0..count {
                    let off = hdr.cell_pointer(parent_no, page, i)?;
                    let cell = parse_index_cell(page, off, usable, true)?;
                    let lc = cell.left_child.ok_or_else(|| {
                        SqliteError::PageCorrupt("index interior missing left_child".to_string())
                    })?;
                    let body = page[off + 4..off + cell.raw_cell_len].to_vec();
                    list.push((lc, body));
                }
                let rmp = hdr.right_most_pointer.ok_or_else(|| {
                    SqliteError::PageCorrupt("index interior missing right_most".to_string())
                })?;
                (list, rmp)
            };

            if slot < entries.len() {
                entries[slot].0 = right_child;
                entries.splice(slot..slot, promoted_entries);
            } else {
                entries.extend(promoted_entries);
                right_most = right_child;
            }

            let raw_cells: Vec<Vec<u8>> = entries
                .iter()
                .map(|(lc, body)| prepend_left_child(*lc, body))
                .collect();

            if let Some(buf) = build_compacted_page(
                parent_no,
                None,
                PageType::IndexInterior,
                Some(right_most),
                &raw_cells,
                page_size,
                usable,
            )? {
                store.write_page(parent_no, buf)?;
                return Ok(());
            }

            // Interior index page overflowed -> byte-fitting 2-way or multi-way split!
            let PromotedPartition { chunks, seps } =
                partition_promoted_byte_fitting(&raw_cells, max_idx_interior_bytes)?;

            if path.is_empty() {
                let mut child_pages = Vec::with_capacity(chunks.len());
                for (j, &(start, end)) in chunks.iter().enumerate() {
                    let child_no = store.alloc_page()?;
                    let chunk_rmp = if j < seps.len() {
                        entries[seps[j]].0
                    } else {
                        right_most
                    };
                    let buf = build_compacted_page(
                        child_no,
                        None,
                        PageType::IndexInterior,
                        Some(chunk_rmp),
                        &raw_cells[start..end],
                        page_size,
                        usable,
                    )?
                    .ok_or_else(|| {
                        SqliteError::BTreeCorrupt("index split root child overflow".to_string())
                    })?;
                    store.write_page(child_no, buf)?;
                    child_pages.push(child_no);
                }

                let root_cells: Vec<Vec<u8>> = seps
                    .iter()
                    .enumerate()
                    .map(|(j, &sep_idx)| prepend_left_child(child_pages[j], &entries[sep_idx].1))
                    .collect();
                let final_right = child_pages[chunks.len() - 1];
                let root_buf = build_compacted_page(
                    parent_no,
                    None,
                    PageType::IndexInterior,
                    Some(final_right),
                    &root_cells,
                    page_size,
                    usable,
                )?
                .ok_or_else(|| SqliteError::BTreeCorrupt("index new root overflow".to_string()))?;
                store.write_page(parent_no, root_buf)?;
                return Ok(());
            }

            let mut child_pages = Vec::with_capacity(chunks.len());
            child_pages.push(parent_no);
            for _ in 1..chunks.len() {
                child_pages.push(store.alloc_page()?);
            }
            for (j, &(start, end)) in chunks.iter().enumerate() {
                let chunk_rmp = if j < seps.len() {
                    entries[seps[j]].0
                } else {
                    right_most
                };
                let buf = build_compacted_page(
                    child_pages[j],
                    None,
                    PageType::IndexInterior,
                    Some(chunk_rmp),
                    &raw_cells[start..end],
                    page_size,
                    usable,
                )?
                .ok_or_else(|| {
                    SqliteError::BTreeCorrupt("index non-root split interior overflow".to_string())
                })?;
                store.write_page(child_pages[j], buf)?;
            }

            promoted_entries = seps
                .iter()
                .enumerate()
                .map(|(j, &sep_idx)| (child_pages[j], entries[sep_idx].1.clone()))
                .collect();
            right_child = child_pages[chunks.len() - 1];
        }
        Ok(())
    }

    /// Range lookup on the first indexed column, returning matching `rowid`s.
    pub fn lookup_range(
        store: &PageStore,
        root_page: PageNumber,
        lo_bound: Option<&Value>,
        hi_bound: Option<&Value>,
    ) -> SqliteResult<Vec<i64>> {
        let usable = store.usable_size()?;
        let mut state = IndexLookupState {
            usable,
            lo_bound,
            hi_bound,
            visited: HashSet::new(),
            out: Vec::new(),
        };
        Self::lookup_recursive(store, root_page, 0, &mut state)?;
        Ok(state.out)
    }

    fn lookup_recursive(
        store: &PageStore,
        page_no: PageNumber,
        depth: usize,
        state: &mut IndexLookupState<'_>,
    ) -> SqliteResult<()> {
        if depth >= MAX_BTREE_DEPTH || !state.visited.insert(page_no.get()) {
            return Err(SqliteError::PageCorrupt(
                "cyclic or overly deep index B-tree".to_string(),
            ));
        }
        let usable = state.usable;
        let page = store.get_page(page_no)?;
        let hdr = BTreePageHeader::decode(page_no, page, usable)?;
        let count = usize::from(hdr.cell_count);
        let is_interior = match hdr.page_type {
            PageType::IndexInterior => true,
            PageType::IndexLeaf => false,
            PageType::TableInterior | PageType::TableLeaf => {
                return Err(SqliteError::PageCorrupt(
                    "unexpected table page in index lookup".to_string(),
                ));
            }
        };

        for i in 0..count {
            let off = hdr.cell_pointer(page_no, page, i)?;
            let cell = parse_index_cell(page, off, usable, is_interior)?;
            let payload = store.read_full_payload(
                cell.local_payload,
                cell.total_payload_len,
                cell.first_overflow_page,
            )?;
            let vals = decode_record(&payload)?;
            let key0 = vals.first().ok_or_else(|| {
                SqliteError::RecordCorrupt("index record missing key column".to_string())
            })?;

            // Visit left child if it could contain keys >= lo_bound.
            if let Some(left_child) = cell.left_child {
                let left_may_overlap = state
                    .lo_bound
                    .is_none_or(|lo| key0.cmp_sqlite(lo) != Ordering::Less);
                if left_may_overlap {
                    Self::lookup_recursive(store, left_child, depth + 1, state)?;
                }
            }

            let ge_lo = state
                .lo_bound
                .is_none_or(|lo| key0.cmp_sqlite(lo) != Ordering::Less);
            let le_hi = state
                .hi_bound
                .is_none_or(|hi| key0.cmp_sqlite(hi) != Ordering::Greater);
            if ge_lo && le_hi {
                if let Some(Value::Integer(rowid)) = vals.last() {
                    state.out.push(*rowid);
                }
            }
            if !le_hi {
                // Current key already > hi_bound; no further cells or right_most can match.
                return Ok(());
            }
        }

        if let Some(rmp) = hdr.right_most_pointer {
            Self::lookup_recursive(store, rmp, depth + 1, state)?;
        }
        Ok(())
    }

    /// Full in-order scan of all decoded index entries.
    pub fn scan_all(store: &PageStore, root_page: PageNumber) -> SqliteResult<Vec<Vec<Value>>> {
        let usable = store.usable_size()?;
        let mut out = Vec::new();
        let mut visited = HashSet::new();
        Self::scan_all_recursive(store, root_page, usable, 0, &mut visited, &mut out)?;
        Ok(out)
    }

    fn scan_all_recursive(
        store: &PageStore,
        page_no: PageNumber,
        usable: usize,
        depth: usize,
        visited: &mut HashSet<u32>,
        out: &mut Vec<Vec<Value>>,
    ) -> SqliteResult<()> {
        if depth >= MAX_BTREE_DEPTH || !visited.insert(page_no.get()) {
            return Err(SqliteError::PageCorrupt(
                "cyclic index B-tree during scan_all".to_string(),
            ));
        }
        let page = store.get_page(page_no)?;
        let hdr = BTreePageHeader::decode(page_no, page, usable)?;
        let count = usize::from(hdr.cell_count);
        let is_interior = match hdr.page_type {
            PageType::IndexInterior => true,
            PageType::IndexLeaf => false,
            PageType::TableInterior | PageType::TableLeaf => {
                return Err(SqliteError::PageCorrupt(
                    "unexpected table page in index scan_all".to_string(),
                ));
            }
        };

        for i in 0..count {
            let off = hdr.cell_pointer(page_no, page, i)?;
            let cell = parse_index_cell(page, off, usable, is_interior)?;
            if let Some(left) = cell.left_child {
                Self::scan_all_recursive(store, left, usable, depth + 1, visited, out)?;
            }
            let payload = store.read_full_payload(
                cell.local_payload,
                cell.total_payload_len,
                cell.first_overflow_page,
            )?;
            out.push(decode_record(&payload)?);
        }
        if let Some(rmp) = hdr.right_most_pointer {
            Self::scan_all_recursive(store, rmp, usable, depth + 1, visited, out)?;
        }
        Ok(())
    }
}

struct TableScanState {
    usable: usize,
    min_rowid: Option<i64>,
    max_rowid: Option<i64>,
    visited: HashSet<u32>,
    out: Vec<(i64, Vec<u8>)>,
}

struct IndexLookupState<'a> {
    usable: usize,
    lo_bound: Option<&'a Value>,
    hi_bound: Option<&'a Value>,
    visited: HashSet<u32>,
    out: Vec<i64>,
}

fn prepend_left_child(left_child: PageNumber, leaf_body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + leaf_body.len());
    out.extend_from_slice(&left_child.get().to_be_bytes());
    out.extend_from_slice(leaf_body);
    out
}

/// Partition `cells` into contiguous byte-fitting chunks (`chunks.len() >= 2`) for Table Leaf
/// splits. Picks the most balanced 2-way split when one fits within `max_page_bytes`, and falls
/// back to a greedy multi-way (e.g. 3-way) split when heterogeneous cell sizes make no 2-way
/// partition fit (such as `[1500 B, 3000 B, 1500 B]` on a 4096 B page).
fn partition_contiguous_byte_fitting(
    cells: &[Vec<u8>],
    max_page_bytes: usize,
) -> SqliteResult<Vec<(usize, usize)>> {
    let n = cells.len();
    if n < 2 {
        return Err(SqliteError::BTreeCorrupt(
            "cannot split table leaf with fewer than 2 cells".to_string(),
        ));
    }

    let mut prefix = Vec::with_capacity(n + 1);
    prefix.push(0usize);
    for cell in cells {
        let cost = cell.len() + 2;
        if cost > max_page_bytes {
            return Err(SqliteError::BTreeCorrupt(format!(
                "single table leaf cell ({} bytes) exceeds page capacity {}",
                cost, max_page_bytes
            )));
        }
        prefix.push(prefix[prefix.len() - 1] + cost);
    }
    let total = prefix[n];

    // Prefer the most byte-balanced valid 2-way split when one exists.
    let mut best_two_way: Option<(usize, usize)> = None;
    for (split, &left) in prefix.iter().enumerate().take(n).skip(1) {
        let right = total - left;
        if left <= max_page_bytes && right <= max_page_bytes {
            let diff = left.abs_diff(right);
            if best_two_way.is_none_or(|(_, best_diff)| diff < best_diff) {
                best_two_way = Some((split, diff));
            }
        }
    }
    if let Some((split, _)) = best_two_way {
        return Ok(vec![(0, split), (split, n)]);
    }

    // No 2-way split fits -> pack greedily into minimal contiguous byte-fitting chunks (3+ way).
    let mut chunks = Vec::new();
    let mut start = 0usize;
    while start < n {
        let mut end = start;
        let mut used = 0usize;
        while end < n {
            let cost = cells[end].len() + 2;
            if end > start && used + cost > max_page_bytes {
                break;
            }
            used += cost;
            end += 1;
        }
        chunks.push((start, end));
        start = end;
    }
    if chunks.len() < 2 {
        return Err(SqliteError::BTreeCorrupt(
            "failed to partition overflowing table leaf".to_string(),
        ));
    }
    Ok(chunks)
}

struct PromotedPartition {
    chunks: Vec<(usize, usize)>,
    seps: Vec<usize>,
}

/// Partition `cells` into non-empty byte-fitting chunks separated by promoted separator cells
/// (`chunks.len() == seps.len() + 1 >= 2`) for Table Interior, Index Leaf, and Index Interior splits.
fn partition_promoted_byte_fitting(
    cells: &[Vec<u8>],
    max_page_bytes: usize,
) -> SqliteResult<PromotedPartition> {
    let n = cells.len();
    if n < 3 {
        return Err(SqliteError::BTreeCorrupt(format!(
            "cannot perform promoted B-tree split with only {} cells",
            n
        )));
    }

    let mut prefix = Vec::with_capacity(n + 1);
    prefix.push(0usize);
    for cell in cells {
        let cost = cell.len() + 2;
        if cost > max_page_bytes {
            return Err(SqliteError::BTreeCorrupt(format!(
                "single B-tree cell ({} bytes) exceeds page capacity {}",
                cost, max_page_bytes
            )));
        }
        prefix.push(prefix[prefix.len() - 1] + cost);
    }
    let total = prefix[n];

    // Prefer the most byte-balanced valid 2-way promoted split when one exists.
    let mut best_two_way: Option<(usize, usize)> = None;
    for sep in 1..(n - 1) {
        let left = prefix[sep];
        let right = total - prefix[sep + 1];
        if left <= max_page_bytes && right <= max_page_bytes {
            let diff = left.abs_diff(right);
            if best_two_way.is_none_or(|(_, best_diff)| diff < best_diff) {
                best_two_way = Some((sep, diff));
            }
        }
    }
    if let Some((sep, _)) = best_two_way {
        return Ok(PromotedPartition {
            chunks: vec![(0, sep), (sep + 1, n)],
            seps: vec![sep],
        });
    }

    // No 2-way split fits -> pack greedily into byte-fitting chunks separated by promoted cells.
    let mut chunks = Vec::new();
    let mut seps = Vec::new();
    let mut start = 0usize;
    while start < n {
        if total - prefix[start] <= max_page_bytes {
            chunks.push((start, n));
            break;
        }
        if start + 2 >= n {
            return Err(SqliteError::BTreeCorrupt(
                "insufficient trailing cells for multi-way promoted B-tree split".to_string(),
            ));
        }
        let max_end = n - 2;
        let mut end = start;
        let mut used = 0usize;
        while end < max_end {
            let cost = cells[end].len() + 2;
            if end > start && used + cost > max_page_bytes {
                break;
            }
            used += cost;
            end += 1;
        }
        chunks.push((start, end));
        seps.push(end);
        start = end + 1;
    }

    if chunks.len() < 2 || chunks.len() != seps.len() + 1 {
        return Err(SqliteError::BTreeCorrupt(
            "failed to partition overflowing B-tree node".to_string(),
        ));
    }
    Ok(PromotedPartition { chunks, seps })
}

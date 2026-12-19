//! SQLite3 format v3 `.db` interoperability: `sqlite_master` catalog parsing/writing,
//! rowid-aliased `INTEGER PRIMARY KEY` record encoding/decoding, and WAL-aware file opening.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::fs;
use std::path::Path;

use crate::btree::{cmp_index_records, IndexBTree, PageStore, TableBTree};
use crate::page::PageNumber;
use crate::sql_parser::{parse_single_statement, ColumnDef, ColumnType, Statement};
use crate::varint::{decode_record, encode_record};
use crate::wal::{recover_wal, wal_path_for, WalIntegrityPolicy, WalRecovery};
use crate::{SqliteError, SqliteResult, Value};

/// Schema metadata for a user table stored in `sqlite_master`.
#[derive(Debug, Clone)]
pub struct TableSchema {
    pub name: String,
    pub root_page: PageNumber,
    pub columns: Vec<ColumnDef>,
    pub sql: String,
    pub integer_pk_col: Option<usize>,
}

impl TableSchema {
    pub fn find_column(&self, col_name: &str) -> Option<(usize, &ColumnDef)> {
        self.columns
            .iter()
            .enumerate()
            .find(|(_, c)| c.name.eq_ignore_ascii_case(col_name))
    }
}

/// Schema metadata for a secondary index stored in `sqlite_master`.
#[derive(Debug, Clone)]
pub struct IndexSchema {
    pub name: String,
    pub table_name: String,
    pub root_page: PageNumber,
    pub columns: Vec<String>,
    pub unique: bool,
    pub sql: String,
}

/// In-memory schema catalog synchronized with SQLite3 `sqlite_master` (Page 1).
#[derive(Debug, Clone, Default)]
pub struct SchemaCatalog {
    tables: HashMap<String, TableSchema>,
    table_order: Vec<String>,
    indexes: HashMap<String, IndexSchema>,
    index_order: Vec<String>,
}

impl SchemaCatalog {
    pub fn new() -> Self {
        Self::default()
    }

    /// Load all tables and indexes from `sqlite_master` (rooted at Page 1) of any SQLite3 v3 `.db`.
    pub fn load_from_store(store: &PageStore) -> SqliteResult<Self> {
        let mut catalog = Self::new();
        let master_rows = TableBTree::scan_all(store, PageNumber::PAGE_ONE)?;
        let mut pending_indexes: Vec<(String, String, PageNumber, Option<String>)> = Vec::new();

        for (_rowid, payload) in master_rows {
            let vals = decode_record(&payload)?;
            if vals.len() < 5 {
                return Err(SqliteError::RecordCorrupt(format!(
                    "sqlite_master row has {} columns, expected 5",
                    vals.len()
                )));
            }
            let obj_type = match &vals[0] {
                Value::Text(s) => s.as_str(),
                _ => {
                    return Err(SqliteError::RecordCorrupt(
                        "sqlite_master.type is not TEXT".to_string(),
                    ));
                }
            };
            let name = match &vals[1] {
                Value::Text(s) => s.clone(),
                _ => {
                    return Err(SqliteError::RecordCorrupt(
                        "sqlite_master.name is not TEXT".to_string(),
                    ));
                }
            };
            let tbl_name = match &vals[2] {
                Value::Text(s) => s.clone(),
                _ => {
                    return Err(SqliteError::RecordCorrupt(
                        "sqlite_master.tbl_name is not TEXT".to_string(),
                    ));
                }
            };
            let rootpage_i64 = match &vals[3] {
                Value::Integer(n) => *n,
                _ => {
                    return Err(SqliteError::RecordCorrupt(
                        "sqlite_master.rootpage is not INTEGER".to_string(),
                    ));
                }
            };
            let sql_opt = match &vals[4] {
                Value::Text(s) => Some(s.clone()),
                Value::Null => None,
                _ => {
                    return Err(SqliteError::RecordCorrupt(
                        "sqlite_master.sql is neither TEXT nor NULL".to_string(),
                    ));
                }
            };

            if rootpage_i64 <= 0 {
                continue;
            }
            let root_page_u32 = u32::try_from(rootpage_i64).map_err(|_| {
                SqliteError::PageCorrupt(format!("invalid sqlite_master rootpage {}", rootpage_i64))
            })?;
            let root_page = PageNumber::new(root_page_u32)?;

            if obj_type.eq_ignore_ascii_case("table") {
                if name.starts_with("sqlite_") {
                    continue;
                }
                let Some(sql) = sql_opt else {
                    continue;
                };
                let stmt = parse_single_statement(&sql)?;
                let Statement::CreateTable {
                    if_not_exists: _,
                    name: _,
                    columns,
                } = stmt
                else {
                    return Err(SqliteError::SchemaError(format!(
                        "sqlite_master table '{}' SQL is not CREATE TABLE",
                        name
                    )));
                };
                let integer_pk_col = detect_integer_pk_col(&columns);
                let key = name.to_ascii_lowercase();
                catalog.table_order.push(key.clone());
                catalog.tables.insert(
                    key,
                    TableSchema {
                        name,
                        root_page,
                        columns,
                        sql,
                        integer_pk_col,
                    },
                );
            } else if obj_type.eq_ignore_ascii_case("index") {
                pending_indexes.push((name, tbl_name, root_page, sql_opt));
            }
        }

        let mut autoindex_ordinal: HashMap<String, usize> = HashMap::new();
        for (name, tbl_name, root_page, sql_opt) in pending_indexes {
            if let Some(sql) = sql_opt {
                let stmt = parse_single_statement(&sql)?;
                let Statement::CreateIndex {
                    if_not_exists: _,
                    unique,
                    name: _,
                    table: _,
                    columns,
                } = stmt
                else {
                    continue;
                };
                let key = name.to_ascii_lowercase();
                catalog.index_order.push(key.clone());
                catalog.indexes.insert(
                    key,
                    IndexSchema {
                        name,
                        table_name: tbl_name,
                        root_page,
                        columns,
                        unique,
                        sql,
                    },
                );
            } else if name.starts_with("sqlite_autoindex_") {
                // Match sqlite_autoindex_<table>_<n> to the corresponding UNIQUE / non-integer PK column.
                let tbl_key = tbl_name.to_ascii_lowercase();
                let ordinal = autoindex_ordinal.entry(tbl_key.clone()).or_insert(0);
                let target_ord = *ordinal;
                *ordinal += 1;
                if let Some(table) = catalog.tables.get(&tbl_key) {
                    let auto_col = table
                        .columns
                        .iter()
                        .enumerate()
                        .filter(|(i, c)| {
                            (c.unique || c.primary_key) && table.integer_pk_col != Some(*i)
                        })
                        .nth(target_ord)
                        .map(|(_, c)| c.name.clone());
                    if let Some(col_name) = auto_col {
                        let key = name.to_ascii_lowercase();
                        catalog.index_order.push(key.clone());
                        catalog.indexes.insert(
                            key,
                            IndexSchema {
                                name,
                                table_name: tbl_name,
                                root_page,
                                columns: vec![col_name],
                                unique: true,
                                sql: String::new(),
                            },
                        );
                    }
                }
            }
        }

        Ok(catalog)
    }

    pub fn get_table(&self, name: &str) -> Option<&TableSchema> {
        self.tables.get(&name.to_ascii_lowercase())
    }

    pub fn get_index(&self, name: &str) -> Option<&IndexSchema> {
        self.indexes.get(&name.to_ascii_lowercase())
    }

    pub fn tables(&self) -> impl Iterator<Item = &TableSchema> {
        self.table_order
            .iter()
            .filter_map(|k| self.tables.get(k))
    }

    pub fn indexes_for_table(&self, table_name: &str) -> Vec<&IndexSchema> {
        self.index_order
            .iter()
            .filter_map(|k| self.indexes.get(k))
            .filter(|idx| idx.table_name.eq_ignore_ascii_case(table_name))
            .collect()
    }

    /// Create a new table, allocate its B-tree root page, and insert its entry into `sqlite_master`.
    pub fn create_table(
        &mut self,
        store: &mut PageStore,
        name: String,
        columns: Vec<ColumnDef>,
    ) -> SqliteResult<&TableSchema> {
        let key = name.to_ascii_lowercase();
        if self.tables.contains_key(&key) {
            return Err(SqliteError::SchemaError(format!(
                "table '{}' already exists",
                name
            )));
        }

        let root_page = TableBTree::create_empty(store)?;
        let sql = format_create_table_sql(&name, &columns);
        let next_id = TableBTree::max_rowid(store, PageNumber::PAGE_ONE)?
            .unwrap_or(0)
            .checked_add(1)
            .ok_or_else(|| SqliteError::Overflow("sqlite_master rowid overflow".to_string()))?;

        let master_record = encode_record(&[
            Value::Text("table".to_string()),
            Value::Text(name.clone()),
            Value::Text(name.clone()),
            Value::Integer(i64::from(root_page.get())),
            Value::Text(sql.clone()),
        ])?;
        TableBTree::insert(store, PageNumber::PAGE_ONE, next_id, &master_record, false)?;

        let integer_pk_col = detect_integer_pk_col(&columns);

        // Emit standard SQLite3 `sqlite_autoindex_<table>_<n>` entries for every inline
        // `UNIQUE` or non-integer `PRIMARY KEY` column so official sqlite3 opens the schema cleanly.
        let mut auto_num = 0usize;
        let mut master_rowid = next_id;
        for (idx, col) in columns.iter().enumerate() {
            if (col.unique || col.primary_key) && integer_pk_col != Some(idx) {
                auto_num += 1;
                let auto_name = format!("sqlite_autoindex_{}_{}", name, auto_num);
                let auto_root = IndexBTree::create_empty(store)?;
                master_rowid = master_rowid
                    .checked_add(1)
                    .ok_or_else(|| SqliteError::Overflow("sqlite_master rowid overflow".to_string()))?;
                let auto_rec = encode_record(&[
                    Value::Text("index".to_string()),
                    Value::Text(auto_name.clone()),
                    Value::Text(name.clone()),
                    Value::Integer(i64::from(auto_root.get())),
                    Value::Null,
                ])?;
                TableBTree::insert(store, PageNumber::PAGE_ONE, master_rowid, &auto_rec, false)?;
                let auto_key = auto_name.to_ascii_lowercase();
                self.index_order.push(auto_key.clone());
                self.indexes.insert(
                    auto_key,
                    IndexSchema {
                        name: auto_name,
                        table_name: name.clone(),
                        root_page: auto_root,
                        columns: vec![col.name.clone()],
                        unique: true,
                        sql: String::new(),
                    },
                );
            }
        }

        store.header.schema_cookie = store.header.schema_cookie.wrapping_add(1);
        store.header.schema_format = 4;
        store.header.text_encoding = 1;
        store.header.file_change_counter = store.header.file_change_counter.wrapping_add(1);
        store.sync_header_to_page1()?;

        self.table_order.push(key.clone());
        self.tables.insert(
            key.clone(),
            TableSchema {
                name,
                root_page,
                columns,
                sql,
                integer_pk_col,
            },
        );
        self.tables.get(&key).ok_or_else(|| {
            SqliteError::SchemaError("failed to retrieve newly registered table".to_string())
        })
    }

    /// Create a new secondary index, backfill all existing rows into its Index B-tree, and persist in `sqlite_master`.
    pub fn create_index(
        &mut self,
        store: &mut PageStore,
        name: String,
        table_name: String,
        columns: Vec<String>,
        unique: bool,
    ) -> SqliteResult<PageNumber> {
        let key = name.to_ascii_lowercase();
        if self.indexes.contains_key(&key) {
            return Err(SqliteError::SchemaError(format!(
                "index '{}' already exists",
                name
            )));
        }
        let table = self.get_table(&table_name).cloned().ok_or_else(|| {
            SqliteError::SchemaError(format!("no such table: {}", table_name))
        })?;
        for col in &columns {
            if table.find_column(col).is_none() {
                return Err(SqliteError::SchemaError(format!(
                    "no such column '{}' on table '{}'",
                    col, table.name
                )));
            }
        }

        let root_page = IndexBTree::create_empty(store)?;
        let sql = format_create_index_sql(&name, &table.name, &columns, unique);

        let idx_schema = IndexSchema {
            name: name.clone(),
            table_name: table.name.clone(),
            root_page,
            columns,
            unique,
            sql: sql.clone(),
        };

        // Backfill existing rows from the table into the Index B-tree, enforcing UNIQUE if set.
        let existing_rows = TableBTree::scan_all(store, table.root_page)?;
        let mut unique_keys: Vec<Vec<Value>> = Vec::new();
        for (rowid, payload) in existing_rows {
            let row_vals = decode_table_row(&table, rowid, &payload)?;
            if unique {
                let key_tuple = extract_index_key_values(&table, &idx_schema, &row_vals)?;
                if key_tuple.iter().all(|v| !matches!(v, Value::Null)) {
                    unique_keys.push(key_tuple);
                }
            }
            let idx_rec = encode_index_entry(&table, &idx_schema, rowid, &row_vals)?;
            IndexBTree::insert(store, root_page, &idx_rec)?;
        }
        if unique && unique_keys.len() >= 2 {
            unique_keys.sort_by(|a, b| cmp_index_records(a, b));
            for pair in unique_keys.windows(2) {
                if cmp_index_records(&pair[0], &pair[1]) == Ordering::Equal {
                    return Err(SqliteError::ConstraintViolation(format!(
                        "UNIQUE constraint failed: index {}",
                        idx_schema.name
                    )));
                }
            }
        }

        let next_id = TableBTree::max_rowid(store, PageNumber::PAGE_ONE)?
            .unwrap_or(0)
            .checked_add(1)
            .ok_or_else(|| SqliteError::Overflow("sqlite_master rowid overflow".to_string()))?;
        let master_record = encode_record(&[
            Value::Text("index".to_string()),
            Value::Text(name),
            Value::Text(table.name.clone()),
            Value::Integer(i64::from(root_page.get())),
            Value::Text(sql),
        ])?;
        TableBTree::insert(store, PageNumber::PAGE_ONE, next_id, &master_record, false)?;

        store.header.schema_cookie = store.header.schema_cookie.wrapping_add(1);
        store.header.file_change_counter = store.header.file_change_counter.wrapping_add(1);
        store.sync_header_to_page1()?;

        self.index_order.push(key.clone());
        self.indexes.insert(key, idx_schema);
        Ok(root_page)
    }

    /// Rebuild all secondary indexes for `table_name` from the authoritative table B-tree.
    pub fn rebuild_indexes_for_table(
        &self,
        store: &mut PageStore,
        table_name: &str,
    ) -> SqliteResult<()> {
        let table = self.get_table(table_name).ok_or_else(|| {
            SqliteError::SchemaError(format!("no such table: {}", table_name))
        })?;
        let indexes = self.indexes_for_table(&table.name);
        if indexes.is_empty() {
            return Ok(());
        }
        let rows = TableBTree::scan_all(store, table.root_page)?;
        for idx in indexes {
            IndexBTree::reset_empty(store, idx.root_page)?;
            for (rowid, payload) in &rows {
                let row_vals = decode_table_row(table, *rowid, payload)?;
                let idx_rec = encode_index_entry(table, idx, *rowid, &row_vals)?;
                IndexBTree::insert(store, idx.root_page, &idx_rec)?;
            }
        }
        Ok(())
    }
}

/// Detect whether the table has an `INTEGER PRIMARY KEY` column (which aliases SQLite3 `rowid`).
pub fn detect_integer_pk_col(columns: &[ColumnDef]) -> Option<usize> {
    let mut pk_indices = columns
        .iter()
        .enumerate()
        .filter(|(_, c)| c.primary_key)
        .map(|(i, c)| (i, c.col_type));
    let (idx, col_type) = pk_indices.next()?;
    if pk_indices.next().is_some() {
        return None;
    }
    if col_type == ColumnType::Integer {
        Some(idx)
    } else {
        None
    }
}

/// Decode a table B-tree row `(rowid, record_payload)` into schema-aligned `Vec<Value>`,
/// substituting `rowid` for SQLite3's `NULL`-encoded `INTEGER PRIMARY KEY` column and
/// applying SQLite3 `OP_RealAffinity` when integer-compressed values are stored in `REAL` columns.
pub fn decode_table_row(
    schema: &TableSchema,
    rowid: i64,
    payload: &[u8],
) -> SqliteResult<Vec<Value>> {
    let mut vals = decode_record(payload)?;
    if vals.len() < schema.columns.len() {
        vals.resize(schema.columns.len(), Value::Null);
    }
    if let Some(pk_idx) = schema.integer_pk_col {
        if let Some(slot) = vals.get_mut(pk_idx) {
            if matches!(slot, Value::Null) {
                *slot = Value::Integer(rowid);
            }
        }
    }
    for (idx, col) in schema.columns.iter().enumerate() {
        if col.col_type == ColumnType::Real {
            if let Some(Value::Integer(n)) = vals.get(idx) {
                vals[idx] = Value::Real(*n as f64);
            }
        }
    }
    Ok(vals)
}

/// Encode schema-aligned `values` into an SQLite3 table record payload,
/// encoding any `INTEGER PRIMARY KEY` column as `NULL` per the SQLite3 file format specification.
pub fn encode_table_row(schema: &TableSchema, values: &[Value]) -> SqliteResult<Vec<u8>> {
    let mut record_vals = values.to_vec();
    if let Some(pk_idx) = schema.integer_pk_col {
        if let Some(slot) = record_vals.get_mut(pk_idx) {
            *slot = Value::Null;
        }
    }
    encode_record(&record_vals)
}

/// Extract the indexed column values (without trailing `rowid`) for a row.
pub fn extract_index_key_values(
    table: &TableSchema,
    index: &IndexSchema,
    row_values: &[Value],
) -> SqliteResult<Vec<Value>> {
    let mut vals = Vec::with_capacity(index.columns.len());
    for col_name in &index.columns {
        let (col_idx, _) = table.find_column(col_name).ok_or_else(|| {
            SqliteError::SchemaError(format!(
                "index '{}' references missing column '{}'",
                index.name, col_name
            ))
        })?;
        let v = row_values.get(col_idx).cloned().unwrap_or(Value::Null);
        vals.push(v);
    }
    Ok(vals)
}

/// Encode an SQLite3 secondary index entry record: `[indexed_col_1, ..., indexed_col_k, rowid]`.
pub fn encode_index_entry(
    table: &TableSchema,
    index: &IndexSchema,
    rowid: i64,
    row_values: &[Value],
) -> SqliteResult<Vec<u8>> {
    let mut vals = extract_index_key_values(table, index, row_values)?;
    vals.push(Value::Integer(rowid));
    encode_record(&vals)
}

/// Format canonical SQLite3 `CREATE TABLE` DDL stored in `sqlite_master.sql`.
pub fn format_create_table_sql(name: &str, columns: &[ColumnDef]) -> String {
    let mut parts = Vec::with_capacity(columns.len());
    for col in columns {
        let mut s = format!("{} {}", col.name, col.col_type.sql_name());
        if col.primary_key {
            s.push_str(" PRIMARY KEY");
            if col.autoincrement {
                s.push_str(" AUTOINCREMENT");
            }
        }
        if col.not_null {
            s.push_str(" NOT NULL");
        }
        if col.unique {
            s.push_str(" UNIQUE");
        }
        parts.push(s);
    }
    format!("CREATE TABLE {} ({})", name, parts.join(", "))
}

/// Format canonical SQLite3 `CREATE INDEX` DDL stored in `sqlite_master.sql`.
pub fn format_create_index_sql(
    name: &str,
    table_name: &str,
    columns: &[String],
    unique: bool,
) -> String {
    if unique {
        format!(
            "CREATE UNIQUE INDEX {} ON {} ({})",
            name,
            table_name,
            columns.join(", ")
        )
    } else {
        format!(
            "CREATE INDEX {} ON {} ({})",
            name,
            table_name,
            columns.join(", ")
        )
    }
}

/// Open a real SQLite3 v3 `.db` file (recovering any companion `-wal` file under `wal_policy`).
pub fn open_sqlite3_db(
    db_path: &Path,
    wal_policy: WalIntegrityPolicy,
) -> SqliteResult<(PageStore, SchemaCatalog, Option<WalRecovery>)> {
    let mut store = if db_path.exists() {
        let meta = fs::metadata(db_path)?;
        if meta.len() == 0 {
            PageStore::new_empty(crate::DEFAULT_PAGE_SIZE)?
        } else {
            let bytes = fs::read(db_path)?;
            PageStore::from_bytes(&bytes)?
        }
    } else {
        PageStore::new_empty(crate::DEFAULT_PAGE_SIZE)?
    };

    let wal_path = wal_path_for(db_path);
    let recovery = if wal_path.exists() && fs::metadata(&wal_path)?.len() > 0 {
        let rec = recover_wal(&wal_path, store.header.page_size, wal_policy)?;
        if let Some(committed_sz) = rec.committed_db_size {
            for (pg_no, pg_bytes) in &rec.committed_frames {
                store.apply_wal_page(*pg_no, pg_bytes.clone())?;
            }
            store.truncate_pages(committed_sz)?;
            store.sync_header_to_page1()?;
        }
        Some(rec)
    } else {
        None
    };

    let catalog = SchemaCatalog::load_from_store(&store)?;
    Ok((store, catalog, recovery))
}

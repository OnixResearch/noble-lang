//! Deterministic SQL planner, expression evaluator, ACID transaction manager, and query executor.

use std::cmp::Ordering;
use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

use crate::btree::{cmp_index_records, IndexBTree, PageStore, TableBTree};
use crate::page::PageNumber;
use crate::sql_parser::{
    parse_sql, BinaryOp, ColumnDef, ColumnType, Expr, JoinKind, SelectItem, SelectStmt, Statement,
    TableRef, UnaryOp,
};
use crate::sqlite3_compat::{
    decode_table_row, encode_index_entry, encode_table_row, extract_index_key_values,
    open_sqlite3_db, SchemaCatalog,
};
use crate::varint::decode_record;
use crate::wal::{
    checkpoint_store_to_db, wal_path_for, WalIntegrityPolicy, WalRecovery, WalWriter,
};
use crate::{QueryResult, Row, SqliteError, SqliteResult, Value, DEFAULT_PAGE_SIZE};

/// Access plan chosen by the deterministic query planner.
#[derive(Debug, Clone)]
enum AccessPlan {
    SqliteMasterScan,
    RowidPointSeek { rowid: i64 },
    RowidRangeScan { min: Option<i64>, max: Option<i64> },
    IndexRangeSeek {
        index_name: String,
        index_root: PageNumber,
        lo: Option<Value>,
        hi: Option<Value>,
    },
    FullTableScan,
}

/// Embedded relational SQL database backed by SQLite3 format v3 B-trees and crash-safe WAL.
pub struct Database {
    db_path: Option<PathBuf>,
    store: PageStore,
    catalog: SchemaCatalog,
    wal_writer: Option<WalWriter>,
    last_recovery: Option<WalRecovery>,
    in_transaction: bool,
    tx_snapshot: Option<(PageStore, SchemaCatalog)>,
    checkpoint_seq: u32,
    skip_checkpoint_on_drop: bool,
}

impl Database {
    /// Open or create a file-backed SQLite3 v3 database with strict BLAKE3+SQLite3 WAL verification.
    pub fn open(path: impl AsRef<Path>) -> SqliteResult<Self> {
        Self::open_with_policy(path, WalIntegrityPolicy::RequireBlake3Seal)
    }

    /// Open a database with an explicit WAL integrity policy.
    pub fn open_with_policy(
        path: impl AsRef<Path>,
        wal_policy: WalIntegrityPolicy,
    ) -> SqliteResult<Self> {
        let db_path = path.as_ref().to_path_buf();
        let (store, catalog, recovery) = open_sqlite3_db(&db_path, wal_policy)?;
        let wal_path = wal_path_for(&db_path);
        let wal_writer = recovery
            .as_ref()
            .map(|rec| WalWriter::from_recovery(wal_path, rec));
        let checkpoint_seq = recovery
            .as_ref()
            .map_or(0, |r| r.header.checkpoint_seq.wrapping_add(1));
        Ok(Self {
            db_path: Some(db_path),
            store,
            catalog,
            wal_writer,
            last_recovery: recovery,
            in_transaction: false,
            tx_snapshot: None,
            checkpoint_seq,
            skip_checkpoint_on_drop: false,
        })
    }

    /// Create an in-memory database (`:memory:`).
    pub fn open_in_memory() -> SqliteResult<Self> {
        let store = PageStore::new_empty(DEFAULT_PAGE_SIZE)?;
        let catalog = SchemaCatalog::new();
        Ok(Self {
            db_path: None,
            store,
            catalog,
            wal_writer: None,
            last_recovery: None,
            in_transaction: false,
            tx_snapshot: None,
            checkpoint_seq: 0,
            skip_checkpoint_on_drop: false,
        })
    }

    /// Inspect WAL recovery statistics from opening this database, if a WAL was present.
    pub fn last_wal_recovery(&self) -> Option<&WalRecovery> {
        self.last_recovery.as_ref()
    }

    /// Inspect the active schema catalog.
    pub fn catalog(&self) -> &SchemaCatalog {
        &self.catalog
    }

    /// Inspect the underlying `PageStore`.
    pub fn page_store(&self) -> &PageStore {
        &self.store
    }

    /// Simulate an abrupt process crash (`SIGKILL` / power loss): drops the handle immediately
    /// without rolling back, committing, or checkpointing the WAL.
    pub fn simulate_crash_drop(mut self) {
        self.skip_checkpoint_on_drop = true;
        drop(self);
    }

    /// Checkpoint all committed WAL frames atomically into the `.db` file and remove WAL files.
    pub fn checkpoint(&mut self) -> SqliteResult<()> {
        if self.in_transaction {
            return Err(SqliteError::TransactionError(
                "cannot checkpoint while a transaction is active".to_string(),
            ));
        }
        let Some(ref db_path) = self.db_path else {
            return Ok(());
        };
        let wal_path = wal_path_for(db_path);
        checkpoint_store_to_db(db_path, &wal_path, &mut self.store)?;
        self.wal_writer = None;
        self.checkpoint_seq = self.checkpoint_seq.wrapping_add(1);
        Ok(())
    }

    /// Execute a multi-statement SQL script and return the result of every statement.
    pub fn execute_script(&mut self, sql: &str) -> SqliteResult<Vec<QueryResult>> {
        let stmts = parse_sql(sql)?;
        let mut results = Vec::with_capacity(stmts.len());
        for stmt in stmts {
            let res = self.execute_statement(&stmt)?;
            results.push(res);
        }
        Ok(results)
    }

    /// Execute one or more SQL statements and return the last statement's `QueryResult`.
    pub fn execute(&mut self, sql: &str) -> SqliteResult<QueryResult> {
        let mut results = self.execute_script(sql)?;
        Ok(results.pop().unwrap_or_else(|| QueryResult::empty(0)))
    }

    /// Execute a single parsed SQL `Statement`.
    pub fn execute_statement(&mut self, stmt: &Statement) -> SqliteResult<QueryResult> {
        match stmt {
            Statement::Begin => self.exec_begin(),
            Statement::Commit => self.exec_commit(),
            Statement::Rollback => self.exec_rollback(),
            Statement::Select(select) => self.exec_select(select),
            Statement::Explain(inner) => self.exec_explain(inner),
            Statement::Pragma { name, arg } => self.exec_pragma(name, arg.as_deref()),
            Statement::CreateTable {
                if_not_exists,
                name,
                columns,
            } => self.run_write_stmt(|db| {
                if *if_not_exists && db.catalog.get_table(name).is_some() {
                    return Ok(QueryResult::empty(0));
                }
                db.catalog
                    .create_table(&mut db.store, name.clone(), columns.clone())?;
                Ok(QueryResult::empty(0))
            }),
            Statement::CreateIndex {
                if_not_exists,
                unique,
                name,
                table,
                columns,
            } => self.run_write_stmt(|db| {
                if *if_not_exists && db.catalog.get_index(name).is_some() {
                    return Ok(QueryResult::empty(0));
                }
                db.catalog.create_index(
                    &mut db.store,
                    name.clone(),
                    table.clone(),
                    columns.clone(),
                    *unique,
                )?;
                Ok(QueryResult::empty(0))
            }),
            Statement::Insert {
                table,
                columns,
                rows,
            } => self.run_write_stmt(|db| db.exec_insert(table, columns.as_deref(), rows)),
            Statement::Update {
                table,
                assignments,
                where_clause,
            } => self.run_write_stmt(|db| {
                db.exec_update(table, assignments, where_clause.as_ref())
            }),
            Statement::Delete {
                table,
                where_clause,
            } => self.run_write_stmt(|db| db.exec_delete(table, where_clause.as_ref())),
        }
    }

    fn exec_begin(&mut self) -> SqliteResult<QueryResult> {
        if self.in_transaction {
            return Err(SqliteError::TransactionError(
                "cannot start a transaction within a transaction".to_string(),
            ));
        }
        self.tx_snapshot = Some((self.store.clone(), self.catalog.clone()));
        self.in_transaction = true;
        Ok(QueryResult::empty(0))
    }

    fn exec_commit(&mut self) -> SqliteResult<QueryResult> {
        if !self.in_transaction {
            return Err(SqliteError::TransactionError(
                "cannot commit - no transaction is active".to_string(),
            ));
        }
        self.store.header.file_change_counter =
            self.store.header.file_change_counter.wrapping_add(1);
        self.store.sync_header_to_page1()?;
        self.store.mark_dirty(PageNumber::PAGE_ONE);
        self.flush_dirty_to_wal(true)?;
        self.in_transaction = false;
        self.tx_snapshot = None;
        Ok(QueryResult::empty(0))
    }

    fn exec_rollback(&mut self) -> SqliteResult<QueryResult> {
        if !self.in_transaction {
            return Err(SqliteError::TransactionError(
                "cannot rollback - no transaction is active".to_string(),
            ));
        }
        if let Some((snap_store, snap_catalog)) = self.tx_snapshot.take() {
            self.store = snap_store;
            self.catalog = snap_catalog;
        }
        if let Some(ref mut writer) = self.wal_writer {
            writer.rollback_uncommitted()?;
        }
        self.in_transaction = false;
        Ok(QueryResult::empty(0))
    }

    /// Execute a mutating statement with atomic per-statement rollback on error and WAL logging.
    fn run_write_stmt<F>(&mut self, f: F) -> SqliteResult<QueryResult>
    where
        F: FnOnce(&mut Self) -> SqliteResult<QueryResult>,
    {
        let stmt_snapshot = (self.store.clone(), self.catalog.clone());
        match f(self) {
            Ok(res) => {
                if self.in_transaction {
                    // Persist uncommitted frames immediately to WAL with db_size_after_commit = 0.
                    self.flush_dirty_to_wal(false)?;
                } else {
                    // Auto-commit transaction: stamp change counter and write WAL commit frame.
                    self.store.header.file_change_counter =
                        self.store.header.file_change_counter.wrapping_add(1);
                    self.store.sync_header_to_page1()?;
                    self.store.mark_dirty(PageNumber::PAGE_ONE);
                    self.flush_dirty_to_wal(true)?;
                }
                Ok(res)
            }
            Err(err) => {
                self.store = stmt_snapshot.0;
                self.catalog = stmt_snapshot.1;
                Err(err)
            }
        }
    }

    fn ensure_wal_initialized(&mut self) -> SqliteResult<()> {
        let Some(ref db_path) = self.db_path else {
            return Ok(());
        };
        if !db_path.exists() {
            let mut empty_base = PageStore::new_empty(self.store.header.page_size)?;
            let bytes = empty_base.to_bytes()?;
            fs::write(db_path, bytes)?;
        }
        if self.wal_writer.is_none() {
            let wal_path = wal_path_for(db_path);
            let mut h = blake3::Hasher::new();
            h.update(b"noble-sqlite-wal-salt/v1");
            h.update(&self.checkpoint_seq.to_be_bytes());
            h.update(&self.store.header.file_change_counter.to_be_bytes());
            let hash = h.finalize();
            let b = hash.as_bytes();
            let salt1 = u32::from_be_bytes([b[0], b[1], b[2], b[3]]);
            let salt2 = u32::from_be_bytes([b[4], b[5], b[6], b[7]]);
            let writer = WalWriter::create_fresh(
                wal_path,
                self.store.header.page_size,
                self.checkpoint_seq,
                salt1,
                salt2,
            )?;
            self.wal_writer = Some(writer);
        }
        Ok(())
    }

    fn flush_dirty_to_wal(&mut self, is_commit: bool) -> SqliteResult<()> {
        if self.db_path.is_none() {
            self.store.clear_dirty_pages();
            return Ok(());
        }
        self.ensure_wal_initialized()?;
        self.store.sync_header_to_page1()?;

        let mut dirty_ids: Vec<u32> = self.store.dirty_pages().iter().copied().collect();
        if dirty_ids.is_empty() && is_commit {
            dirty_ids.push(1);
        }
        if dirty_ids.is_empty() {
            return Ok(());
        }

        let mut frame_pages: Vec<(PageNumber, Vec<u8>)> = Vec::with_capacity(dirty_ids.len());
        for raw in dirty_ids {
            let pg_no = PageNumber::new(raw)?;
            let bytes = self.store.get_page(pg_no)?.to_vec();
            frame_pages.push((pg_no, bytes));
        }

        let commit_db_size = if is_commit {
            Some(self.store.page_count())
        } else {
            None
        };

        if let Some(ref mut writer) = self.wal_writer {
            let refs: Vec<(PageNumber, &[u8])> = frame_pages
                .iter()
                .map(|(p, data)| (*p, data.as_slice()))
                .collect();
            writer.append_pages(&refs, commit_db_size)?;
        }
        self.store.clear_dirty_pages();
        Ok(())
    }

    fn exec_insert(
        &mut self,
        table_name: &str,
        target_cols: Option<&[String]>,
        rows: &[Vec<Expr>],
    ) -> SqliteResult<QueryResult> {
        let schema = self
            .catalog
            .get_table(table_name)
            .cloned()
            .ok_or_else(|| SqliteError::SchemaError(format!("no such table: {}", table_name)))?;

        let col_mapping: Vec<usize> = match target_cols {
            Some(cols) => {
                let mut map = Vec::with_capacity(cols.len());
                for c in cols {
                    let (idx, _) = schema.find_column(c).ok_or_else(|| {
                        SqliteError::SchemaError(format!(
                            "table '{}' has no column named '{}'",
                            schema.name, c
                        ))
                    })?;
                    map.push(idx);
                }
                map
            }
            None => (0..schema.columns.len()).collect(),
        };

        let indexes: Vec<_> = self
            .catalog
            .indexes_for_table(&schema.name)
            .into_iter()
            .cloned()
            .collect();

        let mut next_auto_rowid = TableBTree::max_rowid(&self.store, schema.root_page)?
            .unwrap_or(0)
            .checked_add(1)
            .ok_or_else(|| SqliteError::Overflow("rowid overflow".to_string()))?;

        // Track unique column constraints if any non-integer PK or UNIQUE column exists.
        let unique_cols: Vec<usize> = schema
            .columns
            .iter()
            .enumerate()
            .filter(|(idx, c)| (c.unique || c.primary_key) && schema.integer_pk_col != Some(*idx))
            .map(|(idx, _)| idx)
            .collect();

        let mut inserted = 0usize;
        for expr_row in rows {
            if expr_row.len() != col_mapping.len() {
                return Err(SqliteError::SyntaxError(format!(
                    "INSERT expected {} values, got {}",
                    col_mapping.len(),
                    expr_row.len()
                )));
            }

            let mut row_vals = Vec::with_capacity(schema.columns.len());
            for col in &schema.columns {
                let default_v = match &col.default_expr {
                    Some(e) => eval_scalar_expr(e, &CombinedRow::empty())?,
                    None => Value::Null,
                };
                row_vals.push(default_v);
            }

            for (expr, &col_idx) in expr_row.iter().zip(col_mapping.iter()) {
                let raw_val = eval_scalar_expr(expr, &CombinedRow::empty())?;
                row_vals[col_idx] = apply_column_affinity(raw_val, &schema.columns[col_idx])?;
            }

            let rowid = if let Some(pk_idx) = schema.integer_pk_col {
                match &row_vals[pk_idx] {
                    Value::Null => {
                        let id = next_auto_rowid;
                        next_auto_rowid = next_auto_rowid.saturating_add(1);
                        row_vals[pk_idx] = Value::Integer(id);
                        id
                    }
                    Value::Integer(id) => {
                        if *id >= next_auto_rowid {
                            next_auto_rowid = id.saturating_add(1);
                        }
                        *id
                    }
                    other => {
                        return Err(SqliteError::TypeError(format!(
                            "datatype mismatch for INTEGER PRIMARY KEY '{}': got {}",
                            schema.columns[pk_idx].name,
                            other.typeof_name()
                        )));
                    }
                }
            } else {
                let id = next_auto_rowid;
                next_auto_rowid = next_auto_rowid.saturating_add(1);
                id
            };

            // Enforce NOT NULL constraints.
            for (idx, col) in schema.columns.iter().enumerate() {
                if col.not_null && matches!(row_vals[idx], Value::Null) {
                    return Err(SqliteError::ConstraintViolation(format!(
                        "NOT NULL constraint failed: {}.{}",
                        schema.name, col.name
                    )));
                }
            }

            // Enforce non-rowid PRIMARY KEY / UNIQUE constraints.
            if !unique_cols.is_empty() {
                let existing = TableBTree::scan_all(&self.store, schema.root_page)?;
                for (ex_rowid, ex_payload) in existing {
                    let ex_vals = decode_table_row(&schema, ex_rowid, &ex_payload)?;
                    for &u_idx in &unique_cols {
                        if !matches!(row_vals[u_idx], Value::Null)
                            && row_vals[u_idx].cmp_sqlite(&ex_vals[u_idx]) == Ordering::Equal
                        {
                            return Err(SqliteError::ConstraintViolation(format!(
                                "UNIQUE constraint failed: {}.{}",
                                schema.name, schema.columns[u_idx].name
                            )));
                        }
                    }
                }
            }

            let record_bytes = encode_table_row(&schema, &row_vals)?;
            TableBTree::insert(&mut self.store, schema.root_page, rowid, &record_bytes, false)?;

            for idx in &indexes {
                if idx.unique {
                    let existing_entries = IndexBTree::scan_all(&self.store, idx.root_page)?;
                    let new_key_vals: Vec<Value> = idx
                        .columns
                        .iter()
                        .filter_map(|cn| schema.find_column(cn).map(|(ci, _)| row_vals[ci].clone()))
                        .collect();
                    let all_non_null = new_key_vals.iter().all(|v| !matches!(v, Value::Null));
                    if all_non_null {
                        for entry in existing_entries {
                            if entry.len() >= new_key_vals.len()
                                && entry[..new_key_vals.len()]
                                    .iter()
                                    .zip(new_key_vals.iter())
                                    .all(|(a, b)| a.cmp_sqlite(b) == Ordering::Equal)
                            {
                                return Err(SqliteError::ConstraintViolation(format!(
                                    "UNIQUE constraint failed: index {}",
                                    idx.name
                                )));
                            }
                        }
                    }
                }
                let idx_rec = encode_index_entry(&schema, idx, rowid, &row_vals)?;
                IndexBTree::insert(&mut self.store, idx.root_page, &idx_rec)?;
            }

            inserted += 1;
        }

        Ok(QueryResult::empty(inserted))
    }

    fn exec_update(
        &mut self,
        table_name: &str,
        assignments: &[(String, Expr)],
        where_clause: Option<&Expr>,
    ) -> SqliteResult<QueryResult> {
        let schema = self
            .catalog
            .get_table(table_name)
            .cloned()
            .ok_or_else(|| SqliteError::SchemaError(format!("no such table: {}", table_name)))?;

        let mut assign_indices = Vec::with_capacity(assignments.len());
        for (col_name, expr) in assignments {
            let (idx, _) = schema.find_column(col_name).ok_or_else(|| {
                SqliteError::SchemaError(format!(
                    "table '{}' has no column named '{}'",
                    schema.name, col_name
                ))
            })?;
            assign_indices.push((idx, expr));
        }

        let all_rows = TableBTree::scan_all(&self.store, schema.root_page)?;
        let mut updates: Vec<(i64, i64, Vec<Value>)> = Vec::new();

        for (rowid, payload) in all_rows {
            let vals = decode_table_row(&schema, rowid, &payload)?;
            let combined = CombinedRow::from_single_table(&schema.name, &schema.name, &schema.columns, rowid, &vals);
            if let Some(pred) = where_clause {
                if eval_predicate(pred, &combined)? != Some(true) {
                    continue;
                }
            }

            let mut new_vals = vals;
            for (col_idx, expr) in &assign_indices {
                let raw = eval_scalar_expr(expr, &combined)?;
                new_vals[*col_idx] = apply_column_affinity(raw, &schema.columns[*col_idx])?;
            }

            for (idx, col) in schema.columns.iter().enumerate() {
                if col.not_null && matches!(new_vals[idx], Value::Null) {
                    return Err(SqliteError::ConstraintViolation(format!(
                        "NOT NULL constraint failed: {}.{}",
                        schema.name, col.name
                    )));
                }
            }

            let new_rowid = if let Some(pk_idx) = schema.integer_pk_col {
                match &new_vals[pk_idx] {
                    Value::Integer(id) => *id,
                    other => {
                        return Err(SqliteError::TypeError(format!(
                            "datatype mismatch for INTEGER PRIMARY KEY '{}': got {}",
                            schema.columns[pk_idx].name,
                            other.typeof_name()
                        )));
                    }
                }
            } else {
                rowid
            };

            updates.push((rowid, new_rowid, new_vals));
        }

        let affected = updates.len();
        // Phase 1: delete old rowids for any row whose INTEGER PRIMARY KEY changed so PK swaps
        // succeed while duplicate new PKs still fail closed on Phase 2 (`replace = false`).
        for &(old_rowid, new_rowid, _) in &updates {
            if old_rowid != new_rowid {
                TableBTree::delete(&mut self.store, schema.root_page, old_rowid)?;
            }
        }
        // Phase 2: write updated rows.
        for (old_rowid, new_rowid, new_vals) in updates {
            let rec = encode_table_row(&schema, &new_vals)?;
            let replace = old_rowid == new_rowid;
            TableBTree::insert(&mut self.store, schema.root_page, new_rowid, &rec, replace)?;
        }

        if affected > 0 {
            // Validate all column-level UNIQUE / non-integer PRIMARY KEY constraints and
            // UNIQUE secondary indexes over the post-update table state (atomic rollback via
            // `run_write_stmt` if any constraint is violated).
            let unique_cols: Vec<usize> = schema
                .columns
                .iter()
                .enumerate()
                .filter(|(idx, c)| {
                    (c.unique || c.primary_key) && schema.integer_pk_col != Some(*idx)
                })
                .map(|(idx, _)| idx)
                .collect();
            let unique_indexes: Vec<_> = self
                .catalog
                .indexes_for_table(&schema.name)
                .into_iter()
                .filter(|idx| idx.unique)
                .cloned()
                .collect();

            if !unique_cols.is_empty() || !unique_indexes.is_empty() {
                let post_rows = TableBTree::scan_all(&self.store, schema.root_page)?;
                let mut decoded_rows = Vec::with_capacity(post_rows.len());
                for (rid, payload) in &post_rows {
                    decoded_rows.push(decode_table_row(&schema, *rid, payload)?);
                }

                for col_idx in unique_cols {
                    let mut col_vals: Vec<&Value> = decoded_rows
                        .iter()
                        .filter_map(|r| {
                            let v = &r[col_idx];
                            if matches!(v, Value::Null) {
                                None
                            } else {
                                Some(v)
                            }
                        })
                        .collect();
                    col_vals.sort_by(|a, b| a.cmp_sqlite(b));
                    for pair in col_vals.windows(2) {
                        if pair[0].cmp_sqlite(pair[1]) == Ordering::Equal {
                            return Err(SqliteError::ConstraintViolation(format!(
                                "UNIQUE constraint failed: {}.{}",
                                schema.name, schema.columns[col_idx].name
                            )));
                        }
                    }
                }

                for idx in &unique_indexes {
                    let mut keys: Vec<Vec<Value>> = Vec::with_capacity(decoded_rows.len());
                    for row_vals in &decoded_rows {
                        let key_tuple = extract_index_key_values(&schema, idx, row_vals)?;
                        if key_tuple.iter().all(|v| !matches!(v, Value::Null)) {
                            keys.push(key_tuple);
                        }
                    }
                    keys.sort_by(|a, b| cmp_index_records(a, b));
                    for pair in keys.windows(2) {
                        if cmp_index_records(&pair[0], &pair[1]) == Ordering::Equal {
                            return Err(SqliteError::ConstraintViolation(format!(
                                "UNIQUE constraint failed: index {}",
                                idx.name
                            )));
                        }
                    }
                }
            }

            self.catalog
                .rebuild_indexes_for_table(&mut self.store, &schema.name)?;
        }

        Ok(QueryResult::empty(affected))
    }

    fn exec_delete(
        &mut self,
        table_name: &str,
        where_clause: Option<&Expr>,
    ) -> SqliteResult<QueryResult> {
        let schema = self
            .catalog
            .get_table(table_name)
            .cloned()
            .ok_or_else(|| SqliteError::SchemaError(format!("no such table: {}", table_name)))?;

        let all_rows = TableBTree::scan_all(&self.store, schema.root_page)?;
        let mut to_delete = Vec::new();
        for (rowid, payload) in all_rows {
            let vals = decode_table_row(&schema, rowid, &payload)?;
            if let Some(pred) = where_clause {
                let combined = CombinedRow::from_single_table(
                    &schema.name,
                    &schema.name,
                    &schema.columns,
                    rowid,
                    &vals,
                );
                if eval_predicate(pred, &combined)? != Some(true) {
                    continue;
                }
            }
            to_delete.push(rowid);
        }

        let affected = to_delete.len();
        for rowid in to_delete {
            TableBTree::delete(&mut self.store, schema.root_page, rowid)?;
        }

        if affected > 0 {
            self.catalog
                .rebuild_indexes_for_table(&mut self.store, &schema.name)?;
        }

        Ok(QueryResult::empty(affected))
    }

    fn plan_table_access(
        &self,
        table_ref: &TableRef,
        where_clause: Option<&Expr>,
    ) -> SqliteResult<AccessPlan> {
        if table_ref.name.eq_ignore_ascii_case("sqlite_master")
            || table_ref.name.eq_ignore_ascii_case("sqlite_schema")
        {
            return Ok(AccessPlan::SqliteMasterScan);
        }

        let schema = self.catalog.get_table(&table_ref.name).ok_or_else(|| {
            SqliteError::SchemaError(format!("no such table: {}", table_ref.name))
        })?;

        let Some(pred) = where_clause else {
            return Ok(AccessPlan::FullTableScan);
        };

        let qualifier = table_ref.alias.as_deref().unwrap_or(&table_ref.name);

        // Extract top-level AND conjuncts to match PK or indexed column predicates.
        let mut conjuncts = Vec::new();
        collect_conjuncts(pred, &mut conjuncts);

        // 1. Check for INTEGER PRIMARY KEY point seek or range scan.
        if let Some(pk_idx) = schema.integer_pk_col {
            let pk_name = &schema.columns[pk_idx].name;
            for c in &conjuncts {
                if let Some(Value::Integer(rowid)) =
                    match_col_eq_const(c, qualifier, &schema.name, pk_name)?
                {
                    return Ok(AccessPlan::RowidPointSeek { rowid });
                }
                if let Some((Value::Integer(lo_i), Value::Integer(hi_i))) =
                    match_col_between_const(c, qualifier, &schema.name, pk_name)?
                {
                    return Ok(AccessPlan::RowidRangeScan {
                        min: Some(lo_i),
                        max: Some(hi_i),
                    });
                }
            }
        }

        // 2. Check for secondary index seek or range scan on first indexed column.
        let indexes = self.catalog.indexes_for_table(&schema.name);
        for idx in indexes {
            let Some(first_col) = idx.columns.first() else {
                continue;
            };
            for c in &conjuncts {
                if let Some(val) = match_col_eq_const(c, qualifier, &schema.name, first_col)? {
                    return Ok(AccessPlan::IndexRangeSeek {
                        index_name: idx.name.clone(),
                        index_root: idx.root_page,
                        lo: Some(val.clone()),
                        hi: Some(val),
                    });
                }
                if let Some((lo, hi)) =
                    match_col_between_const(c, qualifier, &schema.name, first_col)?
                {
                    return Ok(AccessPlan::IndexRangeSeek {
                        index_name: idx.name.clone(),
                        index_root: idx.root_page,
                        lo: Some(lo),
                        hi: Some(hi),
                    });
                }
            }
        }

        Ok(AccessPlan::FullTableScan)
    }

    fn load_table_rows(
        &self,
        table_ref: &TableRef,
        plan: &AccessPlan,
    ) -> SqliteResult<(Vec<ColumnMeta>, Vec<CombinedRow>)> {
        let alias = table_ref
            .alias
            .clone()
            .unwrap_or_else(|| table_ref.name.clone());

        if matches!(plan, AccessPlan::SqliteMasterScan) {
            let master_cols = vec![
                ColumnMeta::new(&alias, "sqlite_master", "type"),
                ColumnMeta::new(&alias, "sqlite_master", "name"),
                ColumnMeta::new(&alias, "sqlite_master", "tbl_name"),
                ColumnMeta::new(&alias, "sqlite_master", "rootpage"),
                ColumnMeta::new(&alias, "sqlite_master", "sql"),
            ];
            let raw = TableBTree::scan_all(&self.store, PageNumber::PAGE_ONE)?;
            let mut rows = Vec::with_capacity(raw.len());
            for (rowid, payload) in raw {
                let vals = decode_record(&payload)?;
                rows.push(CombinedRow::new(master_cols.clone(), vals, Some(rowid)));
            }
            return Ok((master_cols, rows));
        }

        let schema = self.catalog.get_table(&table_ref.name).ok_or_else(|| {
            SqliteError::SchemaError(format!("no such table: {}", table_ref.name))
        })?;
        let col_metas: Vec<ColumnMeta> = schema
            .columns
            .iter()
            .map(|c| ColumnMeta::new(&alias, &schema.name, &c.name))
            .collect();

        let raw_rows: Vec<(i64, Vec<u8>)> = match plan {
            AccessPlan::SqliteMasterScan => Vec::new(),
            AccessPlan::RowidPointSeek { rowid } => {
                match TableBTree::get(&self.store, schema.root_page, *rowid)? {
                    Some(payload) => vec![(*rowid, payload)],
                    None => Vec::new(),
                }
            }
            AccessPlan::RowidRangeScan { min, max } => {
                TableBTree::scan_range(&self.store, schema.root_page, *min, *max)?
            }
            AccessPlan::IndexRangeSeek {
                index_name: _,
                index_root,
                lo,
                hi,
            } => {
                let rowids = IndexBTree::lookup_range(
                    &self.store,
                    *index_root,
                    lo.as_ref(),
                    hi.as_ref(),
                )?;
                let unique_rowids: BTreeSet<i64> = rowids.into_iter().collect();
                let mut found = Vec::with_capacity(unique_rowids.len());
                for rid in unique_rowids {
                    if let Some(payload) = TableBTree::get(&self.store, schema.root_page, rid)? {
                        found.push((rid, payload));
                    }
                }
                found
            }
            AccessPlan::FullTableScan => TableBTree::scan_all(&self.store, schema.root_page)?,
        };

        let mut rows = Vec::with_capacity(raw_rows.len());
        for (rowid, payload) in raw_rows {
            let vals = decode_table_row(schema, rowid, &payload)?;
            rows.push(CombinedRow::new(col_metas.clone(), vals, Some(rowid)));
        }
        Ok((col_metas, rows))
    }

    fn exec_select(&self, stmt: &SelectStmt) -> SqliteResult<QueryResult> {
        // 1. FROM + JOINs
        let (all_metas, mut working_rows): (Vec<ColumnMeta>, Vec<CombinedRow>) = match &stmt.from {
            None => (Vec::new(), vec![CombinedRow::empty()]),
            Some(base_ref) => {
                let plan = if stmt.joins.is_empty() {
                    self.plan_table_access(base_ref, stmt.where_clause.as_ref())?
                } else {
                    self.plan_table_access(base_ref, None)?
                };
                let (mut metas, mut rows) = self.load_table_rows(base_ref, &plan)?;

                for join in &stmt.joins {
                    let right_plan = self.plan_table_access(&join.table, None)?;
                    let (right_metas, right_rows) = self.load_table_rows(&join.table, &right_plan)?;
                    let mut combined_metas = metas.clone();
                    combined_metas.extend(right_metas.iter().cloned());

                    let mut next_rows = Vec::new();
                    for left_row in &rows {
                        let mut matched = false;
                        for right_row in &right_rows {
                            let merged = CombinedRow::merge(left_row, right_row);
                            let keep = match &join.on {
                                Some(on_expr) => eval_predicate(on_expr, &merged)? == Some(true),
                                None => true,
                            };
                            if keep {
                                matched = true;
                                next_rows.push(merged);
                            }
                        }
                        if !matched && join.kind == JoinKind::Left {
                            let null_right = CombinedRow::null_row(right_metas.clone());
                            next_rows.push(CombinedRow::merge(left_row, &null_right));
                        }
                    }
                    metas = combined_metas;
                    rows = next_rows;
                }
                (metas, rows)
            }
        };

        // 2. WHERE filter
        if let Some(ref where_expr) = stmt.where_clause {
            let mut filtered = Vec::with_capacity(working_rows.len());
            for row in working_rows {
                if eval_predicate(where_expr, &row)? == Some(true) {
                    filtered.push(row);
                }
            }
            working_rows = filtered;
        }

        // 3. Determine whether aggregation / GROUP BY applies.
        let has_agg = !stmt.group_by.is_empty()
            || stmt.having.is_some()
            || stmt.projection.iter().any(|item| match item {
                SelectItem::Expr { expr, alias: _ } => expr_contains_aggregate(expr),
                SelectItem::Wildcard | SelectItem::QualifiedWildcard(_) => false,
            })
            || stmt
                .order_by
                .iter()
                .any(|o| expr_contains_aggregate(&o.expr));

        // Build output column headers.
        let out_columns = build_output_columns(&stmt.projection, &all_metas)?;

        // 4. Evaluate groups or row-by-row projections, carrying sort context for ORDER BY.
        let mut projected: Vec<(Vec<Value>, SortContext)> = Vec::new();

        if has_agg {
            let groups: Vec<Vec<CombinedRow>> = if stmt.group_by.is_empty() {
                // Single implicit aggregate group (always 1 output row even when 0 input rows).
                vec![working_rows]
            } else {
                let mut group_keys: Vec<Vec<Value>> = Vec::new();
                let mut grouped_rows: Vec<Vec<CombinedRow>> = Vec::new();
                for row in working_rows {
                    let mut key = Vec::with_capacity(stmt.group_by.len());
                    for gexpr in &stmt.group_by {
                        key.push(eval_scalar_expr(gexpr, &row)?);
                    }
                    if let Some(pos) = group_keys.iter().position(|existing| {
                        existing.len() == key.len()
                            && existing
                                .iter()
                                .zip(key.iter())
                                .all(|(a, b)| a.eq_group_key(b))
                    }) {
                        grouped_rows[pos].push(row);
                    } else {
                        group_keys.push(key);
                        grouped_rows.push(vec![row]);
                    }
                }
                grouped_rows
            };

            for group in groups {
                let mut vals = Vec::with_capacity(out_columns.len());
                for item in &stmt.projection {
                    match item {
                        SelectItem::Wildcard => {
                            if let Some(first) = group.first() {
                                vals.extend(first.values.iter().cloned());
                            } else {
                                vals.extend(vec![Value::Null; all_metas.len()]);
                            }
                        }
                        SelectItem::QualifiedWildcard(tbl) => {
                            let sample = group.first();
                            for (i, m) in all_metas.iter().enumerate() {
                                if m.matches_table(tbl) {
                                    vals.push(
                                        sample
                                            .and_then(|r| r.values.get(i).cloned())
                                            .unwrap_or(Value::Null),
                                    );
                                }
                            }
                        }
                        SelectItem::Expr { expr, alias: _ } => {
                            vals.push(eval_agg_expr(expr, &group, None)?);
                        }
                    }
                }

                if let Some(ref having_expr) = stmt.having {
                    let alias_ctx = AliasContext {
                        columns: &out_columns,
                        values: &vals,
                    };
                    let hv = eval_agg_expr(having_expr, &group, Some(&alias_ctx))?;
                    if value_to_three_valued(&hv) != Some(true) {
                        continue;
                    }
                }

                let mut order_vals = Vec::with_capacity(stmt.order_by.len());
                for ob in &stmt.order_by {
                    let ov = eval_order_by_expr(
                        &ob.expr,
                        &out_columns,
                        &vals,
                        Some(&group),
                        None,
                    )?;
                    order_vals.push(ov);
                }
                projected.push((vals, SortContext { order_vals }));
            }
        } else {
            for row in working_rows {
                let mut vals = Vec::with_capacity(out_columns.len());
                for item in &stmt.projection {
                    match item {
                        SelectItem::Wildcard => {
                            vals.extend(row.values.iter().cloned());
                        }
                        SelectItem::QualifiedWildcard(tbl) => {
                            let mut matched_any = false;
                            for (i, m) in all_metas.iter().enumerate() {
                                if m.matches_table(tbl) {
                                    matched_any = true;
                                    vals.push(row.values[i].clone());
                                }
                            }
                            if !matched_any {
                                return Err(SqliteError::SchemaError(format!(
                                    "no such table alias '{}' for {}.*",
                                    tbl, tbl
                                )));
                            }
                        }
                        SelectItem::Expr { expr, alias: _ } => {
                            vals.push(eval_scalar_expr(expr, &row)?);
                        }
                    }
                }

                let mut order_vals = Vec::with_capacity(stmt.order_by.len());
                for ob in &stmt.order_by {
                    let ov = eval_order_by_expr(
                        &ob.expr,
                        &out_columns,
                        &vals,
                        None,
                        Some(&row),
                    )?;
                    order_vals.push(ov);
                }
                projected.push((vals, SortContext { order_vals }));
            }
        }

        // 5. DISTINCT
        if stmt.distinct {
            let mut deduped: Vec<(Vec<Value>, SortContext)> = Vec::new();
            for entry in projected {
                let exists = deduped.iter().any(|(existing, _)| {
                    existing.len() == entry.0.len()
                        && existing
                            .iter()
                            .zip(entry.0.iter())
                            .all(|(a, b)| a.eq_group_key(b))
                });
                if !exists {
                    deduped.push(entry);
                }
            }
            projected = deduped;
        }

        // 6. ORDER BY
        if !stmt.order_by.is_empty() {
            let desc_flags: Vec<bool> = stmt.order_by.iter().map(|o| o.descending).collect();
            projected.sort_by(|(_, a), (_, b)| {
                for (idx, &desc) in desc_flags.iter().enumerate() {
                    let ord = a.order_vals[idx].cmp_sqlite(&b.order_vals[idx]);
                    if ord != Ordering::Equal {
                        return if desc { ord.reverse() } else { ord };
                    }
                }
                Ordering::Equal
            });
        }

        // 7. OFFSET & LIMIT
        let offset_n: usize = match &stmt.offset {
            Some(off_expr) => {
                let v = eval_scalar_expr(off_expr, &CombinedRow::empty())?;
                match v {
                    Value::Integer(n) => usize::try_from(n.max(0)).unwrap_or(0),
                    _ => {
                        return Err(SqliteError::TypeError(
                            "OFFSET must evaluate to an integer".to_string(),
                        ));
                    }
                }
            }
            None => 0,
        };

        let limit_n: Option<usize> = match &stmt.limit {
            Some(lim_expr) => {
                let v = eval_scalar_expr(lim_expr, &CombinedRow::empty())?;
                match v {
                    Value::Integer(n) if n < 0 => None,
                    Value::Integer(n) => Some(usize::try_from(n).unwrap_or(usize::MAX)),
                    _ => {
                        return Err(SqliteError::TypeError(
                            "LIMIT must evaluate to an integer".to_string(),
                        ));
                    }
                }
            }
            None => None,
        };

        let iter = projected.into_iter().skip(offset_n);
        let final_rows: Vec<Row> = match limit_n {
            Some(lim) => iter.take(lim).map(|(vals, _)| Row::new(vals)).collect(),
            None => iter.map(|(vals, _)| Row::new(vals)).collect(),
        };

        Ok(QueryResult {
            columns: out_columns,
            rows: final_rows,
            rows_affected: 0,
        })
    }

    fn exec_explain(&self, inner: &Statement) -> SqliteResult<QueryResult> {
        let mut plan_rows = Vec::new();
        let mut addr = 0i64;
        let mut push_op = |opcode: &str, p1: i64, p2: i64, detail: String| {
            plan_rows.push(Row::new(vec![
                Value::Integer(addr),
                Value::Text(opcode.to_string()),
                Value::Integer(p1),
                Value::Integer(p2),
                Value::Text(detail),
            ]));
            addr += 1;
        };

        match inner {
            Statement::Select(select) => {
                if let Some(ref tbl) = select.from {
                    let access = if select.joins.is_empty() {
                        self.plan_table_access(tbl, select.where_clause.as_ref())?
                    } else {
                        self.plan_table_access(tbl, None)?
                    };
                    match access {
                        AccessPlan::SqliteMasterScan => {
                            push_op("ScanMaster", 1, 0, "SCAN sqlite_master".to_string());
                        }
                        AccessPlan::RowidPointSeek { rowid } => {
                            push_op(
                                "SeekRowid",
                                rowid,
                                0,
                                format!("SEARCH {} USING INTEGER PRIMARY KEY (rowid=?)", tbl.name),
                            );
                        }
                        AccessPlan::RowidRangeScan { min, max } => {
                            push_op(
                                "RangeScanRowid",
                                min.unwrap_or(0),
                                max.unwrap_or(0),
                                format!(
                                    "SEARCH {} USING INTEGER PRIMARY KEY (rowid BETWEEN ? AND ?)",
                                    tbl.name
                                ),
                            );
                        }
                        AccessPlan::IndexRangeSeek {
                            index_name,
                            index_root,
                            lo: _,
                            hi: _,
                        } => {
                            push_op(
                                "SeekIndex",
                                i64::from(index_root.get()),
                                0,
                                format!("SEARCH {} USING INDEX {}", tbl.name, index_name),
                            );
                        }
                        AccessPlan::FullTableScan => {
                            let root = self
                                .catalog
                                .get_table(&tbl.name)
                                .map_or(0, |t| i64::from(t.root_page.get()));
                            push_op("TableScan", root, 0, format!("SCAN {}", tbl.name));
                        }
                    }
                    for j in &select.joins {
                        push_op(
                            "NestedLoopJoin",
                            0,
                            0,
                            format!("{:?} JOIN {}", j.kind, j.table.name),
                        );
                    }
                }
                if select.where_clause.is_some() {
                    push_op("Filter", 0, 0, "APPLY WHERE".to_string());
                }
                if !select.group_by.is_empty() || select.having.is_some() {
                    push_op("GroupAggregate", 0, 0, "GROUP BY / AGGREGATE".to_string());
                }
                if select.distinct {
                    push_op("Distinct", 0, 0, "DEDUPLICATE".to_string());
                }
                if !select.order_by.is_empty() {
                    push_op("Sort", select.order_by.len() as i64, 0, "USE TEMP B-TREE FOR ORDER BY".to_string());
                }
                if select.limit.is_some() {
                    push_op("Limit", 0, 0, "APPLY LIMIT/OFFSET".to_string());
                }
                push_op("ResultRow", select.projection.len() as i64, 0, "EMIT".to_string());
            }
            Statement::Insert {
                table,
                columns: _,
                rows: _,
            } => {
                push_op("Insert", 0, 0, format!("INSERT INTO {}", table));
            }
            Statement::Update {
                table,
                assignments: _,
                where_clause: _,
            } => {
                push_op("Update", 0, 0, format!("UPDATE {}", table));
            }
            Statement::Delete {
                table,
                where_clause: _,
            } => {
                push_op("Delete", 0, 0, format!("DELETE FROM {}", table));
            }
            Statement::CreateTable {
                if_not_exists: _,
                name,
                columns: _,
            } => {
                push_op("CreateTable", 0, 0, format!("CREATE TABLE {}", name));
            }
            Statement::CreateIndex {
                if_not_exists: _,
                unique: _,
                name,
                table: _,
                columns: _,
            } => {
                push_op("CreateIndex", 0, 0, format!("CREATE INDEX {}", name));
            }
            Statement::Begin => push_op("BeginTx", 0, 0, "BEGIN".to_string()),
            Statement::Commit => push_op("CommitTx", 0, 0, "COMMIT".to_string()),
            Statement::Rollback => push_op("RollbackTx", 0, 0, "ROLLBACK".to_string()),
            Statement::Explain(_) => push_op("Explain", 0, 0, "EXPLAIN".to_string()),
            Statement::Pragma { name, arg: _ } => {
                push_op("Pragma", 0, 0, format!("PRAGMA {}", name))
            }
        }

        Ok(QueryResult {
            columns: vec![
                "addr".to_string(),
                "opcode".to_string(),
                "p1".to_string(),
                "p2".to_string(),
                "detail".to_string(),
            ],
            rows: plan_rows,
            rows_affected: 0,
        })
    }

    fn exec_pragma(&self, name: &str, _arg: Option<&str>) -> SqliteResult<QueryResult> {
        if name.eq_ignore_ascii_case("integrity_check") {
            // Verify sqlite_master and every table & index B-tree structurally.
            let _ = TableBTree::scan_all(&self.store, PageNumber::PAGE_ONE)?;
            for tbl in self.catalog.tables() {
                let rows = TableBTree::scan_all(&self.store, tbl.root_page)?;
                for (rowid, payload) in &rows {
                    let _ = decode_table_row(tbl, *rowid, payload)?;
                }
                for idx in self.catalog.indexes_for_table(&tbl.name) {
                    let entries = IndexBTree::scan_all(&self.store, idx.root_page)?;
                    if entries.len() != rows.len() {
                        return Err(SqliteError::BTreeCorrupt(format!(
                            "index '{}' row count {} mismatches table '{}' row count {}",
                            idx.name,
                            entries.len(),
                            tbl.name,
                            rows.len()
                        )));
                    }
                }
            }
            return Ok(QueryResult {
                columns: vec!["integrity_check".to_string()],
                rows: vec![Row::new(vec![Value::Text("ok".to_string())])],
                rows_affected: 0,
            });
        }
        Ok(QueryResult::empty(0))
    }
}

impl Drop for Database {
    fn drop(&mut self) {
        if !self.skip_checkpoint_on_drop && !self.in_transaction && self.wal_writer.is_some() {
            let _ = self.checkpoint();
        }
    }
}

struct SortContext {
    order_vals: Vec<Value>,
}

#[derive(Debug, Clone)]
struct ColumnMeta {
    alias: String,
    table_name: String,
    col_name: String,
}

impl ColumnMeta {
    fn new(alias: &str, table_name: &str, col_name: &str) -> Self {
        Self {
            alias: alias.to_string(),
            table_name: table_name.to_string(),
            col_name: col_name.to_string(),
        }
    }

    fn matches_table(&self, q: &str) -> bool {
        self.alias.eq_ignore_ascii_case(q) || self.table_name.eq_ignore_ascii_case(q)
    }
}

#[derive(Debug, Clone)]
struct CombinedRow {
    metas: Vec<ColumnMeta>,
    values: Vec<Value>,
    single_rowid: Option<i64>,
}

impl CombinedRow {
    fn empty() -> Self {
        Self {
            metas: Vec::new(),
            values: Vec::new(),
            single_rowid: None,
        }
    }

    fn new(metas: Vec<ColumnMeta>, values: Vec<Value>, single_rowid: Option<i64>) -> Self {
        Self {
            metas,
            values,
            single_rowid,
        }
    }

    fn from_single_table(
        alias: &str,
        table_name: &str,
        cols: &[ColumnDef],
        rowid: i64,
        vals: &[Value],
    ) -> Self {
        let metas = cols
            .iter()
            .map(|c| ColumnMeta::new(alias, table_name, &c.name))
            .collect();
        Self {
            metas,
            values: vals.to_vec(),
            single_rowid: Some(rowid),
        }
    }

    fn null_row(metas: Vec<ColumnMeta>) -> Self {
        let len = metas.len();
        Self {
            metas,
            values: vec![Value::Null; len],
            single_rowid: None,
        }
    }

    fn merge(left: &Self, right: &Self) -> Self {
        let mut metas = Vec::with_capacity(left.metas.len() + right.metas.len());
        metas.extend(left.metas.iter().cloned());
        metas.extend(right.metas.iter().cloned());
        let mut values = Vec::with_capacity(left.values.len() + right.values.len());
        values.extend(left.values.iter().cloned());
        values.extend(right.values.iter().cloned());
        Self {
            metas,
            values,
            single_rowid: None,
        }
    }

    fn lookup(&self, table: Option<&str>, col: &str) -> SqliteResult<Value> {
        let mut found: Option<&Value> = None;
        for (m, v) in self.metas.iter().zip(self.values.iter()) {
            let table_ok = match table {
                Some(t) => m.matches_table(t),
                None => true,
            };
            if table_ok && m.col_name.eq_ignore_ascii_case(col) {
                if found.is_some() {
                    return Err(SqliteError::SchemaError(format!(
                        "ambiguous column name: {}",
                        col
                    )));
                }
                found = Some(v);
            }
        }
        if let Some(v) = found {
            return Ok(v.clone());
        }
        if table.is_none()
            && (col.eq_ignore_ascii_case("rowid")
                || col.eq_ignore_ascii_case("_rowid_")
                || col.eq_ignore_ascii_case("oid"))
        {
            if let Some(rid) = self.single_rowid {
                return Ok(Value::Integer(rid));
            }
        }
        Err(SqliteError::SchemaError(match table {
            Some(t) => format!("no such column: {}.{}", t, col),
            None => format!("no such column: {}", col),
        }))
    }
}

fn build_output_columns(
    projection: &[SelectItem],
    all_metas: &[ColumnMeta],
) -> SqliteResult<Vec<String>> {
    let mut cols = Vec::new();
    for item in projection {
        match item {
            SelectItem::Wildcard => {
                for m in all_metas {
                    cols.push(m.col_name.clone());
                }
            }
            SelectItem::QualifiedWildcard(tbl) => {
                for m in all_metas {
                    if m.matches_table(tbl) {
                        cols.push(m.col_name.clone());
                    }
                }
            }
            SelectItem::Expr { expr, alias } => {
                if let Some(a) = alias {
                    cols.push(a.clone());
                } else {
                    cols.push(default_expr_column_name(expr));
                }
            }
        }
    }
    Ok(cols)
}

fn default_expr_column_name(expr: &Expr) -> String {
    match expr {
        Expr::Column { table: _, name } => name.clone(),
        Expr::Function {
            name,
            distinct: _,
            wildcard: true,
            args: _,
        } => format!("{}(*)", name),
        Expr::Function {
            name,
            distinct: _,
            wildcard: false,
            args: _,
        } => format!("{}(...)", name),
        _ => "expr".to_string(),
    }
}

struct AliasContext<'a> {
    columns: &'a [String],
    values: &'a [Value],
}

impl<'a> AliasContext<'a> {
    fn lookup(&self, name: &str) -> Option<Value> {
        self.columns
            .iter()
            .position(|c| c.eq_ignore_ascii_case(name))
            .map(|idx| self.values[idx].clone())
    }
}

fn eval_order_by_expr(
    expr: &Expr,
    out_columns: &[String],
    out_values: &[Value],
    group_ctx: Option<&[CombinedRow]>,
    row_ctx: Option<&CombinedRow>,
) -> SqliteResult<Value> {
    // Support `ORDER BY 1` positional column reference.
    if let Expr::Literal(Value::Integer(pos)) = expr {
        if *pos >= 1 && (*pos as usize) <= out_values.len() {
            return Ok(out_values[(*pos - 1) as usize].clone());
        }
    }
    let alias_ctx = AliasContext {
        columns: out_columns,
        values: out_values,
    };
    // Check projection aliases first for unqualified column references.
    if let Expr::Column { table: None, name } = expr {
        if let Some(v) = alias_ctx.lookup(name) {
            return Ok(v);
        }
    }
    if let Some(group) = group_ctx {
        eval_agg_expr(expr, group, Some(&alias_ctx))
    } else if let Some(row) = row_ctx {
        eval_scalar_expr(expr, row)
    } else {
        eval_scalar_expr(expr, &CombinedRow::empty())
    }
}

fn apply_column_affinity(val: Value, col: &ColumnDef) -> SqliteResult<Value> {
    match (&val, col.col_type) {
        (Value::Null, _) => Ok(Value::Null),
        (Value::Integer(_), ColumnType::Integer | ColumnType::Numeric | ColumnType::Blob) => Ok(val),
        (Value::Integer(n), ColumnType::Real) => Ok(Value::Real(*n as f64)),
        (Value::Integer(n), ColumnType::Text) => Ok(Value::Text(n.to_string())),
        (Value::Real(f), ColumnType::Integer | ColumnType::Numeric) => {
            if f.fract() == 0.0
                && (-9_223_372_036_854_775_808.0..9_223_372_036_854_775_808.0).contains(f)
            {
                Ok(Value::Integer(*f as i64))
            } else {
                Ok(val)
            }
        }
        (Value::Real(_), ColumnType::Real | ColumnType::Blob) => Ok(val),
        (Value::Real(f), ColumnType::Text) => Ok(Value::Text(crate::format_sqlite_real(*f))),
        (Value::Text(s), ColumnType::Integer) => {
            if let Ok(i) = s.trim().parse::<i64>() {
                Ok(Value::Integer(i))
            } else if let Ok(f) = s.trim().parse::<f64>() {
                if f.fract() == 0.0
                    && (-9_223_372_036_854_775_808.0..9_223_372_036_854_775_808.0).contains(&f)
                {
                    Ok(Value::Integer(f as i64))
                } else {
                    Ok(Value::Real(f))
                }
            } else {
                Ok(val)
            }
        }
        (Value::Text(s), ColumnType::Real) => {
            if let Ok(f) = s.trim().parse::<f64>() {
                Ok(Value::Real(f))
            } else {
                Ok(val)
            }
        }
        (Value::Text(s), ColumnType::Numeric) => {
            if let Ok(i) = s.trim().parse::<i64>() {
                Ok(Value::Integer(i))
            } else if let Ok(f) = s.trim().parse::<f64>() {
                Ok(Value::Real(f))
            } else {
                Ok(val)
            }
        }
        (Value::Text(_), ColumnType::Text | ColumnType::Blob) => Ok(val),
        (Value::Blob(_), _) => Ok(val),
    }
}

fn collect_conjuncts<'a>(expr: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let Expr::Binary {
        left,
        op: BinaryOp::And,
        right,
    } = expr
    {
        collect_conjuncts(left, out);
        collect_conjuncts(right, out);
    } else {
        out.push(expr);
    }
}

fn is_matching_col(expr: &Expr, qualifier: &str, table_name: &str, col_name: &str) -> bool {
    match expr {
        Expr::Column { table, name } => {
            let tbl_ok = match table {
                Some(t) => t.eq_ignore_ascii_case(qualifier) || t.eq_ignore_ascii_case(table_name),
                None => true,
            };
            tbl_ok && name.eq_ignore_ascii_case(col_name)
        }
        _ => false,
    }
}

fn is_const_expr(expr: &Expr) -> bool {
    match expr {
        Expr::Literal(_) => true,
        Expr::Unary { op: _, expr } => is_const_expr(expr),
        Expr::Binary {
            left,
            op: _,
            right,
        } => is_const_expr(left) && is_const_expr(right),
        _ => false,
    }
}

fn match_col_eq_const(
    expr: &Expr,
    qualifier: &str,
    table_name: &str,
    col_name: &str,
) -> SqliteResult<Option<Value>> {
    if let Expr::Binary {
        left,
        op: BinaryOp::Eq,
        right,
    } = expr
    {
        if is_matching_col(left, qualifier, table_name, col_name) && is_const_expr(right) {
            let v = eval_scalar_expr(right, &CombinedRow::empty())?;
            if !matches!(v, Value::Null) {
                return Ok(Some(v));
            }
        } else if is_matching_col(right, qualifier, table_name, col_name) && is_const_expr(left) {
            let v = eval_scalar_expr(left, &CombinedRow::empty())?;
            if !matches!(v, Value::Null) {
                return Ok(Some(v));
            }
        }
    }
    Ok(None)
}

fn match_col_between_const(
    expr: &Expr,
    qualifier: &str,
    table_name: &str,
    col_name: &str,
) -> SqliteResult<Option<(Value, Value)>> {
    if let Expr::Between {
        expr: target,
        low,
        high,
        negated: false,
    } = expr
    {
        if is_matching_col(target, qualifier, table_name, col_name)
            && is_const_expr(low)
            && is_const_expr(high)
        {
            let lo = eval_scalar_expr(low, &CombinedRow::empty())?;
            let hi = eval_scalar_expr(high, &CombinedRow::empty())?;
            if !matches!(lo, Value::Null) && !matches!(hi, Value::Null) {
                return Ok(Some((lo, hi)));
            }
        }
    }
    Ok(None)
}

fn expr_contains_aggregate(expr: &Expr) -> bool {
    match expr {
        Expr::Function {
            name,
            distinct: _,
            wildcard: _,
            args,
        } => {
            if is_aggregate_fn(name) {
                return true;
            }
            args.iter().any(expr_contains_aggregate)
        }
        Expr::Unary { op: _, expr }
        | Expr::IsNull { expr, negated: _ }
        | Expr::Cast {
            expr,
            target_type: _,
        } => expr_contains_aggregate(expr),
        Expr::Binary {
            left,
            op: _,
            right,
        } => expr_contains_aggregate(left) || expr_contains_aggregate(right),
        Expr::Between {
            expr,
            low,
            high,
            negated: _,
        } => {
            expr_contains_aggregate(expr)
                || expr_contains_aggregate(low)
                || expr_contains_aggregate(high)
        }
        Expr::Like {
            expr,
            pattern,
            negated: _,
        } => expr_contains_aggregate(expr) || expr_contains_aggregate(pattern),
        Expr::InList {
            expr,
            list,
            negated: _,
        } => expr_contains_aggregate(expr) || list.iter().any(expr_contains_aggregate),
        Expr::Case {
            operand,
            when_clauses,
            else_clause,
        } => {
            operand.as_deref().is_some_and(expr_contains_aggregate)
                || when_clauses
                    .iter()
                    .any(|(w, t)| expr_contains_aggregate(w) || expr_contains_aggregate(t))
                || else_clause.as_deref().is_some_and(expr_contains_aggregate)
        }
        Expr::Literal(_) | Expr::Column { table: _, name: _ } => false,
    }
}

fn is_aggregate_fn(upper_name: &str) -> bool {
    matches!(upper_name, "COUNT" | "SUM" | "MIN" | "MAX" | "AVG" | "TOTAL")
}

fn eval_predicate(expr: &Expr, row: &CombinedRow) -> SqliteResult<Option<bool>> {
    let val = eval_scalar_expr(expr, row)?;
    Ok(value_to_three_valued(&val))
}

fn value_to_three_valued(val: &Value) -> Option<bool> {
    match val {
        Value::Null => None,
        Value::Integer(n) => Some(*n != 0),
        Value::Real(f) => Some(*f != 0.0),
        Value::Text(s) => {
            let trimmed = s.trim();
            if let Ok(i) = trimmed.parse::<i64>() {
                Some(i != 0)
            } else if let Ok(f) = trimmed.parse::<f64>() {
                Some(f != 0.0)
            } else {
                Some(false)
            }
        }
        Value::Blob(_) => Some(false),
    }
}

fn three_valued_to_value(b: Option<bool>) -> Value {
    match b {
        None => Value::Null,
        Some(true) => Value::Integer(1),
        Some(false) => Value::Integer(0),
    }
}

fn eval_scalar_expr(expr: &Expr, row: &CombinedRow) -> SqliteResult<Value> {
    match expr {
        Expr::Literal(v) => Ok(v.clone()),
        Expr::Column { table, name } => row.lookup(table.as_deref(), name),
        Expr::Unary { op, expr } => {
            let v = eval_scalar_expr(expr, row)?;
            eval_unary_op(*op, v)
        }
        Expr::Binary { left, op, right } => {
            eval_binary_with(left, *op, right, |e| eval_scalar_expr(e, row))
        }
        Expr::IsNull { expr, negated } => {
            let v = eval_scalar_expr(expr, row)?;
            let is_null = matches!(v, Value::Null);
            let res = if *negated { !is_null } else { is_null };
            Ok(Value::Integer(if res { 1 } else { 0 }))
        }
        Expr::Between {
            expr,
            low,
            high,
            negated,
        } => {
            let v = eval_scalar_expr(expr, row)?;
            let lo = eval_scalar_expr(low, row)?;
            let hi = eval_scalar_expr(high, row)?;
            Ok(eval_between_values(&v, &lo, &hi, *negated))
        }
        Expr::Like {
            expr,
            pattern,
            negated,
        } => {
            let v = eval_scalar_expr(expr, row)?;
            let p = eval_scalar_expr(pattern, row)?;
            Ok(eval_like_values(&v, &p, *negated))
        }
        Expr::InList {
            expr,
            list,
            negated,
        } => {
            let v = eval_scalar_expr(expr, row)?;
            let mut items = Vec::with_capacity(list.len());
            for item in list {
                items.push(eval_scalar_expr(item, row)?);
            }
            Ok(eval_in_list_values(&v, &items, *negated))
        }
        Expr::Function {
            name,
            distinct: _,
            wildcard: _,
            args,
        } => {
            if is_aggregate_fn(name) {
                return Err(SqliteError::SyntaxError(format!(
                    "misuse of aggregate function {}()",
                    name
                )));
            }
            let mut eval_args = Vec::with_capacity(args.len());
            for a in args {
                eval_args.push(eval_scalar_expr(a, row)?);
            }
            eval_scalar_function(name, &eval_args)
        }
        Expr::Cast { expr, target_type } => {
            let v = eval_scalar_expr(expr, row)?;
            eval_cast_value(v, *target_type)
        }
        Expr::Case {
            operand,
            when_clauses,
            else_clause,
        } => {
            let base = match operand {
                Some(op_expr) => Some(eval_scalar_expr(op_expr, row)?),
                None => None,
            };
            for (when_e, then_e) in when_clauses {
                let matched = match &base {
                    Some(bv) => {
                        let wv = eval_scalar_expr(when_e, row)?;
                        !matches!(bv, Value::Null)
                            && !matches!(wv, Value::Null)
                            && bv.cmp_sqlite(&wv) == Ordering::Equal
                    }
                    None => eval_predicate(when_e, row)? == Some(true),
                };
                if matched {
                    return eval_scalar_expr(then_e, row);
                }
            }
            match else_clause {
                Some(e) => eval_scalar_expr(e, row),
                None => Ok(Value::Null),
            }
        }
    }
}

fn eval_agg_expr(
    expr: &Expr,
    group: &[CombinedRow],
    alias_ctx: Option<&AliasContext<'_>>,
) -> SqliteResult<Value> {
    match expr {
        Expr::Literal(v) => Ok(v.clone()),
        Expr::Column { table, name } => {
            if table.is_none() {
                if let Some(ctx) = alias_ctx {
                    if let Some(v) = ctx.lookup(name) {
                        return Ok(v);
                    }
                }
            }
            match group.first() {
                Some(row) => row.lookup(table.as_deref(), name),
                None => Ok(Value::Null),
            }
        }
        Expr::Unary { op, expr } => {
            let v = eval_agg_expr(expr, group, alias_ctx)?;
            eval_unary_op(*op, v)
        }
        Expr::Binary { left, op, right } => {
            eval_binary_with(left, *op, right, |e| eval_agg_expr(e, group, alias_ctx))
        }
        Expr::IsNull { expr, negated } => {
            let v = eval_agg_expr(expr, group, alias_ctx)?;
            let is_null = matches!(v, Value::Null);
            let res = if *negated { !is_null } else { is_null };
            Ok(Value::Integer(if res { 1 } else { 0 }))
        }
        Expr::Between {
            expr,
            low,
            high,
            negated,
        } => {
            let v = eval_agg_expr(expr, group, alias_ctx)?;
            let lo = eval_agg_expr(low, group, alias_ctx)?;
            let hi = eval_agg_expr(high, group, alias_ctx)?;
            Ok(eval_between_values(&v, &lo, &hi, *negated))
        }
        Expr::Like {
            expr,
            pattern,
            negated,
        } => {
            let v = eval_agg_expr(expr, group, alias_ctx)?;
            let p = eval_agg_expr(pattern, group, alias_ctx)?;
            Ok(eval_like_values(&v, &p, *negated))
        }
        Expr::InList {
            expr,
            list,
            negated,
        } => {
            let v = eval_agg_expr(expr, group, alias_ctx)?;
            let mut items = Vec::with_capacity(list.len());
            for item in list {
                items.push(eval_agg_expr(item, group, alias_ctx)?);
            }
            Ok(eval_in_list_values(&v, &items, *negated))
        }
        Expr::Function {
            name,
            distinct,
            wildcard,
            args,
        } => {
            if is_aggregate_fn(name) {
                return eval_aggregate_function(name, *distinct, *wildcard, args, group);
            }
            let mut eval_args = Vec::with_capacity(args.len());
            for a in args {
                eval_args.push(eval_agg_expr(a, group, alias_ctx)?);
            }
            eval_scalar_function(name, &eval_args)
        }
        Expr::Cast { expr, target_type } => {
            let v = eval_agg_expr(expr, group, alias_ctx)?;
            eval_cast_value(v, *target_type)
        }
        Expr::Case {
            operand,
            when_clauses,
            else_clause,
        } => {
            let base = match operand {
                Some(op_expr) => Some(eval_agg_expr(op_expr, group, alias_ctx)?),
                None => None,
            };
            for (when_e, then_e) in when_clauses {
                let matched = match &base {
                    Some(bv) => {
                        let wv = eval_agg_expr(when_e, group, alias_ctx)?;
                        !matches!(bv, Value::Null)
                            && !matches!(wv, Value::Null)
                            && bv.cmp_sqlite(&wv) == Ordering::Equal
                    }
                    None => {
                        value_to_three_valued(&eval_agg_expr(when_e, group, alias_ctx)?)
                            == Some(true)
                    }
                };
                if matched {
                    return eval_agg_expr(then_e, group, alias_ctx);
                }
            }
            match else_clause {
                Some(e) => eval_agg_expr(e, group, alias_ctx),
                None => Ok(Value::Null),
            }
        }
    }
}

fn eval_aggregate_function(
    name: &str,
    distinct: bool,
    wildcard: bool,
    args: &[Expr],
    group: &[CombinedRow],
) -> SqliteResult<Value> {
    if name == "COUNT" {
        if wildcard {
            return Ok(Value::Integer(group.len() as i64));
        }
        if args.len() != 1 {
            return Err(SqliteError::SyntaxError(
                "COUNT() expects exactly 1 argument".to_string(),
            ));
        }
        let mut vals = Vec::new();
        for row in group {
            let v = eval_scalar_expr(&args[0], row)?;
            if !matches!(v, Value::Null) {
                vals.push(v);
            }
        }
        if distinct {
            vals = dedup_values(vals);
        }
        return Ok(Value::Integer(vals.len() as i64));
    }

    if args.len() != 1 {
        return Err(SqliteError::SyntaxError(format!(
            "{}() expects exactly 1 argument",
            name
        )));
    }
    let mut vals = Vec::new();
    for row in group {
        let v = eval_scalar_expr(&args[0], row)?;
        if !matches!(v, Value::Null) {
            vals.push(v);
        }
    }
    if distinct {
        vals = dedup_values(vals);
    }

    match name {
        "SUM" => {
            if vals.is_empty() {
                return Ok(Value::Null);
            }
            let mut int_sum: i64 = 0;
            let mut float_sum: f64 = 0.0;
            let mut is_float = false;
            for v in vals {
                match to_numeric(&v) {
                    NumericVal::Int(i) => {
                        if is_float {
                            float_sum += i as f64;
                        } else if let Some(s) = int_sum.checked_add(i) {
                            int_sum = s;
                        } else {
                            is_float = true;
                            float_sum = (int_sum as f64) + (i as f64);
                        }
                    }
                    NumericVal::Float(f) => {
                        if !is_float {
                            is_float = true;
                            float_sum = int_sum as f64;
                        }
                        float_sum += f;
                    }
                }
            }
            if is_float {
                Ok(Value::Real(float_sum))
            } else {
                Ok(Value::Integer(int_sum))
            }
        }
        "TOTAL" => {
            let mut sum = 0.0f64;
            for v in vals {
                match to_numeric(&v) {
                    NumericVal::Int(i) => sum += i as f64,
                    NumericVal::Float(f) => sum += f,
                }
            }
            Ok(Value::Real(sum))
        }
        "AVG" => {
            if vals.is_empty() {
                return Ok(Value::Null);
            }
            let count = vals.len() as f64;
            let mut sum = 0.0f64;
            for v in vals {
                match to_numeric(&v) {
                    NumericVal::Int(i) => sum += i as f64,
                    NumericVal::Float(f) => sum += f,
                }
            }
            Ok(Value::Real(sum / count))
        }
        "MIN" => {
            let mut best: Option<Value> = None;
            for v in vals {
                match &best {
                    None => best = Some(v),
                    Some(cur) if v.cmp_sqlite(cur) == Ordering::Less => best = Some(v),
                    Some(_) => {}
                }
            }
            Ok(best.unwrap_or(Value::Null))
        }
        "MAX" => {
            let mut best: Option<Value> = None;
            for v in vals {
                match &best {
                    None => best = Some(v),
                    Some(cur) if v.cmp_sqlite(cur) == Ordering::Greater => best = Some(v),
                    Some(_) => {}
                }
            }
            Ok(best.unwrap_or(Value::Null))
        }
        other => Err(SqliteError::SyntaxError(format!(
            "unsupported aggregate function {}()",
            other
        ))),
    }
}

fn dedup_values(vals: Vec<Value>) -> Vec<Value> {
    let mut out: Vec<Value> = Vec::new();
    for v in vals {
        if !out.iter().any(|e| e.eq_group_key(&v)) {
            out.push(v);
        }
    }
    out
}

fn eval_scalar_function(name: &str, args: &[Value]) -> SqliteResult<Value> {
    match name {
        "COALESCE" => {
            for a in args {
                if !matches!(a, Value::Null) {
                    return Ok(a.clone());
                }
            }
            Ok(Value::Null)
        }
        "ABS" => {
            let v = args.first().ok_or_else(|| {
                SqliteError::SyntaxError("ABS() requires 1 argument".to_string())
            })?;
            match v {
                Value::Null => Ok(Value::Null),
                Value::Integer(i) => i.checked_abs().map(Value::Integer).ok_or_else(|| {
                    SqliteError::Overflow("ABS(i64::MIN) integer overflow".to_string())
                }),
                Value::Real(f) => Ok(Value::Real(f.abs())),
                other => match to_numeric(other) {
                    NumericVal::Int(i) => Ok(Value::Integer(i.wrapping_abs())),
                    NumericVal::Float(f) => Ok(Value::Real(f.abs())),
                },
            }
        }
        "LENGTH" => {
            let v = args.first().ok_or_else(|| {
                SqliteError::SyntaxError("LENGTH() requires 1 argument".to_string())
            })?;
            match v {
                Value::Null => Ok(Value::Null),
                Value::Text(s) => Ok(Value::Integer(s.chars().count() as i64)),
                Value::Blob(b) => Ok(Value::Integer(b.len() as i64)),
                other => Ok(Value::Integer(other.to_sqlite_display().chars().count() as i64)),
            }
        }
        "UPPER" => {
            let v = args.first().ok_or_else(|| {
                SqliteError::SyntaxError("UPPER() requires 1 argument".to_string())
            })?;
            match v {
                Value::Null => Ok(Value::Null),
                other => Ok(Value::Text(other.to_sqlite_display().to_ascii_uppercase())),
            }
        }
        "LOWER" => {
            let v = args.first().ok_or_else(|| {
                SqliteError::SyntaxError("LOWER() requires 1 argument".to_string())
            })?;
            match v {
                Value::Null => Ok(Value::Null),
                other => Ok(Value::Text(other.to_sqlite_display().to_ascii_lowercase())),
            }
        }
        "TYPEOF" => {
            let v = args.first().ok_or_else(|| {
                SqliteError::SyntaxError("TYPEOF() requires 1 argument".to_string())
            })?;
            Ok(Value::Text(v.typeof_name().to_string()))
        }
        "ROUND" => {
            let v = args.first().ok_or_else(|| {
                SqliteError::SyntaxError("ROUND() requires 1 or 2 arguments".to_string())
            })?;
            if matches!(v, Value::Null) {
                return Ok(Value::Null);
            }
            let num = match to_numeric(v) {
                NumericVal::Int(i) => i as f64,
                NumericVal::Float(f) => f,
            };
            let digits = match args.get(1) {
                Some(Value::Integer(d)) => (*d).clamp(0, 15) as i32,
                Some(Value::Null) => return Ok(Value::Null),
                _ => 0,
            };
            let factor = 10_f64.powi(digits);
            Ok(Value::Real((num * factor).round() / factor))
        }
        other => Err(SqliteError::SyntaxError(format!(
            "no such function: {}",
            other
        ))),
    }
}

fn eval_cast_value(v: Value, target: ColumnType) -> SqliteResult<Value> {
    if matches!(v, Value::Null) {
        return Ok(Value::Null);
    }
    match target {
        ColumnType::Integer => match to_numeric(&v) {
            NumericVal::Int(i) => Ok(Value::Integer(i)),
            NumericVal::Float(f) => Ok(Value::Integer(f.trunc() as i64)),
        },
        ColumnType::Real => match to_numeric(&v) {
            NumericVal::Int(i) => Ok(Value::Real(i as f64)),
            NumericVal::Float(f) => Ok(Value::Real(f)),
        },
        ColumnType::Text => Ok(Value::Text(v.to_sqlite_display())),
        ColumnType::Blob => match v {
            Value::Blob(b) => Ok(Value::Blob(b)),
            other => Ok(Value::Blob(other.to_sqlite_display().into_bytes())),
        },
        ColumnType::Numeric => match to_numeric(&v) {
            NumericVal::Int(i) => Ok(Value::Integer(i)),
            NumericVal::Float(f) => Ok(Value::Real(f)),
        },
    }
}

fn eval_unary_op(op: UnaryOp, v: Value) -> SqliteResult<Value> {
    match op {
        UnaryOp::Not => Ok(three_valued_to_value(
            value_to_three_valued(&v).map(|b| !b),
        )),
        UnaryOp::Pos => Ok(v),
        UnaryOp::Neg => match v {
            Value::Null => Ok(Value::Null),
            Value::Integer(i) => match i.checked_neg() {
                Some(n) => Ok(Value::Integer(n)),
                None => Ok(Value::Real(-(i as f64))),
            },
            Value::Real(f) => Ok(Value::Real(-f)),
            other => match to_numeric(&other) {
                NumericVal::Int(i) => Ok(Value::Integer(i.wrapping_neg())),
                NumericVal::Float(f) => Ok(Value::Real(-f)),
            },
        },
    }
}

fn eval_binary_with<F>(left: &Expr, op: BinaryOp, right: &Expr, mut eval: F) -> SqliteResult<Value>
where
    F: FnMut(&Expr) -> SqliteResult<Value>,
{
    match op {
        BinaryOp::And => {
            let lv = value_to_three_valued(&eval(left)?);
            let rv = value_to_three_valued(&eval(right)?);
            let res = match (lv, rv) {
                (Some(false), _) | (_, Some(false)) => Some(false),
                (Some(true), Some(true)) => Some(true),
                _ => None,
            };
            Ok(three_valued_to_value(res))
        }
        BinaryOp::Or => {
            let lv = value_to_three_valued(&eval(left)?);
            let rv = value_to_three_valued(&eval(right)?);
            let res = match (lv, rv) {
                (Some(true), _) | (_, Some(true)) => Some(true),
                (Some(false), Some(false)) => Some(false),
                _ => None,
            };
            Ok(three_valued_to_value(res))
        }
        BinaryOp::Eq
        | BinaryOp::Neq
        | BinaryOp::Lt
        | BinaryOp::Lte
        | BinaryOp::Gt
        | BinaryOp::Gte => {
            let lv = eval(left)?;
            let rv = eval(right)?;
            if matches!(lv, Value::Null) || matches!(rv, Value::Null) {
                return Ok(Value::Null);
            }
            let ord = lv.cmp_sqlite(&rv);
            let b = match op {
                BinaryOp::Eq => ord == Ordering::Equal,
                BinaryOp::Neq => ord != Ordering::Equal,
                BinaryOp::Lt => ord == Ordering::Less,
                BinaryOp::Lte => ord != Ordering::Greater,
                BinaryOp::Gt => ord == Ordering::Greater,
                BinaryOp::Gte => ord != Ordering::Less,
                BinaryOp::And
                | BinaryOp::Or
                | BinaryOp::Add
                | BinaryOp::Sub
                | BinaryOp::Mul
                | BinaryOp::Div
                | BinaryOp::Mod
                | BinaryOp::Concat => false,
            };
            Ok(Value::Integer(if b { 1 } else { 0 }))
        }
        BinaryOp::Concat => {
            let lv = eval(left)?;
            let rv = eval(right)?;
            if matches!(lv, Value::Null) || matches!(rv, Value::Null) {
                return Ok(Value::Null);
            }
            Ok(Value::Text(format!(
                "{}{}",
                lv.to_sqlite_display(),
                rv.to_sqlite_display()
            )))
        }
        BinaryOp::Add | BinaryOp::Sub | BinaryOp::Mul | BinaryOp::Div | BinaryOp::Mod => {
            let lv = eval(left)?;
            let rv = eval(right)?;
            if matches!(lv, Value::Null) || matches!(rv, Value::Null) {
                return Ok(Value::Null);
            }
            eval_arithmetic(op, &lv, &rv)
        }
    }
}

enum NumericVal {
    Int(i64),
    Float(f64),
}

fn to_numeric(v: &Value) -> NumericVal {
    match v {
        Value::Integer(i) => NumericVal::Int(*i),
        Value::Real(f) => NumericVal::Float(*f),
        Value::Text(s) => {
            let trimmed = s.trim();
            if let Ok(i) = trimmed.parse::<i64>() {
                NumericVal::Int(i)
            } else if let Ok(f) = trimmed.parse::<f64>() {
                NumericVal::Float(f)
            } else {
                NumericVal::Int(0)
            }
        }
        Value::Null | Value::Blob(_) => NumericVal::Int(0),
    }
}

fn eval_arithmetic(op: BinaryOp, lv: &Value, rv: &Value) -> SqliteResult<Value> {
    match (to_numeric(lv), to_numeric(rv)) {
        (NumericVal::Int(a), NumericVal::Int(b)) => match op {
            BinaryOp::Add => Ok(a
                .checked_add(b)
                .map_or_else(|| Value::Real((a as f64) + (b as f64)), Value::Integer)),
            BinaryOp::Sub => Ok(a
                .checked_sub(b)
                .map_or_else(|| Value::Real((a as f64) - (b as f64)), Value::Integer)),
            BinaryOp::Mul => Ok(a
                .checked_mul(b)
                .map_or_else(|| Value::Real((a as f64) * (b as f64)), Value::Integer)),
            BinaryOp::Div => {
                if b == 0 {
                    Ok(Value::Null)
                } else {
                    Ok(a
                        .checked_div(b)
                        .map_or_else(|| Value::Real((a as f64) / (b as f64)), Value::Integer))
                }
            }
            BinaryOp::Mod => {
                if b == 0 {
                    Ok(Value::Null)
                } else {
                    Ok(Value::Integer(a.wrapping_rem(b)))
                }
            }
            BinaryOp::And
            | BinaryOp::Or
            | BinaryOp::Eq
            | BinaryOp::Neq
            | BinaryOp::Lt
            | BinaryOp::Lte
            | BinaryOp::Gt
            | BinaryOp::Gte
            | BinaryOp::Concat => Ok(Value::Null),
        },
        (na, nb) => {
            let a = match na {
                NumericVal::Int(i) => i as f64,
                NumericVal::Float(f) => f,
            };
            let b = match nb {
                NumericVal::Int(i) => i as f64,
                NumericVal::Float(f) => f,
            };
            let res = match op {
                BinaryOp::Add => a + b,
                BinaryOp::Sub => a - b,
                BinaryOp::Mul => a * b,
                BinaryOp::Div => {
                    if b == 0.0 {
                        return Ok(Value::Null);
                    }
                    a / b
                }
                BinaryOp::Mod => {
                    if b == 0.0 {
                        return Ok(Value::Null);
                    }
                    ((a as i64).wrapping_rem(b as i64)) as f64
                }
                BinaryOp::And
                | BinaryOp::Or
                | BinaryOp::Eq
                | BinaryOp::Neq
                | BinaryOp::Lt
                | BinaryOp::Lte
                | BinaryOp::Gt
                | BinaryOp::Gte
                | BinaryOp::Concat => 0.0,
            };
            if res.is_nan() {
                Ok(Value::Null)
            } else {
                Ok(Value::Real(res))
            }
        }
    }
}

fn eval_between_values(v: &Value, lo: &Value, hi: &Value, negated: bool) -> Value {
    let ge_lo = if matches!(v, Value::Null) || matches!(lo, Value::Null) {
        None
    } else {
        Some(v.cmp_sqlite(lo) != Ordering::Less)
    };
    let le_hi = if matches!(v, Value::Null) || matches!(hi, Value::Null) {
        None
    } else {
        Some(v.cmp_sqlite(hi) != Ordering::Greater)
    };
    let in_range = match (ge_lo, le_hi) {
        (Some(false), _) | (_, Some(false)) => Some(false),
        (Some(true), Some(true)) => Some(true),
        _ => None,
    };
    let final_b = if negated {
        in_range.map(|b| !b)
    } else {
        in_range
    };
    three_valued_to_value(final_b)
}

fn eval_like_values(v: &Value, pattern: &Value, negated: bool) -> Value {
    if matches!(v, Value::Null) || matches!(pattern, Value::Null) {
        return Value::Null;
    }
    let text = v.to_sqlite_display();
    let pat = pattern.to_sqlite_display();
    let matched = sqlite_like_match(&text, &pat);
    let res = if negated { !matched } else { matched };
    Value::Integer(if res { 1 } else { 0 })
}

/// Linear-space O(N*M) ASCII-case-insensitive SQLite3 `LIKE` matcher (`%` and `_`).
fn sqlite_like_match(text: &str, pattern: &str) -> bool {
    let t: Vec<char> = text.chars().map(|c| c.to_ascii_lowercase()).collect();
    let p: Vec<char> = pattern.chars().map(|c| c.to_ascii_lowercase()).collect();

    let mut ti = 0usize;
    let mut pi = 0usize;
    let mut star_pi: Option<usize> = None;
    let mut star_ti: usize = 0;

    while ti < t.len() {
        if pi < p.len() && (p[pi] == '_' || p[pi] == t[ti]) {
            ti += 1;
            pi += 1;
        } else if pi < p.len() && p[pi] == '%' {
            star_pi = Some(pi);
            pi += 1;
            star_ti = ti;
        } else if let Some(sp) = star_pi {
            pi = sp + 1;
            star_ti += 1;
            ti = star_ti;
        } else {
            return false;
        }
    }

    while pi < p.len() && p[pi] == '%' {
        pi += 1;
    }
    pi == p.len()
}

fn eval_in_list_values(v: &Value, list: &[Value], negated: bool) -> Value {
    if list.is_empty() {
        return Value::Integer(if negated { 1 } else { 0 });
    }
    if matches!(v, Value::Null) {
        return Value::Null;
    }
    let mut saw_null = false;
    for item in list {
        if matches!(item, Value::Null) {
            saw_null = true;
        } else if v.cmp_sqlite(item) == Ordering::Equal {
            return Value::Integer(if negated { 0 } else { 1 });
        }
    }
    if saw_null {
        Value::Null
    } else {
        Value::Integer(if negated { 1 } else { 0 })
    }
}

/// Helper to deduplicate rowid sets when inspecting query results.
pub fn distinct_rowids(ids: &[i64]) -> Vec<i64> {
    let mut seen = HashSet::new();
    let mut out = Vec::with_capacity(ids.len());
    for &id in ids {
        if seen.insert(id) {
            out.push(id);
        }
    }
    out
}

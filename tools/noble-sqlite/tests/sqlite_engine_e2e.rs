#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_sqlite::varint::{
    decode_record, decode_signed_varint, decode_varint, encode_record, encode_varint,
    push_signed_varint, varint_len,
};
use noble_sqlite::wal::{wal_path_for, wal_seal_path_for, WalHeader};
use noble_sqlite::{Database, Value};

static TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

fn sqlite3_bin() -> String {
    env::var("NOBLE_SQLITE3_BIN").unwrap_or_else(|_| "sqlite3".to_string())
}

fn run_sqlite3(db_path: &Path, sql: &str) -> Vec<String> {
    let bin = sqlite3_bin();
    let mut child = Command::new(&bin)
        .arg("-batch")
        .arg("-noheader")
        .arg(db_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("failed to spawn sqlite3 binary '{}': {}", bin, e));
    {
        let mut stdin = child.stdin.take().expect("sqlite3 stdin piped");
        stdin
            .write_all(sql.as_bytes())
            .expect("write SQL script to sqlite3 stdin");
        stdin.write_all(b"\n").expect("write trailing newline");
    }
    let out = child.wait_with_output().expect("wait for sqlite3");
    assert!(
        out.status.success(),
        "sqlite3 failed (status {:?})\nstderr: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8(out.stdout).expect("sqlite3 output must be valid UTF-8");
    stdout.lines().map(str::to_string).collect()
}

struct TempDbGuard {
    dir: PathBuf,
    db_path: PathBuf,
}

impl TempDbGuard {
    fn new(tag: &str) -> Self {
        let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
        let dir = env::temp_dir().join(format!(
            "noble-sqlite-e2e-{}-{}-{}",
            std::process::id(),
            tag,
            id
        ));
        fs::create_dir_all(&dir).expect("create temp test dir");
        let db_path = dir.join("test.db");
        Self { dir, db_path }
    }

    fn path(&self) -> &Path {
        &self.db_path
    }
}

impl Drop for TempDbGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn noble_query_lines(db: &mut Database, sql: &str) -> Vec<String> {
    let res = db
        .execute(sql)
        .unwrap_or_else(|e| panic!("noble-sqlite failed on SQL `{}`: {}", sql, e));
    res.rows.iter().map(|r| r.to_pipe_line()).collect()
}

#[test]
fn varint_and_record_codec_exhaustive() {
    let cases: &[(u64, usize)] = &[
        (0, 1),
        (1, 1),
        (127, 1),
        (128, 2),
        (16_383, 2),
        (16_384, 3),
        ((1u64 << 21) - 1, 3),
        (1u64 << 21, 4),
        ((1u64 << 28) - 1, 4),
        (1u64 << 28, 5),
        ((1u64 << 35) - 1, 5),
        (1u64 << 35, 6),
        ((1u64 << 42) - 1, 6),
        (1u64 << 42, 7),
        ((1u64 << 49) - 1, 7),
        (1u64 << 49, 8),
        ((1u64 << 56) - 1, 8),
        (1u64 << 56, 9),
        ((1u64 << 56) + 0xFF, 9),
        ((1u64 << 63) - 1, 9),
        (1u64 << 63, 9),
        (u64::MAX - 1, 9),
        (u64::MAX, 9),
    ];

    for &(val, expected_len) in cases {
        assert_eq!(varint_len(val), expected_len, "varint_len({})", val);
        let mut buf = [0u8; 9];
        let written = encode_varint(val, &mut buf);
        assert_eq!(written, expected_len, "encode_varint len for {}", val);
        let (decoded, consumed) = decode_varint(&buf[..written]).expect("decode_varint");
        assert_eq!(consumed, expected_len);
        assert_eq!(decoded, val, "round-trip mismatch for {:#X}", val);
    }

    // Signed negative rowids (9th byte full 8 bits preservation).
    for &signed in &[i64::MIN, -1_000_000_000_000, -128, -1, 0, 1, 127, i64::MAX] {
        let mut buf = Vec::new();
        push_signed_varint(&mut buf, signed);
        let (decoded, consumed) = decode_signed_varint(&buf).expect("decode_signed_varint");
        assert_eq!(consumed, buf.len());
        assert_eq!(decoded, signed);
    }

    // Fail-closed truncated / empty varints.
    assert_eq!(decode_varint(&[]).unwrap_err().code(), "ERR_VARINT_CORRUPT");
    assert_eq!(
        decode_varint(&[0x81]).unwrap_err().code(),
        "ERR_VARINT_CORRUPT"
    );
    assert_eq!(
        decode_varint(&[0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88])
            .unwrap_err()
            .code(),
        "ERR_VARINT_CORRUPT"
    );

    // Every SQLite3 serial type round-trip.
    let all_types = vec![
        Value::Null,
        Value::Integer(0),
        Value::Integer(1),
        Value::Integer(-1),
        Value::Integer(42),
        Value::Integer(-128),
        Value::Integer(127),
        Value::Integer(-32_768),
        Value::Integer(32_767),
        Value::Integer(-8_388_608),
        Value::Integer(8_388_607),
        Value::Integer(-100_000),
        Value::Integer(i64::from(i32::MIN)),
        Value::Integer(i64::from(i32::MAX)),
        Value::Integer(-(1_i64 << 47)),
        Value::Integer((1_i64 << 47) - 1),
        Value::Integer(i64::MIN),
        Value::Integer(i64::MAX),
        Value::Real(0.0),
        Value::Real(-123.456_789),
        Value::Real(1.0e20),
        Value::Text(String::new()),
        Value::Text("hello world αβγ".to_string()),
        Value::Blob(Vec::new()),
        Value::Blob(vec![0x00, 0xFF, 0xDE, 0xAD, 0xBE, 0xEF]),
    ];
    let encoded = encode_record(&all_types).expect("encode_record");
    let decoded = decode_record(&encoded).expect("decode_record");
    assert_eq!(decoded, all_types);

    // 135-column record crossing the 128-byte header-size 2-byte varint boundary.
    let wide_row: Vec<Value> = (0..135).map(|i| Value::Integer(i * 3 - 50)).collect();
    let wide_enc = encode_record(&wide_row).expect("encode wide record");
    let wide_dec = decode_record(&wide_enc).expect("decode wide record");
    assert_eq!(wide_dec, wide_row);

    // Fail-closed record corruption checks.
    assert_eq!(
        decode_record(&[]).unwrap_err().code(),
        "ERR_RECORD_CORRUPT"
    );
    // Reserved serial type 10.
    assert_eq!(
        decode_record(&[2, 10]).unwrap_err().code(),
        "ERR_RECORD_CORRUPT"
    );
    // Reserved serial type 11.
    assert_eq!(
        decode_record(&[2, 11]).unwrap_err().code(),
        "ERR_RECORD_CORRUPT"
    );
    // Truncated body.
    assert_eq!(
        decode_record(&[2, 4, 0x01, 0x02]).unwrap_err().code(),
        "ERR_RECORD_CORRUPT"
    );
    // Trailing extra byte.
    assert_eq!(
        decode_record(&[2, 8, 0xFF]).unwrap_err().code(),
        "ERR_RECORD_CORRUPT"
    );
}

#[test]
fn differential_oracle_60_queries_vs_sqlite3() {
    let tmp_sqlite = TempDbGuard::new("diff-sqlite");
    let tmp_noble = TempDbGuard::new("diff-noble");

    let mut noble = Database::open(tmp_noble.path()).expect("open noble db");

    // Seed identical multi-table schema + indexes + data on both engines.
    let setup_sql = r#"
        CREATE TABLE departments (
            id INTEGER PRIMARY KEY,
            name TEXT NOT NULL,
            budget REAL NOT NULL
        );
        CREATE TABLE employees (
            id INTEGER PRIMARY KEY,
            name TEXT NOT NULL,
            dept_id INTEGER,
            salary INTEGER NOT NULL,
            bonus REAL,
            title TEXT
        );
        CREATE TABLE projects (
            id INTEGER PRIMARY KEY,
            dept_id INTEGER NOT NULL,
            code TEXT NOT NULL,
            priority INTEGER NOT NULL
        );
        CREATE INDEX idx_emp_dept ON employees (dept_id);
        CREATE INDEX idx_emp_salary ON employees (salary);
        CREATE INDEX idx_proj_dept ON projects (dept_id);

        INSERT INTO departments VALUES
            (10, 'Engineering', 500000.0),
            (20, 'Research', 350000.5),
            (30, 'Operations', 200000.0),
            (40, 'EmptyDept', 100000.0);

        INSERT INTO employees (id, name, dept_id, salary, bonus, title) VALUES
            (1, 'Alice', 10, 180000, 15000.5, 'Staff Engineer'),
            (2, 'Bob', 10, 150000, 10000.0, 'Senior Engineer'),
            (3, 'Carol', 20, 195000, 20000.25, 'Principal Scientist'),
            (4, 'Dave', 20, 140000, NULL, 'Researcher'),
            (5, 'Eve', 30, 110000, 5000.0, 'Ops Lead'),
            (6, 'Frank', 30, 95000, NULL, 'Ops Engineer'),
            (7, 'Grace', 10, 165000, 12500.0, 'Senior Engineer'),
            (8, 'Heidi', NULL, 125000, 7500.0, 'Contractor'),
            (9, 'Ivan', 20, 140000, 8000.0, 'Researcher'),
            (10, 'Judy', 10, 210000, 25000.0, 'Distinguished Engineer');

        INSERT INTO projects VALUES
            (101, 10, 'NOBLE-CORE', 1),
            (102, 10, 'NOBLE-SQL', 2),
            (103, 20, 'PCC-VERIFY', 1),
            (104, 30, 'FLEET-OPS', 3);
    "#;

    let _ = run_sqlite3(tmp_sqlite.path(), setup_sql);
    noble.execute_script(setup_sql).expect("noble setup");

    // 60+ differential queries covering SELECT, WHERE, BETWEEN, LIKE, NULLs, arithmetic,
    // JOINs, GROUP BY, HAVING, all 6 aggregates, DISTINCT, ORDER BY, LIMIT/OFFSET,
    // UPDATE, DELETE, BEGIN/ROLLBACK/COMMIT.
    let queries: &[&str] = &[
        // 1..10: Basic scans, projections, point lookups, comparisons
        "SELECT id, name, salary FROM employees ORDER BY id;",
        "SELECT name, salary FROM employees WHERE id = 7;",
        "SELECT id, name FROM employees WHERE dept_id = 10 ORDER BY id;",
        "SELECT id, name FROM employees WHERE dept_id != 10 ORDER BY id;",
        "SELECT id, name FROM employees WHERE salary > 150000 ORDER BY salary DESC, id ASC;",
        "SELECT id, name FROM employees WHERE salary >= 150000 ORDER BY id;",
        "SELECT id, name FROM employees WHERE salary < 140000 ORDER BY id;",
        "SELECT id, name FROM employees WHERE salary <= 140000 ORDER BY id;",
        "SELECT id, name FROM employees WHERE salary <> 140000 ORDER BY id;",
        "SELECT name, budget FROM departments ORDER BY id;",
        // 11..20: BETWEEN, AND/OR/NOT, IS NULL / IS NOT NULL, LIKE, IN
        "SELECT id, name FROM employees WHERE salary BETWEEN 125000 AND 180000 ORDER BY id;",
        "SELECT id, name FROM employees WHERE salary NOT BETWEEN 125000 AND 180000 ORDER BY id;",
        "SELECT id, name FROM employees WHERE salary BETWEEN 140000 AND 195000 AND dept_id = 20 ORDER BY id;",
        "SELECT id, name FROM employees WHERE (dept_id = 10 AND salary >= 180000) OR dept_id = 30 ORDER BY id;",
        "SELECT id, name FROM employees WHERE NOT (dept_id = 10) ORDER BY id;",
        "SELECT id, name FROM employees WHERE bonus IS NULL ORDER BY id;",
        "SELECT id, name FROM employees WHERE bonus IS NOT NULL ORDER BY id;",
        "SELECT id, name FROM employees WHERE dept_id IS NULL ORDER BY id;",
        "SELECT id, name FROM employees WHERE title LIKE '%engineer%' ORDER BY id;",
        "SELECT id, name FROM employees WHERE name LIKE '____' ORDER BY id;",
        // 21..30: NOT LIKE, IN, arithmetic, NULL arithmetic, CASE, scalar fns
        "SELECT id, name FROM employees WHERE title NOT LIKE '%Engineer%' ORDER BY id;",
        "SELECT id, name FROM employees WHERE dept_id IN (10, 30) ORDER BY id;",
        "SELECT id, name FROM employees WHERE dept_id NOT IN (10, 30) ORDER BY id;",
        "SELECT id, salary + 10000 AS raised, salary / 1000 AS k_sal, salary % 10000 AS rem FROM employees ORDER BY id;",
        "SELECT id, salary * 2 - 50000 AS calc FROM employees WHERE id <= 5 ORDER BY id;",
        "SELECT id, salary / 0 AS div_zero, bonus + 100.0 AS b_plus FROM employees WHERE id <= 5 ORDER BY id;",
        "SELECT id, COALESCE(bonus, 0.0) AS eff_bonus FROM employees ORDER BY id;",
        "SELECT id, UPPER(name), LOWER(title), LENGTH(name) FROM employees WHERE id <= 4 ORDER BY id;",
        "SELECT id, TYPEOF(salary), TYPEOF(bonus), TYPEOF(name) FROM employees WHERE id IN (1, 4) ORDER BY id;",
        "SELECT id, CASE WHEN salary >= 180000 THEN 'high' WHEN salary >= 140000 THEN 'mid' ELSE 'base' END AS band FROM employees ORDER BY id;",
        // 31..40: DISTINCT, ORDER BY (NULL ordering, alias, multi-col), LIMIT/OFFSET
        "SELECT DISTINCT title FROM employees ORDER BY title ASC;",
        "SELECT DISTINCT dept_id FROM employees ORDER BY dept_id ASC;",
        "SELECT id, bonus FROM employees ORDER BY bonus ASC, id ASC;",
        "SELECT id, bonus FROM employees ORDER BY bonus DESC, id ASC;",
        "SELECT name, salary FROM employees ORDER BY salary DESC, name ASC LIMIT 4;",
        "SELECT name, salary FROM employees ORDER BY salary DESC, name ASC LIMIT 3 OFFSET 2;",
        "SELECT id, name FROM employees ORDER BY id LIMIT 0;",
        "SELECT name, salary * 12 AS annual FROM employees ORDER BY annual DESC, id ASC LIMIT 5;",
        "SELECT id, ABS(-salary) AS abs_sal FROM employees WHERE id <= 3 ORDER BY id;",
        "SELECT CAST(bonus AS INTEGER) FROM employees WHERE bonus IS NOT NULL ORDER BY id;",
        // 41..50: Aggregates, GROUP BY, HAVING, empty-set aggregates
        "SELECT COUNT(*), COUNT(bonus), COUNT(dept_id), SUM(salary), MIN(salary), MAX(salary), AVG(salary) FROM employees;",
        "SELECT COUNT(*), SUM(bonus), MIN(bonus), MAX(bonus), AVG(bonus) FROM employees;",
        "SELECT dept_id, COUNT(*), SUM(salary), MIN(salary), MAX(salary), AVG(salary) FROM employees GROUP BY dept_id ORDER BY dept_id ASC;",
        "SELECT dept_id, COUNT(*), SUM(salary) FROM employees WHERE dept_id IS NOT NULL GROUP BY dept_id HAVING COUNT(*) >= 3 ORDER BY dept_id;",
        "SELECT dept_id, MAX(salary) - MIN(salary) AS spread FROM employees WHERE dept_id IS NOT NULL GROUP BY dept_id HAVING MAX(salary) > 150000 ORDER BY dept_id;",
        "SELECT title, COUNT(*) AS cnt, AVG(salary) AS avg_sal FROM employees GROUP BY title HAVING cnt > 1 ORDER BY title;",
        "SELECT COUNT(*), COUNT(name), SUM(salary), MIN(salary), MAX(salary), AVG(salary) FROM employees WHERE salary > 999999;",
        "SELECT dept_id, COUNT(*) FROM employees WHERE salary > 999999 GROUP BY dept_id;",
        "SELECT COUNT(DISTINCT dept_id), COUNT(DISTINCT title) FROM employees;",
        "SELECT SUM(budget), AVG(budget), MIN(name), MAX(name) FROM departments;",
        // 51..56: INNER JOIN (2-table & 3-table) and LEFT JOIN
        "SELECT e.id, e.name, d.name FROM employees e INNER JOIN departments d ON e.dept_id = d.id ORDER BY e.id;",
        "SELECT e.id, e.name, d.name FROM employees e LEFT JOIN departments d ON e.dept_id = d.id ORDER BY e.id;",
        "SELECT d.name, COUNT(e.id), SUM(e.salary) FROM departments d LEFT JOIN employees e ON d.id = e.dept_id GROUP BY d.name ORDER BY d.name;",
        "SELECT e.name, d.name, p.code FROM employees e INNER JOIN departments d ON e.dept_id = d.id INNER JOIN projects p ON d.id = p.dept_id WHERE p.priority = 1 ORDER BY e.id, p.id;",
        "SELECT d.name, p.code, p.priority FROM departments d INNER JOIN projects p ON d.id = p.dept_id WHERE p.priority <= 2 ORDER BY p.id;",
        "SELECT e.name, p.code FROM employees e INNER JOIN projects p ON e.dept_id = p.dept_id WHERE e.salary >= 180000 ORDER BY e.id, p.id;",
    ];

    assert!(queries.len() >= 56);
    for (idx, &q) in queries.iter().enumerate() {
        let expected = run_sqlite3(tmp_sqlite.path(), q);
        let actual = noble_query_lines(&mut noble, q);
        assert_eq!(
            actual,
            expected,
            "Differential mismatch on query #{}: `{}`",
            idx + 1,
            q
        );
    }

    // 57..62: Transactional mutations (UPDATE, DELETE, BEGIN/ROLLBACK, BEGIN/COMMIT) verified against sqlite3!
    let mutation_steps: &[(&str, &str)] = &[
        (
            "UPDATE employees SET salary = salary + 5000, bonus = 10000.0 WHERE dept_id = 30;",
            "SELECT id, name, salary, bonus FROM employees WHERE dept_id = 30 ORDER BY id;",
        ),
        (
            "DELETE FROM employees WHERE id IN (6, 8);",
            "SELECT id, name, dept_id, salary FROM employees ORDER BY id;",
        ),
        (
            "BEGIN; INSERT INTO employees VALUES (99, 'TempUser', 10, 50000, NULL, 'Intern'); UPDATE employees SET salary = 1 WHERE id = 1; ROLLBACK;",
            "SELECT id, name, salary FROM employees ORDER BY id;",
        ),
        (
            "BEGIN; INSERT INTO employees VALUES (11, 'Karl', 10, 175000, 11000.0, 'Staff Engineer'); UPDATE departments SET budget = budget + 50000.0 WHERE id = 10; COMMIT;",
            "SELECT e.id, e.name, e.salary, d.budget FROM employees e INNER JOIN departments d ON e.dept_id = d.id WHERE e.dept_id = 10 ORDER BY e.id;",
        ),
        (
            "SELECT COUNT(*), SUM(salary), AVG(salary) FROM employees;",
            "SELECT dept_id, COUNT(*), SUM(salary) FROM employees GROUP BY dept_id ORDER BY dept_id;",
        ),
    ];

    let mut total_verified_queries = queries.len();
    for (step_idx, &(mut_sql, verify_sql)) in mutation_steps.iter().enumerate() {
        let _ = run_sqlite3(tmp_sqlite.path(), mut_sql);
        noble
            .execute_script(mut_sql)
            .unwrap_or_else(|e| panic!("noble mutation #{} failed: {}", step_idx + 1, e));

        let expected = run_sqlite3(tmp_sqlite.path(), verify_sql);
        let actual = noble_query_lines(&mut noble, verify_sql);
        assert_eq!(
            actual,
            expected,
            "Differential mismatch after mutation #{}: `{}`",
            step_idx + 1,
            verify_sql
        );
        total_verified_queries += 1;
    }

    assert!(total_verified_queries >= 60);

    // Verify EXPLAIN produces concrete plan opcodes including SeekRowid & SeekIndex.
    let exp_pk = noble
        .execute("EXPLAIN SELECT * FROM employees WHERE id = 1;")
        .expect("explain pk");
    let opcodes_pk: Vec<String> = exp_pk
        .rows
        .iter()
        .map(|r| r.values[1].to_sqlite_display())
        .collect();
    assert!(opcodes_pk.contains(&"SeekRowid".to_string()));

    let exp_idx = noble
        .execute("EXPLAIN SELECT * FROM employees WHERE dept_id = 10;")
        .expect("explain index");
    let opcodes_idx: Vec<String> = exp_idx
        .rows
        .iter()
        .map(|r| r.values[1].to_sqlite_display())
        .collect();
    assert!(opcodes_idx.contains(&"SeekIndex".to_string()));

    // Checkpoint and verify sqlite3 integrity_check on the differential DB too!
    noble.checkpoint().expect("checkpoint diff noble db");
    let integrity = run_sqlite3(tmp_noble.path(), "PRAGMA integrity_check;");
    assert_eq!(integrity, vec!["ok".to_string()]);
}

#[test]
fn bidirectional_db_interop_multi_page_with_sqlite3() {
    // =========================================================================
    // Direction A: Official sqlite3 3.53.3 creates a multi-page 1,250-row .db
    // (interior + leaf B-tree pages + overflow pages + secondary index) ->
    // noble-sqlite opens and queries it with 100% exact row-for-row parity!
    // =========================================================================
    let tmp_a = TempDbGuard::new("interop-sqlite-to-noble");
    let mut build_sql_a = String::from(
        "BEGIN;\n\
         CREATE TABLE items (id INTEGER PRIMARY KEY, cat TEXT NOT NULL, price REAL NOT NULL, note TEXT NOT NULL);\n\
         CREATE INDEX idx_items_cat ON items (cat);\n\
         CREATE TABLE categories (cat TEXT NOT NULL, label TEXT NOT NULL);\n\
         INSERT INTO categories VALUES ('cat_0', 'Alpha'), ('cat_1', 'Beta'), ('cat_2', 'Gamma'), ('cat_3', 'Delta'), ('cat_4', 'Epsilon');\n",
    );
    let big_blob_text = "OVERFLOW_PAYLOAD_".repeat(320); // ~5,440 bytes -> triggers real SQLite3 overflow pages!
    for i in 1..=1250_i64 {
        let cat = format!("cat_{}", i % 5);
        let price = (i as f64) * 1.25;
        let note = if i % 250 == 0 {
            format!("big-{}-{}", i, big_blob_text)
        } else {
            format!("item-record-number-{:05}-padding-for-multi-page-btree", i)
        };
        build_sql_a.push_str(&format!(
            "INSERT INTO items VALUES ({}, '{}', {}, '{}');\n",
            i, cat, price, note
        ));
    }
    build_sql_a.push_str("COMMIT;\n");
    let _ = run_sqlite3(tmp_a.path(), &build_sql_a);

    let db_len_a = fs::metadata(tmp_a.path()).expect("stat db_a").len();
    assert!(
        db_len_a >= 20 * 4096,
        "expected multi-page sqlite3 db (>= 20 pages), got {} bytes",
        db_len_a
    );

    let mut noble_a = Database::open(tmp_a.path()).expect("noble opens sqlite3 multi-page db");
    let check_queries_a = &[
        "SELECT COUNT(*), MIN(id), MAX(id), SUM(id), AVG(price) FROM items;",
        "SELECT id, cat, price, LENGTH(note) FROM items WHERE id = 1;",
        "SELECT id, cat, price, LENGTH(note) FROM items WHERE id = 500;",
        "SELECT id, cat, price, LENGTH(note) FROM items WHERE id = 1250;",
        "SELECT id, cat, price FROM items WHERE id BETWEEN 620 AND 630 ORDER BY id;",
        "SELECT cat, COUNT(*), SUM(price) FROM items GROUP BY cat ORDER BY cat;",
        "SELECT id, price FROM items WHERE cat = 'cat_3' ORDER BY id DESC LIMIT 10;",
        "SELECT i.id, c.label, i.price FROM items i INNER JOIN categories c ON i.cat = c.cat WHERE i.id IN (1, 250, 750, 1250) ORDER BY i.id;",
    ];
    for &q in check_queries_a {
        let expected = run_sqlite3(tmp_a.path(), q);
        let actual = noble_query_lines(&mut noble_a, q);
        assert_eq!(actual, expected, "sqlite3->noble parity mismatch on `{}`", q);
    }

    // =========================================================================
    // Direction B: noble-sqlite builds a multi-page 1,250-row .db with leaf
    // splits, root splits, interior splits, overflow pages, secondary index,
    // UPDATEs, DELETEs (freelist!), and re-INSERTs -> official sqlite3 3.53.3
    // runs PRAGMA integrity_check (= "ok") AND verifies 100% identical SELECTs!
    // =========================================================================
    let tmp_b = TempDbGuard::new("interop-noble-to-sqlite");
    let mut noble_b = Database::open(tmp_b.path()).expect("create noble db_b");
    noble_b
        .execute_script(
            "BEGIN;\n\
             CREATE TABLE ledger (id INTEGER PRIMARY KEY, bucket TEXT NOT NULL, amount REAL NOT NULL, memo TEXT NOT NULL);\n\
             CREATE INDEX idx_ledger_bucket ON ledger (bucket);\n",
        )
        .expect("create schema on noble_b");

    // Insert 1,250 rows in shuffled/non-monotonic order to stress B-tree leaf & interior splits!
    let mut insert_batch = String::new();
    for step in 0..1250_i64 {
        // Bijection mod 1250 using coprime multiplier 733 to exercise out-of-order splits!
        let id = ((step * 733) % 1250) + 1;
        let bucket = format!("bkt_{}", id % 7);
        let amount = (id as f64) * 2.5;
        let memo = if id % 200 == 0 {
            format!("ovf-{}-{}", id, big_blob_text)
        } else {
            format!("noble-ledger-entry-{:05}-btree-split-verification-payload", id)
        };
        insert_batch.push_str(&format!(
            "INSERT INTO ledger VALUES ({}, '{}', {}, '{}');\n",
            id, bucket, amount, memo
        ));
    }
    insert_batch.push_str("COMMIT;\n");
    noble_b.execute_script(&insert_batch).expect("insert 1250 rows");

    // Exercise UPDATEs, DELETEs (populating SQLite3 freelist & pruning empty leaves), and re-INSERTs!
    noble_b
        .execute_script(
            "BEGIN;\n\
             UPDATE ledger SET amount = amount + 100.0, bucket = 'bkt_updated' WHERE id BETWEEN 100 AND 199;\n\
             DELETE FROM ledger WHERE id BETWEEN 300 AND 549;\n\
             INSERT INTO ledger VALUES (1501, 'bkt_reused', 999.5, 'reused-freelist-page-row-1');\n\
             INSERT INTO ledger VALUES (1502, 'bkt_reused', 1000.5, 'reused-freelist-page-row-2');\n\
             COMMIT;\n",
        )
        .expect("update/delete/reinsert on noble_b");

    let self_check = noble_query_lines(&mut noble_b, "PRAGMA integrity_check;");
    assert_eq!(self_check, vec!["ok".to_string()]);
    noble_b.checkpoint().expect("checkpoint noble_b to .db");

    let db_len_b = fs::metadata(tmp_b.path()).expect("stat db_b").len();
    assert!(
        db_len_b >= 20 * 4096,
        "expected multi-page noble db (>= 20 pages), got {} bytes",
        db_len_b
    );

    // Official sqlite3 3.53.3 MUST pass PRAGMA integrity_check = "ok"!
    let sqlite_integrity = run_sqlite3(tmp_b.path(), "PRAGMA integrity_check;");
    assert_eq!(
        sqlite_integrity,
        vec!["ok".to_string()],
        "official sqlite3 PRAGMA integrity_check failed on noble-sqlite .db!"
    );

    let check_queries_b = &[
        "SELECT COUNT(*), MIN(id), MAX(id), SUM(id), SUM(amount) FROM ledger;",
        "SELECT bucket, COUNT(*), SUM(amount) FROM ledger GROUP BY bucket ORDER BY bucket;",
        "SELECT id, bucket, amount, LENGTH(memo) FROM ledger WHERE id IN (1, 150, 200, 400, 600, 1000, 1250, 1501, 1502) ORDER BY id;",
        "SELECT id, amount FROM ledger WHERE bucket = 'bkt_updated' ORDER BY id LIMIT 10;",
        "SELECT id, bucket, memo FROM ledger WHERE bucket = 'bkt_reused' ORDER BY id;",
        "SELECT id, LENGTH(memo) FROM ledger WHERE id = 800;",
        "SELECT type, name, tbl_name FROM sqlite_master ORDER BY name;",
    ];
    for &q in check_queries_b {
        let sqlite_res = run_sqlite3(tmp_b.path(), q);
        let noble_res = noble_query_lines(&mut noble_b, q);
        assert_eq!(
            sqlite_res, noble_res,
            "noble->sqlite3 parity mismatch on `{}`",
            q
        );
    }
}

#[test]
fn wal_crash_recovery_and_fail_closed_corruption_negatives() {
    // 1. Verify exact live sqlite3 3.53.3 WAL header checksum byte vector.
    let live_sqlite3_wal_hdr: [u8; 32] = [
        0x37, 0x7f, 0x06, 0x82, 0x00, 0x2d, 0xe2, 0x18, 0x00, 0x00, 0x10, 0x00, 0x00, 0x00, 0x00,
        0x00, 0xb8, 0xb5, 0x3e, 0xe1, 0xe4, 0xb7, 0x35, 0x3b, 0xb6, 0x25, 0xb8, 0xcb, 0xa9, 0x43,
        0x48, 0x54,
    ];
    let parsed_wal_hdr = WalHeader::decode(&live_sqlite3_wal_hdr)
        .expect("real sqlite3 3.53.3 WAL header must verify");
    assert_eq!(parsed_wal_hdr.page_size, 4096);
    assert_eq!(parsed_wal_hdr.salt1, 0xb8b5_3ee1);
    assert_eq!(parsed_wal_hdr.salt2, 0xe4b7_353b);
    assert_eq!(parsed_wal_hdr.encode(), live_sqlite3_wal_hdr);

    // 2. Crash recovery: committed Tx1 + Tx2 preserved, uncommitted mid-Tx3 frames truncated cleanly!
    let tmp = TempDbGuard::new("wal-crash-recovery");
    {
        let mut db = Database::open(tmp.path()).expect("open db");
        db.execute_script(
            "CREATE TABLE accounts (id INTEGER PRIMARY KEY, owner TEXT NOT NULL, balance INTEGER NOT NULL);\n\
             BEGIN;\n\
             INSERT INTO accounts VALUES (1, 'Alice', 1000), (2, 'Bob', 2000);\n\
             COMMIT;\n\
             BEGIN;\n\
             INSERT INTO accounts VALUES (3, 'Carol', 3000);\n\
             UPDATE accounts SET balance = 1500 WHERE id = 1;\n\
             COMMIT;\n\
             BEGIN;\n\
             INSERT INTO accounts VALUES (4, 'UncommittedDave', 9999);\n\
             UPDATE accounts SET balance = 0 WHERE id = 2;\n",
        )
        .expect("run committed + uncommitted tx");
        // Simulate abrupt power loss / SIGKILL before COMMIT!
        db.simulate_crash_drop();
    }

    // Reopen: WAL recovery MUST preserve Tx1+Tx2 and truncate uncommitted Tx3 frames.
    {
        let mut recovered = Database::open(tmp.path()).expect("recover after crash");
        let rec = recovered
            .last_wal_recovery()
            .expect("expected WAL recovery stats");
        assert!(
            rec.committed_frame_count > 0,
            "must have replayed committed frames"
        );
        assert!(
            rec.truncated_uncommitted_frames > 0,
            "must have truncated uncommitted crash frames"
        );
        let rows = noble_query_lines(
            &mut recovered,
            "SELECT id, owner, balance FROM accounts ORDER BY id;",
        );
        assert_eq!(
            rows,
            vec![
                "1|Alice|1500".to_string(),
                "2|Bob|2000".to_string(),
                "3|Carol|3000".to_string(),
            ]
        );
        recovered.checkpoint().expect("checkpoint recovered db");
    }
    assert_eq!(
        run_sqlite3(tmp.path(), "PRAGMA integrity_check;"),
        vec!["ok".to_string()]
    );
    assert_eq!(
        run_sqlite3(
            tmp.path(),
            "SELECT id, owner, balance FROM accounts ORDER BY id;"
        ),
        vec![
            "1|Alice|1500".to_string(),
            "2|Bob|2000".to_string(),
            "3|Carol|3000".to_string(),
        ]
    );

    // 3. Fail-closed 1-bit WAL corruption negative controls (7 distinct tamper sites).
    let wal_tamper_cases: &[(&str, usize, bool)] = &[
        ("wal_hdr_magic", 0, false),
        ("wal_hdr_salt", 16, false),
        ("wal_hdr_checksum", 28, false),
        ("wal_frame0_header", 32, false),
        ("wal_frame0_payload", 32 + 24 + 100, false),
        ("wal_seal_header", 8, true),
        ("wal_seal_frame0", 40, true),
    ];
    for &(label, bit_offset, corrupt_seal_file) in wal_tamper_cases {
        let t = TempDbGuard::new(label);
        {
            let mut db = Database::open(t.path()).expect("open db");
            db.execute_script(
                "CREATE TABLE kv (k INTEGER PRIMARY KEY, v TEXT NOT NULL);\n\
                 INSERT INTO kv VALUES (1, 'sealed');\n",
            )
            .expect("insert");
            db.simulate_crash_drop();
        }
        let wal_p = wal_path_for(t.path());
        let seal_p = wal_seal_path_for(&wal_p);
        let target_file = if corrupt_seal_file { &seal_p } else { &wal_p };
        let mut bytes = fs::read(target_file).expect("read wal/seal file");
        bytes[bit_offset] ^= 0x01;
        fs::write(target_file, &bytes).expect("write tampered wal/seal file");

        let err = match Database::open(t.path()) {
            Ok(_) => panic!("tampered WAL ({}) must fail closed", label),
            Err(e) => e,
        };
        assert_eq!(
            err.code(),
            "ERR_WAL_CORRUPT",
            "expected ERR_WAL_CORRUPT for {}, got {}",
            label,
            err
        );
    }

    // Missing BLAKE3 seal file must also fail closed with ERR_WAL_CORRUPT.
    {
        let t = TempDbGuard::new("wal_missing_seal");
        {
            let mut db = Database::open(t.path()).expect("open db");
            db.execute_script("CREATE TABLE kv (k INTEGER PRIMARY KEY); INSERT INTO kv VALUES (1);")
                .expect("insert");
            db.simulate_crash_drop();
        }
        let seal_p = wal_seal_path_for(&wal_path_for(t.path()));
        fs::remove_file(&seal_p).expect("remove seal");
        let err = match Database::open(t.path()) {
            Ok(_) => panic!("missing WAL BLAKE3 seal must fail closed"),
            Err(e) => e,
        };
        assert_eq!(err.code(), "ERR_WAL_CORRUPT");
    }

    // 4. Fail-closed 1-bit .db page & header corruption negative controls (7 distinct tamper sites).
    let db_tamper_offsets: &[(&str, usize)] = &[
        ("db_magic", 0),
        ("db_page_size", 17),
        ("db_payload_frac", 21),
        ("db_reserved_zero", 80),
        ("db_page1_btree_type", 100),
    ];
    for &(label, offset) in db_tamper_offsets {
        let t = TempDbGuard::new(label);
        {
            let mut db = Database::open(t.path()).expect("open db");
            db.execute_script("CREATE TABLE t (id INTEGER PRIMARY KEY); INSERT INTO t VALUES (1);")
                .expect("seed");
            db.checkpoint().expect("checkpoint");
        }
        let mut bytes = fs::read(t.path()).expect("read db");
        bytes[offset] ^= 0x01;
        fs::write(t.path(), &bytes).expect("write tampered db");
        let err = match Database::open(t.path()) {
            Ok(_) => panic!("tampered .db ({}) must fail closed", label),
            Err(e) => e,
        };
        assert_eq!(
            err.code(),
            "ERR_PAGE_CORRUPT",
            "expected ERR_PAGE_CORRUPT for {}, got {}",
            label,
            err
        );
    }

    // OOB cell pointer in Page 1 -> ERR_PAGE_CORRUPT.
    {
        let t = TempDbGuard::new("db_oob_cell_ptr");
        {
            let mut db = Database::open(t.path()).expect("open db");
            db.execute_script("CREATE TABLE t (id INTEGER PRIMARY KEY);")
                .expect("seed");
            db.checkpoint().expect("checkpoint");
        }
        let mut bytes = fs::read(t.path()).expect("read db");
        // Page 1 B-tree header is at 100..108; cell pointer 0 is at 108..110.
        // Set cell pointer 0 to 0xFFFF (> 4096 usable_size).
        bytes[108] = 0xFF;
        bytes[109] = 0xFF;
        fs::write(t.path(), &bytes).expect("write oob ptr db");
        let err = match Database::open(t.path()) {
            Ok(_) => panic!("OOB cell pointer must fail closed"),
            Err(e) => e,
        };
        assert_eq!(err.code(), "ERR_PAGE_CORRUPT");
    }

    // Truncated .db file -> ERR_PAGE_CORRUPT.
    {
        let t = TempDbGuard::new("db_truncated");
        {
            let mut db = Database::open(t.path()).expect("open db");
            db.execute_script("CREATE TABLE t (id INTEGER PRIMARY KEY);")
                .expect("seed");
            db.checkpoint().expect("checkpoint");
        }
        let bytes = fs::read(t.path()).expect("read db");
        fs::write(t.path(), &bytes[..512]).expect("write truncated db");
        let err = match Database::open(t.path()) {
            Ok(_) => panic!("truncated .db must fail closed"),
            Err(e) => e,
        };
        assert_eq!(err.code(), "ERR_PAGE_CORRUPT");
    }

    // 5. SQL syntax, schema, constraint, type, and transaction errors (zero panics!).
    let mut mem = Database::open_in_memory().expect("in-memory db");
    mem.execute("CREATE TABLE strict_t (id INTEGER PRIMARY KEY, name TEXT NOT NULL);")
        .expect("create table");
    mem.execute("INSERT INTO strict_t VALUES (1, 'ok');")
        .expect("insert 1");

    assert_eq!(
        mem.execute("SELECT 'unterminated").unwrap_err().code(),
        "ERR_SQL_SYNTAX"
    );
    assert_eq!(
        mem.execute("SELECT 1 FROM strict_t EXTRA GARBAGE")
            .unwrap_err()
            .code(),
        "ERR_SQL_SYNTAX"
    );
    assert_eq!(
        mem.execute("SELECT * FROM nonexistent_table")
            .unwrap_err()
            .code(),
        "ERR_SQL_SCHEMA"
    );
    assert_eq!(
        mem.execute("SELECT missing_col FROM strict_t")
            .unwrap_err()
            .code(),
        "ERR_SQL_SCHEMA"
    );
    assert_eq!(
        mem.execute("INSERT INTO strict_t VALUES (2, NULL);")
            .unwrap_err()
            .code(),
        "ERR_CONSTRAINT"
    );
    assert_eq!(
        mem.execute("INSERT INTO strict_t VALUES (1, 'dup');")
            .unwrap_err()
            .code(),
        "ERR_CONSTRAINT"
    );
    assert_eq!(
        mem.execute("INSERT INTO strict_t VALUES ('not_an_int', 'bad');")
            .unwrap_err()
            .code(),
        "ERR_SQL_TYPE"
    );
    assert_eq!(
        mem.execute("COMMIT;").unwrap_err().code(),
        "ERR_TRANSACTION"
    );
    assert_eq!(
        mem.execute("ROLLBACK;").unwrap_err().code(),
        "ERR_TRANSACTION"
    );
}

#[test]
fn cli_end_to_end_exec_and_json_mode() {
    let tmp = TempDbGuard::new("cli-e2e");
    let bin = env!("CARGO_BIN_EXE_noble-sqlite");

    let out_pipe = Command::new(bin)
        .arg(tmp.path())
        .arg("--exec")
        .arg(
            "CREATE TABLE metrics (id INTEGER PRIMARY KEY, label TEXT NOT NULL, val REAL NOT NULL);\n\
             INSERT INTO metrics VALUES (1, 'latency', 1.25), (2, 'throughput', 950.5);\n\
             SELECT id, label, val FROM metrics ORDER BY id;",
        )
        .output()
        .expect("run noble-sqlite CLI");
    assert!(
        out_pipe.status.success(),
        "CLI failed: {}",
        String::from_utf8_lossy(&out_pipe.stderr)
    );
    let pipe_lines: Vec<String> = String::from_utf8(out_pipe.stdout)
        .expect("utf8")
        .lines()
        .map(str::to_string)
        .collect();
    assert_eq!(
        pipe_lines,
        vec!["1|latency|1.25".to_string(), "2|throughput|950.5".to_string()]
    );

    let out_json = Command::new(bin)
        .arg(tmp.path())
        .arg("--exec")
        .arg("SELECT label, val FROM metrics ORDER BY id;")
        .arg("--json")
        .output()
        .expect("run noble-sqlite CLI --json");
    assert!(out_json.status.success());
    let parsed: serde_json::Value =
        serde_json::from_slice(&out_json.stdout).expect("valid JSON output");
    assert_eq!(parsed["rows"][0]["label"], "latency");
    assert_eq!(parsed["rows"][1]["val"], 950.5);

    // Official sqlite3 verifies the CLI-created database.
    assert_eq!(
        run_sqlite3(tmp.path(), "PRAGMA integrity_check;"),
        vec!["ok".to_string()]
    );
}

#[test]
fn depth3_interior_page_splits_table_and_index_integrity() {
    let tmp = TempDbGuard::new("depth3-interior-splits");
    let mut db = Database::open(tmp.path()).expect("open depth3 db");

    db.execute_script(
        "BEGIN;\n\
         CREATE TABLE wide_rows (id INTEGER PRIMARY KEY, idx_key TEXT NOT NULL, body TEXT NOT NULL);\n\
         CREATE INDEX idx_wide_key ON wide_rows (idx_key);\n",
    )
    .expect("create wide_rows");

    // 1,150 rows × (~240B indexed key + ~1,700B body) -> ~1,950B per row -> <= 2 rows/leaf
    // -> >575 leaves -> forces REAL depth-3 TableInterior (0x05) AND IndexInterior (0x02) splits!
    let key_pad = "K".repeat(220);
    let body_pad = "B".repeat(1680);
    let mut sql = String::new();
    for step in 0..1150_i64 {
        let id = ((step * 613) % 1150) + 1; // coprime permutation for adversarial split order
        sql.push_str(&format!(
            "INSERT INTO wide_rows VALUES ({}, 'k{:05}_{}', 'b{:05}_{}');\n",
            id, id, key_pad, id, body_pad
        ));
    }
    sql.push_str("COMMIT;\n");
    db.execute_script(&sql).expect("insert 1150 wide rows");

    // Delete 300 rows to exercise multi-level empty-leaf pruning + freelist reuse.
    db.execute_script(
        "BEGIN;\n\
         DELETE FROM wide_rows WHERE id BETWEEN 200 AND 499;\n\
         COMMIT;\n",
    )
    .expect("delete 300 rows from depth3 tree");

    assert_eq!(
        noble_query_lines(&mut db, "PRAGMA integrity_check;"),
        vec!["ok".to_string()]
    );
    db.checkpoint().expect("checkpoint depth3 db");

    // Confirm file is genuinely huge (>= 600 pages -> depth 3!).
    let file_pages = fs::metadata(tmp.path()).expect("stat depth3 db").len() / 4096;
    assert!(
        file_pages >= 600,
        "expected >= 600 pages for depth-3 interior splits, got {}",
        file_pages
    );

    // Official sqlite3 3.53.3 MUST pass PRAGMA integrity_check = "ok"!
    assert_eq!(
        run_sqlite3(tmp.path(), "PRAGMA integrity_check;"),
        vec!["ok".to_string()],
        "official sqlite3 PRAGMA integrity_check failed on depth-3 interior split DB!"
    );

    // Exact query parity against official sqlite3 across point, index, range, and aggregate queries.
    let target_key = format!("k00777_{}", key_pad);
    let queries = [
        "SELECT COUNT(*), MIN(id), MAX(id), SUM(id) FROM wide_rows;".to_string(),
        "SELECT id, LENGTH(idx_key), LENGTH(body) FROM wide_rows WHERE id IN (1, 199, 200, 499, 500, 1150) ORDER BY id;".to_string(),
        format!(
            "SELECT id, LENGTH(body) FROM wide_rows WHERE idx_key = '{}';",
            target_key
        ),
        "SELECT id FROM wide_rows WHERE id BETWEEN 500 AND 510 ORDER BY id;".to_string(),
    ];
    for q in &queries {
        assert_eq!(
            noble_query_lines(&mut db, q),
            run_sqlite3(tmp.path(), q),
            "depth-3 parity mismatch on `{}`",
            q
        );
    }
}

#[test]
fn heterogeneous_btree_splits_table_and_index_integrity() {
    // Regression test for P1 #1: heterogeneous table cell widths on both root & non-root splits
    // (including 3-way split [1500, 3000, 1500]) AND heterogeneous index key widths.
    let shapes: &[(&str, &[usize])] = &[
        ("table_200_1500_3000", &[200, 1500, 3000]),
        ("table_1500_3000_200", &[1500, 3000, 200]),
        ("table_1500_3000_1500_threeway", &[1500, 3000, 1500]),
    ];

    for &(label, lens) in shapes {
        let tmp = TempDbGuard::new(label);
        let mut db = Database::open(tmp.path()).expect("open shape db");
        db.execute("CREATE TABLE h (id INTEGER PRIMARY KEY, payload TEXT NOT NULL);")
            .expect("create h");

        // Trigger root leaf split with exact shape.
        for (i, &len) in lens.iter().enumerate() {
            let id = (i as i64 + 1) * 10;
            let text = "A".repeat(len);
            db.execute(&format!("INSERT INTO h VALUES ({}, '{}');", id, text))
                .unwrap_or_else(|e| panic!("shape {} root insert #{} failed: {}", label, i, e));
        }

        // Also trigger non-root leaf splits with the same adversarial shapes at multiple key bands.
        for band in 1..=6_i64 {
            for (i, &len) in lens.iter().enumerate() {
                let id = band * 100 + (i as i64 + 1) * 10;
                let text = "B".repeat(len);
                db.execute(&format!("INSERT INTO h VALUES ({}, '{}');", id, text))
                    .unwrap_or_else(|e| {
                        panic!("shape {} non-root band {} insert #{} failed: {}", label, band, i, e)
                    });
            }
        }

        assert_eq!(
            noble_query_lines(&mut db, "PRAGMA integrity_check;"),
            vec!["ok".to_string()]
        );
        db.checkpoint().expect("checkpoint shape db");
        assert_eq!(
            run_sqlite3(tmp.path(), "PRAGMA integrity_check;"),
            vec!["ok".to_string()],
            "sqlite3 integrity_check failed for shape {}",
            label
        );
        let q = "SELECT id, LENGTH(payload) FROM h ORDER BY id;";
        assert_eq!(
            noble_query_lines(&mut db, q),
            run_sqlite3(tmp.path(), q),
            "parity mismatch for shape {}",
            label
        );
    }

    // Heterogeneous IndexBTree key widths (mixing 8 B keys with 980 B keys across 220 rows,
    // exercising both IndexLeaf and IndexInterior heterogeneous splits).
    let tmp_idx = TempDbGuard::new("hetero-index-splits");
    let mut db_idx = Database::open(tmp_idx.path()).expect("open hetero index db");
    db_idx
        .execute_script(
            "BEGIN;\n\
             CREATE TABLE hi (id INTEGER PRIMARY KEY, k TEXT NOT NULL);\n\
             CREATE INDEX idx_hi_k ON hi (k);\n",
        )
        .expect("create hi");

    let long_pad = "Z".repeat(960);
    let mut sql = String::new();
    for step in 0..220_i64 {
        let id = ((step * 137) % 220) + 1;
        let key = if id % 3 == 0 {
            format!("m{:04}_{}", id, long_pad)
        } else if id % 3 == 1 {
            format!("s{:04}", id)
        } else {
            format!("x{:04}_{}", id, "Y".repeat(420))
        };
        sql.push_str(&format!("INSERT INTO hi VALUES ({}, '{}');\n", id, key));
    }
    sql.push_str("COMMIT;\n");
    db_idx
        .execute_script(&sql)
        .expect("insert 220 heterogeneous index keys");

    assert_eq!(
        noble_query_lines(&mut db_idx, "PRAGMA integrity_check;"),
        vec!["ok".to_string()]
    );
    db_idx.checkpoint().expect("checkpoint hetero index db");
    assert_eq!(
        run_sqlite3(tmp_idx.path(), "PRAGMA integrity_check;"),
        vec!["ok".to_string()],
        "sqlite3 integrity_check failed on heterogeneous index split DB"
    );
    let target_long = format!("m0099_{}", long_pad);
    let idx_queries = [
        "SELECT COUNT(*), MIN(id), MAX(id) FROM hi;".to_string(),
        "SELECT id, LENGTH(k) FROM hi WHERE k = 's0010';".to_string(),
        format!("SELECT id, LENGTH(k) FROM hi WHERE k = '{}';", target_long),
        "SELECT id, LENGTH(k) FROM hi ORDER BY k ASC, id ASC LIMIT 25;".to_string(),
    ];
    for q in &idx_queries {
        assert_eq!(
            noble_query_lines(&mut db_idx, q),
            run_sqlite3(tmp_idx.path(), q),
            "heterogeneous index parity mismatch on `{}`",
            q
        );
    }
}

#[test]
fn unique_constraints_enforced_on_update_and_create_unique_index() {
    let tmp = TempDbGuard::new("unique-constraints");
    let mut db = Database::open(tmp.path()).expect("open unique db");

    // 1. Column UNIQUE enforced on UPDATE with atomic rollback on conflict.
    db.execute_script(
        "CREATE TABLE u (id INTEGER PRIMARY KEY, email TEXT UNIQUE);\n\
         INSERT INTO u VALUES (1, 'a@x'), (2, 'b@x'), (3, NULL), (4, NULL);\n",
    )
    .expect("seed u");
    let err_upd_col = db
        .execute("UPDATE u SET email = 'a@x' WHERE id = 2;")
        .unwrap_err();
    assert_eq!(err_upd_col.code(), "ERR_CONSTRAINT");
    // Atomic rollback preserved original rows.
    assert_eq!(
        noble_query_lines(&mut db, "SELECT id, email FROM u ORDER BY id;"),
        vec![
            "1|a@x".to_string(),
            "2|b@x".to_string(),
            "3|".to_string(),
            "4|".to_string(),
        ]
    );

    // Valid unique-value swap across two rows must succeed.
    db.execute(
        "UPDATE u SET email = CASE WHEN id = 1 THEN 'b@x' ELSE 'a@x' END WHERE id IN (1, 2);",
    )
    .expect("swap unique values");
    assert_eq!(
        noble_query_lines(&mut db, "SELECT id, email FROM u WHERE id IN (1, 2) ORDER BY id;"),
        vec!["1|b@x".to_string(), "2|a@x".to_string()]
    );

    // 2. Non-integer PRIMARY KEY enforced on UPDATE.
    db.execute_script(
        "CREATE TABLE p (code TEXT PRIMARY KEY, val INTEGER);\n\
         INSERT INTO p VALUES ('k1', 10), ('k2', 20);\n",
    )
    .expect("seed p");
    let err_upd_pk = db
        .execute("UPDATE p SET code = 'k1' WHERE code = 'k2';")
        .unwrap_err();
    assert_eq!(err_upd_pk.code(), "ERR_CONSTRAINT");
    assert_eq!(
        noble_query_lines(&mut db, "SELECT code, val FROM p ORDER BY code;"),
        vec!["k1|10".to_string(), "k2|20".to_string()]
    );

    // 3. UNIQUE INDEX enforced on UPDATE.
    db.execute_script(
        "CREATE TABLE tagged (id INTEGER PRIMARY KEY, tag TEXT);\n\
         CREATE UNIQUE INDEX idx_tagged_tag ON tagged (tag);\n\
         INSERT INTO tagged VALUES (1, 'alpha'), (2, 'beta'), (3, NULL), (4, NULL);\n",
    )
    .expect("seed tagged");
    let err_upd_idx = db
        .execute("UPDATE tagged SET tag = 'alpha' WHERE id = 2;")
        .unwrap_err();
    assert_eq!(err_upd_idx.code(), "ERR_CONSTRAINT");
    assert_eq!(
        noble_query_lines(&mut db, "SELECT id, tag FROM tagged ORDER BY id;"),
        vec![
            "1|alpha".to_string(),
            "2|beta".to_string(),
            "3|".to_string(),
            "4|".to_string(),
        ]
    );

    // 4. CREATE UNIQUE INDEX backfill rejects pre-existing duplicate non-NULL rows atomically.
    db.execute_script(
        "CREATE TABLE dup_src (id INTEGER PRIMARY KEY, code TEXT);\n\
         INSERT INTO dup_src VALUES (1, 'dup'), (2, 'ok'), (3, 'dup');\n",
    )
    .expect("seed dup_src");
    let err_backfill = db
        .execute("CREATE UNIQUE INDEX idx_dup_code ON dup_src (code);")
        .unwrap_err();
    assert_eq!(err_backfill.code(), "ERR_CONSTRAINT");
    // Index must NOT have been registered in catalog/sqlite_master after failure.
    assert!(db.catalog().get_index("idx_dup_code").is_none());

    // After removing the duplicate (leaving multiple NULLs + distinct non-NULLs), CREATE UNIQUE INDEX succeeds.
    db.execute("UPDATE dup_src SET code = NULL WHERE id = 3;")
        .expect("clear duplicate");
    db.execute("INSERT INTO dup_src VALUES (4, NULL);")
        .expect("second NULL allowed");
    db.execute("CREATE UNIQUE INDEX idx_dup_code ON dup_src (code);")
        .expect("create unique index after dedup");

    db.checkpoint().expect("checkpoint unique db");
    assert_eq!(
        run_sqlite3(tmp.path(), "PRAGMA integrity_check;"),
        vec!["ok".to_string()]
    );
}

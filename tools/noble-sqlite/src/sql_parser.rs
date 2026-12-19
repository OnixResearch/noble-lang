//! Recursive-descent SQL lexer and parser with whole-input exhaustion and typed AST.

use crate::{SqliteError, SqliteResult, Value};

/// Column storage affinity / declared type.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ColumnType {
    Integer,
    Text,
    Real,
    Blob,
    Numeric,
}

impl ColumnType {
    /// Map an SQLite3 declared type name to its SQLite3 type affinity.
    pub fn from_type_name(raw: &str) -> Self {
        let up = raw.to_ascii_uppercase();
        if up.contains("INT") {
            Self::Integer
        } else if up.contains("CHAR") || up.contains("CLOB") || up.contains("TEXT") {
            Self::Text
        } else if up.contains("BLOB") || up.is_empty() {
            Self::Blob
        } else if up.contains("REAL") || up.contains("FLOA") || up.contains("DOUB") {
            Self::Real
        } else {
            Self::Numeric
        }
    }

    pub fn sql_name(self) -> &'static str {
        match self {
            Self::Integer => "INTEGER",
            Self::Text => "TEXT",
            Self::Real => "REAL",
            Self::Blob => "BLOB",
            Self::Numeric => "NUMERIC",
        }
    }
}

/// Column definition in `CREATE TABLE`.
#[derive(Debug, Clone, PartialEq)]
pub struct ColumnDef {
    pub name: String,
    pub col_type: ColumnType,
    pub primary_key: bool,
    pub autoincrement: bool,
    pub not_null: bool,
    pub unique: bool,
    pub default_expr: Option<Expr>,
}

/// Top-level SQL statement AST.
#[derive(Debug, Clone, PartialEq)]
pub enum Statement {
    CreateTable {
        if_not_exists: bool,
        name: String,
        columns: Vec<ColumnDef>,
    },
    CreateIndex {
        if_not_exists: bool,
        unique: bool,
        name: String,
        table: String,
        columns: Vec<String>,
    },
    Insert {
        table: String,
        columns: Option<Vec<String>>,
        rows: Vec<Vec<Expr>>,
    },
    Select(Box<SelectStmt>),
    Update {
        table: String,
        assignments: Vec<(String, Expr)>,
        where_clause: Option<Expr>,
    },
    Delete {
        table: String,
        where_clause: Option<Expr>,
    },
    Begin,
    Commit,
    Rollback,
    Explain(Box<Statement>),
    Pragma {
        name: String,
        arg: Option<String>,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub struct SelectStmt {
    pub distinct: bool,
    pub projection: Vec<SelectItem>,
    pub from: Option<TableRef>,
    pub joins: Vec<JoinClause>,
    pub where_clause: Option<Expr>,
    pub group_by: Vec<Expr>,
    pub having: Option<Expr>,
    pub order_by: Vec<OrderByItem>,
    pub limit: Option<Expr>,
    pub offset: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq)]
pub enum SelectItem {
    Wildcard,
    QualifiedWildcard(String),
    Expr { expr: Expr, alias: Option<String> },
}

#[derive(Debug, Clone, PartialEq)]
pub struct TableRef {
    pub name: String,
    pub alias: Option<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JoinKind {
    Inner,
    Left,
    Cross,
}

#[derive(Debug, Clone, PartialEq)]
pub struct JoinClause {
    pub kind: JoinKind,
    pub table: TableRef,
    pub on: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq)]
pub struct OrderByItem {
    pub expr: Expr,
    pub descending: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinaryOp {
    Or,
    And,
    Eq,
    Neq,
    Lt,
    Lte,
    Gt,
    Gte,
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Concat,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnaryOp {
    Not,
    Neg,
    Pos,
}

#[derive(Debug, Clone, PartialEq)]
pub enum Expr {
    Literal(Value),
    Column {
        table: Option<String>,
        name: String,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Binary {
        left: Box<Expr>,
        op: BinaryOp,
        right: Box<Expr>,
    },
    IsNull {
        expr: Box<Expr>,
        negated: bool,
    },
    Between {
        expr: Box<Expr>,
        low: Box<Expr>,
        high: Box<Expr>,
        negated: bool,
    },
    Like {
        expr: Box<Expr>,
        pattern: Box<Expr>,
        negated: bool,
    },
    InList {
        expr: Box<Expr>,
        list: Vec<Expr>,
        negated: bool,
    },
    Function {
        name: String,
        distinct: bool,
        wildcard: bool,
        args: Vec<Expr>,
    },
    Cast {
        expr: Box<Expr>,
        target_type: ColumnType,
    },
    Case {
        operand: Option<Box<Expr>>,
        when_clauses: Vec<(Expr, Expr)>,
        else_clause: Option<Box<Expr>>,
    },
}

#[derive(Debug, Clone, PartialEq)]
enum TokenKind {
    Ident(String),
    Integer(String),
    Float(String),
    StringLit(String),
    BlobLit(Vec<u8>),
    LParen,
    RParen,
    Comma,
    Semicolon,
    Dot,
    Star,
    Plus,
    Minus,
    Slash,
    Percent,
    Concat,
    Eq,
    Neq,
    Lt,
    Lte,
    Gt,
    Gte,
    Eof,
}

#[derive(Debug, Clone)]
struct Token {
    kind: TokenKind,
    pos: usize,
}

fn tokenize(input: &str) -> SqliteResult<Vec<Token>> {
    let bytes = input.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0usize;

    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        // Line comment: -- ...
        if b == b'-' && bytes.get(i + 1) == Some(&b'-') {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        // Block comment: /* ... */
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            let start = i;
            i += 2;
            let mut closed = false;
            while i + 1 < bytes.len() {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(SqliteError::SyntaxError(format!(
                    "unterminated block comment at byte {}",
                    start
                )));
            }
            continue;
        }

        let start = i;
        // Hex blob literal: X'...' or x'...'
        if (b == b'X' || b == b'x') && bytes.get(i + 1) == Some(&b'\'') {
            i += 2;
            let hex_start = i;
            while i < bytes.len() && bytes[i] != b'\'' {
                i += 1;
            }
            if i >= bytes.len() {
                return Err(SqliteError::SyntaxError(format!(
                    "unterminated blob literal at byte {}",
                    start
                )));
            }
            let hex_str = &input[hex_start..i];
            i += 1;
            if !hex_str.len().is_multiple_of(2) {
                return Err(SqliteError::SyntaxError(format!(
                    "odd number of hex digits in blob literal at byte {}",
                    start
                )));
            }
            let mut blob = Vec::with_capacity(hex_str.len() / 2);
            let hbytes = hex_str.as_bytes();
            let mut h = 0usize;
            while h < hbytes.len() {
                let hi = decode_hex_nibble(hbytes[h]).ok_or_else(|| {
                    SqliteError::SyntaxError(format!("invalid hex digit at byte {}", start))
                })?;
                let lo = decode_hex_nibble(hbytes[h + 1]).ok_or_else(|| {
                    SqliteError::SyntaxError(format!("invalid hex digit at byte {}", start))
                })?;
                blob.push((hi << 4) | lo);
                h += 2;
            }
            tokens.push(Token {
                kind: TokenKind::BlobLit(blob),
                pos: start,
            });
            continue;
        }

        // Single-quoted string literal ('...' with '' escaping).
        if b == b'\'' {
            i += 1;
            let mut s = String::new();
            let mut closed = false;
            while i < bytes.len() {
                let ch = input[i..].chars().next().ok_or_else(|| {
                    SqliteError::SyntaxError("unexpected EOF in string".to_string())
                })?;
                i += ch.len_utf8();
                if ch == '\'' {
                    if bytes.get(i) == Some(&b'\'') {
                        s.push('\'');
                        i += 1;
                    } else {
                        closed = true;
                        break;
                    }
                } else {
                    s.push(ch);
                }
            }
            if !closed {
                return Err(SqliteError::SyntaxError(format!(
                    "unterminated string literal at byte {}",
                    start
                )));
            }
            tokens.push(Token {
                kind: TokenKind::StringLit(s),
                pos: start,
            });
            continue;
        }

        // Quoted identifier ("...", `...`, [...]).
        if b == b'"' || b == b'`' || b == b'[' {
            let close = if b == b'[' { b']' } else { b };
            i += 1;
            let mut ident = String::new();
            let mut closed = false;
            while i < bytes.len() {
                let ch = input[i..].chars().next().ok_or_else(|| {
                    SqliteError::SyntaxError("unexpected EOF in quoted identifier".to_string())
                })?;
                i += ch.len_utf8();
                if ch as u32 == u32::from(close) {
                    if close != b']' && bytes.get(i) == Some(&close) {
                        ident.push(ch);
                        i += 1;
                    } else {
                        closed = true;
                        break;
                    }
                } else {
                    ident.push(ch);
                }
            }
            if !closed {
                return Err(SqliteError::SyntaxError(format!(
                    "unterminated quoted identifier at byte {}",
                    start
                )));
            }
            tokens.push(Token {
                kind: TokenKind::Ident(ident),
                pos: start,
            });
            continue;
        }

        // Numeric literal (integer or float).
        if b.is_ascii_digit() || (b == b'.' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit)) {
            let mut is_float = false;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            if i < bytes.len() && bytes[i] == b'.' {
                is_float = true;
                i += 1;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
            }
            if i < bytes.len() && (bytes[i] == b'e' || bytes[i] == b'E') {
                is_float = true;
                i += 1;
                if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
                    i += 1;
                }
                let exp_start = i;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                if i == exp_start {
                    return Err(SqliteError::SyntaxError(format!(
                        "invalid exponent in numeric literal at byte {}",
                        start
                    )));
                }
            }
            let text = input[start..i].to_string();
            tokens.push(Token {
                kind: if is_float {
                    TokenKind::Float(text)
                } else {
                    TokenKind::Integer(text)
                },
                pos: start,
            });
            continue;
        }

        // Unquoted identifier or keyword.
        if b.is_ascii_alphabetic() || b == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            tokens.push(Token {
                kind: TokenKind::Ident(input[start..i].to_string()),
                pos: start,
            });
            continue;
        }

        // Two-character and single-character operators/punctuation.
        let kind = match b {
            b'(' => {
                i += 1;
                TokenKind::LParen
            }
            b')' => {
                i += 1;
                TokenKind::RParen
            }
            b',' => {
                i += 1;
                TokenKind::Comma
            }
            b';' => {
                i += 1;
                TokenKind::Semicolon
            }
            b'.' => {
                i += 1;
                TokenKind::Dot
            }
            b'*' => {
                i += 1;
                TokenKind::Star
            }
            b'+' => {
                i += 1;
                TokenKind::Plus
            }
            b'-' => {
                i += 1;
                TokenKind::Minus
            }
            b'/' => {
                i += 1;
                TokenKind::Slash
            }
            b'%' => {
                i += 1;
                TokenKind::Percent
            }
            b'|' => {
                if bytes.get(i + 1) == Some(&b'|') {
                    i += 2;
                    TokenKind::Concat
                } else {
                    return Err(SqliteError::SyntaxError(format!(
                        "unexpected '|' at byte {}",
                        start
                    )));
                }
            }
            b'=' => {
                if bytes.get(i + 1) == Some(&b'=') {
                    i += 2;
                } else {
                    i += 1;
                }
                TokenKind::Eq
            }
            b'!' => {
                if bytes.get(i + 1) == Some(&b'=') {
                    i += 2;
                    TokenKind::Neq
                } else {
                    return Err(SqliteError::SyntaxError(format!(
                        "unexpected '!' at byte {}",
                        start
                    )));
                }
            }
            b'<' => {
                if bytes.get(i + 1) == Some(&b'=') {
                    i += 2;
                    TokenKind::Lte
                } else if bytes.get(i + 1) == Some(&b'>') {
                    i += 2;
                    TokenKind::Neq
                } else {
                    i += 1;
                    TokenKind::Lt
                }
            }
            b'>' => {
                if bytes.get(i + 1) == Some(&b'=') {
                    i += 2;
                    TokenKind::Gte
                } else {
                    i += 1;
                    TokenKind::Gt
                }
            }
            other => {
                return Err(SqliteError::SyntaxError(format!(
                    "unexpected character '{}' (0x{:02X}) at byte {}",
                    other as char, other, start
                )));
            }
        };
        tokens.push(Token { kind, pos: start });
    }

    tokens.push(Token {
        kind: TokenKind::Eof,
        pos: bytes.len(),
    });
    Ok(tokens)
}

fn decode_hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

/// Parse a SQL script containing one or more `;`-separated SQL statements with strict whole-input exhaustion.
pub fn parse_sql(input: &str) -> SqliteResult<Vec<Statement>> {
    let tokens = tokenize(input)?;
    let mut parser = Parser { tokens, pos: 0 };
    let mut stmts = Vec::new();
    while !parser.is_eof() {
        while parser.consume_if(&TokenKind::Semicolon) {}
        if parser.is_eof() {
            break;
        }
        let stmt = parser.parse_statement()?;
        stmts.push(stmt);
        if !parser.is_eof() && !parser.consume_if(&TokenKind::Semicolon) {
            return Err(parser.err_here("expected ';' or end of input after statement"));
        }
    }
    Ok(stmts)
}

/// Parse a single SQL statement (used for `sqlite_master.sql` DDL parsing).
pub fn parse_single_statement(input: &str) -> SqliteResult<Statement> {
    let mut stmts = parse_sql(input)?;
    if stmts.len() != 1 {
        return Err(SqliteError::SyntaxError(format!(
            "expected exactly 1 SQL statement, found {}",
            stmts.len()
        )));
    }
    Ok(stmts.remove(0))
}

struct Parser {
    tokens: Vec<Token>,
    pos: usize,
}

impl Parser {
    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn peek_offset(&self, offset: usize) -> &Token {
        let idx = (self.pos + offset).min(self.tokens.len() - 1);
        &self.tokens[idx]
    }

    fn is_eof(&self) -> bool {
        matches!(self.peek().kind, TokenKind::Eof)
    }

    fn advance(&mut self) -> &Token {
        let idx = self.pos.min(self.tokens.len() - 1);
        if self.pos + 1 < self.tokens.len() {
            self.pos += 1;
        }
        &self.tokens[idx]
    }

    fn err_here(&self, msg: &str) -> SqliteError {
        let tok = self.peek();
        SqliteError::SyntaxError(format!("{} near {:?} at byte {}", msg, tok.kind, tok.pos))
    }

    fn consume_if(&mut self, expected: &TokenKind) -> bool {
        if &self.peek().kind == expected {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, expected: &TokenKind) -> SqliteResult<()> {
        if &self.peek().kind == expected {
            self.advance();
            Ok(())
        } else {
            Err(self.err_here(&format!("expected {:?}", expected)))
        }
    }

    fn peek_keyword(&self, kw: &str) -> bool {
        match &self.peek().kind {
            TokenKind::Ident(s) => s.eq_ignore_ascii_case(kw),
            _ => false,
        }
    }

    fn peek_keyword_at(&self, offset: usize, kw: &str) -> bool {
        match &self.peek_offset(offset).kind {
            TokenKind::Ident(s) => s.eq_ignore_ascii_case(kw),
            _ => false,
        }
    }

    fn consume_keyword(&mut self, kw: &str) -> bool {
        if self.peek_keyword(kw) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn expect_keyword(&mut self, kw: &str) -> SqliteResult<()> {
        if self.consume_keyword(kw) {
            Ok(())
        } else {
            Err(self.err_here(&format!("expected keyword '{}'", kw)))
        }
    }

    fn expect_ident(&mut self) -> SqliteResult<String> {
        match self.peek().kind.clone() {
            TokenKind::Ident(name) => {
                self.advance();
                Ok(name)
            }
            _ => Err(self.err_here("expected identifier")),
        }
    }

    fn parse_statement(&mut self) -> SqliteResult<Statement> {
        if self.consume_keyword("CREATE") {
            self.parse_create()
        } else if self.consume_keyword("INSERT") {
            self.parse_insert()
        } else if self.peek_keyword("SELECT") {
            Ok(Statement::Select(Box::new(self.parse_select()?)))
        } else if self.consume_keyword("UPDATE") {
            self.parse_update()
        } else if self.consume_keyword("DELETE") {
            self.parse_delete()
        } else if self.consume_keyword("BEGIN") {
            let _ = self.consume_keyword("DEFERRED")
                || self.consume_keyword("IMMEDIATE")
                || self.consume_keyword("EXCLUSIVE");
            let _ = self.consume_keyword("TRANSACTION");
            Ok(Statement::Begin)
        } else if self.consume_keyword("COMMIT") || self.consume_keyword("END") {
            let _ = self.consume_keyword("TRANSACTION");
            Ok(Statement::Commit)
        } else if self.consume_keyword("ROLLBACK") {
            let _ = self.consume_keyword("TRANSACTION");
            Ok(Statement::Rollback)
        } else if self.consume_keyword("EXPLAIN") {
            if self.consume_keyword("QUERY") {
                self.expect_keyword("PLAN")?;
            }
            let inner = self.parse_statement()?;
            Ok(Statement::Explain(Box::new(inner)))
        } else if self.consume_keyword("PRAGMA") {
            let name = self.expect_ident()?;
            let arg = if self.consume_if(&TokenKind::Eq) {
                Some(self.expect_ident_or_lit_string()?)
            } else if self.consume_if(&TokenKind::LParen) {
                let a = self.expect_ident_or_lit_string()?;
                self.expect(&TokenKind::RParen)?;
                Some(a)
            } else {
                None
            };
            Ok(Statement::Pragma { name, arg })
        } else {
            Err(self.err_here("unexpected start of SQL statement"))
        }
    }

    fn expect_ident_or_lit_string(&mut self) -> SqliteResult<String> {
        match self.peek().kind.clone() {
            TokenKind::Ident(s) | TokenKind::StringLit(s) | TokenKind::Integer(s) => {
                self.advance();
                Ok(s)
            }
            _ => Err(self.err_here("expected pragma argument")),
        }
    }

    fn parse_create(&mut self) -> SqliteResult<Statement> {
        if self.consume_keyword("TABLE") {
            let if_not_exists = if self.consume_keyword("IF") {
                self.expect_keyword("NOT")?;
                self.expect_keyword("EXISTS")?;
                true
            } else {
                false
            };
            let name = self.expect_ident()?;
            self.expect(&TokenKind::LParen)?;
            let mut columns: Vec<ColumnDef> = Vec::new();
            let mut table_pk_cols: Vec<String> = Vec::new();
            loop {
                // Handle table-level constraints (PRIMARY KEY (...), UNIQUE (...), CONSTRAINT ..., FOREIGN KEY ..., CHECK (...)).
                if self.peek_keyword("PRIMARY")
                    || self.peek_keyword("UNIQUE")
                    || self.peek_keyword("CONSTRAINT")
                    || self.peek_keyword("FOREIGN")
                    || self.peek_keyword("CHECK")
                {
                    if self.consume_keyword("CONSTRAINT") {
                        let _ = self.expect_ident()?;
                    }
                    if self.consume_keyword("PRIMARY") {
                        self.expect_keyword("KEY")?;
                        self.expect(&TokenKind::LParen)?;
                        loop {
                            let c = self.expect_ident()?;
                            table_pk_cols.push(c);
                            let _ = self.consume_keyword("ASC") || self.consume_keyword("DESC");
                            if !self.consume_if(&TokenKind::Comma) {
                                break;
                            }
                        }
                        self.expect(&TokenKind::RParen)?;
                    } else {
                        // Skip balanced tokens for other table-level constraints until ',' or ')'.
                        self.skip_constraint_tokens()?;
                    }
                } else {
                    let col_name = self.expect_ident()?;
                    let col_type = self.parse_optional_column_type()?;
                    let mut primary_key = false;
                    let mut autoincrement = false;
                    let mut not_null = false;
                    let mut unique = false;
                    let mut default_expr = None;

                    loop {
                        if self.consume_keyword("PRIMARY") {
                            self.expect_keyword("KEY")?;
                            primary_key = true;
                            let _ = self.consume_keyword("ASC") || self.consume_keyword("DESC");
                            if self.consume_keyword("AUTOINCREMENT") {
                                autoincrement = true;
                            }
                        } else if self.consume_keyword("NOT") {
                            self.expect_keyword("NULL")?;
                            not_null = true;
                        } else if self.consume_keyword("NULL") {
                            not_null = false;
                        } else if self.consume_keyword("UNIQUE") {
                            unique = true;
                        } else if self.consume_keyword("DEFAULT") {
                            if self.consume_if(&TokenKind::LParen) {
                                let e = self.parse_expr()?;
                                self.expect(&TokenKind::RParen)?;
                                default_expr = Some(e);
                            } else {
                                default_expr = Some(self.parse_unary()?);
                            }
                        } else if self.consume_keyword("CHECK") {
                            self.expect(&TokenKind::LParen)?;
                            let _ = self.parse_expr()?;
                            self.expect(&TokenKind::RParen)?;
                        } else if self.consume_keyword("COLLATE") {
                            let _ = self.expect_ident()?;
                        } else if self.consume_keyword("REFERENCES") {
                            let _ = self.expect_ident()?;
                            if self.consume_if(&TokenKind::LParen) {
                                while !self.consume_if(&TokenKind::RParen) {
                                    if self.is_eof() {
                                        return Err(self.err_here("unclosed REFERENCES"));
                                    }
                                    self.advance();
                                }
                            }
                        } else {
                            break;
                        }
                    }

                    columns.push(ColumnDef {
                        name: col_name,
                        col_type,
                        primary_key,
                        autoincrement,
                        not_null,
                        unique,
                        default_expr,
                    });
                }

                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen)?;
            // Optional STRICT modifier (consume if present).
            let _ = self.consume_keyword("STRICT");

            if table_pk_cols.len() == 1 {
                for col in &mut columns {
                    if col.name.eq_ignore_ascii_case(&table_pk_cols[0]) {
                        col.primary_key = true;
                    }
                }
            }

            if columns.is_empty() {
                return Err(self.err_here("CREATE TABLE requires at least one column"));
            }
            Ok(Statement::CreateTable {
                if_not_exists,
                name,
                columns,
            })
        } else {
            let unique = self.consume_keyword("UNIQUE");
            self.expect_keyword("INDEX")?;
            let if_not_exists = if self.consume_keyword("IF") {
                self.expect_keyword("NOT")?;
                self.expect_keyword("EXISTS")?;
                true
            } else {
                false
            };
            let name = self.expect_ident()?;
            self.expect_keyword("ON")?;
            let table = self.expect_ident()?;
            self.expect(&TokenKind::LParen)?;
            let mut columns = Vec::new();
            loop {
                let col = self.expect_ident()?;
                let _ = self.consume_keyword("ASC") || self.consume_keyword("DESC");
                columns.push(col);
                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen)?;
            if columns.is_empty() {
                return Err(self.err_here("CREATE INDEX requires at least one column"));
            }
            Ok(Statement::CreateIndex {
                if_not_exists,
                unique,
                name,
                table,
                columns,
            })
        }
    }

    fn skip_constraint_tokens(&mut self) -> SqliteResult<()> {
        let mut depth = 0usize;
        while !self.is_eof() {
            match self.peek().kind {
                TokenKind::LParen => {
                    depth += 1;
                    self.advance();
                }
                TokenKind::RParen => {
                    if depth == 0 {
                        return Ok(());
                    }
                    depth -= 1;
                    self.advance();
                }
                TokenKind::Comma if depth == 0 => return Ok(()),
                _ => {
                    self.advance();
                }
            }
        }
        Err(self.err_here("unterminated table constraint"))
    }

    fn parse_optional_column_type(&mut self) -> SqliteResult<ColumnType> {
        let mut type_parts = Vec::new();
        while let TokenKind::Ident(s) = &self.peek().kind {
            if is_column_constraint_keyword(s) {
                break;
            }
            type_parts.push(s.clone());
            self.advance();
        }
        // Optional precision like VARCHAR(255) or DECIMAL(10, 2).
        if self.consume_if(&TokenKind::LParen) {
            let mut depth = 1usize;
            while depth > 0 && !self.is_eof() {
                match self.peek().kind {
                    TokenKind::LParen => depth += 1,
                    TokenKind::RParen => depth -= 1,
                    _ => {}
                }
                self.advance();
            }
        }
        let joined = type_parts.join(" ");
        Ok(ColumnType::from_type_name(&joined))
    }

    fn parse_insert(&mut self) -> SqliteResult<Statement> {
        self.expect_keyword("INTO")?;
        let table = self.expect_ident()?;
        let columns = if self.consume_if(&TokenKind::LParen) {
            let mut cols = Vec::new();
            loop {
                cols.push(self.expect_ident()?);
                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen)?;
            Some(cols)
        } else {
            None
        };

        self.expect_keyword("VALUES")?;
        let mut rows = Vec::new();
        loop {
            self.expect(&TokenKind::LParen)?;
            let mut vals = Vec::new();
            loop {
                vals.push(self.parse_expr()?);
                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen)?;
            rows.push(vals);
            if !self.consume_if(&TokenKind::Comma) {
                break;
            }
        }
        Ok(Statement::Insert {
            table,
            columns,
            rows,
        })
    }

    fn parse_select(&mut self) -> SqliteResult<SelectStmt> {
        self.expect_keyword("SELECT")?;
        let distinct = self.consume_keyword("DISTINCT");
        if !distinct {
            let _ = self.consume_keyword("ALL");
        }

        let mut projection = Vec::new();
        loop {
            if self.consume_if(&TokenKind::Star) {
                projection.push(SelectItem::Wildcard);
            } else if matches!(self.peek().kind, TokenKind::Ident(_))
                && self.peek_offset(1).kind == TokenKind::Dot
                && self.peek_offset(2).kind == TokenKind::Star
            {
                let tbl = self.expect_ident()?;
                self.advance(); // '.'
                self.advance(); // '*'
                projection.push(SelectItem::QualifiedWildcard(tbl));
            } else {
                let expr = self.parse_expr()?;
                let alias = if self.consume_keyword("AS") || self.is_alias_ident() {
                    Some(self.expect_ident()?)
                } else {
                    None
                };
                projection.push(SelectItem::Expr { expr, alias });
            }
            if !self.consume_if(&TokenKind::Comma) {
                break;
            }
        }

        let from = if self.consume_keyword("FROM") {
            Some(self.parse_table_ref()?)
        } else {
            None
        };

        let mut joins = Vec::new();
        loop {
            let kind = if self.consume_keyword("INNER") {
                self.expect_keyword("JOIN")?;
                Some(JoinKind::Inner)
            } else if self.consume_keyword("LEFT") {
                let _ = self.consume_keyword("OUTER");
                self.expect_keyword("JOIN")?;
                Some(JoinKind::Left)
            } else if self.consume_keyword("CROSS") {
                self.expect_keyword("JOIN")?;
                Some(JoinKind::Cross)
            } else if self.consume_keyword("JOIN") {
                Some(JoinKind::Inner)
            } else if from.is_some() && self.consume_if(&TokenKind::Comma) {
                Some(JoinKind::Cross)
            } else {
                None
            };
            let Some(join_kind) = kind else {
                break;
            };
            let table = self.parse_table_ref()?;
            let on = if self.consume_keyword("ON") {
                Some(self.parse_expr()?)
            } else {
                None
            };
            joins.push(JoinClause {
                kind: join_kind,
                table,
                on,
            });
        }

        let where_clause = if self.consume_keyword("WHERE") {
            Some(self.parse_expr()?)
        } else {
            None
        };

        let mut group_by = Vec::new();
        if self.consume_keyword("GROUP") {
            self.expect_keyword("BY")?;
            loop {
                group_by.push(self.parse_expr()?);
                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
        }

        let having = if self.consume_keyword("HAVING") {
            Some(self.parse_expr()?)
        } else {
            None
        };

        let mut order_by = Vec::new();
        if self.consume_keyword("ORDER") {
            self.expect_keyword("BY")?;
            loop {
                let expr = self.parse_expr()?;
                let descending = if self.consume_keyword("DESC") {
                    true
                } else {
                    let _ = self.consume_keyword("ASC");
                    false
                };
                order_by.push(OrderByItem { expr, descending });
                if !self.consume_if(&TokenKind::Comma) {
                    break;
                }
            }
        }

        let (limit, offset) = if self.consume_keyword("LIMIT") {
            let lim = self.parse_expr()?;
            let off = if self.consume_keyword("OFFSET") {
                Some(self.parse_expr()?)
            } else if self.consume_if(&TokenKind::Comma) {
                // SQLite supports `LIMIT offset, count` syntax.
                let count = self.parse_expr()?;
                return Ok(SelectStmt {
                    distinct,
                    projection,
                    from,
                    joins,
                    where_clause,
                    group_by,
                    having,
                    order_by,
                    limit: Some(count),
                    offset: Some(lim),
                });
            } else {
                None
            };
            (Some(lim), off)
        } else {
            (None, None)
        };

        Ok(SelectStmt {
            distinct,
            projection,
            from,
            joins,
            where_clause,
            group_by,
            having,
            order_by,
            limit,
            offset,
        })
    }

    fn parse_table_ref(&mut self) -> SqliteResult<TableRef> {
        let name = self.expect_ident()?;
        let alias = if self.consume_keyword("AS") || self.is_alias_ident() {
            Some(self.expect_ident()?)
        } else {
            None
        };
        Ok(TableRef { name, alias })
    }

    fn is_alias_ident(&self) -> bool {
        match &self.peek().kind {
            TokenKind::Ident(s) => !is_clause_keyword(s),
            _ => false,
        }
    }

    fn parse_update(&mut self) -> SqliteResult<Statement> {
        let table = self.expect_ident()?;
        self.expect_keyword("SET")?;
        let mut assignments = Vec::new();
        loop {
            let col = self.expect_ident()?;
            self.expect(&TokenKind::Eq)?;
            let val = self.parse_expr()?;
            assignments.push((col, val));
            if !self.consume_if(&TokenKind::Comma) {
                break;
            }
        }
        let where_clause = if self.consume_keyword("WHERE") {
            Some(self.parse_expr()?)
        } else {
            None
        };
        Ok(Statement::Update {
            table,
            assignments,
            where_clause,
        })
    }

    fn parse_delete(&mut self) -> SqliteResult<Statement> {
        self.expect_keyword("FROM")?;
        let table = self.expect_ident()?;
        let where_clause = if self.consume_keyword("WHERE") {
            Some(self.parse_expr()?)
        } else {
            None
        };
        Ok(Statement::Delete {
            table,
            where_clause,
        })
    }

    fn parse_expr(&mut self) -> SqliteResult<Expr> {
        self.parse_or()
    }

    fn parse_or(&mut self) -> SqliteResult<Expr> {
        let mut left = self.parse_and()?;
        while self.consume_keyword("OR") {
            let right = self.parse_and()?;
            left = Expr::Binary {
                left: Box::new(left),
                op: BinaryOp::Or,
                right: Box::new(right),
            };
        }
        Ok(left)
    }

    fn parse_and(&mut self) -> SqliteResult<Expr> {
        let mut left = self.parse_not()?;
        while self.consume_keyword("AND") {
            let right = self.parse_not()?;
            left = Expr::Binary {
                left: Box::new(left),
                op: BinaryOp::And,
                right: Box::new(right),
            };
        }
        Ok(left)
    }

    fn parse_not(&mut self) -> SqliteResult<Expr> {
        if self.consume_keyword("NOT") {
            let expr = self.parse_not()?;
            return Ok(Expr::Unary {
                op: UnaryOp::Not,
                expr: Box::new(expr),
            });
        }
        self.parse_comparison()
    }

    fn parse_comparison(&mut self) -> SqliteResult<Expr> {
        let mut expr = self.parse_additive()?;

        loop {
            if self.consume_keyword("IS") {
                let negated = self.consume_keyword("NOT");
                self.expect_keyword("NULL")?;
                expr = Expr::IsNull {
                    expr: Box::new(expr),
                    negated,
                };
                continue;
            }

            // [NOT] BETWEEN / [NOT] LIKE / [NOT] IN
            let negated_pred = self.peek_keyword("NOT")
                && (self.peek_keyword_at(1, "BETWEEN")
                    || self.peek_keyword_at(1, "LIKE")
                    || self.peek_keyword_at(1, "IN"));
            if negated_pred {
                self.advance(); // consume NOT
            }

            if self.consume_keyword("BETWEEN") {
                // Parse low & high at additive precedence so `AND` binds to BETWEEN cleanly.
                let low = self.parse_additive()?;
                self.expect_keyword("AND")?;
                let high = self.parse_additive()?;
                expr = Expr::Between {
                    expr: Box::new(expr),
                    low: Box::new(low),
                    high: Box::new(high),
                    negated: negated_pred,
                };
                continue;
            }

            if self.consume_keyword("LIKE") {
                let pattern = self.parse_additive()?;
                expr = Expr::Like {
                    expr: Box::new(expr),
                    pattern: Box::new(pattern),
                    negated: negated_pred,
                };
                continue;
            }

            if self.consume_keyword("IN") {
                self.expect(&TokenKind::LParen)?;
                let mut list = Vec::new();
                if !self.consume_if(&TokenKind::RParen) {
                    loop {
                        list.push(self.parse_expr()?);
                        if !self.consume_if(&TokenKind::Comma) {
                            break;
                        }
                    }
                    self.expect(&TokenKind::RParen)?;
                }
                expr = Expr::InList {
                    expr: Box::new(expr),
                    list,
                    negated: negated_pred,
                };
                continue;
            }

            let op = match self.peek().kind {
                TokenKind::Eq => Some(BinaryOp::Eq),
                TokenKind::Neq => Some(BinaryOp::Neq),
                TokenKind::Lt => Some(BinaryOp::Lt),
                TokenKind::Lte => Some(BinaryOp::Lte),
                TokenKind::Gt => Some(BinaryOp::Gt),
                TokenKind::Gte => Some(BinaryOp::Gte),
                _ => None,
            };
            if let Some(bin_op) = op {
                self.advance();
                let right = self.parse_additive()?;
                expr = Expr::Binary {
                    left: Box::new(expr),
                    op: bin_op,
                    right: Box::new(right),
                };
                continue;
            }
            break;
        }
        Ok(expr)
    }

    fn parse_additive(&mut self) -> SqliteResult<Expr> {
        let mut left = self.parse_multiplicative()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Plus => Some(BinaryOp::Add),
                TokenKind::Minus => Some(BinaryOp::Sub),
                TokenKind::Concat => Some(BinaryOp::Concat),
                _ => None,
            };
            let Some(bin_op) = op else {
                break;
            };
            self.advance();
            let right = self.parse_multiplicative()?;
            left = Expr::Binary {
                left: Box::new(left),
                op: bin_op,
                right: Box::new(right),
            };
        }
        Ok(left)
    }

    fn parse_multiplicative(&mut self) -> SqliteResult<Expr> {
        let mut left = self.parse_unary()?;
        loop {
            let op = match self.peek().kind {
                TokenKind::Star => Some(BinaryOp::Mul),
                TokenKind::Slash => Some(BinaryOp::Div),
                TokenKind::Percent => Some(BinaryOp::Mod),
                _ => None,
            };
            let Some(bin_op) = op else {
                break;
            };
            self.advance();
            let right = self.parse_unary()?;
            left = Expr::Binary {
                left: Box::new(left),
                op: bin_op,
                right: Box::new(right),
            };
        }
        Ok(left)
    }

    fn parse_unary(&mut self) -> SqliteResult<Expr> {
        if self.consume_if(&TokenKind::Minus) {
            if let TokenKind::Integer(raw) = &self.peek().kind {
                if raw == "9223372036854775808" {
                    self.advance();
                    return Ok(Expr::Literal(Value::Integer(i64::MIN)));
                }
            }
            let inner = self.parse_unary()?;
            return Ok(Expr::Unary {
                op: UnaryOp::Neg,
                expr: Box::new(inner),
            });
        }
        if self.consume_if(&TokenKind::Plus) {
            let inner = self.parse_unary()?;
            return Ok(Expr::Unary {
                op: UnaryOp::Pos,
                expr: Box::new(inner),
            });
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> SqliteResult<Expr> {
        if self.consume_if(&TokenKind::LParen) {
            let e = self.parse_expr()?;
            self.expect(&TokenKind::RParen)?;
            return Ok(e);
        }

        if self.consume_keyword("NULL") {
            return Ok(Expr::Literal(Value::Null));
        }
        if self.consume_keyword("TRUE") {
            return Ok(Expr::Literal(Value::Integer(1)));
        }
        if self.consume_keyword("FALSE") {
            return Ok(Expr::Literal(Value::Integer(0)));
        }

        if self.consume_keyword("CAST") {
            self.expect(&TokenKind::LParen)?;
            let expr = self.parse_expr()?;
            self.expect_keyword("AS")?;
            let ty_name = self.expect_ident()?;
            self.expect(&TokenKind::RParen)?;
            return Ok(Expr::Cast {
                expr: Box::new(expr),
                target_type: ColumnType::from_type_name(&ty_name),
            });
        }

        if self.consume_keyword("CASE") {
            let operand = if !self.peek_keyword("WHEN") {
                Some(Box::new(self.parse_expr()?))
            } else {
                None
            };
            let mut when_clauses = Vec::new();
            while self.consume_keyword("WHEN") {
                let cond = self.parse_expr()?;
                self.expect_keyword("THEN")?;
                let res = self.parse_expr()?;
                when_clauses.push((cond, res));
            }
            let else_clause = if self.consume_keyword("ELSE") {
                Some(Box::new(self.parse_expr()?))
            } else {
                None
            };
            self.expect_keyword("END")?;
            if when_clauses.is_empty() {
                return Err(self.err_here("CASE requires at least one WHEN clause"));
            }
            return Ok(Expr::Case {
                operand,
                when_clauses,
                else_clause,
            });
        }

        match self.peek().kind.clone() {
            TokenKind::Integer(raw) => {
                self.advance();
                if let Ok(i) = raw.parse::<i64>() {
                    Ok(Expr::Literal(Value::Integer(i)))
                } else if let Ok(f) = raw.parse::<f64>() {
                    Ok(Expr::Literal(Value::Real(f)))
                } else {
                    Err(SqliteError::SyntaxError(format!(
                        "invalid integer literal '{}'",
                        raw
                    )))
                }
            }
            TokenKind::Float(raw) => {
                self.advance();
                let f = raw.parse::<f64>().map_err(|_| {
                    SqliteError::SyntaxError(format!("invalid float literal '{}'", raw))
                })?;
                Ok(Expr::Literal(Value::Real(f)))
            }
            TokenKind::StringLit(s) => {
                self.advance();
                Ok(Expr::Literal(Value::Text(s)))
            }
            TokenKind::BlobLit(b) => {
                self.advance();
                Ok(Expr::Literal(Value::Blob(b)))
            }
            TokenKind::Ident(ident) => {
                self.advance();
                // Function call: ident(...)
                if self.consume_if(&TokenKind::LParen) {
                    if self.consume_if(&TokenKind::Star) {
                        self.expect(&TokenKind::RParen)?;
                        return Ok(Expr::Function {
                            name: ident.to_ascii_uppercase(),
                            distinct: false,
                            wildcard: true,
                            args: Vec::new(),
                        });
                    }
                    let distinct = self.consume_keyword("DISTINCT");
                    let mut args = Vec::new();
                    if !self.consume_if(&TokenKind::RParen) {
                        loop {
                            args.push(self.parse_expr()?);
                            if !self.consume_if(&TokenKind::Comma) {
                                break;
                            }
                        }
                        self.expect(&TokenKind::RParen)?;
                    }
                    return Ok(Expr::Function {
                        name: ident.to_ascii_uppercase(),
                        distinct,
                        wildcard: false,
                        args,
                    });
                }
                // Qualified column: table.col
                if self.consume_if(&TokenKind::Dot) {
                    let col = self.expect_ident()?;
                    return Ok(Expr::Column {
                        table: Some(ident),
                        name: col,
                    });
                }
                Ok(Expr::Column {
                    table: None,
                    name: ident,
                })
            }
            _ => Err(self.err_here("expected expression")),
        }
    }
}

fn is_column_constraint_keyword(word: &str) -> bool {
    matches!(
        word.to_ascii_uppercase().as_str(),
        "PRIMARY" | "NOT" | "NULL" | "UNIQUE" | "DEFAULT" | "CHECK" | "COLLATE" | "REFERENCES"
    )
}

fn is_clause_keyword(word: &str) -> bool {
    matches!(
        word.to_ascii_uppercase().as_str(),
        "FROM"
            | "WHERE"
            | "GROUP"
            | "HAVING"
            | "ORDER"
            | "LIMIT"
            | "OFFSET"
            | "INNER"
            | "LEFT"
            | "RIGHT"
            | "FULL"
            | "OUTER"
            | "CROSS"
            | "JOIN"
            | "ON"
            | "UNION"
            | "INTERSECT"
            | "EXCEPT"
            | "SET"
            | "VALUES"
            | "AND"
            | "OR"
    )
}

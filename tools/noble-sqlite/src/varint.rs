//! Exact SQLite3 9-byte big-endian varint and record serial-type codec.

use crate::{SqliteError, SqliteResult, Value};

/// Maximum encoded byte length of an SQLite3 varint.
pub const MAX_VARINT_LEN: usize = 9;

/// Upper threshold below which a varint fits in <= 8 bytes (56 bits).
const NINE_BYTE_MASK: u64 = 0xFF00_0000_0000_0000;

/// Compute the exact encoded byte length (1..=9) of `value` as an SQLite3 varint.
pub fn varint_len(value: u64) -> usize {
    if (value & NINE_BYTE_MASK) != 0 {
        return 9;
    }
    let mut v = value;
    let mut n = 1usize;
    while v >= 0x80 {
        v >>= 7;
        n += 1;
    }
    n
}

/// Encode `value` (`0..=u64::MAX`) into `out` using SQLite3's exact 9-byte big-endian varint format.
///
/// Bytes `0..8` carry 7 bits each with continuation bit `0x80` set on all non-final bytes.
/// When `value >= (1 << 56)`, all 9 bytes are used and byte `8` carries the full low 8 bits.
pub fn encode_varint(value: u64, out: &mut [u8; MAX_VARINT_LEN]) -> usize {
    if (value & NINE_BYTE_MASK) != 0 {
        out[8] = (value & 0xFF) as u8;
        let mut v = value >> 8;
        let mut idx = 8usize;
        while idx > 0 {
            idx -= 1;
            out[idx] = ((v & 0x7F) as u8) | 0x80;
            v >>= 7;
        }
        return 9;
    }

    let mut rev = [0u8; MAX_VARINT_LEN];
    let mut n = 0usize;
    let mut v = value;
    loop {
        rev[n] = ((v & 0x7F) as u8) | 0x80;
        n += 1;
        v >>= 7;
        if v == 0 {
            break;
        }
    }
    // Clear continuation bit on the least significant (last emitted) byte.
    rev[0] &= 0x7F;
    let mut i = 0usize;
    while i < n {
        out[i] = rev[n - 1 - i];
        i += 1;
    }
    n
}

/// Append an encoded SQLite3 varint to `buf`.
pub fn push_varint(buf: &mut Vec<u8>, value: u64) {
    let mut tmp = [0u8; MAX_VARINT_LEN];
    let len = encode_varint(value, &mut tmp);
    buf.extend_from_slice(&tmp[..len]);
}

/// Decode an SQLite3 varint from `bytes`, returning `(value, bytes_consumed)`.
///
/// Fails closed with `ERR_VARINT_CORRUPT` on empty or truncated inputs.
pub fn decode_varint(bytes: &[u8]) -> SqliteResult<(u64, usize)> {
    if bytes.is_empty() {
        return Err(SqliteError::VarintCorrupt("empty varint input".to_string()));
    }

    let mut acc: u64 = 0;
    let mut i = 0usize;
    while i < 8 {
        let byte = match bytes.get(i) {
            Some(b) => *b,
            None => {
                return Err(SqliteError::VarintCorrupt(format!(
                    "truncated varint at byte {}",
                    i
                )));
            }
        };
        acc = (acc << 7) | u64::from(byte & 0x7F);
        if (byte & 0x80) == 0 {
            return Ok((acc, i + 1));
        }
        i += 1;
    }

    // 9th byte uses all 8 bits with no continuation bit.
    let last_byte = match bytes.get(8) {
        Some(b) => *b,
        None => {
            return Err(SqliteError::VarintCorrupt(
                "truncated 9-byte varint".to_string(),
            ));
        }
    };
    acc = (acc << 8) | u64::from(last_byte);
    Ok((acc, 9))
}

/// Signed 64-bit SQLite3 rowid varint helper (two's-complement bitcast per SQLite3 spec).
pub fn decode_signed_varint(bytes: &[u8]) -> SqliteResult<(i64, usize)> {
    let (raw, len) = decode_varint(bytes)?;
    Ok((raw as i64, len))
}

/// Encode a signed 64-bit SQLite3 rowid varint.
pub fn push_signed_varint(buf: &mut Vec<u8>, value: i64) {
    push_varint(buf, value as u64);
}

/// Closed SQLite3 record serial-type enumeration (File Format Section 2.1).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SerialType {
    Null,
    Int8,
    Int16,
    Int24,
    Int32,
    Int48,
    Int64,
    Float64,
    ConstZero,
    ConstOne,
    Blob(usize),
    Text(usize),
}

impl SerialType {
    /// Decode a raw serial-type varint code into a validated `SerialType`.
    pub fn from_code(code: u64) -> SqliteResult<Self> {
        match code {
            0 => Ok(Self::Null),
            1 => Ok(Self::Int8),
            2 => Ok(Self::Int16),
            3 => Ok(Self::Int24),
            4 => Ok(Self::Int32),
            5 => Ok(Self::Int48),
            6 => Ok(Self::Int64),
            7 => Ok(Self::Float64),
            8 => Ok(Self::ConstZero),
            9 => Ok(Self::ConstOne),
            10 | 11 => Err(SqliteError::RecordCorrupt(format!(
                "reserved SQLite3 serial type {}",
                code
            ))),
            n if n >= 12 && (n % 2 == 0) => {
                let len_u64 = (n - 12) / 2;
                let len = usize::try_from(len_u64).map_err(|_| {
                    SqliteError::RecordCorrupt(format!("blob serial type length overflow: {}", n))
                })?;
                Ok(Self::Blob(len))
            }
            n => {
                let len_u64 = (n - 13) / 2;
                let len = usize::try_from(len_u64).map_err(|_| {
                    SqliteError::RecordCorrupt(format!("text serial type length overflow: {}", n))
                })?;
                Ok(Self::Text(len))
            }
        }
    }

    /// Encode this `SerialType` back to its raw SQLite3 serial-type varint code.
    pub fn to_code(self) -> SqliteResult<u64> {
        match self {
            Self::Null => Ok(0),
            Self::Int8 => Ok(1),
            Self::Int16 => Ok(2),
            Self::Int24 => Ok(3),
            Self::Int32 => Ok(4),
            Self::Int48 => Ok(5),
            Self::Int64 => Ok(6),
            Self::Float64 => Ok(7),
            Self::ConstZero => Ok(8),
            Self::ConstOne => Ok(9),
            Self::Blob(len) => {
                let len_u64 = u64::try_from(len).map_err(|_| {
                    SqliteError::Overflow("blob length exceeds u64".to_string())
                })?;
                len_u64
                    .checked_mul(2)
                    .and_then(|v| v.checked_add(12))
                    .ok_or_else(|| SqliteError::Overflow("blob serial code overflow".to_string()))
            }
            Self::Text(len) => {
                let len_u64 = u64::try_from(len).map_err(|_| {
                    SqliteError::Overflow("text length exceeds u64".to_string())
                })?;
                len_u64
                    .checked_mul(2)
                    .and_then(|v| v.checked_add(13))
                    .ok_or_else(|| SqliteError::Overflow("text serial code overflow".to_string()))
            }
        }
    }

    /// Byte size in the record body for this serial type.
    pub fn payload_len(self) -> usize {
        match self {
            Self::Null | Self::ConstZero | Self::ConstOne => 0,
            Self::Int8 => 1,
            Self::Int16 => 2,
            Self::Int24 => 3,
            Self::Int32 => 4,
            Self::Int48 => 6,
            Self::Int64 | Self::Float64 => 8,
            Self::Blob(n) | Self::Text(n) => n,
        }
    }

    /// Select the minimal SQLite3 serial type for a runtime `Value`.
    pub fn for_value(value: &Value) -> Self {
        match value {
            Value::Null => Self::Null,
            Value::Integer(0) => Self::ConstZero,
            Value::Integer(1) => Self::ConstOne,
            Value::Integer(v) => {
                if *v >= i64::from(i8::MIN) && *v <= i64::from(i8::MAX) {
                    Self::Int8
                } else if *v >= i64::from(i16::MIN) && *v <= i64::from(i16::MAX) {
                    Self::Int16
                } else if *v >= -(1_i64 << 23) && *v <= ((1_i64 << 23) - 1) {
                    Self::Int24
                } else if *v >= i64::from(i32::MIN) && *v <= i64::from(i32::MAX) {
                    Self::Int32
                } else if *v >= -(1_i64 << 47) && *v <= ((1_i64 << 47) - 1) {
                    Self::Int48
                } else {
                    Self::Int64
                }
            }
            Value::Real(f) => {
                if f.is_nan() {
                    Self::Null
                } else {
                    Self::Float64
                }
            }
            Value::Text(s) => Self::Text(s.len()),
            Value::Blob(b) => Self::Blob(b.len()),
        }
    }
}

/// Encode a slice of SQLite3 `Value`s into a canonical SQLite3 record payload.
pub fn encode_record(values: &[Value]) -> SqliteResult<Vec<u8>> {
    let mut serial_types = Vec::with_capacity(values.len());
    let mut serial_codes = Vec::with_capacity(values.len());
    let mut serial_header_bytes = 0usize;
    let mut body_bytes = 0usize;

    for val in values {
        let st = SerialType::for_value(val);
        let code = st.to_code()?;
        serial_header_bytes = serial_header_bytes
            .checked_add(varint_len(code))
            .ok_or_else(|| SqliteError::Overflow("record header size overflow".to_string()))?;
        body_bytes = body_bytes
            .checked_add(st.payload_len())
            .ok_or_else(|| SqliteError::Overflow("record body size overflow".to_string()))?;
        serial_types.push(st);
        serial_codes.push(code);
    }

    // Solve fixed-point: header_size == varint_len(header_size) + serial_header_bytes.
    let mut header_size = serial_header_bytes
        .checked_add(1)
        .ok_or_else(|| SqliteError::Overflow("record header size overflow".to_string()))?;
    loop {
        let needed_prefix = varint_len(header_size as u64);
        let candidate = serial_header_bytes
            .checked_add(needed_prefix)
            .ok_or_else(|| SqliteError::Overflow("record header size overflow".to_string()))?;
        if candidate == header_size {
            break;
        }
        header_size = candidate;
    }

    let total_len = header_size
        .checked_add(body_bytes)
        .ok_or_else(|| SqliteError::Overflow("record total size overflow".to_string()))?;
    let mut out = Vec::with_capacity(total_len);
    push_varint(&mut out, header_size as u64);
    for code in serial_codes {
        push_varint(&mut out, code);
    }

    for (val, st) in values.iter().zip(serial_types.iter()) {
        match (val, st) {
            (Value::Null, SerialType::Null)
            | (Value::Real(_), SerialType::Null)
            | (Value::Integer(_), SerialType::ConstZero)
            | (Value::Integer(_), SerialType::ConstOne) => {}
            (Value::Integer(v), SerialType::Int8) => out.push((*v as i8) as u8),
            (Value::Integer(v), SerialType::Int16) => out.extend_from_slice(&(*v as i16).to_be_bytes()),
            (Value::Integer(v), SerialType::Int24) => {
                let b = v.to_be_bytes();
                out.extend_from_slice(&b[5..8]);
            }
            (Value::Integer(v), SerialType::Int32) => out.extend_from_slice(&(*v as i32).to_be_bytes()),
            (Value::Integer(v), SerialType::Int48) => {
                let b = v.to_be_bytes();
                out.extend_from_slice(&b[2..8]);
            }
            (Value::Integer(v), SerialType::Int64) => out.extend_from_slice(&v.to_be_bytes()),
            (Value::Real(f), SerialType::Float64) => out.extend_from_slice(&f.to_be_bytes()),
            (Value::Text(s), SerialType::Text(_)) => out.extend_from_slice(s.as_bytes()),
            (Value::Blob(b), SerialType::Blob(_)) => out.extend_from_slice(b),
            (
                Value::Null | Value::Integer(_) | Value::Real(_) | Value::Text(_) | Value::Blob(_),
                SerialType::Null
                | SerialType::Int8
                | SerialType::Int16
                | SerialType::Int24
                | SerialType::Int32
                | SerialType::Int48
                | SerialType::Int64
                | SerialType::Float64
                | SerialType::ConstZero
                | SerialType::ConstOne
                | SerialType::Blob(_)
                | SerialType::Text(_),
            ) => {
                return Err(SqliteError::RecordCorrupt(
                    "internal serial type mismatch during encode".to_string(),
                ));
            }
        }
    }

    Ok(out)
}

/// Decode a canonical SQLite3 record payload into `Vec<Value>`, verifying whole-record bounds.
pub fn decode_record(record: &[u8]) -> SqliteResult<Vec<Value>> {
    if record.is_empty() {
        return Err(SqliteError::RecordCorrupt("empty record payload".to_string()));
    }

    let (hdr_size_u64, hdr_prefix_len) = decode_varint(record)
        .map_err(|e| SqliteError::RecordCorrupt(format!("invalid record header varint: {}", e)))?;
    let hdr_size = usize::try_from(hdr_size_u64)
        .map_err(|_| SqliteError::RecordCorrupt("record header size overflow".to_string()))?;
    if hdr_size < hdr_prefix_len || hdr_size > record.len() {
        return Err(SqliteError::RecordCorrupt(format!(
            "record header size {} out of bounds (prefix {}, record len {})",
            hdr_size,
            hdr_prefix_len,
            record.len()
        )));
    }

    let mut serial_types = Vec::new();
    let mut hdr_pos = hdr_prefix_len;
    while hdr_pos < hdr_size {
        let slice = record.get(hdr_pos..hdr_size).ok_or_else(|| {
            SqliteError::RecordCorrupt("record header slice out of bounds".to_string())
        })?;
        let (code, consumed) = decode_varint(slice).map_err(|e| {
            SqliteError::RecordCorrupt(format!("truncated serial type in record header: {}", e))
        })?;
        hdr_pos = hdr_pos
            .checked_add(consumed)
            .ok_or_else(|| SqliteError::RecordCorrupt("header offset overflow".to_string()))?;
        serial_types.push(SerialType::from_code(code)?);
    }
    if hdr_pos != hdr_size {
        return Err(SqliteError::RecordCorrupt(
            "record header varint crossed header boundary".to_string(),
        ));
    }

    let mut body_pos = hdr_size;
    let mut values = Vec::with_capacity(serial_types.len());
    for st in serial_types {
        let len = st.payload_len();
        let end = body_pos
            .checked_add(len)
            .ok_or_else(|| SqliteError::RecordCorrupt("record body offset overflow".to_string()))?;
        let slice = record.get(body_pos..end).ok_or_else(|| {
            SqliteError::RecordCorrupt(format!(
                "record body truncated: need {}..{}, record len {}",
                body_pos,
                end,
                record.len()
            ))
        })?;
        body_pos = end;

        let value = match st {
            SerialType::Null => Value::Null,
            SerialType::ConstZero => Value::Integer(0),
            SerialType::ConstOne => Value::Integer(1),
            SerialType::Int8 => Value::Integer(i64::from(slice[0] as i8)),
            SerialType::Int16 => Value::Integer(i64::from(i16::from_be_bytes([slice[0], slice[1]]))),
            SerialType::Int24 => {
                let sign: u8 = if (slice[0] & 0x80) != 0 { 0xFF } else { 0x00 };
                let v = i32::from_be_bytes([sign, slice[0], slice[1], slice[2]]);
                Value::Integer(i64::from(v))
            }
            SerialType::Int32 => Value::Integer(i64::from(i32::from_be_bytes([
                slice[0], slice[1], slice[2], slice[3],
            ]))),
            SerialType::Int48 => {
                let sign: u8 = if (slice[0] & 0x80) != 0 { 0xFF } else { 0x00 };
                let v = i64::from_be_bytes([
                    sign, sign, slice[0], slice[1], slice[2], slice[3], slice[4], slice[5],
                ]);
                Value::Integer(v)
            }
            SerialType::Int64 => Value::Integer(i64::from_be_bytes([
                slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
            ])),
            SerialType::Float64 => {
                let f = f64::from_be_bytes([
                    slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
                ]);
                if f.is_nan() {
                    Value::Null
                } else {
                    Value::Real(f)
                }
            }
            SerialType::Blob(_) => Value::Blob(slice.to_vec()),
            SerialType::Text(_) => {
                let s = std::str::from_utf8(slice).map_err(|e| {
                    SqliteError::RecordCorrupt(format!("invalid UTF-8 in TEXT column: {}", e))
                })?;
                Value::Text(s.to_string())
            }
        };
        values.push(value);
    }

    if body_pos != record.len() {
        return Err(SqliteError::RecordCorrupt(format!(
            "trailing unconsumed bytes in record: consumed {}, len {}",
            body_pos,
            record.len()
        )));
    }

    Ok(values)
}

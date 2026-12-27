#![forbid(unsafe_code)]
use std::{collections::BTreeMap, env, fs, path::PathBuf, process};

const PINS: &str = "../../pins/verifier-toolchain.json";

enum Val {
    Str(String),
    Obj(BTreeMap<String, Val>),
}

type Obj = BTreeMap<String, Val>;

struct Cur<'a>(&'a [u8], usize);

impl<'a> Cur<'a> {
    fn ws(&mut self) {
        while self.0.get(self.1).is_some_and(u8::is_ascii_whitespace) {
            self.1 += 1;
        }
    }

    fn next(&mut self) -> Result<u8, String> {
        let &c = self
            .0
            .get(self.1)
            .ok_or_else(|| format!("EOF@{}", self.1))?;
        self.1 += 1;
        Ok(c)
    }

    fn req(&mut self, w: u8) -> Result<(), String> {
        (self.next()? == w)
            .then_some(())
            .ok_or_else(|| format!("want '{}' @{}", char::from(w), self.1))
    }

    fn str(&mut self) -> Result<String, String> {
        self.req(b'"')?;
        let mut s = String::new();
        loop {
            let c = self.next()?;
            if c == b'"' {
                return Ok(s);
            }
            if c == b'\\' {
                let e = self.next()?;
                let i = b"\"\\/nrt"
                    .iter()
                    .position(|&x| x == e)
                    .ok_or_else(|| format!("bad \\{}", char::from(e)))?;
                s.push(['"', '\\', '/', '\n', '\r', '\t'][i]);
            } else if (0x20..=0x7e).contains(&c) {
                s.push(char::from(c));
            } else {
                return Err(format!("bad 0x{c:02x}"));
            }
        }
    }

    fn obj(&mut self) -> Result<Obj, String> {
        self.req(b'{')?;
        let mut m = Obj::new();
        self.ws();
        if self.0.get(self.1) == Some(&b'}') {
            self.1 += 1;
            return Ok(m);
        }
        loop {
            self.ws();
            let k = self.str()?;
            self.ws();
            self.req(b':')?;
            self.ws();
            let v = match self.0.get(self.1) {
                Some(b'"') => Val::Str(self.str()?),
                Some(b'{') => Val::Obj(self.obj()?),
                _ => return Err(format!("bad@{}", self.1)),
            };
            if m.insert(k.clone(), v).is_some() {
                return Err(format!("dup `{k}`"));
            }
            self.ws();
            match self.next()? {
                b',' => {}
                b'}' => return Ok(m),
                _ => return Err(format!("sep@{}", self.1)),
            }
        }
    }
}

fn rstr<'a>(o: &'a Obj, k: &str) -> Result<&'a str, String> {
    match o.get(k) {
        Some(Val::Str(s)) if !s.is_empty() => Ok(s),
        _ => Err(format!("no `{k}`")),
    }
}

fn robj<'a>(o: &'a Obj, k: &str) -> Result<&'a Obj, String> {
    match o.get(k) {
        Some(Val::Obj(m)) => Ok(m),
        _ => Err(format!("no `{k}`")),
    }
}

fn hex64<'a>(r: &'a str) -> Result<&'a str, String> {
    (r.len() == 64 && r.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')))
        .then_some(r)
        .ok_or_else(|| format!("hex `{r}`"))
}

fn run() -> Result<(), String> {
    println!("cargo:rerun-if-changed={PINS}");
    println!("cargo:rerun-if-changed=src/pcc_elf/verifier_pins.rs");
    let manifest_dir = PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").ok_or("CARGO_MANIFEST_DIR")?);
    let raw = fs::read_to_string(manifest_dir.join(PINS)).map_err(|e| e.to_string())?;
    let mut c = Cur(raw.as_bytes(), 0);
    c.ws();
    let root = c.obj()?;
    c.ws();
    if c.1 != c.0.len() || rstr(&root, "schema")? != "noble-verifier-toolchain-pins/v1" {
        return Err("bad pins".into());
    }
    let (_, pfx, def, bins) = (
        rstr(&root, "lean_version")?,
        rstr(&root, "nix_store_prefix")?,
        rstr(&root, "default_lean_bin")?,
        robj(&root, "binaries")?,
    );
    if !pfx.starts_with("/nix/store/") || !pfx.ends_with('/') {
        return Err("bad prefix".into());
    }
    println!("cargo:rustc-env=NOBLE_PIN_DEFAULT_LEAN_BIN={def}");
    println!("cargo:rustc-env=NOBLE_PIN_LEAN_435_STORE_PREFIX={pfx}");
    for (k, cp) in [
        ("lean", "LEAN_435_BINARY"),
        ("libleanshared", "LIBLEANSHARED_435"),
        ("libInit_shared", "LIBINIT_SHARED_435"),
        ("leanexport", "LEANEXPORT_435"),
        ("nanoda_bin", "NANODA_435"),
        ("con_ron", "CON_RON_435"),
        ("leanchecker_paranoid", "LEANCHECKER_PARANOID_435"),
    ] {
        let e = robj(bins, k)?;
        if k == "lean" && def != format!("{pfx}{}", rstr(e, "rel_path")?) {
            return Err("lean path mismatch".into());
        }
        let b3 = hex64(rstr(e, "blake3")?)?;
        let s2 = hex64(rstr(e, "sha256")?)?;
        println!("cargo:rustc-env=NOBLE_PIN_{cp}_BLAKE3={b3}");
        println!("cargo:rustc-env=NOBLE_PIN_{cp}_SHA256={s2}");
    }
    Ok(())
}

fn main() {
    if let Err(err) = run() {
        eprintln!("noble-pcc build.rs error: {err}");
        process::exit(1);
    }
}

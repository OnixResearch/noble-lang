# `noble-execd` & `noble-exec` — Portable Zero-Kernel-Patch `.npkg` Execution Daemon

Portable proof-carrying `.npkg` execution admission daemon (`noble-execd`) and ultra-thin Linux `binfmt_misc` handler (`noble-exec`) for both **NixOS (`onix-core`)** and **OnixOS (`onixos`)**.

## Architecture (Zero Kernel Patch)

No custom Linux kernel patch or out-of-tree `.ko` module is required:

1. **Stock Linux `binfmt_misc`** matches the 8-byte `.npkg` magic (`NPKG\x01\x00\x00\x00`) and invokes `noble-exec`:
   ```text
   :npkg:M::NPKG\x01\x00\x00\x00::/run/current-system/sw/bin/noble-exec:OC
   ```
2. **`noble-exec`** connects to `noble-execd` over a Unix domain socket (`$NOBLE_EXECD_SOCKET` or `/run/noble-execd/execd.sock`) and sends a length-delimited JSON `ExecAdmit { npkg_path }` RPC.
3. **`noble-execd`** opens the `.npkg` **once** (`O_NOFOLLOW | O_NONBLOCK`, regular files only, `<= 256 MiB`), hashes the container via BLAKE3, and:
   - **Cold miss:** verifies the entire container in-process via `noble-witness-check::verify_npkg_bytes` (header, zero-padding gaps, all 6 section BLAKE3 digests, W^X ELF64 `LoaderImage` `PF_X` equality, 1-to-1 `.npkg` symtab ↔ `.dynsym` bijection, SP 800-208 `LMS_SHAKE_M32_H5` signature against the daemon's pinned root key, optional `--require-replayed` live triple-kernel replay, and executable `e_entry` containment inside `PF_X`). Atomically materializes the verified ELF64 payload to `<cache-dir>/<artifact_blake3>.elf` (`create_new 0o600` → `sync_all` → `chmod 0o500` → optional `fsverity enable` → atomic no-clobber `hard_link` + temp unlink; never overwrites a mismatched existing file).
   - **Warm hit:** matches the single-read `npkg_blake3` in its bounded in-memory verified admission table (`0` extra LMS/ELF64/Lean verifications!), validates the immutable `0o500` cached ELF (`--cache-verify rehash` re-hashes unless `fs-verity` is active; `--cache-verify trust-immutable` verifies daemon-owned `(dev, ino, size, mtime, mode == 0o500)`), and returns the cached path immediately.
4. **`noble-exec`** replaces itself directly via `std::os::unix::process::CommandExt::exec` on `<cache-dir>/<artifact_blake3>.elf` — preserving `argv[1..]` and environment with **zero `memfd` copy** on warm exec and **zero `unsafe`** (`#![forbid(unsafe_code)]`). If `noble-execd` rejects the `.npkg` or is unreachable, `noble-exec` fails closed with exit code `126` and a structured error code (`E_EXECD_UNAVAILABLE` / `E_NPKG_*` / `E_LMS_*`).
5. **Zero-Copy `mmap` Library Admission (`LibraryAdmit`):** Callers (e.g., `noble_npkg.h` or Rust services using the `3.25×–41×` faster in-process zero-copy `mmap` path) send `LibraryAdmit { npkg_path }` over the same socket and receive `{ verified: true, exec_text_off, exec_text_len, exec_text_blake3, payload_cache_path, header_blake3, symtab_json, symbols }`. Pure library `.npkg` containers (`e_entry == 0`) are admitted by `LibraryAdmit` and rejected fail-closed (`E_NPKG_NOT_EXECUTABLE`) by `ExecAdmit`.

## Length-Delimited JSON RPC Protocol

Every request and response is framed as `[u32 big-endian byte length][UTF-8 JSON payload]` (`<= 64 KiB` request, `<= 4 MiB` response):

| Request (`action`) | Response (`kind`) | Purpose |
|---|---|---|
| `{"action":"exec_admit","npkg_path":"/path/to/app.npkg"}` | `admitted` / `denied` | Verify executable `.npkg`, materialize `0o500` cached ELF, return `payload_cache_path` + verified digests & `symtab_json`. |
| `{"action":"library_admit","npkg_path":"/path/to/lib.npkg"}` | `admitted` / `denied` | Verify library or executable `.npkg`, return `exec_text_off`, `exec_text_len`, `exec_text_blake3`, `payload_cache_path`, `header_blake3`, `symtab_json`. |
| `{"action":"cache_status"}` | `cache_status` | Return `cached_entries`, `verifications_total`, `cache_hits`, `cache_misses`, `denials_total`, `exec_admissions_total`, `library_admissions_total`. |
| `{"action":"health"}` | `health` | Return daemon status, pinned `pubkey_blake3`, `require_replayed`, `fsverity_mode`, `cache_verify_mode`. |

## Packaging Templates

- Systemd unit template: [`packaging/noble-execd.service`](packaging/noble-execd.service)
- `binfmt.d` drop-in: [`packaging/noble-npkg.conf`](packaging/noble-npkg.conf)

### NixOS (`onix-core`) Reference Module Snippet

```nix
{ config, lib, pkgs, noble-lang, ... }:
let
  nobleExecd = noble-lang.packages.${pkgs.system}.noble-execd;
in
{
  users.groups.noble-execd = { };
  users.users.noble-execd = {
    isSystemUser = true;
    group = "noble-execd";
    description = "Noble .npkg execution admission daemon";
  };

  boot.binfmt.registrations.npkg = {
    recognitionType = "magic";
    magicOrExtension = ''NPKG\x01\x00\x00\x00'';
    interpreter = "${nobleExecd}/bin/noble-exec";
    preserveArgvZero = false;
    openBinary = true;
    matchCredentials = true;
  };

  systemd.services.noble-execd = {
    description = "Noble .npkg Execution Admission & Verified Cache Daemon";
    wantedBy = [ "multi-user.target" ];
    after = [ "local-fs.target" ];
    before = [ "systemd-binfmt.service" ];
    serviceConfig = {
      Type = "simple";
      User = "noble-execd";
      Group = "noble-execd";
      RuntimeDirectory = "noble-execd";
      RuntimeDirectoryMode = "0755";
      CacheDirectory = "noble-exec";
      CacheDirectoryMode = "0755";
      ExecStart = lib.concatStringsSep " " [
        "${nobleExecd}/bin/noble-execd"
        "--socket /run/noble-execd/execd.sock"
        "--cache-dir /var/cache/noble-exec"
        "--pubkey-json /etc/noble-execd/root-pubkey.json"
        "--fsverity auto"
        "--cache-verify rehash"
        "--socket-mode 0666"
      ];
      Restart = "on-failure";
      RestartSec = "1s";
      NoNewPrivileges = true;
      PrivateTmp = true;
      ProtectSystem = "strict";
      ProtectHome = "read-only";
      RestrictAddressFamilies = [ "AF_UNIX" ];
      MemoryDenyWriteExecute = true;
      SystemCallArchitectures = "native";
    };
  };
}
```

### OnixOS (`onixos`) Reference Nickel Module Snippet

```nickel
# modules/noble-execd.ncl — OnixOS declarative .npkg binfmt_misc + admission daemon
let NobleExecdConfig = {
  package | String = "noble-execd",
  socket_path | String = "/run/noble-execd/execd.sock",
  cache_dir | String = "/var/cache/noble-exec",
  pubkey_json | String = "/etc/noble-execd/root-pubkey.json",
  fsverity | [| 'auto, 'required, 'off |] = 'auto,
  cache_verify | [| 'rehash, 'trust_immutable |] = 'rehash,
  require_replayed | Bool = false,
} in
{
  binfmt_misc.npkg = {
    name = "npkg",
    type = "magic",
    offset = 0,
    magic = "NPKG\\x01\\x00\\x00\\x00",
    interpreter = "/run/current-system/sw/bin/noble-exec",
    flags = "OC",
  },

  services.noble_execd = {
    description = "Noble .npkg Execution Admission Daemon",
    user = "noble-execd",
    group = "noble-execd",
    runtime_dir = "/run/noble-execd",
    cache_dir = NobleExecdConfig.cache_dir,
    exec_start = [
      "/run/current-system/sw/bin/noble-execd",
      "--socket", NobleExecdConfig.socket_path,
      "--cache-dir", NobleExecdConfig.cache_dir,
      "--pubkey-json", NobleExecdConfig.pubkey_json,
      "--fsverity", "auto",
      "--cache-verify", "rehash",
      "--socket-mode", "0666",
    ],
    hardening = {
      no_new_privileges = true,
      restrict_address_families = ["AF_UNIX"],
      memory_deny_write_execute = true,
      protect_system = "strict",
    },
  },
}
```

## Verification & Measured Latency (Reference AMD Zen 5 Host, Release Build)

Run the full E2E suite (cold/warm exec, `argv` forwarding, `LibraryAdmit`, 5 fail-closed tamper/wrong-pubkey controls, symlink/no-clobber/unavailable/fs-verity-required controls, and 250-iteration interleaved latency benchmark):

```bash
cargo test --release --manifest-path tools/noble-execd/Cargo.toml -- --nocapture
```

Measured on the reference AMD Zen 5 host (`250` interleaved iterations after `10` warmups, `verifications_total = 1`, `cache_hits = 509`, `0` extra verifications on warm hits):
- **Warm `ExecAdmit` Unix socket RPC** (single-read `O_NOFOLLOW` + BLAKE3 + cache check): **`62.9 µs`** median
- **Stock freestanding static-PIE ELF** (`fork+execve`, zero `ld-linux.so`): **`108.9 µs`** median (`71.6 µs` uncontended)
- **Warm `noble-exec` end-to-end** (`noble-exec` process startup + Unix socket RPC + `CommandExt::exec` on `0o500` cached ELF): **`607.4 µs`** median (`+498.5 µs` delta, `5.58×` vs zero-libc static-PIE; most of the delta is dynamic glibc loader startup for `noble-exec` itself, which drops when built as a static musl binary).

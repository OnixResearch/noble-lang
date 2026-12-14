#!/usr/bin/env bash
# test-cleanroom.sh — Live End-to-End Clean-Room Consumer Bundle Verification
#
# Proves that the shipped Noble consumer release tarball works completely
# standalone on x86_64-linux with ZERO repository access and ZERO host state:
#   1. Builds a fresh reproducible consumer tarball into an ephemeral build dir
#      (keeps the repository working tree 100% clean).
#   2. Verifies BLAKE3SUMS and audits all text/script/header/pin files inside the
#      unpacked tarball for zero host-local paths.
#   3. Unpacks the tarball into an isolated temp directory and executes
#      `verify-and-run.sh` under `env -i` (and inside `bwrap` with read-only
#      system runtime mounts + ZERO repository mount whenever `bwrap` is present):
#        - `bin/noble-witness-check verify-npkg` PASS on BOTH `libnoble_crypto.npkg`
#          (14/14 symbols, 0 uncovered RX) AND `libnoble_parse.npkg` (3/3 symbols,
#          0 uncovered RX) via BOTH keyless BLAKE3 `--pinned-spec-manifest` AND
#          PQ SP 800-208 LMS
#        - `bin/noble-pack inspect-isa` PASS on 4-ISA `libnoble_crypto_fat.npkg`
#          (multi-ISA AUTHENTICATED_BYTES: x86_64-avx512vl + x86_64-avx2 + aarch64-neon 448 B)
#        - Compiles `examples/ff-consumer-demo/demo.c` with stock `cc` (zero `-ldl`)
#        - Runs zero-copy `mmap` crypto + parser + multi-ISA fat dispatch demo PASS
#        - Live 1-bit tamper checks rejected fail-closed on ALL 3 `.npkg` bundles PASS
#   4. Also tests `examples/ff-consumer-demo/Makefile` if `make` is available.
#
# Usage:
#   ./tools/noble-release/test-cleanroom.sh [--version <VER>] [--witness-bin <PATH>] [--pack-bin <PATH>] [--lower-bin <PATH>]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

VERSION="v0.1-alpha"
TOOLS_BIN=""
EXTRA_BUILD_ARGS=()

while [ $# -gt 0 ]; do
  case "$1" in
    --version)
      VERSION="$2"
      EXTRA_BUILD_ARGS+=(--version "$2")
      shift 2
      ;;
    --witness-bin)
      EXTRA_BUILD_ARGS+=(--witness-bin "$2")
      shift 2
      ;;
    --pack-bin)
      EXTRA_BUILD_ARGS+=(--pack-bin "$2")
      shift 2
      ;;
    --lower-bin)
      EXTRA_BUILD_ARGS+=(--lower-bin "$2")
      shift 2
      ;;
    --tools-bin)
      TOOLS_BIN="$2"
      EXTRA_BUILD_ARGS+=(--tools-bin "$2")
      shift 2
      ;;
    *)
      echo "ERROR: unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

WORK_ROOT="$(mktemp -d)"
trap 'rm -rf "$WORK_ROOT"' EXIT

BUILD_DIR="$WORK_ROOT/dist"
UNPACK_DIR="$WORK_ROOT/unpack"
mkdir -p "$BUILD_DIR" "$UNPACK_DIR"

echo "=== [Clean-Room 1/5] Building consumer bundle into ephemeral dir ==="
"$SCRIPT_DIR/build-consumer-bundle.sh" --out-dir "$BUILD_DIR" "${EXTRA_BUILD_ARGS[@]}"

TARBALL_NAME="noble-${VERSION}-x86_64-linux-consumer.tar.gz"
TARBALL_PATH="$BUILD_DIR/$TARBALL_NAME"
TARBALL_BYTES="$(wc -c < "$TARBALL_PATH" | tr -d '[:space:]')"
TARBALL_BLAKE3="$(awk '{print $1}' "$BUILD_DIR/BLAKE3SUMS")"

echo ""
echo "=== [Clean-Room 2/5] Verifying BLAKE3SUMS & unpacking tarball ==="
if command -v b3sum >/dev/null 2>&1; then
  (cd "$BUILD_DIR" && b3sum -c BLAKE3SUMS)
else
  if [ -z "$TOOLS_BIN" ] || [ ! -x "$TOOLS_BIN" ]; then
    for cand in "${CARGO_TARGET_DIR:-$REPO_ROOT/target}/release/noble-tools" "$HOME/.cargo-target/release/noble-tools"; do
      if [ -x "$cand" ]; then
        TOOLS_BIN="$cand"
        break
      fi
    done
  fi
  if [ -z "$TOOLS_BIN" ] || [ ! -x "$TOOLS_BIN" ]; then
    echo "[FAIL] Neither b3sum nor noble-tools found to verify BLAKE3SUMS" >&2
    exit 1
  fi
  ACTUAL_B3="$("$TOOLS_BIN" release-bundle --blake3-file "$TARBALL_PATH")"
  EXPECTED_FILE="$(awk '{print $2}' "$BUILD_DIR/BLAKE3SUMS")"
  if [ "$ACTUAL_B3" != "$TARBALL_BLAKE3" ] || [ "$EXPECTED_FILE" != "$TARBALL_NAME" ]; then
    echo "[FAIL] BLAKE3SUMS mismatch: expected ${TARBALL_BLAKE3} ${TARBALL_NAME}, got ${ACTUAL_B3} ${EXPECTED_FILE}" >&2
    exit 1
  fi
  echo "${TARBALL_NAME}: OK (portable BLAKE3 verifier)"
fi
tar -xzf "$TARBALL_PATH" -C "$UNPACK_DIR"

BUNDLE_ROOT="$UNPACK_DIR/noble-${VERSION}-x86_64-linux-consumer"
if [ ! -d "$BUNDLE_ROOT" ]; then
  echo "[FAIL] Expected unpacked directory $BUNDLE_ROOT" >&2
  exit 1
fi

echo ""
echo "=== [Clean-Room 3/5] Auditing shipped text files & BLAKE3SUMS for zero host-local paths ==="
FORBIDDEN_HOST_RE='/[h]ome/|/[U]sers/|/[t]mp/|as[p]en3'
LEAK_HITS="$(grep -rnE "$FORBIDDEN_HOST_RE" \
  "$BUILD_DIR/BLAKE3SUMS" \
  "$BUNDLE_ROOT/verify-and-run.sh" \
  "$BUNDLE_ROOT/pins" \
  "$BUNDLE_ROOT/include" \
  "$BUNDLE_ROOT/examples" || true)"
if [ -n "$LEAK_HITS" ]; then
  echo "[FAIL] Found forbidden host-local path in shipped consumer bundle:" >&2
  echo "$LEAK_HITS" >&2
  exit 1
fi
echo "[PASS] Zero host-local paths in shipped scripts, headers, pins, and examples"

# Discover minimal clean runtime PATH containing standard POSIX utils + stock C compiler
CC_CAND="${CC:-}"
CC_BIN=""
if [ -n "$CC_CAND" ]; then
  CC_BIN="$(command -v "$CC_CAND" 2>/dev/null || true)"
fi
if [ -z "$CC_BIN" ]; then
  for cand in cc gcc clang; do
    if command -v "$cand" >/dev/null 2>&1; then
      CC_BIN="$(command -v "$cand")"
      break
    fi
  done
fi
if [ -z "$CC_BIN" ] || [ ! -x "$CC_BIN" ]; then
  echo "[FAIL] No stock C compiler found on host" >&2
  exit 1
fi

SH_DIR="$(dirname "$(command -v sh)")"
CC_DIR="$(dirname "$CC_BIN")"
CLEAN_PATH="$CC_DIR:$SH_DIR"
for extra_dir in /usr/bin /bin /run/current-system/sw/bin; do
  if [ -d "$extra_dir" ] && [[ ":$CLEAN_PATH:" != *":$extra_dir:"* ]]; then
    CLEAN_PATH="$CLEAN_PATH:$extra_dir"
  fi
done

echo ""
echo "=== [Clean-Room 4/5] Running unpacked verify-and-run.sh in isolated clean-room ==="
T_START_MS="$(date +%s%3N 2>/dev/null || echo $(( $(date +%s) * 1000 )))"

BWRAP_BIN="$(command -v bwrap 2>/dev/null || true)"
ISOLATION_MODE="env-i"

if [ -n "$BWRAP_BIN" ] && [ -x "$BWRAP_BIN" ]; then
  BWRAP_ARGS=(--unshare-pid --die-with-parent --proc /proc --dev /dev)
  for sysdir in /usr /lib /lib64 /bin /etc /run/current-system/sw /nix/store; do
    if [ -e "$sysdir" ]; then
      BWRAP_ARGS+=(--ro-bind "$sysdir" "$sysdir")
    fi
  done
  # Mount unpacked consumer bundle READ-ONLY at /work/bundle — ZERO repo or $HOME access!
  BWRAP_ARGS+=(
    --tmpfs /work
    --ro-bind "$BUNDLE_ROOT" /work/bundle
    --dir /work/home
    --dir /work/tmp
    --chdir /work/bundle
  )
  ISOLATION_MODE="bwrap+ro-bundle+env-i"
  "$BWRAP_BIN" "${BWRAP_ARGS[@]}" \
    "$(command -v env)" -i \
      "PATH=$CLEAN_PATH" \
      "HOME=/work/home" \
      "TMPDIR=/work/tmp" \
      "CC=$CC_BIN" \
      "$(command -v bash)" -euo pipefail -c "
        if [ -e '$REPO_ROOT' ]; then
          echo '[FAIL] Clean-room violation: repository path is visible inside sandbox!' >&2
          exit 1
        fi
        exec /work/bundle/verify-and-run.sh
      "
else
  CLEAN_HOME="$WORK_ROOT/clean_home"
  CLEAN_TMP="$WORK_ROOT/clean_tmp"
  mkdir -p "$CLEAN_HOME" "$CLEAN_TMP"
  (
    cd "$BUNDLE_ROOT"
    env -i \
      "PATH=$CLEAN_PATH" \
      "HOME=$CLEAN_HOME" \
      "TMPDIR=$CLEAN_TMP" \
      "CC=$CC_BIN" \
      ./verify-and-run.sh
  )
fi

T_END_MS="$(date +%s%3N 2>/dev/null || echo $(( $(date +%s) * 1000 )))"
CLEANROOM_MS=$(( T_END_MS - T_START_MS ))

echo ""
echo "=== [Clean-Room 5/5] Verifying Makefile consumer build in isolated copy ==="
MAKE_BIN="$(command -v make 2>/dev/null || true)"
if [ -n "$MAKE_BIN" ]; then
  MAKE_DIR="$(dirname "$MAKE_BIN")"
  MAKE_COPY="$WORK_ROOT/make_copy"
  cp -a "$BUNDLE_ROOT" "$MAKE_COPY"
  (
    cd "$MAKE_COPY/examples/ff-consumer-demo"
    env -i "PATH=$MAKE_DIR:$CLEAN_PATH" "HOME=$WORK_ROOT/make_home" "CC=$CC_BIN" make run
    env -i "PATH=$MAKE_DIR:$CLEAN_PATH" "HOME=$WORK_ROOT/make_home" "CC=$CC_BIN" make clean
  )
  echo "[PASS] Makefile standalone build + run + clean verified"
else
  echo "[SKIP] 'make' not installed in current shell (direct cc path already verified in step 4/5)"
fi

echo ""
echo "=== CLEAN-ROOM VERIFICATION PASSED ==="
echo "  tarball:        $TARBALL_NAME"
echo "  tarball_bytes:  $TARBALL_BYTES"
echo "  tarball_blake3: $TARBALL_BLAKE3"
echo "  isolation:      $ISOLATION_MODE"
echo "  elapsed_ms:     $CLEANROOM_MS"

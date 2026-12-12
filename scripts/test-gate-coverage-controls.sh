#!/usr/bin/env bash
# Data-control regression suite for the two coverage gates in vault 37 P1:
#   - Vermilion report: roster completeness, per-module phases/coverage, measured
#     solver provenance (never a literal zero-solver false);
#   - Verus reviewed-property pins: weakening/strengthening drift, roster gaps,
#     unextractable sources, and a fake aggregate `verified=455, 0 errors`.
# Fixtures only; no real Vermilion/Verus toolchain or network access is used.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "${ROOT}"
exec python3 -m unittest -v \
    scripts.tests.test_vermilion_core_gates \
    scripts.tests.test_verus_reviewed_properties

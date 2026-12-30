#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum --strict -c SHA256SUMS
python3 checks/replay.py
(
    cd lean
    export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
    if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
        lake exe cache get
    fi
    rm -rf -- .lake/build
    lake build Bridge963
    for module in Selection963 Bridge963; do
        lake env leanchecker "$module"
        echo "Replayed $module"
    done
    python3 audit.py
)
sha256sum --strict -c SHA256SUMS >/dev/null
echo 'Verification passed'

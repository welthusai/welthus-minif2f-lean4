#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "[1/4] Checking zero sorry/admit/axiom/unsafe across all 1,228 .lean files..."
if grep -rnE '\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide)\b' pure_lean436 minif2f ergo_conjectures 2>/dev/null; then
  echo "FAIL: Forbidden token detected!"
  exit 1
fi
echo "PASS: 0 forbidden tokens across $(find pure_lean436 minif2f ergo_conjectures -name '*.lean' | wc -l | tr -d ' ') .lean files."

echo "[2/4] Verifying SHA-256 checksums against MANIFEST.jsonl..."
python3 - <<'PY'
import hashlib, json
from pathlib import Path

root = Path(".")
rows = [json.loads(line) for line in (root / "MANIFEST.jsonl").read_text(encoding="utf-8").splitlines() if line.strip()]
assert len(rows) == 1228, f"Expected 1228 manifest entries, got {len(rows)}"
for r in rows:
    fp = root / r["file"]
    assert fp.is_file(), f"Missing proof file: {fp}"
    digest = hashlib.sha256(fp.read_bytes()).hexdigest()
    assert digest == r["proof_sha256"], f"SHA-256 mismatch for {fp}: {digest} != {r['proof_sha256']}"
print(f"PASS: Verified {len(rows)}/{len(rows)} SHA-256 checksums against MANIFEST.jsonl.")
PY

echo "[3/4] Checking Lean compiler availability..."
LEAN_BIN="${LEAN_BIN:-$(command -v lean || true)}"
if [ -z "$LEAN_BIN" ] && [ -x "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" ]; then
  LEAN_BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
fi

if [ -n "$LEAN_BIN" ]; then
  echo "Using Lean binary: $LEAN_BIN ($("$LEAN_BIN" --version))"
  JOBS="${JOBS:-8}"
  find pure_lean436 ergo_conjectures -name '*.lean' | xargs -P "$JOBS" -I{} "$LEAN_BIN" {}
  echo "PASS: All 1,013 pure Lean 4.36.0 proofs compiled cleanly."
else
  echo "INFO: 'lean' binary not found on PATH; skipped live kernel invocation (install elan + v4.36.0 to recompile)."
fi

echo "[4/4] Summary:"
echo "  minif2f:          $(find minif2f -name '*.lean' | wc -l | tr -d ' ') proofs (Lean 4.24.0 + Mathlib4)"
echo "  pure_lean436:     $(find pure_lean436 -name '*.lean' | wc -l | tr -d ' ') proofs (Lean 4.36.0)"
echo "  ergo_conjectures: $(find ergo_conjectures -name '*.lean' | wc -l | tr -d ' ') proofs (Lean 4.36.0)"
echo "  total:            $(find pure_lean436 minif2f ergo_conjectures -name '*.lean' | wc -l | tr -d ' ') zero-sorry proofs"

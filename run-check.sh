#!/usr/bin/env bash
# Top-level cross-confirmation gate.
# TWO tracks that fail differently: CAS (PARI/GP) and Rocq.
# tests/ compiles the Rocq golden checks after the library.
# Certora, Halmos, and rocq-of-solidity are skipped: this repo has no bytecode.
# Each track skips cleanly when its tool is absent. A present tool that fails exits non-zero.
set -uo pipefail
cd "$(dirname "$0")"

fail=0
echo "===================== CAS (PARI/GP) ====================="
bash cas/run-check.sh || fail=1
echo
echo "===================== Rocq =============================="
bash rocq/run-check.sh || fail=1
echo
echo "===================== Rocq tests ========================"
bash tests/run-check.sh || fail=1
echo
echo "===================== Coverage (generated map) =========="
CHECK=1 bash rocq/gen-coverage.sh || fail=1
echo
echo "===================== Lamport route STATUS =============="
if [[ -x ../formal-verification/tooling/lamport-gate ]]; then
  bash ../formal-verification/tooling/lamport-gate --root . || fail=1
else
  echo "lamport-gate: harness tooling not found — SKIP"
fi

echo
if [[ $fail -eq 0 ]]; then
  echo "defi-proofs: all present tracks OK"
else
  echo "defi-proofs: a track FAILED" >&2
  exit 1
fi

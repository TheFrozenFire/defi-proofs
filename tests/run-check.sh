#!/usr/bin/env bash
# Compile the test theory. The library is already built by rocq/run-check.sh.
# Same Rocq as that build: opam switch rocq-lsp, rocq compile.
set -uo pipefail
cd "$(dirname "$0")"

if ! grep -qE '\.v$' _CoqProject; then
  echo "tests: no .v files in _CoqProject yet"
  exit 0
fi

if [[ -n "${COQC:-}" ]]; then
  read -r -a RC <<< "$COQC"
  TOOL_DESC="\$COQC override: $COQC"
elif opam switch list --short 2>/dev/null | grep -qx 'rocq-lsp' \
     && opam exec --switch=rocq-lsp -- sh -c 'command -v rocq >/dev/null 2>&1'; then
  RC=(opam exec --switch=rocq-lsp -- rocq compile)
  TOOL_DESC="opam rocq-lsp switch (rocq compile)"
elif command -v rocq >/dev/null 2>&1; then
  RC=(rocq compile)
  TOOL_DESC="rocq compile (PATH)"
else
  echo "tests: no rocq toolchain found — SKIP"
  exit 0
fi
echo "[tests] toolchain: $TOOL_DESC"

flags=(-R . DeFiProofsTests -R ../rocq DeFiProofs -R ../../rocq-proofs RocqProofs -native-compiler no)
fail=0
while IFS= read -r f; do
  printf '[tests] %s\n' "$f"
  if ! "${RC[@]}" "${flags[@]}" "$f" >/tmp/defi_tests.log 2>&1; then
    echo "  FAIL: $f" >&2
    cat /tmp/defi_tests.log >&2
    fail=1
    break
  fi
done < <(grep -E '\.v$' _CoqProject)

if [[ $fail -eq 0 ]]; then echo "tests: compiled"; else exit 1; fi

#!/usr/bin/env bash
# Compile this tree with the same Rocq the interactive server uses.
# No .v files yet: exit 0 without touching the toolchain.
set -uo pipefail
cd "$(dirname "$0")"

if ! grep -qE '\.v$' _CoqProject; then
  echo "rocq: no .v files in _CoqProject yet"
  exit 0
fi

# --- Toolchain selection -----------------------------------------------------------------------
# There is ONE local Rocq toolchain: the opam `rocq-lsp` switch, the SAME one that
# rocq-mcp/pet uses. Building here produces the .vo that pet loads.
#
# The rocq-lsp switch ships `rocq` but NOT its own `coqc`, so a bare `coqc` (even under
# `opam exec`) can resolve to another binary and clobber pet's .vo. Invoke `rocq compile`.
#   1. $COQC set explicitly            -> honor it (word-split)
#   2. opam `rocq-lsp` switch present  -> `opam exec --switch=rocq-lsp -- rocq compile`
#   3. `rocq` on PATH                  -> `rocq compile`
#   4. `coqc` on PATH                  -> `coqc` (last resort)
#   5. none                            -> SKIP (exit 0)
if [[ -n "${COQC:-}" ]]; then
  read -r -a RC <<< "$COQC"
  TOOL_DESC="\$COQC override: $COQC"
elif opam switch list --short 2>/dev/null | grep -qx 'rocq-lsp' \
     && opam exec --switch=rocq-lsp -- sh -c 'command -v rocq >/dev/null 2>&1'; then
  RC=(opam exec --switch=rocq-lsp -- rocq compile)
  TOOL_DESC="opam rocq-lsp switch (rocq compile) — matches rocq-mcp/pet"
elif command -v rocq >/dev/null 2>&1; then
  RC=(rocq compile)
  TOOL_DESC="rocq compile (PATH)"
elif command -v coqc >/dev/null 2>&1; then
  RC=(coqc)
  TOOL_DESC="coqc (PATH) — WARNING: a foreign coqc can clobber pet's .vo"
else
  echo "rocq: no rocq/coqc toolchain found — SKIP"; exit 0
fi
echo "[rocq] toolchain: $TOOL_DESC"

DEP="../../rocq-proofs"
if [[ ! -d "$DEP" ]]; then
  echo "rocq: dependency $DEP not found — clone TheFrozenFire/rocq-proofs beside this repo — SKIP"
  exit 0
fi

fail=0
echo "[rocq] building RocqProofs dependency"
while IFS= read -r f; do
  if ! "${RC[@]}" -R "$DEP" RocqProofs -native-compiler no "$DEP/$f" >/tmp/defi_dep.log 2>&1; then
    echo "  FAIL (dep): $f" >&2; cat /tmp/defi_dep.log >&2; fail=1; break
  fi
done < <(grep -E '\.v$' "$DEP/_CoqProject")

if [[ $fail -eq 0 ]]; then
  while IFS= read -r f; do
    printf '[rocq] %s\n' "$f"
    if ! "${RC[@]}" -R . DeFiProofs -R "$DEP" RocqProofs -native-compiler no "$f" >/tmp/defi.log 2>&1; then
      echo "  FAIL: $f" >&2; cat /tmp/defi.log >&2; fail=1; break
    fi
  done < <(grep -E '\.v$' _CoqProject)
fi

if [[ $fail -eq 0 ]]; then echo "rocq: compiled"; else exit 1; fi

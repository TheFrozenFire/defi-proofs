#!/usr/bin/env bash
set -uo pipefail
cd "$(dirname "$0")"
shopt -s nullglob
witnesses=( [0-9][0-9]_*.gp [0-9][0-9][0-9]_*.gp )
if [[ ${#witnesses[@]} -eq 0 ]]; then
  echo "cas: no witnesses registered yet"
  exit 0
fi
# gp -q exits 0 even on error() on this build. The harness gate inspects output.
GATE="$(cd .. && pwd)/../formal-verification/tooling/cas-gate.sh"
if [[ ! -f "$GATE" ]]; then
  echo "cas: harness cas-gate.sh not found — SKIP"
  exit 0
fi
# shellcheck disable=SC1090
source "$GATE"
cas_gate "${witnesses[@]}"

#!/bin/sh
# One command for a clean checkout. No local source files are modified.
set -eu
cd "$(dirname "$0")/.."
case "$#:${1:-}" in
  0:|1:--fresh) ;;
  *) echo "usage: sh scripts/verify.sh [--fresh]" >&2; exit 2 ;;
esac
if ! command -v lake >/dev/null 2>&1 && [ -f "$HOME/.elan/env" ]; then
  . "$HOME/.elan/env"
fi
command -v lake >/dev/null 2>&1 || {
  echo "Install elan (https://github.com/leanprover/elan) and put lake on PATH." >&2
  exit 1
}

echo "Checking the distributed files against SHA256SUMS..."
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum --check SHA256SUMS >/dev/null || {
    sha256sum --check SHA256SUMS | grep -v ': OK$' >&2 || true
    exit 1
  }
elif command -v shasum >/dev/null 2>&1; then
  shasum -a 256 -c SHA256SUMS >/dev/null || {
    shasum -a 256 -c SHA256SUMS | grep -v ': OK$' >&2 || true
    exit 1
  }
else
  echo "Install sha256sum or shasum to check this checkout." >&2
  exit 1
fi

if [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Init.olean ]; then
  echo "Fetching the pinned dependencies and mathlib cache..."
  lake exe cache get PCF PCF.Projection LCMA
fi
echo "Building the libraries and checking theorem statements and proof dependencies..."
sh scripts/check-main.sh "$@"
echo "Verified the flow and LCMA results under the explicit hypotheses in PCF/Release.md and LCMA/README.md."
echo "The flow exists for all time. Under properness and the stated comparisons, the same flow converges exponentially in every order."

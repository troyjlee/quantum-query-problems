#!/bin/sh
# Set up the unpushed StockTrading dependency from local Git objects only.
set -eu
cd "$(dirname "$0")/.."
src=${1:-"$HOME/TEX/ADVERSARY/MonoidProduct"}
src=$(cd "$src" && pwd -P)
monoid=1d2b2e2bf4aaeb05c2104a3681fc5998df5c6d7e
tcs=55d7c9c11ee4240328a71b1ab43d66f27a976da6
dest=.lake/private-deps/MonoidProduct
tcs_src="$src/.lake/packages/TCSFormalizations"
tcs_dest=.lake/packages/TCSFormalizations
mkdir -p .lake/private-deps .lake/packages

ensure_checkout () {
    if [ ! -e "$1" ]; then
        git clone --quiet --no-checkout -- "$2" "$1"
        git -C "$1" checkout --quiet --detach "$3"
    fi
    if [ "$(git -C "$1" rev-parse HEAD)" != "$3" ]; then
        echo "Unexpected checkout at $1; expected $3" >&2
        exit 1
    fi
    if [ -n "$(git -C "$1" status --porcelain)" ]; then
        echo "Expected a clean checkout at $1" >&2
        exit 1
    fi
}

ensure_checkout "$dest" "$src" "$monoid"
ensure_checkout "$tcs_dest" "$tcs_src" "$tcs"
git -C "$tcs_dest" remote set-url origin https://github.com/troyjlee/tcs-formalizations

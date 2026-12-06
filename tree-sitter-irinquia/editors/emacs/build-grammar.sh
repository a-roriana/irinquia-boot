#!/usr/bin/env bash
# Compile the tree-sitter-irinquia shared library for Emacs 29+ (`treesit`).
#
# Default output: ./tree-sitter/ next to this script — irinquia-ts-mode.el adds
# that directory to `treesit-extra-load-path`, so no further setup is needed.
# Usage: build-grammar.sh [OUT_DIR]   (e.g. ~/.emacs.d/tree-sitter)
# Env:   CC=compiler (default: cc)
set -euo pipefail

HERE=$(cd "$(dirname "$0")" && pwd)
SRC_DIR=$(cd "$HERE/../../src" && pwd)
OUT_DIR=${1:-"$HERE/tree-sitter"}
CC=${CC:-cc}

mkdir -p "$OUT_DIR"
case "$(uname -s)" in
  Darwin) EXT=dylib ;;
  MINGW*|MSYS*|CYGWIN*) EXT=dll ;;
  *)      EXT=so ;;
esac

# parser.c plus an external scanner, if the grammar ever grows one
SOURCES=("$SRC_DIR"/*.c)

"$CC" -shared -fPIC -O2 -I"$SRC_DIR" "${SOURCES[@]}" -o "$OUT_DIR/libtree-sitter-irinquia.$EXT"
echo "wrote $OUT_DIR/libtree-sitter-irinquia.$EXT"

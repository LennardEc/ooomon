#!/bin/sh
# Build the ooomon reference binary from the Isabelle-exported core.
# Prerequisites: opam packages zarith and stdlib-shims.
set -e
cd "$(dirname "$0")"
cp ../OOOMon/generated/OOOMonitor.Export/code/ooomon.ocaml ooomon.ml
ocamlfind ocamlopt -package zarith,stdlib-shims -linkpkg ooomon.ml main.ml -o ooomon
echo "built: $(pwd)/ooomon"

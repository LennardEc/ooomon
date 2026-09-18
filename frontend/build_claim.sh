#!/bin/sh
# Build the claimmon binary from the Isabelle-exported claim network.
# The core materialises at Progress/generated/Progress.ClaimExport/code/ on
# every `isabelle build -e -d Progress Progress`.
# Prerequisites: opam packages zarith and stdlib-shims.
set -e
cd "$(dirname "$0")"
cp ../Progress/generated/Progress.ClaimExport/code/timelymon_claim.ocaml claimcore.ml
ocamlfind ocamlopt -package zarith,stdlib-shims -linkpkg -w -a -alert -all \
  claimcore.ml claim_main.ml -o claimmon
echo "built: $(pwd)/claimmon"

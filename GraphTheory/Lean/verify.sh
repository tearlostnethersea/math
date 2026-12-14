#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build Wall
lake env lean VerifyTypes.lean
# The macOS checker may crash when replaying several sibling modules concurrently.
for module in Common Spine Marks Slots C242 C302 Results; do
  lake env leanchecker -v "Wall.$module"
done
lake env leanexport Wall -- Wall.result242 Wall.result302 Wall.repair302 Wall.C302.refutation | \
  "$(lean --print-prefix)/bin/nanoda_bin" nanoda.json

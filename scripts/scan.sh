#!/bin/sh
# Scan the main tree for the escape hatches of spec 09.2: sorry, admit, a new axiom, native_decide, implemented_by and @[extern]. The scan includes the archive in Archive/ and the package in base/. Singularity/WIP is not scanned, because it is not imported by Singularity.lean. The script prints each hit and exits with code 1 when it finds one.
# The script also rejects a bare `import Mathlib`: each file imports the Mathlib modules it uses, since the whole of Mathlib slows the build and brings instances and names that clash with the ones a file means.
set -eu
hits=$(grep -rnE '\bsorry\b|\badmit\b|^[[:space:]]*(private |protected )?axiom |native_decide|implemented_by|@\[extern' Singularity Singularity.lean Archive base/SingularityBase base/SingularityBase.lean --include='*.lean' | grep -v '^Singularity/WIP/' | grep -vE ':[0-9]+:[[:space:]]*(--|/-|\*)' || true)
if [ -n "$hits" ]; then
  echo "$hits"
  echo "the main tree has an escape hatch; move the proof to Singularity/WIP"
  exit 1
fi
bare=$(grep -rnE '^import[[:space:]]+Mathlib[[:space:]]*$' Singularity Singularity.lean Archive base/SingularityBase base/SingularityBase.lean --include='*.lean' | grep -v '^Singularity/WIP/' || true)
if [ -n "$bare" ]; then
  echo "$bare"
  echo "a file imports all of Mathlib; import the Mathlib modules it uses (#min_imports lists them)"
  exit 1
fi
echo "the main tree has no escape hatch and no bare import Mathlib"

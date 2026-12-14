/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity

/-!
# The archive

This file is the root of the library `SingularityArchive`, which is not a default target. It imports the umbrella `Singularity`, so `lake build SingularityArchive` builds the main line and all the code outside it: the folders that moved to `Archive/Singularity`, and the older folders of `Singularity` that stay in place for now. The CI builds it once a week and on demand, not on each pull request.

A moved file keeps its module name, so `Archive/Singularity/Curves/Affine.lean` is the module `Singularity.Curves.Affine`, and no import changes when a folder moves. The list of moved folders is in `lakefile.toml` and in `docs/layout.md`.
-/

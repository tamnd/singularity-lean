/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Basic
import Singularity.Patching.PL
import Singularity.Patching.Saturated
import Singularity.Patching.Elementary
import Singularity.Patching.Cutoff
import Singularity.Patching.Collar
import Singularity.Patching.Glue
import Singularity.Patching.Slice
import Singularity.Patching.Four
import Singularity.Patching.HypersurfaceJoin
import Singularity.Patching.PointFilling
import Singularity.Patching.SphereFilling
import Singularity.Patching.Global
import Singularity.Patching.Main

/-!
# The abstract patching theorem

This folder formalizes Chapter 10 of Volume 10 of the handbook, the abstract patching theorem, over a patching system on compact Hausdorff spaces. The statement is `Singularity.Patching.AbstractPatchingTheorem` in `Singularity.Statements.Patching`.

## Main results

* `Patching.exists_pos_sublevel_subset`, `PatchingSystem.eq_empty_of_indepLevels_ge`, `PatchingSystem.exists_level_indep`, `PatchingSystem.exists_indep_values`, `PatchingSystem.exists_bump`: Lemma 10.3.1.
* `PatchingSystem.exists_cutoff`: Lemma 10.3.2.
* `PatchingSystem.exists_collar`, `PatchingSystem.exists_collarFn`: Lemma 10.3.4.
* `PatchingSystem.glue_interior`, `PatchingSystem.glue_collar`: Lemma 10.3.5.
* `PatchingSystem.slice_one`, `PatchingSystem.slice`, `PatchingSystem.slice_interior`: Lemma 10.3.6.
* `PatchingSystem.hypersurfaceJoin_of_sphereFilling`, `Patching.hypersurfaceJoinOfSphereFilling`: Proposition 10.4.2.
* `PatchingSystem.sphereFilling_of_pointFilling`, `Patching.sphereFillingOfPointFilling`: Proposition 10.4.3.
* `PatchingSystem.pointFilling`, `Patching.pointFillingHolds`: Proposition 10.4.4.
* `PatchingSystem.globalModels_of_hypersurfaceJoin`: Proposition 10.4.5.
* `Patching.abstractPatchingTheorem_of_steps`: Theorem 10.2.1, from the statements of Propositions 10.4.2, 10.4.3 and 10.4.4.
-/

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
import Singularity.Patching.FibreCharts
import Singularity.Patching.Four
import Singularity.Patching.HypersurfaceJoin
import Singularity.Patching.PointFilling
import Singularity.Patching.SphereFilling
import Singularity.Patching.Global
import Singularity.Patching.Main
import Singularity.Patching.RankOne
import Singularity.Patching.Examples

/-!
# The abstract patching theorem

This folder formalizes Chapter 10 of Volume 10 of the handbook, the abstract patching theorem, over a patching system on compact Hausdorff spaces. The statement is `Singularity.Patching.AbstractPatchingTheorem` in `Singularity.Statements.Patching`.

## Main results

* `Patching.exists_pos_sublevel_subset`, `PatchingSystem.eq_empty_of_indepLevels_ge`, `PatchingSystem.exists_level_indep`, `PatchingSystem.exists_indep_values`, `PatchingSystem.exists_bump`: Lemma 10.3.1.
* `PatchingSystem.exists_cutoff`: Lemma 10.3.2.
* `PatchingSystem.exists_collar`, `PatchingSystem.exists_collarFn`: Lemma 10.3.4.
* `PatchingSystem.glue_interior_of`, `PatchingSystem.glue_collar`: Lemma 10.3.5, from P1 alone.
* `PatchingSystem.slice_one`, `PatchingSystem.slice`, `PatchingSystem.slice_interior`: Lemma 10.3.6, from P2 (`PatchingSystem.SliceGluingProperty`) alone.
* `PatchingSystem.exists_levelFibre_subset_interior_vis`: P8 at one point from a model that sees the log function over the level fibre with finitely many coordinates frozen, from P2 and P6.
* `PatchingSystem.hypersurfaceJoin_of_sphereFilling`, `Patching.hypersurfaceJoinOfSphereFilling`: Proposition 10.4.2, from P1 and P2 alone.
* `PatchingSystem.sphereFilling_of_pointFilling`, `Patching.sphereFillingOfPointFilling`: Proposition 10.4.3, from P1, and P7 on `L_{[i+1]}` (`PatchingSystem.FamilyPrincipalizationAt`), alone.
* `PatchingSystem.pointFilling`, `Patching.pointFillingHolds`: Proposition 10.4.4, from P1, P2, P4, P5 and P6 (`PatchingSystem.PointFillingHypotheses`) alone.
* `PatchingSystem.globalModels_of_hypersurfaceJoin`: Proposition 10.4.5.
* `Patching.abstractPatchingTheorem`: Theorem 10.2.1, the abstract patching theorem.
* `Patching.exists_visible_univ`: Corollary 10.2.2.
* `Patching.rankOne_patching`, `Patching.exists_visible_univ_of_rankOne`: Proposition 10.2.4, the case `D = 1` from P1, P3, P7 on `L_∅` and P8 alone.
* `Examples.nonCompact`: Example 10.5.1, compactness is needed.
* `Examples.chartsNearFibres_needed`: Example 10.5.2, P8 is needed.
* `Examples.gluing_needed`: Example 10.5.3, P1 is needed.
-/

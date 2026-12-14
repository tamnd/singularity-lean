/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.DualComplexSkeleton
import Singularity.Link.RetractionContinuous
import Singularity.Link.RetractionFibre
import Singularity.Link.SkeletonCover
import Singularity.Link.SncLink

/-!
# Proof of Theorem 7.5.3

This file proves Theorem 7.5.3 of Volume 10 (`Singularity.SncLinkTheorem`), the structure of the link of an snc pair `(X, π)` with `X` separated and of finite type over a field. The scheme `X` is Noetherian, and each part is proved in its own file:

* the cells are closed embeddings (`Singularity.LinkPoint.exists_isClosedEmbedding_stratumSimplex`);
* each point of the skeleton is in exactly one open cell (`Singularity.LinkPoint.existsUnique_of_mem_skeleton`), the skeleton is closed (`Singularity.LinkPoint.isClosed_skeleton`), and it is homeomorphic to the dual complex (`Singularity.LinkPoint.exists_homeomorph_dualComplex`);
* the retraction exists (`Singularity.LinkPoint.exists_isRetraction`), is continuous (`Singularity.LinkPoint.continuous_of_isRetraction`) and is the identity on the skeleton (`Singularity.LinkPoint.IsRetraction.eq_of_mem_skeleton`);
* it increases seminorms (`Singularity.LinkPoint.IsRetraction.exists_specializes_le`, `Singularity.LinkPoint.IsRetraction.idealNorm_le`), with equality on the components of the boundary (`Singularity.LinkPoint.IsRetraction.componentWeight_eq`);
* its fibre over a monomial point with rationally independent weights at a closed stratum is a point (`Singularity.LinkPoint.IsRetraction.eq_of_linearIndependent`).

## Main results

* `Singularity.sncLinkTheorem`: Theorem 7.5.3.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Singularity

/-- Theorem 7.5.3 (links of snc pairs): for an snc pair `(X, π)` with `X` separated and of finite type over a field, the cells are closed embeddings of the simplices, the open cells partition the skeleton, which is closed and homeomorphic to the dual complex, and the retraction onto the skeleton exists, is continuous, is the identity on the skeleton, increases the seminorms with equality on the components of the boundary, and has one point fibres over the monomial points with rationally independent weights at closed strata. -/
theorem sncLinkTheorem : SncLinkTheorem.{u} := by
  intro k _ X f _ _ _ π hπ
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  choose r hr using fun w => LinkPoint.exists_isRetraction f hπ w
  refine ⟨fun η T z hη hz => LinkPoint.exists_isClosedEmbedding_stratumSimplex f hπ hη hz,
    fun u hu => LinkPoint.existsUnique_of_mem_skeleton f hπ hu, LinkPoint.isClosed_skeleton f hπ,
    LinkPoint.exists_homeomorph_dualComplex f hπ, r, hr, LinkPoint.continuous_of_isRetraction f hπ hr,
    fun u hu => (hr u).eq_of_mem_skeleton f hπ hu, fun w => (hr w).exists_specializes_le f hπ,
    fun w J => (hr w).idealNorm_le f hπ J, fun w Z hZ => (hr w).componentWeight_eq f hπ hZ,
    fun x T z hx hxc hz α hα hlin u w hu => ⟨fun hwu => ?_, fun hwu => ?_⟩⟩
  · have h := hr w
    rw [hwu] at h
    exact h.eq_of_linearIndependent f hπ hx hxc hz hα hlin hu
  · subst hwu
    exact (hr w).eq_of_mem_skeleton f hπ ⟨x, hx, T, z, hz, α, hα, hu⟩

end Singularity

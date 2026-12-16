/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Reduction.StrongResolution
import Singularity.Scheme.RegularLocus

/-!
# Resolution by one blowup

Corollary 8.1.6 of Volume 10 of the handbook, in the form of the book. Assume `OB_n(k)`, the assertion of Definition 8.1.3 that every pair over `k` of dimension at most `n` has a strong resolution. Let `X` be a variety over `k` with `dim X ≤ n`. Then the singular locus `Sing X` is closed and nowhere dense, and there is an ideal sheaf `J` with support exactly `Sing X` whose blowup `σ` is a resolution of `X`, an isomorphism over `X ∖ Sing X`, with `σ⁻¹(Sing X)` an snc divisor.

## The proof

The regular locus of `X` is open (`regularLocus_isOpen_of_field`), so `Sing X` is closed, and it has empty interior since `X` is reduced (`interior_compl_regularLocus_of_isReduced`). So `(X, Sing X)` is a pair, with the vanishing ideal of `Sing X` as boundary. A strong resolution `J` of it has `V(J) ⊆ Sing X` by condition (a) and `Sing X ⊆ V(J)` by Proposition 8.1.4(3). Then `σ` is a strong resolution of `X` in the sense of `IsStrongResolution`, which contains the isomorphism over `X ∖ V(J)` and the snc condition, and it is a resolution (`IsStrongResolution.isResolution`).

## Main results

* `Singularity.interior_compl_regularLocus_of_isReduced`: the singular locus of a reduced scheme has empty interior.
* `Singularity.OneBlowupInDim.exists_resolution`: Corollary 8.1.6.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry Topology

universe u

namespace Singularity

/-- The singular locus of a reduced scheme has empty interior. A nonempty open set contains a point `x`, and with it the generic point of an irreducible component through `x`. The local ring at that generic point is a field, since the scheme is reduced, so it is regular. -/
theorem interior_compl_regularLocus_of_isReduced (X : Scheme.{u}) [IsReduced X] :
    interior (regularLocus X)ᶜ = ∅ := by
  by_contra h
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr h
  obtain ⟨Z, hZ, hxZ⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible {x} isIrreducible_singleton
  have hgen : closure {hZ.1.genericPoint} = Z := by
    have := hZ.1.isGenericPoint_genericPoint_closure
    rwa [(isClosed_of_mem_irreducibleComponents Z hZ).closure_eq] at this
  have hspec : hZ.1.genericPoint ⤳ x :=
    specializes_iff_mem_closure.2 (by rw [hgen]; exact hxZ (Set.mem_singleton x))
  have hη := hspec.mem_open isOpen_interior hx
  have hfield := isField_stalk_of_closure_mem_irreducibleComponents X _ (by rw [hgen]; exact hZ)
  have : IsRegularLocalRing (X.presheaf.stalk hZ.1.genericPoint) := by
    let := hfield.toField
    infer_instance
  exact interior_subset hη this

/-- **Corollary 8.1.6, resolution by one blowup.** Assume `OB_n(k)`. Let `X` be a variety over `k` with `dim X ≤ n`. Then `Sing X` is closed with empty interior, and there is an ideal sheaf `J` with support `Sing X` such that the blowup `π` along `J` is a strong resolution of `X` (an isomorphism over `X ∖ Sing X`, with `π⁻¹(Sing X)` an snc divisor) and a resolution of `X`. -/
theorem OneBlowupInDim.exists_resolution {n : ℕ} {k : Type u} [Field k]
    (h : OneBlowupInDim.{u} n k) (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IsVariety X f]
    (hX : topologicalKrullDim X ≤ n) :
    IsClosed (regularLocus X)ᶜ ∧ interior (regularLocus X)ᶜ = ∅ ∧
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (J : X.IdealSheafData),
        (J.support : Set X) = (regularLocus X)ᶜ ∧ IsStrongResolution π J ∧ IsResolution π := by
  have : LocallyOfFiniteType f := IsVariety.finiteType
  have : IsReduced X := IsVariety.reduced (f := f)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have hclosed := (regularLocus_isOpen_of_field X f).isClosed_compl
  have hint := interior_compl_regularLocus_of_isReduced X
  let Z : TopologicalSpace.Closeds X := ⟨(regularLocus X)ᶜ, hclosed⟩
  have hB : ((Scheme.IdealSheafData.vanishingIdeal Z).support : Set X) = (regularLocus X)ᶜ := by
    simp [Z]
  obtain ⟨W, π, J, hJ⟩ := h X f hX _ hB.ge (by rw [hB]; exact hint)
  have hs := hJ.isStrongResolution hB
  exact ⟨hclosed, hint, W, π, J, (hJ.support_subset.trans hB.le).antisymm
    hJ.compl_regularLocus_subset, hs, hs.isResolution⟩

end Singularity

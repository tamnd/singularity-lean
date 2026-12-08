/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.BoundaryControl
import Singularity.Control.ValidLocus

/-!
# Tubes of closed sets of a normalized blowup

This file proves Lemma 9.4.3 of Volume 10 of the handbook. Let `X` be an integral normal locally Noetherian scheme, `π` an ideal sheaf and `I` admissible for `π`, and let `g : X_I ⟶ X` be a normalized blowup along `I`. It is a model of `(X, π)`, so the tube of a closed set `Z` of `X_I`, the set of points of the link `L(X, π)` whose centre on `X_I` lies in `Z`, is open (Proposition 7.3.8(1)), and it is the set of points with `|I_Z| < 1` on `X_I` for an ideal sheaf `I_Z` with support `Z` (Proposition 7.1.6(4)).

## Main results

* `setOf_liesOver_centre_mem_support_eq`, `isOpen_setOf_liesOver_centre_mem_of_isNormalizedBlowup`, `isOpen_setOf_liesOver_idealNorm_lt_one`: Lemma 9.4.3, the tube of a closed set `Z` of `X_I` is `{w : |I_Z|_w < 1}` and is open.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- Lemma 9.4.3 of Volume 10 of the handbook, the equality: for `g : Z ⟶ X` with `Z` locally Noetherian and an ideal sheaf `K` on `Z`, the tube of the support of `K`, the set of points of `L(X, π)` whose centre on `Z` lies in `V(K)`, is the set of points with `|K| < 1` computed on `Z` (Proposition 7.1.6(4)). -/
theorem setOf_liesOver_centre_mem_support_eq {Z : Scheme.{u}} [IsLocallyNoetherian Z] (g : Z ⟶ X)
    (K : Z.IdealSheafData) :
    {w : LinkPoint X π | ∃ v : BethPoint Z, v.LiesOver g w.toBethPoint ∧ v.centre ∈ K.support} =
      {w | ∃ v : BethPoint Z, v.LiesOver g w.toBethPoint ∧ v.idealNorm K < 1} := by
  ext w
  simp only [Set.mem_ofPred_eq, BethPoint.idealNorm_lt_one_iff]

/-- Lemma 9.4.3 of Volume 10 of the handbook, the openness: the tube of a closed set `F` of a normalized blowup `X_I` along an admissible `I` is open in `L(X, π)`, for `X` an integral quasi-compact locally Noetherian scheme with integrally closed local rings. The normalized blowup is proper and an isomorphism off `V(I) ⊆ V(π)`, so it is a model and Proposition 7.3.8(1) applies (`LinkPoint.isOpen_setOf_liesOver_centre_mem`). -/
theorem isOpen_setOf_liesOver_centre_mem_of_isNormalizedBlowup [IsIntegral X]
    [IsLocallyNoetherian X] [CompactSpace X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {I : X.IdealSheafData} (hI : IsAdmissible π I) {Z : Scheme.{u}} {g : Z ⟶ X}
    (hg : IsNormalizedBlowup g I) {F : Set Z} (hF : IsClosed F) :
    IsOpen {w : LinkPoint X π | ∃ v : BethPoint Z, v.LiesOver g w.toBethPoint ∧ v.centre ∈ F} := by
  have := hg.isProper
  have := hg.isLocallyNoetherian
  have := hg.isIso_restrict_supportCompl hX
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have hsub : (π.support : Set X)ᶜ ⊆ supportCompl I := fun x hx hxI => hx (hI hxI)
  exact LinkPoint.isOpen_setOf_liesOver_centre_mem g hsub hF

/-- Lemma 9.4.3 of Volume 10 of the handbook: for a normalized blowup `X_I` along an admissible `I` and an ideal sheaf `I_Z` on `X_I`, the set `{w : |I_Z|_w < 1}` of points of `L(X, π)`, with `|I_Z|_w` computed on `X_I`, is the tube of `Z = V(I_Z)` (`setOf_liesOver_centre_mem_support_eq`), so it is open. -/
theorem isOpen_setOf_liesOver_idealNorm_lt_one [IsIntegral X] [IsLocallyNoetherian X]
    [CompactSpace X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {I : X.IdealSheafData} (hI : IsAdmissible π I) {Z : Scheme.{u}} {g : Z ⟶ X}
    (hg : IsNormalizedBlowup g I) (K : Z.IdealSheafData) :
    IsOpen {w : LinkPoint X π | ∃ v : BethPoint Z, v.LiesOver g w.toBethPoint ∧
      v.idealNorm K < 1} := by
  have := hg.isLocallyNoetherian
  rw [← setOf_liesOver_centre_mem_support_eq]
  exact isOpen_setOf_liesOver_centre_mem_of_isNormalizedBlowup hX hI hg K.support.isClosed

end Singularity

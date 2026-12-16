/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckFiniteTop

/-!
# Quotient coordinates of the kind `inv` at the last level

This file is part of item F24 of the plan for Statement F (issue #1434). At the level `j = n` the variables and the base map are quotient coordinates of the kind `inv` (`Singularity.Model.PowerSeriesModel.isQuotientCoordinates_inv_of_eq`).

At `j = n` there are no fibre variables, and two points of the open unit polydisc with the same fibre norms are equal (`Singularity.Model.PowerSeriesModel.eq_of_hasSameFibreNorms`). So the relation of the kind `inv` is equality, the relation of the kind `top`, and the quotient coordinates of the kind `top` (`Singularity.Model.PowerSeriesModel.isQuotientCoordinates_top`) are also of the kind `inv`. Over a big extension the same holds for the base change, since a big extension is spherically complete. A large field is spherically complete, so the case `j = n` of the input `Singularity.Model.InvLevelOfDeckFinite` holds, and the input reduces to its case `j < n`.

## Main results

* `Singularity.Model.PowerSeriesModel.quotientRel_inv_iff_top_of_eq`: at `j = n` the relation of the kind `inv` is the relation of the kind `top`.
* `Singularity.Model.PowerSeriesModel.isQuotientCoordinates_inv_of_eq`: at `j = n` the variables and the base map are quotient coordinates of the kind `inv`.
* `Singularity.Model.PowerSeriesModel.hasQuotientCoordinates_inv_of_eq`: at `j = n`, over a large field, the model has quotient coordinates of the kind `inv`.
* `Singularity.Model.InvLevelOfDeckFiniteLt`: the case `j < n` of the input `Singularity.Model.InvLevelOfDeckFinite` (item F24).
* `Singularity.Model.invLevelOfDeckFinite_of_lt`: the input `Singularity.Model.InvLevelOfDeckFinite` (item F24) follows from its case `j < n`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}

/-- At `j = n`, over a spherically complete field, two points of the open unit polydisc have the same fibre norms exactly when they are equal. -/
theorem quotientRel_inv_iff_top_of_eq [Fact p.Prime] (S : PowerSeriesModel p w η t j)
    (hj : j ≤ n) (hjn : j = n) (hsc : IsSphericallyComplete w) {a a' : Fin j → P} :
    S.QuotientRel hj .inv a a' ↔ S.QuotientRel hj .top a a' :=
  ⟨fun h => ⟨h.1.1.1, S.eq_of_hasSameFibreNorms hj hjn hsc h.1⟩, quotientRel_mono.1⟩

/-- **Quotient coordinates of the kind `inv` at the last level** (part of item F24). At `j = n`, over a spherically complete field, the variables and the base map are quotient coordinates of the kind `inv`. -/
theorem isQuotientCoordinates_inv_of_eq [Fact p.Prime] (S : PowerSeriesModel p w η t j)
    (hj : j ≤ n) (hjn : j = n) (hsc : IsSphericallyComplete w) :
    S.IsQuotientCoordinates hj .inv X (S.baseMap hj) :=
  have h := S.isQuotientCoordinates_top hj
  { h with
    separates := fun a a' ha ha' =>
      (h.separates a a' ha ha').trans (S.quotientRel_inv_iff_top_of_eq hj hjn hsc).symm
    separates_baseChange := fun E S' hS a a' ha ha' =>
      (h.separates_baseChange E S' hS a a' ha ha').trans
        (S'.quotientRel_inv_iff_top_of_eq hj hjn E.isLarge.isSphericallyComplete).symm }

/-- At `j = n`, over a large field, the model has quotient coordinates of the kind `inv`. -/
theorem hasQuotientCoordinates_inv_of_eq [Fact p.Prime] (S : PowerSeriesModel p w η t j)
    (hj : j ≤ n) (hjn : j = n) (hL : IsLargeValuedField k w) : S.HasQuotientCoordinates hj .inv :=
  ⟨X, S.baseMap hj, S.isQuotientCoordinates_inv_of_eq hj hjn hL.isSphericallyComplete⟩

end PowerSeriesModel

section Lt

variable (k : Type u) [Field k] (p : ℕ)

/-- **Levels of the kind `inv` below the last level** (the case `j < n` of item F24). The input
`InvLevelOfDeckFinite` with the extra hypothesis `j < n`: this is what is left of item F24 once the
case `j = n` is settled. -/
def InvLevelOfDeckFiniteLt : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), j < n → StateFrame k p v t s → s ≤ j →
    s < n → ∀ (P : Type u) [Field P] [Algebra k P] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      IsLargeValuedField k w → (∀ g, w (η g) = v g) →
      ∀ S : PowerSeriesModel p w η t j, S.HasFibreCoordinates → S.DeckProperties hj →
        S.DeckTransformationsFinite hj → HasSeparatingFlow k v ∨ S.HasQuotientCoordinates hj .inv

variable {k p}

/-- **Levels of the kind `inv` at the last level** (part of item F24). The input
`InvLevelOfDeckFinite` follows from its case `j < n`: at `j = n` the model has quotient coordinates
of the kind `inv` over every large field. -/
theorem invLevelOfDeckFinite_of_lt [Fact p.Prime] (h : InvLevelOfDeckFiniteLt k p) :
    InvLevelOfDeckFinite k p := by
  intro _ K _ _ _ v n t s j hj hfr hsj hsn P _ _ w η hL hη S hS hD hfin
  rcases hj.lt_or_eq with hlt | heq
  · exact h K v t s j hj hlt hfr hsj hsn P w η hL hη S hS hD hfin
  · exact Or.inr (S.hasQuotientCoordinates_inv_of_eq hj heq hL)

end Lt

end Model

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.DeckFiniteTop

/-!
# Quotient coordinates of the kind `inv` at the last level

This file is part of item F24 of the plan for Statement F (issue #1434). At the level `j = n` the variables and the base map are quotient coordinates of the kind `inv` (`Singularity.Model.PowerSeriesModel.isQuotientCoordinates_inv_of_eq`).

At `j = n` there are no fibre variables, and two points of the open unit polydisc with the same fibre norms are equal (`Singularity.Model.PowerSeriesModel.eq_of_hasSameFibreNorms`). So the relation of the kind `inv` is equality, the relation of the kind `top`, and the quotient coordinates of the kind `top` (`Singularity.Model.PowerSeriesModel.isQuotientCoordinates_top`) are also of the kind `inv`. Over a big extension the same holds for the base change, since a big extension is spherically complete.

## Main results

* `Singularity.Model.PowerSeriesModel.quotientRel_inv_iff_top_of_eq`: at `j = n` the relation of the kind `inv` is the relation of the kind `top`.
* `Singularity.Model.PowerSeriesModel.isQuotientCoordinates_inv_of_eq`: at `j = n` the variables and the base map are quotient coordinates of the kind `inv`.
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
  ⟨fun h => ⟨h.1.1, S.eq_of_hasSameFibreNorms hj hjn hsc h⟩, quotientRel_mono.1⟩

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

end PowerSeriesModel

end Model

end Singularity

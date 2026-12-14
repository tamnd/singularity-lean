/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange

/-!
# The deck properties at level zero

This file is part of item F23 of the plan for Statement F (issue #1434). A power series model at level `0` has the deck properties (`Singularity.Model.PowerSeriesModel.deckProperties_zero`).

At level `0` there are no base variables. A family of `0` series in `0` variables and a point of the `0` dimensional polydisc are both unique, so the only family is the identity family `X`, which is a deck transformation (`Singularity.Model.PowerSeriesModel.isDeckTransformation_X`), and every point is the origin. Every field of the deck properties follows.

* Existence and uniqueness: the identity family relates every point to itself, and it is the only family.
* Fibre norms: a deck transformation fixes every point, and a point has the same fibre norms as itself.
* Displacement: the displacement norm is a supremum over the empty index set, so it is `0`.
* Homogeneity: the identity automorphism of the big extension and the identity family conjugate the base map and every set of families to themselves.
* Base change: the identity family of the base change is the image of the identity family of the model.

## Main results

* `Singularity.Model.PowerSeriesModel.isDeckTransformation_of_level_zero`: at level `0` every family is a deck transformation.
* `Singularity.Model.PowerSeriesModel.deckProperties_zero`: a model at level `0` has the deck properties.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K}

/-- At level `0` every family of series is a deck transformation: it is the identity family. -/
theorem isDeckTransformation_of_level_zero (S : PowerSeriesModel p w η t 0) (hj : 0 ≤ n)
    (δ : Fin 0 → MvPowerSeries (Fin 0) P) : S.IsDeckTransformation hj δ := by
  rw [Subsingleton.elim δ fun m => X m]
  exact isDeckTransformation_X S hj

/-- **The deck properties at level zero** (part of item F23). A power series model at level `0` has the deck properties: the only family of series is the identity family, and the only point is the origin. -/
theorem deckProperties_zero (S : PowerSeriesModel p w η t 0) (hj : 0 ≤ n) :
    S.DeckProperties hj where
  existsUnique _ _ _ :=
    ⟨fun m => X m, ⟨isDeckTransformation_X S hj, Subsingleton.elim _ _⟩,
      fun _ _ => Subsingleton.elim _ _⟩
  hasSameFibreNorms δ _ a ha := by
    have e : (fun m => valueAt w a (δ m)) = a := Subsingleton.elim _ _
    rw [e]
    exact hasSameFibreNorms_refl ha
  compFamily _ _ _ _ := isDeckTransformation_of_level_zero S hj _
  displacementNorm_lt _ _ := by
    rw [displacementNorm, Real.iSup_of_isEmpty]
    exact zero_lt_one
  finite _ _ := Set.subsingleton_of_subsingleton.finite
  isHomogeneousEverywhere _ E _ _ :=
    ⟨RingEquiv.refl E.Q, X, fun m => m.elim0, fun _ => rfl, isUnitPolydiscAutomorphism_X E.val,
      fun m => m.elim0, fun δ hδ => ⟨δ, hδ, fun m => m.elim0⟩,
      fun δ hδ => ⟨δ, hδ, fun m => m.elim0⟩⟩
  baseChange E S' _ := by
    refine ⟨fun δ' => ⟨fun _ => ⟨fun m => X m, isDeckTransformation_X S hj,
      Subsingleton.elim _ _⟩, fun _ => isDeckTransformation_of_level_zero S' hj δ'⟩,
      fun a a' => ⟨fun h => ⟨h.1.1, fun m => X m, ⟨isDeckTransformation_X S' hj,
        Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _⟩, fun h => ?_⟩⟩
    have e : a' = a := Subsingleton.elim _ _
    rw [e]
    exact hasSameFibreNorms_refl h.1

end PowerSeriesModel

end Model

end Singularity

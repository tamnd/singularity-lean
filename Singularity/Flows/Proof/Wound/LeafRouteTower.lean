/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FibreTower
import Singularity.Flows.Proof.Wound.LeafRoute

/-!
# The leaf route with fibres extended to the field

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
The extension of fibres from the model field to the field, `FibreExtendsToField`, is proved as
`Singularity.Model.fibreExtendsToField` without hypotheses. Each theorem here is a theorem of
`LeafAssembly` or `LeafRoute` with that input supplied, so it is no longer a hypothesis.

## Main results

* `Singularity.Model.exists_carriedFibre_tower` and
  `Singularity.Model.exists_carriedFibre_of_leafDisc_tower`: the carried leaf fibre.
* `Singularity.Model.existsFibreSystem_of_leafFibre_tower`,
  `Singularity.Model.existsFibreSystem_of_inputs_tower`,
  `Singularity.Model.existsFibreSystem_of_leafDisc_tower` and
  `Singularity.Model.existsFibreSystem_of_arc_tower`: fibre systems.
* `Singularity.Model.existsUniversalFibre_of_leafFibre_tower` and
  `Singularity.Model.existsUniversalFibre_of_leafDisc_tower`: universal fibres.
* `Singularity.Model.displacementBound_of_leafFibre_tower` and
  `Singularity.Model.displacementBound_of_leafDisc_tower`: the displacement bound (D).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable (k : Type u) [Field k] (p : ℕ)

/-- **The carried leaf fibre, with fibres extended.** From leaf discs, the statements on leaf
fibres and integral displacement on the model: for every line flow there are a separating basis
of `K` over the base field at level `j` and a universal fibre for it that moves `t_j` by at least
`|λ|` at some coefficient. -/
theorem exists_carriedFibre_tower (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hF : ExistsLeafFibre k p)
    (hM : LeafFibreMovesLastBase k p) (hB : LeafFibreFixesBase k p)
    (hU : LeafFibreUniversal k p) (hC : CarriedFibreDisplacement k p) :
    ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
      {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
      ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0)
        (η : K →ₐ[k] P), (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
          Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
            ∃ (y : Fin (n - j) → K) (Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P)
              (e : Fin (n - j) →₀ ℕ), AlgebraicIndependent (baseField k t j) y ∧
              Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K ∧
              IsUniversalFibre w (baseField k t j) η y Ψ ∧
              w L.lam ≤ w (coeff e (Ψ (lastBase t hj) - C (η (lastBase t hj)))) :=
  exists_carriedFibre k p hL hIM (fibreExtendsToField k p) hF hM hB hU hC

/-- **The leaf route, with fibres extended.** Leaf discs, the statements on leaf fibres and
integral displacement on the model give `ExistsFibreSystem`. -/
theorem existsFibreSystem_of_leafFibre_tower (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hF : ExistsLeafFibre k p)
    (hM : LeafFibreMovesLastBase k p) (hB : LeafFibreFixesBase k p)
    (hU : LeafFibreUniversal k p) (hC : CarriedFibreDisplacement k p) :
    ExistsFibreSystem k p :=
  existsFibreSystem_of_leafFibre k p hL hIM (fibreExtendsToField k p) hF hM hB hU hC

/-- **The leaf route from arcs, with fibres extended.** Arcs that force overconvergence, leaf
discs and the statements on leaf fibres give `ExistsFibreSystem`. -/
theorem existsFibreSystem_of_inputs_tower (hArc : ArcOverconvergent k p)
    (hL : ExistsLeafDisc k p) (hF : ExistsLeafFibre k p) (hM : LeafFibreMovesLastBase k p)
    (hB : LeafFibreFixesBase k p) (hU : LeafFibreUniversal k p)
    (hC : CarriedFibreDisplacement k p) : ExistsFibreSystem k p :=
  existsFibreSystem_of_inputs k p hArc hL (fibreExtendsToField k p) hF hM hB hU hC

/-- **Universal fibres by the leaf route, with fibres extended.** Leaf discs, the statements on
leaf fibres and integral displacement on the model give `ExistsUniversalFibre`. -/
theorem existsUniversalFibre_of_leafFibre_tower (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hF : ExistsLeafFibre k p)
    (hM : LeafFibreMovesLastBase k p) (hB : LeafFibreFixesBase k p)
    (hU : LeafFibreUniversal k p) (hC : CarriedFibreDisplacement k p) :
    ExistsUniversalFibre k p :=
  existsUniversalFibre_of_leafFibre k p hL hIM (fibreExtendsToField k p) hF hM hB hU hC

/-- **(D) by the leaf route, with fibres extended.** Leaf discs, the statements on leaf fibres
and integral displacement on the model give `DisplacementBound`. -/
theorem displacementBound_of_leafFibre_tower (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hF : ExistsLeafFibre k p)
    (hM : LeafFibreMovesLastBase k p) (hB : LeafFibreFixesBase k p)
    (hU : LeafFibreUniversal k p) (hC : CarriedFibreDisplacement k p) :
    DisplacementBound k p :=
  displacementBound_of_leafFibre k p hL hIM (fibreExtendsToField k p) hF hM hB hU hC

/-- **The carried leaf fibre from a leaf disc, with fibres extended.** From leaf discs, integral
displacement on the model, `LeafFibreMovesLastBase` and `LeafFibreUniversal`: for every line flow
there are a separating basis of `K` over the base field at level `j` and a universal fibre for it
that moves `t_j` by at least `|λ|` at some coefficient. -/
theorem exists_carriedFibre_of_leafDisc_tower (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hM : LeafFibreMovesLastBase k p)
    (hU : LeafFibreUniversal k p) :
    ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
      {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
      ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0)
        (η : K →ₐ[k] P), (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
          Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
            ∃ (y : Fin (n - j) → K) (Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P)
              (e : Fin (n - j) →₀ ℕ), AlgebraicIndependent (baseField k t j) y ∧
              Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K ∧
              IsUniversalFibre w (baseField k t j) η y Ψ ∧
              w L.lam ≤ w (coeff e (Ψ (lastBase t hj) - C (η (lastBase t hj)))) :=
  exists_carriedFibre_of_leafDisc k p hL hIM (fibreExtendsToField k p) hM hU

/-- **Fibre systems from a leaf disc, with fibres extended.** Leaf discs, integral displacement
on the model, `LeafFibreMovesLastBase` and `LeafFibreUniversal` give `ExistsFibreSystem`. -/
theorem existsFibreSystem_of_leafDisc_tower (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hM : LeafFibreMovesLastBase k p)
    (hU : LeafFibreUniversal k p) : ExistsFibreSystem k p :=
  existsFibreSystem_of_leafDisc k p hL hIM (fibreExtendsToField k p) hM hU

/-- **Fibre systems from arcs, with fibres extended.** Arcs that force overconvergence, leaf
discs, `LeafFibreMovesLastBase` and `LeafFibreUniversal` give `ExistsFibreSystem`. -/
theorem existsFibreSystem_of_arc_tower (hArc : ArcOverconvergent k p) (hL : ExistsLeafDisc k p)
    (hM : LeafFibreMovesLastBase k p) (hU : LeafFibreUniversal k p) : ExistsFibreSystem k p :=
  existsFibreSystem_of_arc k p hArc hL (fibreExtendsToField k p) hM hU

/-- **Universal fibres from a leaf disc, with fibres extended.** Leaf discs, integral
displacement on the model, `LeafFibreMovesLastBase` and `LeafFibreUniversal` give
`ExistsUniversalFibre`. -/
theorem existsUniversalFibre_of_leafDisc_tower (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hM : LeafFibreMovesLastBase k p)
    (hU : LeafFibreUniversal k p) : ExistsUniversalFibre k p :=
  existsUniversalFibre_of_leafDisc k p hL hIM (fibreExtendsToField k p) hM hU

/-- **(D) from a leaf disc, with fibres extended.** Leaf discs, integral displacement on the
model, `LeafFibreMovesLastBase` and `LeafFibreUniversal` give `DisplacementBound`. -/
theorem displacementBound_of_leafDisc_tower (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hM : LeafFibreMovesLastBase k p)
    (hU : LeafFibreUniversal k p) : DisplacementBound k p :=
  displacementBound_of_leafDisc k p hL hIM (fibreExtendsToField k p) hM hU

end Model

end Singularity

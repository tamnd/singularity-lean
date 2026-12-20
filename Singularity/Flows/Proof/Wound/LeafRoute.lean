/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.CarriedFibre
import Singularity.Flows.Proof.Wound.LeafAssembly
import Singularity.Flows.Proof.Wound.LeafFibreExists

/-!
# The leaf route with the proved leaf fibre steps

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
The theorems of `Singularity.Flows.Proof.Wound.LeafAssembly` take every leaf fibre statement as
a hypothesis. Three of them are now proved: `ExistsLeafFibre`, `LeafFibreFixesBase` and
`CarriedFibreDisplacement`. This file restates the leaf route with those three discharged, so that
it depends on leaf discs, integral displacement on the model (or arcs that force
overconvergence), the extension of fibres to the field, `LeafFibreMovesLastBase` and
`LeafFibreUniversal`.

## Main results

* `Singularity.Model.exists_carriedFibre_of_leafDisc`: the carried leaf fibre.
* `Singularity.Model.existsFibreSystem_of_leafDisc`, `Singularity.Model.existsFibreSystem_of_arc`:
  fibre systems.
* `Singularity.Model.existsUniversalFibre_of_leafDisc`,
  `Singularity.Model.displacementBound_of_leafDisc`: universal fibres and (D).

## Proof

Each theorem is the corresponding theorem of `LeafAssembly` applied to
`Singularity.Model.existsLeafFibre`, `Singularity.Model.leafFibreFixesBase` and
`Singularity.Model.carriedFibreDisplacement`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable (k : Type u) [Field k] (p : ℕ)

/-- **The carried leaf fibre from a leaf disc.** From leaf discs, integral displacement on the
model, the extension of fibres to the field, `LeafFibreMovesLastBase` and `LeafFibreUniversal`:
for every line flow there are a separating basis of `K` over the base field at level `j` and a
universal fibre for it that moves `t_j` by at least `|λ|` at some coefficient. -/
theorem exists_carriedFibre_of_leafDisc (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hX : FibreExtendsToField k p)
    (hM : LeafFibreMovesLastBase k p) (hU : LeafFibreUniversal k p) :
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
  exists_carriedFibre k p hL hIM hX (existsLeafFibre k p) hM (leafFibreFixesBase k p) hU
    (carriedFibreDisplacement k p)

/-- **Fibre systems from a leaf disc.** Leaf discs, integral displacement on the model, the
extension of fibres to the field, `LeafFibreMovesLastBase` and `LeafFibreUniversal` give
`ExistsFibreSystem`. -/
theorem existsFibreSystem_of_leafDisc (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hX : FibreExtendsToField k p)
    (hM : LeafFibreMovesLastBase k p) (hU : LeafFibreUniversal k p) : ExistsFibreSystem k p :=
  existsFibreSystem_of_leafFibre k p hL hIM hX (existsLeafFibre k p) hM (leafFibreFixesBase k p)
    hU (carriedFibreDisplacement k p)

/-- **Fibre systems from arcs.** Arcs that force overconvergence, leaf discs, the extension of
fibres to the field, `LeafFibreMovesLastBase` and `LeafFibreUniversal` give
`ExistsFibreSystem`. -/
theorem existsFibreSystem_of_arc (hArc : ArcOverconvergent k p) (hL : ExistsLeafDisc k p)
    (hX : FibreExtendsToField k p) (hM : LeafFibreMovesLastBase k p)
    (hU : LeafFibreUniversal k p) : ExistsFibreSystem k p :=
  existsFibreSystem_of_inputs k p hArc hL hX (existsLeafFibre k p) hM (leafFibreFixesBase k p) hU
    (carriedFibreDisplacement k p)

/-- **Universal fibres from a leaf disc.** The same inputs give `ExistsUniversalFibre`. -/
theorem existsUniversalFibre_of_leafDisc (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hX : FibreExtendsToField k p)
    (hM : LeafFibreMovesLastBase k p) (hU : LeafFibreUniversal k p) :
    ExistsUniversalFibre k p :=
  existsUniversalFibre_of_leafFibre k p hL hIM hX (existsLeafFibre k p) hM
    (leafFibreFixesBase k p) hU (carriedFibreDisplacement k p)

/-- **(D) from a leaf disc.** The same inputs give `DisplacementBound`. -/
theorem displacementBound_of_leafDisc (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hX : FibreExtendsToField k p)
    (hM : LeafFibreMovesLastBase k p) (hU : LeafFibreUniversal k p) : DisplacementBound k p :=
  displacementBound_of_leafFibre k p hL hIM hX (existsLeafFibre k p) hM (leafFibreFixesBase k p)
    hU (carriedFibreDisplacement k p)

end Model

end Singularity

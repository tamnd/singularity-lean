/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.Transcendence
import Singularity.Flows.Proof.Wound.ArcDisplacement
import Singularity.Flows.Proof.Wound.IntegralDisplacement
import Singularity.Flows.Proof.Wound.LeafBasis
import Singularity.Flows.Proof.Wound.LeafFibre
import Singularity.Flows.Proof.Wound.LineFlowExists

/-!
# The leaf route to fibre systems

Part of the descent on levels in the plan for Statement F (issue #1434, Handbook Section 19.3).
This file assembles the leaf route: leaf discs, the statements on leaf fibres of
`Singularity.Flows.Proof.Wound.LeafFibre`, integral displacement on the model and the extension of
fibres to the field give `Singularity.Model.ExistsFibreSystem`, and also universal fibres and the
displacement bound.

## Main results

* `Singularity.Model.nonempty_fibreSystem_of_coeff_ge`: a separating basis with a universal fibre
  that moves `t_j` by at least `|λ|` at some coefficient gives a fibre system, under (I).
* `Singularity.Model.exists_carriedFibre`: the leaf fibre carried to `K` is such a fibre.
* `Singularity.Model.existsFibreSystem_of_leafFibre`: the leaf route gives `ExistsFibreSystem`.
* `Singularity.Model.existsFibreSystem_of_inputs`: the same with arcs that force overconvergence
  in place of integral displacement on the model.
* `Singularity.Model.existsUniversalFibre_of_leafFibre`,
  `Singularity.Model.displacementBound_of_leafFibre`: universal fibres and (D) by the same route.

## Proof

Take a leaf disc `(u, A)` of the quotient coordinates over the orbit of a line flow, the leaf
fibre `Ψ₀` and a leaf basis of the model field. The leaf fibre is universal over the base field
at level `j`, so it extends to a universal fibre `Ψ = c(Ψ₀)` of `K` for `t_j, ..., t_(n-1)`.
Since `Ψ₀` moves `t_j` along `λ A(Z_0)` and `c` does not shrink coefficients, `Ψ` moves `t_j` by
at least `|λ|`. Integral displacement bounds the coefficient at twice that exponent by `|λ|`,
which is the hypothesis of `Singularity.Model.FibreSystem.of_coeff`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/
open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n}

/-- **Fibre systems from a large coefficient.** Assume (I). A separating basis `y` of `K` over
the base field at level `j` with a universal fibre `Ψ` such that some coefficient of
`Ψ(t_j) - η(t_j)` has absolute value at least `|λ|` gives a fibre system: (I) bounds the
coefficient at twice that exponent by `|λ|`. -/
theorem nonempty_fibreSystem_of_coeff_ge (hI : IntegralDisplacement k p) [PerfectField k]
    [CharP K p] {v : Valuation K ℝ≥0} {s : ℕ} (hS : StateFrame k p v t s) (hsj : s ≤ j)
    (hη : ∀ g, w (η g) = v g) {Y : LevelData p w η t (j + 1) hj .flat}
    (hO : Y.T.toTangentSetting.OrthonormalPreserved) (L : LineFlow Y) (y : Fin (n - j) → K)
    (hy : AlgebraicIndependent (baseField k t j) y)
    (hsep : Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K)
    (Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P) (hΨ : IsUniversalFibre w (baseField k t j) η y Ψ)
    (e : Fin (n - j) →₀ ℕ)
    (he : w L.lam ≤ w (coeff e (Ψ (lastBase t hj) - C (η (lastBase t hj))))) :
    Nonempty (FibreSystem L) := by
  have hle : w (coeff ((1 + 1) • e) (Ψ (lastBase t hj) - C (η (lastBase t hj)))) ≤ w L.lam :=
    hI K v t s j hj hS hsj P w η hη Y hO L (BigIsometricExtension.self Y.T.isLarge) (n - j) Ψ
      hΨ.isContractiveFibre ((1 + 1) • e)
  exact FibreSystem.of_coeff L y hy hsep Ψ hΨ e he (Or.inr ⟨1, le_rfl, hle.trans he⟩)

variable (k p)

/-- **The carried leaf fibre.** From leaf discs, the statements on leaf fibres, integral
displacement on the model and the extension of fibres to the field: for every line flow there
are a separating basis of `K` over the base field at level `j` and a universal fibre for it that
moves `t_j` by at least `|λ|` at some coefficient. -/
theorem exists_carriedFibre (hL : ExistsLeafDisc k p) (hIM : IntegralDisplacementOnModel k p)
    (hX : FibreExtendsToField k p) (hF : ExistsLeafFibre k p) (hM : LeafFibreMovesLastBase k p)
    (hB : LeafFibreFixesBase k p) (hU : LeafFibreUniversal k p)
    (hC : CarriedFibreDisplacement k p) :
    ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
      {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
      ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0)
        (η : K →ₐ[k] P), (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
          Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
            ∃ (y : Fin (n - j) → K) (Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P)
              (e : Fin (n - j) →₀ ℕ), AlgebraicIndependent (baseField k t j) y ∧
              Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K ∧
              IsUniversalFibre w (baseField k t j) η y Ψ ∧
              w L.lam ≤ w (coeff e (Ψ (lastBase t hj) - C (η (lastBase t hj)))) := by
  intro _ K _ _ _ v n t s j hj hS hsj P _ _ _ w η hη Y hO L
  have : Fact p.Prime := ⟨prime_of_charP_expChar K P⟩
  obtain ⟨u, A, hu⟩ := hL K v t s j hj hS hsj P w η hη Y hO L
  obtain ⟨Ψ₀, hΨ₀⟩ := hF K v t s j hj hS hsj P w η hη Y hO L u A hu
  obtain ⟨y₀, hy₀, hind, hsep, hdet⟩ := PowerSeriesModel.exists_leafBasis hS hj Y.S
  have hU₀ := hU hIM K v t s j hj hS hsj P w η hη Y hO L u A hu Ψ₀ hΨ₀
    (hB K v t s j hj hS hsj P w η hη Y hO L u A hu Ψ₀ hΨ₀) y₀ hy₀ hind hsep hdet
  obtain ⟨Ψ, c, hΨ, hc, hΨc, hdom⟩ := hX K v t s j hj hS hsj P w η hη Y hO y₀ Ψ₀ hind hsep hU₀
  obtain ⟨e, he⟩ := hC K v t s j hj hS hsj P w η hη Y hO L u A hu Ψ₀
    (hM K v t s j hj hS hsj P w η hη Y hO L u A hu Ψ₀ hΨ₀) Ψ c hc hΨc hdom
  have hj' : j ≤ n := by omega
  exact ⟨_, Ψ, e, algebraicIndependent_baseField hj' hS.isTranscendenceBasis.1,
    isSeparable_adjoin_baseField hj' hS.isSeparable, hΨ, he⟩

/-- **The leaf route.** Leaf discs, the statements on leaf fibres, integral displacement on the
model and the extension of fibres to the field give `ExistsFibreSystem`, with a fibre system for
every line flow. -/
theorem existsFibreSystem_of_leafFibre (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hX : FibreExtendsToField k p)
    (hF : ExistsLeafFibre k p) (hM : LeafFibreMovesLastBase k p) (hB : LeafFibreFixesBase k p)
    (hU : LeafFibreUniversal k p) (hC : CarriedFibreDisplacement k p) :
    ExistsFibreSystem k p := by
  intro _ K _ _ _ v n t s j hj hS hsj P _ _ _ w η hη Y hO L
  obtain ⟨y, Ψ, e, hy, hsep, hΨ, he⟩ :=
    exists_carriedFibre k p hL hIM hX hF hM hB hU hC K v t s j hj hS hsj P w η hη Y hO L
  exact Or.inr (nonempty_fibreSystem_of_coeff_ge (integralDisplacement_of_onModel hIM) hS hsj hη
    hO L y hy hsep Ψ hΨ e he)

/-- **The leaf route from arcs.** Arcs that force overconvergence, leaf discs, the statements on
leaf fibres and the extension of fibres to the field give `ExistsFibreSystem`. -/
theorem existsFibreSystem_of_inputs (hArc : ArcOverconvergent k p) (hL : ExistsLeafDisc k p)
    (hX : FibreExtendsToField k p) (hF : ExistsLeafFibre k p) (hM : LeafFibreMovesLastBase k p)
    (hB : LeafFibreFixesBase k p) (hU : LeafFibreUniversal k p)
    (hC : CarriedFibreDisplacement k p) : ExistsFibreSystem k p :=
  existsFibreSystem_of_leafFibre k p hL (integralDisplacement_of_arc (h := hArc)) hX hF hM hB hU hC

/-- **Universal fibres by the leaf route.** The inputs of the leaf route give
`ExistsUniversalFibre`, through the line flows of `Singularity.Model.existsLineFlow`. -/
theorem existsUniversalFibre_of_leafFibre (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hX : FibreExtendsToField k p)
    (hF : ExistsLeafFibre k p) (hM : LeafFibreMovesLastBase k p) (hB : LeafFibreFixesBase k p)
    (hU : LeafFibreUniversal k p) (hC : CarriedFibreDisplacement k p) :
    ExistsUniversalFibre k p := by
  intro _ K _ _ _ v n t s j hj hS hsj P _ _ _ w η hη Y hO
  obtain ⟨L⟩ := existsLineFlow k p K v t s j hj hS hsj P w η hη Y hO
  obtain ⟨y, Ψ, e, hy, hsep, hΨ, he⟩ :=
    exists_carriedFibre k p hL hIM hX hF hM hB hU hC K v t s j hj hS hsj P w η hη Y hO L
  exact ⟨y, Ψ, hy, hsep, hΨ⟩

/-- **(D) by the leaf route.** The inputs of the leaf route give `DisplacementBound`, with the
carried leaf fibre in the trivial big isometric extension. -/
theorem displacementBound_of_leafFibre (hL : ExistsLeafDisc k p)
    (hIM : IntegralDisplacementOnModel k p) (hX : FibreExtendsToField k p)
    (hF : ExistsLeafFibre k p) (hM : LeafFibreMovesLastBase k p) (hB : LeafFibreFixesBase k p)
    (hU : LeafFibreUniversal k p) (hC : CarriedFibreDisplacement k p) :
    DisplacementBound k p := by
  intro _ K _ _ _ v n t s j hj hS hsj P _ _ _ w η hη Y hO L
  obtain ⟨y, Ψ, e, hy, hsep, hΨ, he⟩ :=
    exists_carriedFibre k p hL hIM hX hF hM hB hU hC K v t s j hj hS hsj P w η hη Y hO L
  exact ⟨BigIsometricExtension.self Y.T.isLarge, n - j, Ψ, e, hΨ.isContractiveFibre, he⟩

end Model

end Singularity

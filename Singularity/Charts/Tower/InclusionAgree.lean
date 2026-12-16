/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.AxisTransport
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Proof.ThetaPushBall
import Singularity.Charts.Tower.ActionLiftSeries
import Singularity.Charts.Tower.InclusionEval
import Singularity.Charts.Tower.TowerData

/-!
# The chart tower over the inclusion is the restriction of the level-2 evaluation

Let `X` be a tower record and `T` a chart tower whose bottom chart is the bottom chart `C₁` of `X`, with radius at most that of `X`. Suppose `T` over the inclusion agrees with the lift `T₂` of `X` on the chart ring of `C₁`, and an evaluation `E₂` of `H(C₂, a)` agrees with the lift `T₃` on the chart ring of `C₂`, both on the whole closed polydisc of radius `T.ρ`. Then on that polydisc `T` over the inclusion is the restriction of `E₂` to `H(C₁, a)`.

## Main results

* `Tower.TowerData.chartHensel_le`: `H(C₁, a) ⊆ H(C₂, a)` for the two lower charts of a tower record.
* `Tower.TowerData.eval_eq_inclusionEval`: the chart tower over the inclusion is the restriction of the level-2 evaluation, at every parameter of the polydisc of radius `T.ρ`.

## The proof

Both sides are ball points of `H(C₁, a)` that fix `a`, so they are equal once they agree on the chart ring of `C₁` (`IsBallPoint.eq_of_chartHensel`). There the two agreements turn them into the lifts `T₂` and `T₃` of the same action at the scaled parameters, and these agree by `IsActionLift.transport_eq`: the scaled parameters `ν σ` lie in the closed unit polydisc since `|σ| ≤ T.ρ ≤ ρ` and `ρ |ν| ≤ 1`. The parameters `σ` themselves may lie outside the unit polydisc.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

namespace Tower

open Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}

/-- `H(C₁, a) ⊆ H(C₂, a)` for the two lower charts of a tower record, read at any chart equal to `C₁`. -/
theorem TowerData.chartHensel_le (X : TowerData p K a FF ℓA) {C : Chart k κ} (hC₁ : C = X.C₁) :
    chartHenselSubring C a ≤ chartHenselSubring X.C₂ a :=
  hC₁ ▸ chartHenselSubring_mono (SetLike.coe_subset_coe.2 (X.h₂ true).ring_le) a

/-- **The chart tower over the inclusion is the restriction of the level-2 evaluation.** Let `T` be a chart tower with bottom chart `C₁` and radius `T.ρ ≤ ρ`, and `E₂` an evaluation of `H(C₂, a)` on the polydisc of radius `T.ρ`. If on that polydisc `T` over the inclusion is the lift `T₂` on the chart ring of `C₁`, and `E₂` is the lift `T₃` on the chart ring of `C₂`, and `K` has a Gauss tuple of radius `1`, then at every `|σ| ≤ T.ρ` the tower over the inclusion is `E₂` at `σ` restricted to `H(C₁, a)`. -/
theorem TowerData.eval_eq_inclusionEval (X : TowerData p K a FF ℓA) {ϑ : ℝ≥0}
    {Θ' : (K →+* HahnSeries ℝ κ) → (Fin X.e → HahnSeries ℝ κ) → (K →+* HahnSeries ℝ κ)}
    (T : ChartTowerθ K a ϑ Θ') (E₂ : InclusionEval K X.C₂ a X.e T.ρ) (hC₁ : T.H.C = X.C₁)
    (hρ : T.ρ ≤ X.ρ)
    (hB₁ : ∀ s : Fin X.e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ T.ρ) →
      ∀ (f : chartSub K X.C₁) (hf : ((f : K) : HahnSeries ℝ κ) ∈ chartHenselSubring T.H.C a),
        T.eval (chartHenselSubring T.H.C' a).subtype s ⟨_, hf⟩ =
          X.T₂ true (extendPt (restrictPt K.val X.C₂)
            fun i => ((X.ν₂ : K) : HahnSeries ℝ κ) * s i) f)
    (hB₂ : ∀ s : Fin X.e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ T.ρ) →
      ∀ (f : chartSub K X.C₂) (hf : ((f : K) : HahnSeries ℝ κ) ∈ chartHenselSubring X.C₂ a),
        E₂.eval s ⟨_, hf⟩ =
          X.T₃ true (extendPt (restrictPt K.val X.C₃)
            fun i => ((X.ν₃ : K) : HahnSeries ℝ κ) * s i) f)
    (hK : ∃ s₀ : Fin X.e → HahnSeries ℝ κ, IsGaussTuple K s₀ fun _ => 1)
    {σ : Fin X.e → HahnSeries ℝ κ} (hσ : ∀ i, absVal (σ i) ≤ T.ρ) :
    T.eval (chartHenselSubring T.H.C' a).subtype σ =
      (E₂.eval σ).comp (Subring.inclusion (X.chartHensel_le hC₁)) := by
  have hle := X.chartHensel_le hC₁
  have hs : ∀ ν : HahnSeries ℝ κ, X.ρ * absVal ν ≤ 1 → ∀ i, absVal (ν * σ i) ≤ 1 :=
    fun ν hν i => by
      rw [map_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_right ((hσ i).trans hρ) zero_le).trans hν
  refine IsBallPoint.eq_of_chartHensel T.H.chart.toIsRegularLocalChart T.H.a_le
    (T.ballPoint _ (IsBallPoint.subtype _ T.H.chart'.z_ne_zero 0) σ hσ).nil
    ((E₂.ballPoint σ hσ).comp_inclusion hle).nil (fun f hf => ?_) (fun i => ?_)
  · have hf₁ : f ∈ X.C₁.ring := hC₁ ▸ hf
    have hfK : f ∈ K := Chart.ring_subset_of_model_subset X.mono.1.model.2.1 hf₁
    refine (hB₁ σ hσ ⟨⟨f, hfK⟩, hf₁⟩ (mem_chartHenselSubring_of_mem_ring hf)).trans
      (Eq.trans ?_ (hB₂ σ hσ ⟨⟨f, hfK⟩, (X.h₂ true).ring_le hf₁⟩
        (hle (mem_chartHenselSubring_of_mem_ring hf))).symm)
    exact IsActionLift.transport_eq (X.h₂ true) (X.h₃ true)
      (fun r => X.mono.2.1.absVal_le_one_of_mem_ring r.2)
      (fun r => X.mono.2.2.1.absVal_le_one_of_mem_ring r.2) hK _ _ rfl
      (hs _ X.ν_le.1) (hs _ X.ν_le.2.1)
  · rw [T.eval_a _ (T.H.chart'.toIsRegularLocalChart.isLocalContraction_subtype T.H.a_le) σ hσ]
    exact (E₂.eval_a σ hσ i _).symm

end Tower

end Singularity.Charts

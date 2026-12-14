/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaExpansion
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.ThetaPushBall

/-!
# The push point of route Θ

This file is part of item Θ0-ii of route Θ for Statement C. The push of Θ4 starts from a Gauss
tuple `(u, s′, c)` of radii `(r, 1, …, 1)` over `L(a)` with `1 < ρ r`, and evaluates the chart
tower over the inclusion of `H(C′, a)` at the parameter `s′ / u`. That parameter is a Gauss tuple
of radius `r⁻¹ ≤ ρ`, so the tower applies: the value is a ball point of `H(C, a)` that fixes `a`.

## Main definitions

* `Charts.ChartTowerθ.pushPoint`: the tower over the inclusion of `H(C′, a)` at `s′ / u`.

## Main statements

* `Charts.ChartTowerθ.isGaussTuple_pushParam`: `s′ / u` is a Gauss tuple of radius `r⁻¹` over
  `L(a)`, and `r⁻¹ ≤ ρ`.
* `Charts.ChartTowerθ.isBallPoint_pushPoint`: the push point is a ball point of `H(C, a)` that
  fixes `a`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

section PushPoint

variable {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {e : ℕ}
  {ϑ : ℝ≥0} {Θ : (L →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ)}

/-- **The push point.** The chart tower over the inclusion of `H(C′, a)` at the parameter
`s′ / u`. -/
noncomputable def ChartTowerθ.pushPoint (T : ChartTowerθ L a ϑ Θ) (s' : Fin e → Ω) (u : Ω) :
    chartHenselSubring T.H.C a →+* Ω :=
  T.eval (chartHenselSubring T.H.C' a).subtype fun i => s' i / u

/-- **The push parameter.** If `(u, s′, c)` is a Gauss tuple of radii `(r, 1, …, 1)` over `L(a)`
with `r > 0` and `1 < ρ r`, then `s′ / u` is a Gauss tuple of radius `r⁻¹` over `L(a)`, and
`r⁻¹ ≤ ρ`. -/
theorem ChartTowerθ.isGaussTuple_pushParam (T : ChartTowerθ L a ϑ Θ) {m : ℕ} {u : Ω}
    {s' : Fin e → Ω} {c : Fin m → Ω} {r : ℝ≥0} (hr : 0 < r)
    (h : IsGaussTuple (adjoinTuple L a)
      (Fin.cons (α := fun _ => Ω) u (Fin.append s' c)) (Fin.cons (α := fun _ => ℝ≥0) r 1))
    (hpush : 1 < T.ρ * r) :
    IsGaussTuple (adjoinTuple L a) (fun i => s' i / u) (fun _ => r⁻¹) ∧ r⁻¹ ≤ T.ρ := by
  refine ⟨?_, ?_⟩
  · have := (isGaussTuple_div hr h).comp (Fin.castAdd_injective e m)
    simpa [Function.comp_def, Fin.append_left] using this
  · calc r⁻¹ = r⁻¹ * 1 := (mul_one _).symm
      _ ≤ r⁻¹ * (T.ρ * r) := mul_le_mul_of_nonneg_left hpush.le zero_le
      _ = T.ρ := by rw [mul_comm T.ρ r, inv_mul_cancel_left₀ hr.ne']

/-- **The push point is a ball point.** When `|s′_i / u| ≤ ρ`, the push point is a ball point of
`H(C, a)` with bound `0` on `k`, and it fixes `a`. -/
theorem ChartTowerθ.isBallPoint_pushPoint (T : ChartTowerθ L a ϑ Θ) {u : Ω} {s' : Fin e → Ω}
    (hs : ∀ i, absVal (s' i / u) ≤ T.ρ) :
    IsBallPoint k (chartHenselSubring T.H.C a) T.H.C.z 0 (T.pushPoint s' u) ∧
      ∀ i (h : a i ∈ chartHenselSubring T.H.C a), T.pushPoint s' u ⟨a i, h⟩ = a i := by
  refine ⟨T.ballPoint _ (IsBallPoint.subtype (k := k) _ T.H.chart'.z_ne_zero 0) _ hs,
    fun i h => ?_⟩
  rw [ChartTowerθ.pushPoint,
    T.eval_a _ (T.H.chart'.toIsRegularLocalChart.isLocalContraction_subtype T.H.a_le) _ hs i h]
  rfl

end PushPoint

end Singularity.Charts

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.ActionLiftSeries
import Singularity.Charts.Tower.LiftInputs
import Singularity.Charts.Tower.TowerData

/-!
# The push on the base field

Move 2 of the corank step pushes the field `K` of a configuration along a tower record `R`. On the
ring of the third chart `C₃` the push is the top lift `T₄` of `R` at the point that is the
inclusion of `K` on the ring of `C₄` and sends the parameters to `ν₄ τ`, for a tuple `τ` that is
Gauss over `K` of radius `1 / r` with `1 < ρ r`. This file shows that this map extends to a
`k`-embedding of `K`.

## Main statements

* `Charts.Tower.isFractionRing_chartSub`: `K` is the fraction field of the chart subring of a
  regular local chart of `K`.
* `Charts.Tower.IsActionLift.injective_of_isGaussTuple`: an action lift at the inclusion, with
  the parameters scaled from a Gauss tuple over `K`, is injective.
* `Charts.Tower.IsActionLift.exists_algHom_eq`: an injective action lift at the inclusion and a
  tuple of the closed unit polydisc extends to a `k`-embedding of `K`.
* `Charts.Tower.TowerData.exists_pushBase`: the top lift of a tower record at `ν₄ τ` is a
  `k`-embedding of `K` on the ring of `C₃`.

## The proofs

At the inclusion the lift is a series `Σ_n b_n τ^n` with coefficients in the closure of `K` and
constant term `ℓ.act K.val 0 f` (`Charts.Tower.IsActionLift.exists_isSeriesSum_mul`). At a Gauss
tuple every term is at most the value (`Charts.IsGaussTuple.absVal_of_tendsto_sum`), so the value
`0` forces `ℓ.act K.val 0 f = 0`, hence `f = 0`. The extension to `K` is the lift to the fraction
field, and it fixes `k` by the clause `const` at the admissible point.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

namespace Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)}

/-- `K` is the fraction field of the chart subring of a regular local chart of `K`: every element
of `K` is a quotient of elements of the affine model. -/
theorem isFractionRing_chartSub {C : Chart k κ} (hC : IsRegularLocalChart K C) :
    IsFractionRing (chartSub K C) K := by
  have : FaithfulSMul (chartSub K C) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  have hloc : ∀ x ∈ C.model, x ∈ C.ring := fun x hx =>
    ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩
  refine IsFractionRing.of_field _ K fun f => ?_
  obtain ⟨a, ha, b, hb, -, he⟩ := hC.model.2.2.1 f f.2
  refine ⟨⟨⟨a, hC.model.2.1 ha⟩, hloc a ha⟩, ⟨⟨b, hC.model.2.1 hb⟩, hloc b hb⟩, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div]
  exact he

namespace IsActionLift

variable {e : ℕ} {ℓ : Letter.HenselianPointAction K e} {C C' : Chart k κ} {ν : chartSub K C'}
  {T : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) →
    chartSub K C →+* HahnSeries ℝ κ}

/-- **Injectivity at a Gauss tuple.** At the inclusion of `K` and the parameters `ν τ`, for `τ`
Gauss over `K` with `|ν τ_i| ≤ 1`, an action lift is injective on `chartSub K C`. -/
theorem injective_of_isGaussTuple (h : IsActionLift K ℓ C C' ν T)
    (hR : ∀ r : chartSub K C', absVal ((r : K) : HahnSeries ℝ κ) ≤ 1)
    {τ : Fin e → HahnSeries ℝ κ} {t : ℝ≥0} (hτ : IsGaussTuple K τ fun _ => t)
    (hντ : ∀ i, absVal (((ν : K) : HahnSeries ℝ κ) * τ i) ≤ 1) :
    Function.Injective
      (T (extendPt (restrictPt K.val C') fun i => ((ν : K) : HahnSeries ℝ κ) * τ i)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨b, hb0, hb, hsum⟩ := h.exists_isSeriesSum_mul hR f
  have h0 := (hτ.absVal_of_tendsto_sum (fun n => mem_limitClosure.1 (hb n)) (hsum τ hντ)).1 0
  rw [hf, map_zero, hb0] at h0
  simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, mul_one, le_zero_iff,
    Valuation.zero_iff] at h0
  exact Subtype.ext ((ℓ.act K.val 0 : K →+* HahnSeries ℝ κ).injective (h0.trans (map_zero _).symm))

/-- **The extension to `K`.** If the action lift at the inclusion of `K` and a tuple `σ` of the
closed unit polydisc is injective on `chartSub K C`, it is a `k`-embedding of `K` on
`chartSub K C`. -/
theorem exists_algHom_eq (h : IsActionLift K ℓ C C' ν T) (hC : IsRegularLocalChart K C)
    (hR : ∀ r : chartSub K C', absVal ((r : K) : HahnSeries ℝ κ) ≤ 1)
    {σ : Fin e → HahnSeries ℝ κ} (hσ : ∀ i, absVal (σ i) ≤ 1)
    (hinj : Function.Injective (T (extendPt (restrictPt K.val C') σ))) :
    ∃ Q₀ : K →ₐ[k] HahnSeries ℝ κ,
      ∀ f : chartSub K C, Q₀ f = T (extendPt (restrictPt K.val C') σ) f := by
  have := isFractionRing_chartSub hC
  refine ⟨{ IsFractionRing.lift hinj with commutes' := fun c => ?_ },
    fun f => IsFractionRing.lift_algebraMap hinj f⟩
  have h1 := h.const c (extendPt (restrictPt K.val C') σ)
    (HenselFun.isAdmissiblePoint_evalPt hR (P := restrictPt K.val C') (fun _ => rfl) hσ)
  change IsFractionRing.lift hinj (algebraMap (chartSub K C) K (chartSubOfK K C c)) = _
  rw [IsFractionRing.lift_algebraMap, h1]
  simp [extendPt]

end IsActionLift

namespace TowerData

variable {p N : ℕ} {a : Fin N → HahnSeries ℝ κ} {n : ℕ} {FF : Fin n → Bridge.IsometricFamily K a}
  {nA : ℕ} {ℓA : Fin nA → Letter.HenselianPointAction K 1}

/-- **The push on `K`.** For `τ` Gauss over `K` of radius `1 / r` with `0 < r` and `1 < ρ r`, the
top lift of `R` at the inclusion of `K` and the parameters `ν₄ τ` is a `k`-embedding of `K` on
the ring of `C₃`. -/
theorem exists_pushBase (R : TowerData p K a FF ℓA) {τ : Fin R.e → HahnSeries ℝ κ} {r : ℝ≥0}
    (hr : 0 < r) (hρr : 1 < R.ρ * r) (hτ : IsGaussTuple K τ fun _ => r⁻¹) :
    ∃ Q₀ : K →ₐ[k] HahnSeries ℝ κ, ∀ f : chartSub K R.C₃, Q₀ f =
      R.T₄ (extendPt (restrictPt K.val R.C₄) fun i => ((R.ν₄ : K) : HahnSeries ℝ κ) * τ i) f := by
  have hR := absVal_le_one_of_mem_chartSub R.mono.2.2.2.toIsRegularLocalChart
  have hν : absVal ((R.ν₄ : K) : HahnSeries ℝ κ) ≤ r :=
    le_of_mul_le_mul_left (R.ν_le.2.2.trans hρr.le) (zero_lt_one.trans R.one_lt_ρ)
  have hντ (i : Fin R.e) : absVal (((R.ν₄ : K) : HahnSeries ℝ κ) * τ i) ≤ 1 := by
    have hτi : absVal (τ i) = r⁻¹ := hτ.absVal_eq i
    rw [map_mul, hτi]
    calc absVal ((R.ν₄ : K) : HahnSeries ℝ κ) * r⁻¹ ≤ r * r⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hr.ne'
  exact R.h₄.exists_algHom_eq R.mono.2.2.1.toIsRegularLocalChart hR hντ
    (R.h₄.injective_of_isGaussTuple hR hτ hντ)

end TowerData

end Tower

end Singularity.Charts

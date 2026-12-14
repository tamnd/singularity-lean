/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ChartNormal
import Singularity.Charts.Proof.TranslationPoint

/-!
# The good radius of a coordinate: maps near the identity

Two facts on `k`-algebra maps `Q : K → Ω` used for part (iii) of the good radius (part B3.1b of plan block R1 for Statement C, #1435).

* An injective `k`-algebra map of the ring `R` of a regular local chart of `K` extends to `K`, the fraction field of `R`.
* If `Q` moves `a` and `b ≠ 0` by at most `δ < 1` times their sizes, it moves `a / b` by at most `δ |a / b|`.

## Main results

* `Charts.Letter.exists_algHom_extend_of_injective`.
* `Charts.Letter.absVal_map_div_sub_le`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-- **Extension of an injective map.** An injective `k`-algebra map of the ring `R` of a regular local chart of `K` extends to `K`, the fraction field of `R`. -/
theorem exists_algHom_extend_of_injective (hR : IsRegularLocalChart K C)
    (Q₀ : C.ring →ₐ[k] HahnSeries ℝ κ) (hinj : Function.Injective Q₀) :
    ∃ Q : K →ₐ[k] HahnSeries ℝ κ, ∀ f : C.ring, Q (ofAmbient K f) = Q₀ f := by
  let ι := IsRegularLocalChart.ringToField hR
  let _ : Algebra C.ring K := ι.toRingHom.toAlgebra
  have : IsScalarTower k C.ring K := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have : IsFractionRing C.ring K := IsRegularLocalChart.isFractionRing hR
  let Q : K →ₐ[k] HahnSeries ℝ κ := IsFractionRing.liftAlgHom (K := K) hinj
  have hQ : ∀ g : C.ring, Q (algebraMap C.ring K g) = Q₀ g := fun g => by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  refine ⟨Q, fun f => ?_⟩
  rw [ofAmbient_of_mem (hR.model.localRing_subset f.2), ← hQ]
  rfl

/-- **Quotients of near elements.** If a `k`-algebra map `Q` of `K` moves `a` and `b ≠ 0` by at most `δ < 1` times their sizes, it moves `a / b` by at most `δ |a / b|`. -/
theorem absVal_map_div_sub_le (Q : K →ₐ[k] HahnSeries ℝ κ) {δ : ℝ≥0} (hδ1 : δ < 1) {a b : K}
    (hb : b ≠ 0) (ha : absVal (Q a - (a : HahnSeries ℝ κ)) ≤ δ * absVal (a : HahnSeries ℝ κ))
    (hb' : absVal (Q b - (b : HahnSeries ℝ κ)) ≤ δ * absVal (b : HahnSeries ℝ κ)) :
    absVal (Q (a / b) - ((a / b : K) : HahnSeries ℝ κ)) ≤
      δ * absVal ((a / b : K) : HahnSeries ℝ κ) := by
  have hb0 : (b : HahnSeries ℝ κ) ≠ 0 := fun h0 => hb (Subtype.ext h0)
  have hpb : 0 < absVal (b : HahnSeries ℝ κ) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hb0)
  have hQb : absVal (Q b) = absVal (b : HahnSeries ℝ κ) :=
    Valuation.map_eq_of_sub_lt _ (hb'.trans_lt (mul_lt_of_lt_one_left hpb hδ1))
  have hQb0 : Q b ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hQb
    exact hpb.ne hQb
  rw [map_div₀, IntermediateField.coe_div, div_sub_div _ _ hQb0 hb0,
    show Q a * (b : HahnSeries ℝ κ) - Q b * (a : HahnSeries ℝ κ) =
      (b : HahnSeries ℝ κ) * (Q a - (a : HahnSeries ℝ κ)) -
        (a : HahnSeries ℝ κ) * (Q b - (b : HahnSeries ℝ κ)) by ring, map_div₀,
    map_mul, hQb, map_div₀, mul_div_assoc',
    ← mul_div_mul_right (δ * absVal (a : HahnSeries ℝ κ)) (absVal (b : HahnSeries ℝ κ)) hpb.ne']
  refine (div_le_div_iff_of_pos_right (mul_pos hpb hpb)).2 (Valuation.map_sub_le _ ?_ ?_)
  · rw [map_mul, mul_comm (absVal (b : HahnSeries ℝ κ))]
    exact mul_le_mul_left ha _
  · rw [map_mul]
    exact (mul_le_mul_right hb' _).trans_eq (by ring)

end Singularity.Charts.Letter

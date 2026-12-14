/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.ChartPBasis
import Singularity.Charts.Proof.AxisLetter
import Singularity.Charts.Proof.GoodRadius
import Singularity.Charts.Proof.RadiusPositive
import Singularity.Charts.Proof.RadiusProperties

/-!
# The good radius of a coordinate: the closed disc

Let `C` be a monomial chart of a subfield `K` of `Ω = κ((t^ℝ))` and `y_j` one of its non-monomial coordinates. Over an F-finite ground field there is exactly one translation `α` along `y_j`. We take for `r` the radius of `α` with the cap `(1 + |y_j|) / 2`, which lies strictly between `|y_j|` and `1`. This file proves the first part of the good radius property of `r` (part B3.1b of plan block R1 for Statement C, #1435):

* every formal flow that translates along `y_j` has the map `α`, so it is norm-nonincreasing at `r`;
* if `Ω` has Gauss elements of all radii and `K` is full with local monomialization, then `0 < r`, `r` is below the cap, and `α` is not tight at `r`;
* for `|b| ≤ r` the point `Q_b` of `α` moves each nonzero `f` of the ring `R` of `C` by less than `|f|`;
* a `k`-algebra map of `R` with this strict move extends to `K` with the same strict move.

## Main results

* `Charts.Letter.goodFlow`, `Charts.Letter.isNormNonincreasingAt_goodRadius`.
* `Charts.Letter.goodRadius_pos_lt`.
* `Charts.Letter.absVal_point_sub_lt`.
* `Charts.Letter.exists_algHom_extend`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}

/-! ### The flow of the good radius -/

/-- The cap `(1 + |y_j|) / 2` of the good radius. -/
noncomputable def goodCap (C : Chart k κ) (j : Fin C.c) : ℝ≥0 :=
  (1 + absVal (C.y j)) / 2

section Flow

variable {p : ℕ} [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p) (hC : IsMonomialChart K C)
  (j : Fin C.c)

include hC in
/-- The cap lies above `|y_j|`. -/
theorem absVal_y_lt_goodCap : absVal (C.y j) < goodCap C j := by
  rw [goodCap, lt_div_iff₀ two_pos, mul_two]
  exact add_lt_add_of_lt_of_le (hC.absVal_y_lt_one j) le_rfl

include hC in
/-- The cap lies below `1`. -/
theorem goodCap_lt_one : goodCap C j < 1 := by
  rw [goodCap, div_lt_iff₀ two_pos, one_mul, ← one_add_one_eq_two]
  exact add_lt_add_of_le_of_lt le_rfl (hC.absVal_y_lt_one j)

include hC in
theorem goodCap_pos : 0 < goodCap C j :=
  zero_le.trans_lt (absVal_y_lt_goodCap hC j)

/-- The translation along `y_j`, the only one over an F-finite ground field. -/
noncomputable def yTranslation : K →ₐ[k] PowerSeries K :=
  (hC.toIsRegularLocalChart.existsUnique_isCoordinateTranslation hk
    (Sum.inr (Sum.inl j))).exists.choose

theorem isCoordinateTranslation_yTranslation :
    IsCoordinateTranslation K C (Sum.inr (Sum.inl j)) (yTranslation hk hC j) :=
  (hC.toIsRegularLocalChart.existsUnique_isCoordinateTranslation hk
    (Sum.inr (Sum.inl j))).exists.choose_spec

/-- **The flow of the good radius**: the translation along `y_j` with the cap `(1 + |y_j|) / 2`. Its radius is the good radius `r`. -/
noncomputable def goodFlow : FormalFlow K :=
  (isCoordinateTranslation_yTranslation hk hC j).toFormalFlow hk hC.toIsRegularLocalChart
    (goodCap C j) (goodCap_pos hC j) (goodCap_lt_one hC j)

/-- Every formal flow that translates along `y_j` has the map of the good flow. -/
theorem toAlgHom_eq_yTranslation (F : FormalFlow K)
    (hF : IsCoordinateTranslation K C (Sum.inr (Sum.inl j)) F.toAlgHom) :
    F.toAlgHom = yTranslation hk hC j :=
  (hC.toIsRegularLocalChart.existsUnique_isCoordinateTranslation hk _).unique hF
    (isCoordinateTranslation_yTranslation hk hC j)

/-- **The export of norm-nonincreasing.** Every formal flow that translates along `y_j` is norm-nonincreasing at the good radius. -/
theorem isNormNonincreasingAt_goodRadius (F : FormalFlow K)
    (hF : IsCoordinateTranslation K C (Sum.inr (Sum.inl j)) F.toAlgHom) :
    IsNormNonincreasingAt K F.toAlgHom (goodFlow hk hC j).radius := by
  rw [toAlgHom_eq_yTranslation hk hC j F hF]
  exact (goodFlow hk hC j).isNormNonincreasingAt_radius

/-- **Bounds on the good radius.** If `Ω` has Gauss elements of all radii and `K` is full with local monomialization, then the good radius `r` is positive and below the cap, and the translation along `y_j` is not tight at `r`. -/
theorem goodRadius_pos_lt (hG : HasGaussElements k κ) (hLM : HasLM K) (hfull : IsFull K) :
    0 < (goodFlow hk hC j).radius ∧ (goodFlow hk hC j).radius < goodCap C j ∧
      ¬ IsTightAt K (yTranslation hk hC j) (goodFlow hk hC j).radius := by
  have hF := isCoordinateTranslation_yTranslation hk hC j
  obtain ⟨hlt, hnt⟩ :=
    (goodFlow hk hC j).not_isTightAt_radius_of_isCoordinateTranslation_of_hasGaussElements hG hC
      j hF (absVal_y_lt_goodCap hC j)
  exact ⟨(goodFlow hk hC j).radius_pos_iff.2
    (hF.exists_isNormNonincreasingAt_of_hasGaussElements hG hLM hfull hC.toIsRegularLocalChart),
    hlt, hnt⟩

end Flow

/-! ### The strict move on the closed disc -/

section Disc

open IsCoordinateTranslation

variable (hR : IsRegularLocalChart K C) {l : C.Idx} {α : K →ₐ[k] PowerSeries K}
  (h : IsCoordinateTranslation K C l α)

/-- **The strict move on the closed disc.** Let `α` be norm-nonincreasing and not tight at `ρ`, and `|b| ≤ ρ` with `|b| < 1`. Then the point `Q_b` moves each nonzero `f` of the ring by less than `|f|`. The terms of `Q_b(f) - f` of degree `e ≥ 1` are below `|f|` since `α` is not tight at `ρ`, and the tail from a degree `n` with `|b|^n < |f|` on is below `|f|` too. -/
theorem absVal_point_sub_lt {ρ : ℝ≥0} (hρ : IsNormNonincreasingAt K α ρ)
    (hnt : ¬ IsTightAt K α ρ) {b : HahnSeries ℝ κ} (hbρ : absVal b ≤ ρ) (hb : absVal b < 1)
    (f : C.ring) (hf0 : (f : HahnSeries ℝ κ) ≠ 0) :
    absVal (point hR h hb f - (f : HahnSeries ℝ κ)) < absVal (f : HahnSeries ℝ κ) := by
  have hfK : (f : HahnSeries ℝ κ) ∈ K := hR.model.localRing_subset f.2
  have hpos : 0 < absVal (f : HahnSeries ℝ κ) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hf0)
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one hpos hb
  set T := truncEval b (ringSeries hR h f) (n + 1) with hT
  -- `T - f` is the sum of the terms of degree `1` to `n`
  have hhead : T - (f : HahnSeries ℝ κ) = ∑ d ∈ Finset.range n, axisTerm K α b f (d + 1) := by
    have hterm : ∀ d, ((PowerSeries.coeff d (ringSeries hR h f) : C.ring) : HahnSeries ℝ κ) *
        b ^ d = axisTerm K α b f d := fun d => by
      rw [coe_coeff_ringSeries hR h f d]
      rfl
    rw [hT, truncEval_eq_sum, Finset.sum_range_succ']
    simp only [hterm]
    rw [axisTerm_zero h.constantCoeff_eq b hfK, add_sub_cancel_right]
  have h1 : absVal (T - (f : HahnSeries ℝ κ)) < absVal (f : HahnSeries ℝ κ) := by
    rw [hhead]
    exact Valuation.map_sum_lt _ hpos.ne' fun d _ =>
      absVal_axisTerm_lt hρ hnt hbρ hfK hf0 d.succ_ne_zero
  have h2 : absVal (T - point hR h hb f) < absVal (f : HahnSeries ℝ κ) := by
    rw [point_apply]
    exact (absVal_truncEval_sub_seriesEval_le (fun _ hs => hR.model.absVal_le_one hs) hb
      (ringSeries hR h f) (n + 1)).trans_lt
        ((pow_le_pow_of_le_one zero_le hb.le n.le_succ).trans_lt hn)
  rw [← sub_sub_sub_cancel_left (f : HahnSeries ℝ κ) _ T]
  exact Valuation.map_sub_lt _ h1 h2

end Disc

/-! ### Extension from the ring to the field -/

/-- A map that moves each nonzero `f` by less than `|f|` keeps `|f|`. -/
theorem absVal_eq_of_absVal_sub_lt {R : Subalgebra k (HahnSeries ℝ κ)}
    {Q : R →ₐ[k] HahnSeries ℝ κ}
    (hQ : ∀ f : R, (f : HahnSeries ℝ κ) ≠ 0 → absVal (Q f - (f : HahnSeries ℝ κ)) < absVal (f : HahnSeries ℝ κ))
    (f : R) : absVal (Q f) = absVal (f : HahnSeries ℝ κ) := by
  by_cases hf : (f : HahnSeries ℝ κ) = 0
  · obtain rfl : f = 0 := Subtype.ext hf
    simp
  · exact Valuation.map_eq_of_sub_lt _ (hQ f hf)

/-- **Extension of a strict move.** Let `C` be a regular local chart of `K`. A `k`-algebra map `Q₀` of the ring `R` of `C` that moves each nonzero `f` by less than `|f|` extends to `K`, since `K` is the fraction field of `R`, and the extension moves each nonzero `f ∈ K` by less than `|f|`. -/
theorem exists_algHom_extend (hR : IsRegularLocalChart K C) (Q₀ : C.ring →ₐ[k] HahnSeries ℝ κ)
    (hQ₀ : ∀ f : C.ring, (f : HahnSeries ℝ κ) ≠ 0 →
      absVal (Q₀ f - (f : HahnSeries ℝ κ)) < absVal (f : HahnSeries ℝ κ)) :
    ∃ Q : K →ₐ[k] HahnSeries ℝ κ, (∀ f : C.ring, Q (ofAmbient K f) = Q₀ f) ∧
      ∀ f : K, f ≠ 0 → absVal (Q f - (f : HahnSeries ℝ κ)) < absVal (f : HahnSeries ℝ κ) := by
  have habs := absVal_eq_of_absVal_sub_lt hQ₀
  have hinj : Function.Injective Q₀ := by
    rw [injective_iff_map_eq_zero]
    intro g hg
    have hg' := habs g
    rw [hg, map_zero] at hg'
    exact Subtype.ext ((Valuation.zero_iff _).1 hg'.symm)
  -- `K` is the fraction field of `R`
  let ι : C.ring →ₐ[k] K := subalgebraIncl hR.model.localRing_subset
  let _ : Algebra C.ring K := ι.toRingHom.toAlgebra
  have : IsScalarTower k C.ring K := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  have : FaithfulSMul C.ring K := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab =>
    Subtype.ext (congrArg (fun x : K => (x : HahnSeries ℝ κ)) hab)
  have hfrac : ∀ z : K, ∃ a b : C.ring, (b : HahnSeries ℝ κ) ≠ 0 ∧
      z = algebraMap C.ring K a / algebraMap C.ring K b := by
    intro z
    obtain ⟨a, ha, b, hb, hb0, hz⟩ := hR.model.2.2.1 z z.2
    refine ⟨⟨a, mem_localRing_of_mem ha⟩, ⟨b, mem_localRing_of_mem hb⟩, hb0, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact hz
  have : IsFractionRing C.ring K := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, b, -, hz⟩ := hfrac z
    exact ⟨a, b, hz⟩
  let Q : K →ₐ[k] HahnSeries ℝ κ := IsFractionRing.liftAlgHom (K := K) hinj
  have hQ : ∀ g : C.ring, Q (algebraMap C.ring K g) = Q₀ g := fun g => by
    rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  refine ⟨Q, fun f => ?_, fun f hf => ?_⟩
  · rw [ofAmbient_of_mem (hR.model.localRing_subset f.2), ← hQ]
    rfl
  obtain ⟨a, b, hb0, rfl⟩ := hfrac f
  have ha0 : (a : HahnSeries ℝ κ) ≠ 0 := fun h0 => hf (by
    rw [show a = 0 from Subtype.ext h0, map_zero, zero_div])
  have hpa : 0 < absVal (a : HahnSeries ℝ κ) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha0)
  have hpb : 0 < absVal (b : HahnSeries ℝ κ) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hb0)
  have hQb0 : Q₀ b ≠ 0 := fun h0 => by
    have := habs b
    rw [h0, map_zero] at this
    exact hpb.ne this
  rw [map_div₀, hQ, hQ, IntermediateField.coe_div]
  change absVal (Q₀ a / Q₀ b - (a : HahnSeries ℝ κ) / (b : HahnSeries ℝ κ)) <
    absVal ((a : HahnSeries ℝ κ) / (b : HahnSeries ℝ κ))
  rw [div_sub_div _ _ hQb0 hb0, show Q₀ a * (b : HahnSeries ℝ κ) - Q₀ b * (a : HahnSeries ℝ κ) =
    (b : HahnSeries ℝ κ) * (Q₀ a - (a : HahnSeries ℝ κ)) -
      (a : HahnSeries ℝ κ) * (Q₀ b - (b : HahnSeries ℝ κ)) by ring, map_div₀, map_mul, habs b,
    map_div₀,
    ← mul_div_mul_right (absVal (a : HahnSeries ℝ κ)) _ hpb.ne']
  refine (div_lt_div_iff_of_pos_right (mul_pos hpb hpb)).2 (Valuation.map_sub_lt _ ?_ ?_)
  · rw [map_mul, mul_comm]
    exact mul_lt_mul_of_pos_right (hQ₀ a ha0) hpb
  · rw [map_mul]
    exact mul_lt_mul_of_pos_left (hQ₀ b hb0) hpa

end Singularity.Charts.Letter

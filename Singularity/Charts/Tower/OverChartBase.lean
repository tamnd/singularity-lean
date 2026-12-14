/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LogJacInf
import Singularity.Charts.Tower.Maps
import Singularity.Monomialization.Chart.Toric

/-!
# The bottom chart of the tower over a chart

The tower over a monomial chart starts from an affine model `A` of the field `K` and a finite set
`S₁` of non-zero elements of `K`. Its bottom chart `C₁` must have monomial denominators over `A`,
have every element of `S₁` as an adapted monomial, and have a chart constant whose fourth power
lies above a given floor `θ' < 1`. This file finds such a chart, and the ceiling for the radius of
the extra letters.

## Main results

* `Chart.Dominates.isMonomial`: a monomial of a chart is a monomial of every regular local chart
  that dominates it.
* `Chart.Dominates.hasMonomialDenominators`: monomial denominators over a subring pass from a chart
  to every regular local chart that dominates it.
* `Tower.exists_bottomChart`: for a full field with local monomialization, an affine model `A`, a
  finite set `S₁` and `θ' < 1`, there is a monomial chart `C₁` with monomial denominators over
  `A`, every element of `S₁` adapted, and `θ' < logJacInf K C₁ ^ 4`.
* `Tower.exists_ceiling`: for finitely many thresholds below `1` there is a ceiling `ρ₁ > 1` such
  that `1 / ρA` lies strictly between every threshold and `1` for each radius `1 < ρA ≤ ρ₁`.

## The proof

A chart `C'` that dominates `C` has `R_C ⊆ R_{C'}`, and each monomial coordinate of `C` is a
monomial of `C'`. So the units and the monomial coordinates of `C` are monomials of `C'`, and
products and integer powers of monomials are monomials. For the denominators, take `f ∈ R_{C'}`:
domination gives a monomial `b ∈ R_C` of `C'` with `f b ∈ R_C`, and the denominators of `C` over
`A` give monomials `b₁, b₂ ∈ A` of `C` with `b b₁ ∈ A` and `f b b₂ ∈ A`. Then `b b₁ b₂ ∈ A` is a
monomial of `C'` and `f b b₁ b₂ ∈ A`.

For the bottom chart, local monomialization gives a monomial chart `C_A` with monomial
denominators over `A` and `S₁` adapted. The chart constant tends to `1` along domination: there is
a monomial chart `C₁` that dominates `C_A`, keeps `S₁` adapted and has `θ'^{1/4} < logJacInf K C₁`.
Raising to the fourth power gives `θ' < logJacInf K C₁ ^ 4`, and the denominators pass from `C_A`
to `C₁`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- A monomial of the chart `C` is a monomial of every regular local chart `C'` that dominates
`C`. -/
theorem Chart.Dominates.isMonomial {C C' : Chart k κ} (hC : IsRegularLocalChart L C)
    (hC' : IsRegularLocalChart L C') (hd : C'.Dominates C) {f : HahnSeries ℝ κ}
    (hf : IsMonomial C f) : IsMonomial C' f :=
  isMonomial_of_subchart hC.model.2.2.2 hC'.model.2.2.2 hC'.z_ne_zero hd.ring_le hd.2 hf

/-- Monomial denominators over the subring `A` pass from the chart `C` to every regular local
chart `C'` that dominates `C`. -/
theorem Chart.Dominates.hasMonomialDenominators {C C' : Chart k κ}
    (hC : IsRegularLocalChart L C) (hC' : IsRegularLocalChart L C') (hd : C'.Dominates C)
    {A : Subring (HahnSeries ℝ κ)} (hA : HasMonomialDenominators C (A : Set (HahnSeries ℝ κ))) :
    HasMonomialDenominators C' (A : Set (HahnSeries ℝ κ)) :=
  hasMonomialDenominators_trans hC'.z_ne_zero (hA.1.trans (SetLike.coe_subset_coe.2 hd.ring_le))
    hd.1 fun d hd' => by
      obtain ⟨b, hbA, hb, hdb⟩ := hA.2 d hd'
      exact ⟨b, hbA, hd.isMonomial hC hC' hb, hdb⟩

namespace Tower

/-- **The bottom chart.** Let `K` be a full field with local monomialization, `A` an affine model
of `K`, `S₁` a finite set of non-zero elements of `K` and `θ' < 1`. Then some monomial chart `C₁`
of `K` has monomial denominators over `A`, has every element of `S₁` as an adapted monomial, and
satisfies `θ' < logJacInf K C₁ ^ 4`. -/
theorem exists_bottomChart {K : IntermediateField k (HahnSeries ℝ κ)} (hLM : HasLM K)
    (hfull : IsFull K) {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn K A)
    (S₁ : Finset (HahnSeries ℝ κ)) (hS₁ : ∀ x ∈ S₁, x ∈ K ∧ x ≠ 0) {θ' : ℝ≥0} (hθ' : θ' < 1) :
    ∃ C₁ : Chart k κ, IsMonomialChart K C₁ ∧
      HasMonomialDenominators C₁ (A : Set (HahnSeries ℝ κ)) ∧ (∀ x ∈ S₁, IsAdapted C₁ x) ∧
      θ' < Bridge.logJacInf K C₁ ^ 4 := by
  obtain ⟨C₀, hC₀, hden₀, -⟩ := hLM A hA S₁ hS₁
  have h4 : (0 : ℝ) < ((4 : ℕ) : ℝ)⁻¹ := by norm_num
  obtain ⟨C₁, hC₁, hd, had, hlt⟩ := Bridge.exists_dominates_adapted_lt_logJacInf hLM hfull hC₀
    (NNReal.rpow_lt_one hθ' h4) S₁ hS₁
  refine ⟨C₁, hC₁, hd.hasMonomialDenominators (A := A.toSubring) hC₀.toIsRegularLocalChart
    hC₁.toIsRegularLocalChart hden₀, had, ?_⟩
  calc θ' = (θ' ^ ((4 : ℕ) : ℝ)⁻¹) ^ 4 := (NNReal.rpow_inv_natCast_pow θ' four_ne_zero).symm
    _ < Bridge.logJacInf K C₁ ^ 4 := pow_lt_pow_left₀ hlt (zero_le _) four_ne_zero

/-- **The ceiling for the radius of the extra letters.** For finitely many thresholds `ρh i < 1`
there is `ρ₁ > 1` such that, for every radius `1 < ρA ≤ ρ₁` and every `r` with `ρA r = 1`, the
value `r` lies strictly between every threshold and `1`. -/
theorem exists_ceiling {n : ℕ} (ρh : Fin n → ℝ≥0) (hρh : ∀ i, ρh i < 1) :
    ∃ ρ₁ : ℝ≥0, 1 < ρ₁ ∧ ∀ ρA r : ℝ≥0, 1 < ρA → ρA ≤ ρ₁ → ρA * r = 1 →
      (∀ i, ρh i < r) ∧ r < 1 := by
  set m : ℝ≥0 := max 2⁻¹ (Finset.univ.sup ρh) with hm
  have hm1 : m < 1 := max_lt (by norm_num)
    ((Finset.sup_lt_iff zero_lt_one).2 fun i _ => hρh i)
  set ρ' : ℝ≥0 := (1 + m) / 2 with hρ'
  have hmρ' : m < ρ' := by rw [hρ', lt_div_iff₀ two_pos]; linarith
  have hρ'1 : ρ' < 1 := by rw [hρ', div_lt_iff₀ two_pos]; linarith
  have hρ'0 : 0 < ρ' := lt_of_le_of_lt (zero_le _) hmρ'
  refine ⟨ρ'⁻¹, one_lt_inv₀ hρ'0 |>.2 hρ'1, fun ρA r hρA hle hr => ?_⟩
  have hρA0 : 0 < ρA := zero_lt_one.trans hρA
  have hr' : r = ρA⁻¹ := eq_inv_of_mul_eq_one_right hr
  have hρ'r : ρ' ≤ r := by
    rw [hr']
    calc ρ' = ρ'⁻¹⁻¹ := (inv_inv ρ').symm
      _ ≤ ρA⁻¹ := inv_anti₀ hρA0 hle
  refine ⟨fun i => ?_, by rw [hr']; exact inv_lt_one_of_one_lt₀ hρA⟩
  calc ρh i ≤ Finset.univ.sup ρh := Finset.le_sup (Finset.mem_univ i)
    _ ≤ m := le_max_right _ _
    _ < ρ' := hmρ'
    _ ≤ r := hρ'r

end Tower

end Singularity.Charts

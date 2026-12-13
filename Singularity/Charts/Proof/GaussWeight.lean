/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.FormalFlow

/-!
# The weighted Gauss norm of a formal flow

Let `F` be a formal flow of `L` with map `α`. The weight of the coefficient of index `m` of `α(y)`
at `Λ` is `|coeff_m α(y)| Λ^m`, and the weighted Gauss norm is `N_Λ(y) = sup_m |coeff_m α(y)| Λ^m`.
The flow is norm-nonincreasing at `Λ` exactly when `N_Λ(y) ≤ |y|` for every `y`.

If the coefficients of `α(y)` and `α(z)` are bounded at some `Λ' > Λ`, their weights at `Λ` tend to
`0`, so the supremum is attained, and `N_Λ` is multiplicative: take the least indices `i₀` and `j₀`
at which the maxima are attained; in the Leibniz sum for the coefficient of index `i₀ + j₀` of
`α(y z)`, the term `(i₀, j₀)` has weight `N_Λ(y) N_Λ(z)` and every other term has smaller weight.

**The inverse trick.** If the coefficients of every `α(y)` are bounded at `Λ'`, then `F` is
norm-nonincreasing at every `Λ < Λ'`. Indeed `N_Λ(y) ≥ |y|` (the constant coefficient is `y`),
`N_Λ(1) ≤ 1`, and multiplicativity gives `N_Λ(y) N_Λ(y⁻¹) ≤ 1`, so `N_Λ(y) ≤ |y|`. This replaces
an incomparability argument for extensions of absolute values; it needs neither a subfield over
which `L` is algebraic nor agreement on one, only boundedness of every `α(y)`.

## Main definitions

* `Charts.FormalFlow.coeffWeight`: the weight `|coeff_m α(y)| Λ^m`.
* `Charts.FormalFlow.gaussWeight`: the weighted Gauss norm `N_Λ(y)`.

## Main statements

* `Charts.FormalFlow.coeffWeight_add_le`, `Charts.FormalFlow.coeffWeight_mul_le`: the weights
  of a sum and a product.
* `Charts.FormalFlow.absVal_le_gaussWeight`: `|y| ≤ N_Λ(y)`.
* `Charts.FormalFlow.exists_least_eq_gaussWeight`: under decay, the supremum is attained, at a
  least index.
* `Charts.FormalFlow.gaussWeight_mul`: under decay, `N_Λ` is multiplicative.
* `Charts.FormalFlow.isNormNonincreasingAt_of_bounded`: the inverse trick.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

local notation "Ω" => HahnSeries ℝ κ

namespace FormalFlow

variable (F : FormalFlow L)

/-- The weight `|coeff_m α(y)| Λ^m` of the coefficient of index `m` of `α(y)` at `Λ`. -/
noncomputable def coeffWeight (Λ : ℝ≥0) (y : L) (m : ℕ) : ℝ≥0 :=
  absVal ((PowerSeries.coeff m (F.toAlgHom y) : L) : Ω) * Λ ^ m

/-- The weighted Gauss norm `N_Λ(y) = sup_m |coeff_m α(y)| Λ^m` of `α(y)` at `Λ`. It is `0` when
the weights are unbounded. -/
noncomputable def gaussWeight (Λ : ℝ≥0) (y : L) : ℝ≥0 :=
  ⨆ m, F.coeffWeight Λ y m

variable {F} {Λ Λ' : ℝ≥0}

/-- The weight of index `0` is `|y|`. -/
theorem coeffWeight_zero (Λ : ℝ≥0) (y : L) : F.coeffWeight Λ y 0 = absVal (y : Ω) := by
  rw [coeffWeight, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    F.constantCoeff_eq]

/-- The weights of `0` vanish. -/
theorem coeffWeight_zero_left (Λ : ℝ≥0) (m : ℕ) : F.coeffWeight Λ 0 m = 0 := by
  simp [coeffWeight]

/-- The weights of `1` are at most `1`. -/
theorem coeffWeight_one_le (Λ : ℝ≥0) (m : ℕ) : F.coeffWeight Λ 1 m ≤ 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [coeffWeight_zero, OneMemClass.coe_one, map_one]
  · simp [coeffWeight, map_one, PowerSeries.coeff_one, hm]

/-- The weights increase with `Λ`. -/
theorem coeffWeight_mono (h : Λ ≤ Λ') (y : L) (m : ℕ) :
    F.coeffWeight Λ y m ≤ F.coeffWeight Λ' y m :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le h m) zero_le

/-- The weight of a sum is at most the larger weight. -/
theorem coeffWeight_add_le (Λ : ℝ≥0) (y z : L) (m : ℕ) :
    F.coeffWeight Λ (y + z) m ≤ max (F.coeffWeight Λ y m) (F.coeffWeight Λ z m) := by
  unfold coeffWeight
  rw [map_add, map_add, IntermediateField.coe_add, ← max_mul_of_nonneg _ _ zero_le]
  exact mul_le_mul_of_nonneg_right (Valuation.map_add _ _ _) zero_le

/-- A term of the Leibniz sum: `|coeff_i α(y) coeff_j α(z)| Λ^(i+j)` is the product of the
weights. -/
theorem coeffWeight_mul_coeffWeight (Λ : ℝ≥0) (y z : L) (i j : ℕ) :
    F.coeffWeight Λ y i * F.coeffWeight Λ z j =
      absVal (((PowerSeries.coeff i (F.toAlgHom y) * PowerSeries.coeff j (F.toAlgHom z) : L)) :
        Ω) * Λ ^ (i + j) := by
  rw [coeffWeight, coeffWeight, IntermediateField.coe_mul, map_mul, pow_add]
  ring

/-- If the weights of `y` are at most `A` and those of `z` at most `B`, the weights of `y z` are
at most `A B`, by the Leibniz formula. -/
theorem coeffWeight_mul_le {A B : ℝ≥0} {y z : L} (hy : ∀ i, F.coeffWeight Λ y i ≤ A)
    (hz : ∀ j, F.coeffWeight Λ z j ≤ B) (m : ℕ) : F.coeffWeight Λ (y * z) m ≤ A * B := by
  rcases eq_or_ne (Λ ^ m) 0 with h0 | h0
  · rw [coeffWeight, h0, mul_zero]
    exact zero_le
  have hpos := pos_iff_ne_zero.2 h0
  rw [coeffWeight, ← le_div_iff₀ hpos, map_mul, PowerSeries.coeff_mul,
    AddSubmonoidClass.coe_finsetSum]
  refine Valuation.map_sum_le _ fun p hp => ?_
  rw [le_div_iff₀ hpos, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, ← coeffWeight_mul_coeffWeight]
  exact mul_le_mul' (hy _) (hz _)

/-- A weight is at most the weighted Gauss norm, when the weights are bounded. -/
theorem coeffWeight_le_gaussWeight {y : L} (h : BddAbove (Set.range (F.coeffWeight Λ y)))
    (m : ℕ) : F.coeffWeight Λ y m ≤ F.gaussWeight Λ y :=
  le_ciSup h m

/-- `|y| ≤ N_Λ(y)`, when the weights are bounded. -/
theorem absVal_le_gaussWeight {y : L} (h : BddAbove (Set.range (F.coeffWeight Λ y))) :
    absVal (y : Ω) ≤ F.gaussWeight Λ y :=
  coeffWeight_zero (F := F) Λ y ▸ coeffWeight_le_gaussWeight h 0

/-- `N_Λ(y) ≤ B` when every weight is at most `B`. -/
theorem gaussWeight_le {y : L} {B : ℝ≥0} (h : ∀ m, F.coeffWeight Λ y m ≤ B) :
    F.gaussWeight Λ y ≤ B :=
  ciSup_le h

/-- Bounded weights at `Λ' > Λ` decay at `Λ`: they are eventually below every `ε > 0`. -/
theorem exists_coeffWeight_lt (hΛ : Λ < Λ') {y : L} {B : ℝ≥0}
    (hB : ∀ m, F.coeffWeight Λ' y m ≤ B) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ n, ∀ m, n ≤ m → F.coeffWeight Λ y m < ε := by
  have hΛ' : Λ' ≠ 0 := (pos_of_gt hΛ).ne'
  have hq : Λ / Λ' < 1 := (div_lt_one (pos_of_gt hΛ)).2 hΛ
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one zero_le hq).const_mul B
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  refine ⟨n, fun m hm => lt_of_le_of_lt ?_ (hn m hm)⟩
  have he : F.coeffWeight Λ y m = F.coeffWeight Λ' y m * (Λ / Λ') ^ m := by
    rw [coeffWeight, coeffWeight, div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero m hΛ')]
  rw [he]
  exact mul_le_mul_of_nonneg_right (hB m) zero_le

/-- Under decay, the weighted Gauss norm of `y ≠ 0` is attained, at a least index `i`: the weight
of `i` is `N_Λ(y)` and the weights of smaller indices are smaller. -/
theorem exists_least_eq_gaussWeight (hΛ : Λ < Λ') {y : L} {B : ℝ≥0}
    (hB : ∀ m, F.coeffWeight Λ' y m ≤ B) (hy : y ≠ 0) :
    ∃ i, F.coeffWeight Λ y i = F.gaussWeight Λ y ∧
      ∀ j < i, F.coeffWeight Λ y j < F.gaussWeight Λ y := by
  classical
  have hy0 : 0 < absVal (y : Ω) := pos_iff_ne_zero.2 (by simpa using hy)
  obtain ⟨n, hn⟩ := exists_coeffWeight_lt hΛ hB hy0
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_max_image (Finset.range (n + 1)) (F.coeffWeight Λ y)
    ⟨0, by simp⟩
  have hmax : ∀ m, F.coeffWeight Λ y m ≤ F.coeffWeight Λ y i₁ := fun m => by
    rcases le_or_gt m n with hm | hm
    · exact hi₁ m (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    · exact ((hn m hm.le).trans_eq (coeffWeight_zero Λ y).symm).le.trans
        (hi₁ 0 (by simp))
  have hN : F.gaussWeight Λ y = F.coeffWeight Λ y i₁ :=
    le_antisymm (gaussWeight_le hmax) (coeffWeight_le_gaussWeight ⟨_, by
      rintro _ ⟨m, rfl⟩; exact hmax m⟩ i₁)
  have hex : ∃ i, F.coeffWeight Λ y i = F.gaussWeight Λ y := ⟨i₁, hN.symm⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, fun j hj => lt_of_le_of_ne (hN ▸ hmax j) ?_⟩
  exact Nat.find_min hex hj

/-- **The weighted Gauss norm is multiplicative under decay.** If the weights of `y` and `z` are
bounded at `Λ' > Λ`, then `N_Λ(y z) = N_Λ(y) N_Λ(z)`. -/
theorem gaussWeight_mul (hΛ : Λ < Λ') {y z : L} {A B : ℝ≥0}
    (hA : ∀ m, F.coeffWeight Λ' y m ≤ A) (hB : ∀ m, F.coeffWeight Λ' z m ≤ B) :
    F.gaussWeight Λ (y * z) = F.gaussWeight Λ y * F.gaussWeight Λ z := by
  have bdd : ∀ {x : L} {C : ℝ≥0}, (∀ m, F.coeffWeight Λ' x m ≤ C) →
      BddAbove (Set.range (F.coeffWeight Λ x)) := fun h =>
    ⟨_, by rintro _ ⟨m, rfl⟩; exact (coeffWeight_mono hΛ.le _ m).trans (h m)⟩
  have hle := fun m => coeffWeight_mul_le (coeffWeight_le_gaussWeight (bdd hA))
    (coeffWeight_le_gaussWeight (bdd hB)) m
  rcases eq_or_ne y 0 with rfl | hy
  · simp [gaussWeight, coeffWeight_zero_left]
  rcases eq_or_ne z 0 with rfl | hz
  · simp [gaussWeight, coeffWeight_zero_left]
  refine le_antisymm (gaussWeight_le hle) ?_
  obtain ⟨i₀, hi₀, hi⟩ := exists_least_eq_gaussWeight hΛ hA hy
  obtain ⟨j₀, hj₀, hj⟩ := exists_least_eq_gaussWeight hΛ hB hz
  have hNy : 0 < F.gaussWeight Λ y :=
    (pos_iff_ne_zero.2 (by simpa using hy) : 0 < absVal (y : Ω)).trans_le
      (absVal_le_gaussWeight (bdd hA))
  have hNz : 0 < F.gaussWeight Λ z :=
    (pos_iff_ne_zero.2 (by simpa using hz) : 0 < absVal (z : Ω)).trans_le
      (absVal_le_gaussWeight (bdd hB))
  have hprod := coeffWeight_mul_coeffWeight (F := F) Λ y z i₀ j₀
  rw [hi₀, hj₀] at hprod
  refine le_trans (le_of_eq ?_) (coeffWeight_le_gaussWeight ⟨_, by
    rintro _ ⟨m, rfl⟩; exact hle m⟩ (i₀ + j₀))
  rw [coeffWeight, map_mul, PowerSeries.coeff_mul, AddSubmonoidClass.coe_finsetSum,
    Valuation.map_sum_eq_of_lt _
      (j := (i₀, j₀)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl), hprod]
  · intro p hp
    obtain ⟨hp, hne⟩ := Finset.mem_sdiff.1 hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    refine lt_of_mul_lt_mul_right (a := Λ ^ (i₀ + j₀)) ?_ zero_le
    rw [← hprod, ← hsum, ← coeffWeight_mul_coeffWeight]
    rcases lt_trichotomy p.1 i₀ with h | h | h
    · exact (mul_le_mul_of_nonneg_left (coeffWeight_le_gaussWeight (bdd hB) _)
        zero_le).trans_lt
        (mul_lt_mul_of_pos_right (hi _ h) hNz)
    · exact absurd (Prod.ext h (show p.2 = j₀ by omega)) (by simpa using hne)
    · exact (mul_le_mul_of_nonneg_right (coeffWeight_le_gaussWeight (bdd hA) _)
        zero_le).trans_lt
        (mul_lt_mul_of_pos_left (hj _ (by omega)) hNy)

/-- **The inverse trick.** If the coefficients of every `α(y)` are bounded at `Λ'`, then the flow
is norm-nonincreasing at every `Λ < Λ'`: `N_Λ(y) N_Λ(y⁻¹) = N_Λ(1) ≤ 1` and `|y⁻¹| ≤ N_Λ(y⁻¹)`
give `N_Λ(y) ≤ |y|`. -/
theorem isNormNonincreasingAt_of_bounded (hΛ : Λ < Λ')
    (h : ∀ y : L, ∃ B : ℝ≥0, ∀ m, F.coeffWeight Λ' y m ≤ B) :
    IsNormNonincreasingAt L F.toAlgHom Λ := by
  intro y m
  rw [seriesCoeff, ofAmbient_coe]
  change F.coeffWeight Λ y m ≤ _
  rcases eq_or_ne y 0 with rfl | hy
  · rw [coeffWeight_zero_left]
    exact zero_le
  obtain ⟨A, hA⟩ := h y
  obtain ⟨B, hB⟩ := h y⁻¹
  have bdd : ∀ {x : L} {C : ℝ≥0}, (∀ m, F.coeffWeight Λ' x m ≤ C) →
      BddAbove (Set.range (F.coeffWeight Λ x)) := fun h =>
    ⟨_, by rintro _ ⟨m, rfl⟩; exact (coeffWeight_mono hΛ.le _ m).trans (h m)⟩
  have hmul := gaussWeight_mul hΛ hA hB
  rw [mul_inv_cancel₀ hy] at hmul
  have h1 : F.gaussWeight Λ y * F.gaussWeight Λ y⁻¹ ≤ 1 :=
    hmul ▸ gaussWeight_le (coeffWeight_one_le Λ)
  have hinv : absVal ((y⁻¹ : L) : Ω) = (absVal (y : Ω))⁻¹ := by
    rw [IntermediateField.coe_inv, map_inv₀]
  have hy0 : absVal (y : Ω) ≠ 0 := by simpa using hy
  have h2 := (mul_le_mul_of_nonneg_left (absVal_le_gaussWeight (bdd hB)) zero_le).trans h1
  rw [hinv, ← div_eq_mul_inv, div_le_one (pos_iff_ne_zero.2 hy0)] at h2
  exact (coeffWeight_le_gaussWeight (bdd hA) m).trans h2

end FormalFlow

end Singularity.Charts

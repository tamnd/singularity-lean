/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.OutsideArtinSchreierState
import Singularity.Monomialization.OneVariable.OutsideRootCount

/-!
# The residual count of the ramified Artin-Schreier example

Example 16.5.5 of Volume 10 of the handbook, step 7, the residual polynomial and the residual count. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)`, `τ = ∑_{n ≥ 1} x^{-1/p^n}`, `f ∈ Ω` of positive order, `U = xτ + xf` and `ψ = Y^p - x^{p-1} Y - x^{p-1}`. The book takes `u = U`, `a_0 = x^{p-1}`, the chart `S = (k[x]_{(x)}; x; ;)` of `l`, `e = p` and `g = p - 1`:

* `|U^a x^b| = 1` exactly for the multiples of `(p, -(p - 1))`, since `|U| = |x|^{1 - 1/p}`;
* the coefficients `ψ_0 = ψ_1 = -x^{p-1}` and `ψ_p = 1` are monomials of `S`;
* `|ψ_0| = |ψ_p U^p| = |x|^{p-1}`, while `|ψ_1 U| = |x|^{p-1} |U|` is smaller, so `N_0 = {0, p}` and `n_0 = 0`;
* `c_0 = 1`, `c_1 = ψ_p x^{p-1} / ψ_0 = -1` and `c_m = 0` for `m ≥ 2`, so `ψ̄'(Z) = 1 - Z`;
* `ζ = U^p / x^{p-1} = 1 + xτ + x f^p` has residue `1`, a simple root of `ψ̄'`, so the residual count gives `pot(l, U, ψ) = p · 1`, in accordance with step 2 (`pot_artinSchreierExample`).

## Main results

* `artinSchreierExamplePoly`: the polynomial `ψ` over `l`.
* `absVal_div_sub_one_lt_artinSchreierExample`, `absVal_div_artinSchreierExample` and `residue_div_artinSchreierExample`: `|ζ - 1| < 1`, so `|ζ| = 1` and `ζ̄ = 1`.
* `absVal_pow_artinSchreierExample`: `|U|^p = |x|^{p-1}`.
* `zMonomial_artinSchreierExample` and `adjMonomial_artinSchreierExample`: `x^g = x^{p-1}` and `U^e x^{-g} = ζ`.
* `absVal_adjMonomial_eq_one_iff_artinSchreierExample`: `|U^a x^b| = 1` exactly for the multiples of `(p, -(p - 1))`.
* `isMonomial_coeff_artinSchreierExample`: the coefficients of `ψ` are monomials of `S`.
* `dominantIndices_artinSchreierExample` and `leastDominant_artinSchreierExample`: `N_0 = {0, p}` and `n_0 = 0`.
* `residualCoeff_one_artinSchreierExample` and `residualPoly_artinSchreierExample`: `c_1 = -1` and `ψ̄'(Z) = 1 - Z`.
* `rootMultiplicity_residualPoly_artinSchreierExample`: `ζ̄ = 1` is a simple root of `ψ̄'`.
* `pot_eq_mul_rootMultiplicity_artinSchreierExample`: the residual count `pot(l, U, ψ) = p mult_ζ̄(ψ̄')`.

## Choices

The chart `S` is `AbhyankarPoint.monomialChart k (fun _ : Fin 1 => x)`, as in `OneVariable/OutsideRootCount.lean`, and the exponent `g = p - 1` is the natural number `p - 1` cast to `ℤ`. The residual count needs `Ω` algebraically closed, as in `OneVariable/ResidualCount.lean`, and `k` of characteristic `p`.

## What is not proved

The reduced polynomial `ψ'` over `l' = k(x')` with `pot' = 0` of step 7 and the new state of step 10 are in `OneVariable/OutsideArtinSchreierReduced.lean`. The monomial chart of step 9 is in `OneVariable/OutsideArtinSchreierChart.lean`, and the resolving chart in `OneVariable/OutsideArtinSchreierResolving.lean`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts HahnSeries

attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {p : ℕ} {x U f : HahnSeries ℝ κ}

variable (k) in
/-- Example 16.5.5 of Volume 10: the polynomial `ψ = Y^p - x^{p-1} Y - x^{p-1}` over `l = k(x)`, written `Y^p - (x^{p-1} Y + x^{p-1})` as in `pot_artinSchreierExample`. -/
noncomputable def artinSchreierExamplePoly (x : HahnSeries ℝ κ) (p : ℕ) :
    Polynomial (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) :=
  X ^ p - (Polynomial.C ⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩ * X +
    Polynomial.C ⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩)

section Unit

variable [hp : Fact p.Prime] [CharP κ p]

/-- Example 16.5.5 of Volume 10, step 5: `ζ - 1 = xτ + x f^p` has absolute value less than `1`. -/
theorem absVal_div_sub_one_lt_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal (U ^ p / x ^ (p - 1) - 1) < 1 := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hx1 : absVal x < 1 := by
    rw [hx]
    exact absVal_lt_one_of_order_pos (by rw [order_single one_ne_zero]; exact one_pos)
  have hxτ : absVal (x * artinSchreierRoot κ p) < 1 := by
    rw [map_mul, ← absVal_eq_mul_artinSchreierExample hU hf]
    exact absVal_lt_one_artinSchreierExample hx hU hf
  rw [div_artinSchreierExample hx0 (pow_sub_artinSchreierRoot_eq_inv hx) hU, add_assoc,
    add_sub_cancel_left]
  refine lt_of_le_of_lt ((absVal (κ := κ)).map_add _ _) (max_lt hxτ ?_)
  rw [map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) (absVal_lt_one_of_order_pos hf).le)) hx1

/-- Example 16.5.5 of Volume 10, step 5: `|ζ| = 1` for `ζ = U^p / x^{p-1}`. -/
theorem absVal_div_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal (U ^ p / x ^ (p - 1)) = 1 := by
  rw [← add_sub_cancel (1 : HahnSeries ℝ κ) (U ^ p / x ^ (p - 1))]
  exact absVal_one_add_of_absVal_lt_one (absVal_div_sub_one_lt_artinSchreierExample hx hU hf)

/-- Example 16.5.5 of Volume 10, step 5: the residue of `ζ = U^p / x^{p-1}` is `1`. -/
theorem residue_div_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    residue (U ^ p / x ^ (p - 1)) = 1 := by
  rw [← add_sub_cancel (1 : HahnSeries ℝ κ) (U ^ p / x ^ (p - 1)), residue_add,
    residue_eq_zero_of_absVal_lt_one (absVal_div_sub_one_lt_artinSchreierExample hx hU hf),
    add_zero]
  simp [residue, HahnSeries.coeff_one]

/-- Example 16.5.5 of Volume 10, step 5: `|U|^p = |x|^{p-1}`. -/
theorem absVal_pow_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal U ^ p = absVal x ^ (p - 1) := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have h := absVal_div_artinSchreierExample hx hU hf
  rw [map_div₀, map_pow, map_pow, div_eq_one_iff_eq (pow_ne_zero _
    ((Valuation.ne_zero_iff _).2 hx0))] at h
  exact h

end Unit

/-- Example 16.5.5 of Volume 10: for `g = p - 1`, the monomial `x^g` of `S` is `x^{p-1}`. -/
theorem zMonomial_artinSchreierExample (x : HahnSeries ℝ κ) (p : ℕ) :
    zMonomial (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x)
      (fun _ => ((p - 1 : ℕ) : ℤ)) = x ^ (p - 1) := by
  change ∏ _i : Fin 1, x ^ (((p - 1 : ℕ) : ℤ)) = x ^ (p - 1)
  simp

/-- Example 16.5.5 of Volume 10: for `e = p` and `g = p - 1`, the unit monomial `U^e x^{-g}` is `ζ = U^p / x^{p-1}`. -/
theorem adjMonomial_artinSchreierExample (x U : HahnSeries ℝ κ) (p : ℕ) :
    adjMonomial (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x) U
      (((p ^ 1 : ℕ) : ℤ), -fun _ => ((p - 1 : ℕ) : ℤ)) = U ^ p / x ^ (p - 1) := by
  rw [adjMonomial, zMonomial_neg, zMonomial_artinSchreierExample, pow_one, zpow_natCast,
    div_eq_mul_inv]

/-- Example 16.5.5 of Volume 10: `b_1 (1 - 1/p) + b_2 = 0` exactly for the multiples `b` of `(p, -(p - 1))`. -/
theorem exists_eq_smul_iff_artinSchreierExample (hp0 : (p : ℝ) ≠ 0) (hp1 : 1 ≤ p)
    (b : ℤ × (Fin 1 → ℤ)) :
    (b.1 : ℝ) * (1 - (p : ℝ)⁻¹) + (b.2 0 : ℝ) = 0 ↔
      ∃ t : ℤ, b = t • (((p ^ 1 : ℕ) : ℤ), -fun _ => ((p - 1 : ℕ) : ℤ)) := by
  have hc : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
  constructor
  · intro h
    have h1 : (b.1 : ℝ) * ((p : ℝ) - 1) + (p : ℝ) * (b.2 0 : ℝ) = 0 := by
      linear_combination (p : ℝ) * h + (b.1 : ℝ) * mul_inv_cancel₀ hp0
    have h2 : b.1 * ((p : ℤ) - 1) + (p : ℤ) * b.2 0 = 0 := by exact_mod_cast h1
    refine ⟨b.1 + b.2 0, Prod.ext ?_ (funext fun i => ?_)⟩
    · simp only [Prod.smul_fst, smul_eq_mul, pow_one]
      linear_combination (-1 : ℤ) * h2
    · rw [Fin.fin_one_eq_zero i]
      simp only [Prod.smul_snd, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hc]
      linear_combination h2
  · rintro ⟨t, rfl⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, pow_one,
      hc]
    push_cast
    linear_combination (-(t : ℝ)) * mul_inv_cancel₀ hp0

/-- Example 16.5.5 of Volume 10: `|U^a x^b| = 1` exactly for the multiples of `(p, -(p - 1))`, since `|U| = |x|^{1 - 1/p}`. -/
theorem absVal_adjMonomial_eq_one_iff_artinSchreierExample [hp : Fact p.Prime]
    (hx : x = single 1 1) (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order)
    (b : ℤ × (Fin 1 → ℤ)) :
    absVal (adjMonomial (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x) U b) = 1 ↔
      ∃ t : ℤ, b = t • (((p ^ 1 : ℕ) : ℤ), -fun _ => ((p - 1 : ℕ) : ℤ)) := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hs0 : single (1 - (p : ℝ)⁻¹) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  have hU0 : U ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_artinSchreierExample hx hU hf]
    exact (Valuation.ne_zero_iff absVal).2 hs0)
  have hUo : U.order = 1 - (p : ℝ)⁻¹ := by
    rw [order_eq_of_absVal_eq hU0 hs0 (absVal_artinSchreierExample hx hU hf),
      order_single one_ne_zero]
  have hxo : x.order = 1 := by
    rw [hx, order_single one_ne_zero]
  have hz : zOrder (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x) b.2 = (b.2 0 : ℝ) := by
    change ∑ i : Fin 1, (b.2 i : ℝ) * x.order = _
    rw [Fin.sum_univ_one, hxo, mul_one]
  refine (absVal_adjMonomial_eq_one_iff (C := AbhyankarPoint.monomialChart k fun _ : Fin 1 => x)
    hU0 (fun _ => hx0) b).trans ?_
  have hω : adjOrder (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x) U b =
      (b.1 : ℝ) * (1 - (p : ℝ)⁻¹) + (b.2 0 : ℝ) := by
    refine (adjOrder_apply (C := AbhyankarPoint.monomialChart k fun _ : Fin 1 => x) (U := U)
      b).trans ?_
    rw [zsmul_eq_mul, hUo, hz]
  rw [hω]
  exact exists_eq_smul_iff_artinSchreierExample (Nat.cast_ne_zero.2 hp.out.ne_zero)
    hp.out.one_lt.le b

section Coeff

variable [hp : Fact p.Prime]

/-- Example 16.5.5 of Volume 10: `ψ_0 = -x^{p-1}`. -/
theorem coeff_zero_artinSchreierExample :
    (((artinSchreierExamplePoly k x p).coeff 0 :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) : HahnSeries ℝ κ) =
        -x ^ (p - 1) := by
  simp [artinSchreierExamplePoly, coeff_X_pow, hp.out.ne_zero.symm]

/-- Example 16.5.5 of Volume 10: `ψ_1 = -x^{p-1}`. -/
theorem coeff_one_artinSchreierExample :
    (((artinSchreierExamplePoly k x p).coeff 1 :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) : HahnSeries ℝ κ) =
        -x ^ (p - 1) := by
  simp [artinSchreierExamplePoly, coeff_X_pow, coeff_C, hp.out.one_lt.ne]

/-- Example 16.5.5 of Volume 10: `ψ_p = 1`. -/
theorem coeff_self_artinSchreierExample :
    (((artinSchreierExamplePoly k x p).coeff p :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) : HahnSeries ℝ κ) = 1 := by
  simp [artinSchreierExamplePoly, coeff_X, coeff_C, hp.out.ne_zero, hp.out.one_lt.ne]

omit hp in
variable (x) in
/-- Example 16.5.5 of Volume 10: the support of `ψ` lies in `{0, 1, p}`. -/
theorem mem_support_artinSchreierExample {n : ℕ}
    (hn : n ∈ (artinSchreierExamplePoly k x p).support) : n = 0 ∨ n = 1 ∨ n = p := by
  rw [mem_support_iff] at hn
  by_contra h
  push Not at h
  exact hn (by
    simp [artinSchreierExamplePoly, coeff_X_pow, coeff_X, coeff_C, h.1, h.2.2, Ne.symm h.2.1])

/-- Example 16.5.5 of Volume 10: `0`, `1` and `p` lie in the support of `ψ`. -/
theorem mem_support_zero_one_self_artinSchreierExample (hx : x = single 1 1) :
    0 ∈ (artinSchreierExamplePoly k x p).support ∧ 1 ∈ (artinSchreierExamplePoly k x p).support ∧
      p ∈ (artinSchreierExamplePoly k x p).support := by
  have hx0 : x ^ (p - 1) ≠ 0 := by
    rw [hx]
    exact pow_ne_zero _ (single_ne_zero one_ne_zero)
  refine ⟨mem_support_iff.2 fun h => hx0 ?_, mem_support_iff.2 fun h => hx0 ?_,
    mem_support_iff.2 fun h => (one_ne_zero (α := HahnSeries ℝ κ)) ?_⟩
  · have h0 := coeff_zero_artinSchreierExample (k := k) (x := x) (p := p)
    rw [h, ZeroMemClass.coe_zero] at h0
    exact neg_eq_zero.1 h0.symm
  · have h1 := coeff_one_artinSchreierExample (k := k) (x := x) (p := p)
    rw [h, ZeroMemClass.coe_zero] at h1
    exact neg_eq_zero.1 h1.symm
  · have h1 := coeff_self_artinSchreierExample (k := k) (x := x) (p := p)
    rw [h, ZeroMemClass.coe_zero] at h1
    exact h1.symm

/-- Example 16.5.5 of Volume 10: the coefficients `ψ_0 = ψ_1 = -x^{p-1}` and `ψ_p = 1` are monomials of `S`. -/
theorem isMonomial_coeff_artinSchreierExample {n : ℕ}
    (hn : n ∈ (artinSchreierExamplePoly k x p).support) :
    IsMonomial (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x)
      (((artinSchreierExamplePoly k x p).coeff n :
        adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) : HahnSeries ℝ κ) := by
  have hneg : IsMonomial (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x) (-x ^ (p - 1)) := by
    refine ⟨-1, ⟨neg_mem (one_mem _), neg_ne_zero.2 one_ne_zero, ?_⟩,
      fun _ => ((p - 1 : ℕ) : ℤ), ?_⟩
    · rw [inv_neg_one]
      exact neg_mem (one_mem _)
    · change -x ^ (p - 1) = -1 * ∏ _i : Fin 1, x ^ (((p - 1 : ℕ) : ℤ))
      simp
  rcases mem_support_artinSchreierExample x hn with rfl | rfl | rfl
  · rw [coeff_zero_artinSchreierExample]
    exact hneg
  · rw [coeff_one_artinSchreierExample]
    exact hneg
  · rw [coeff_self_artinSchreierExample]
    refine ⟨1, ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩, 0, ?_⟩
    simp

variable [CharP κ p]

/-- Example 16.5.5 of Volume 10: `|ψ_n U^n| ≤ |x|^{p-1}` on the support of `ψ`, with equality exactly for `n = 0` and `n = p`. -/
theorem absVal_coeff_mul_pow_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) {n : ℕ}
    (hn : n ∈ (artinSchreierExamplePoly k x p).support) :
    (absVal (((artinSchreierExamplePoly k x p).coeff n :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) : HahnSeries ℝ κ) *
        absVal U ^ n = absVal x ^ (p - 1) ↔ n = 0 ∨ n = p) ∧
    absVal (((artinSchreierExamplePoly k x p).coeff n :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) : HahnSeries ℝ κ) *
        absVal U ^ n ≤ absVal x ^ (p - 1) := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hxp : 0 < absVal x ^ (p - 1) := pow_pos ((Valuation.pos_iff _).2 hx0) _
  have hU1 := absVal_lt_one_artinSchreierExample hx hU hf
  have hp1 := hp.out.one_lt
  rcases mem_support_artinSchreierExample x hn with rfl | rfl | rfl
  · rw [coeff_zero_artinSchreierExample, Valuation.map_neg, map_pow, pow_zero, mul_one]
    exact ⟨iff_of_true rfl (Or.inl rfl), le_rfl⟩
  · rw [coeff_one_artinSchreierExample, Valuation.map_neg, map_pow, pow_one]
    have hlt : absVal x ^ (p - 1) * absVal U < absVal x ^ (p - 1) := mul_lt_of_lt_one_right hxp hU1
    exact ⟨iff_of_false hlt.ne (by omega), hlt.le⟩
  · rw [coeff_self_artinSchreierExample, map_one, one_mul, absVal_pow_artinSchreierExample hx hU hf]
    exact ⟨iff_of_true rfl (Or.inr rfl), le_rfl⟩

/-- Example 16.5.5 of Volume 10: the dominant indices of `ψ` at `U` are `N_0 = {0, p}`. -/
theorem dominantIndices_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    dominantIndices (artinSchreierExamplePoly k x p) U = {0, p} := by
  have h0 := (mem_support_zero_one_self_artinSchreierExample (k := k) (p := p) hx).1
  have hval := fun {n : ℕ} (hn : n ∈ (artinSchreierExamplePoly k x p).support) =>
    absVal_coeff_mul_pow_artinSchreierExample hx hU hf hn
  ext n
  rw [dominantIndices, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hn, hle⟩
    refine (hval hn).1.1 (le_antisymm (hval hn).2 ?_)
    have h := hle 0 h0
    rwa [((hval h0).1.2 (Or.inl rfl))] at h
  · intro h
    have hn : n ∈ (artinSchreierExamplePoly k x p).support := by
      rcases h with rfl | rfl
      · exact h0
      · exact (mem_support_zero_one_self_artinSchreierExample hx).2.2
    refine ⟨hn, fun n' hn' => ?_⟩
    rw [(hval hn).1.2 h]
    exact (hval hn').2

/-- Example 16.5.5 of Volume 10: the least dominant index is `n_0 = 0`. -/
theorem leastDominant_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    leastDominant (artinSchreierExamplePoly k x p) U = 0 := by
  refine Nat.le_zero.1 (leastDominant_le ?_)
  rw [dominantIndices_artinSchreierExample hx hU hf]
  exact Finset.mem_insert_self _ _

/-- Example 16.5.5 of Volume 10: `c_1 = ψ_p x^{p-1} / ψ_0 = -1`. -/
theorem residualCoeff_one_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    residualCoeff (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x)
      (artinSchreierExamplePoly k x p) U (fun _ => ((p - 1 : ℕ) : ℤ)) p 1 = -1 := by
  have hx0 : x ^ (p - 1) ≠ 0 := by
    rw [hx]
    exact pow_ne_zero _ (single_ne_zero one_ne_zero)
  have hp' : p ∈ dominantIndices (artinSchreierExamplePoly k x p) U := by
    rw [dominantIndices_artinSchreierExample hx hU hf]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [residualCoeff, leastDominant_artinSchreierExample hx hU hf, zero_add, mul_one,
    ite_eq_left hp', coeff_self_artinSchreierExample, coeff_zero_artinSchreierExample, one_mul,
    pow_one, zMonomial_artinSchreierExample]
  exact div_neg_self hx0

/-- Example 16.5.5 of Volume 10: `c_m = 0` for `m ≥ 2`, as `pm` is not in the support of `ψ`. -/
theorem residualCoeff_eq_zero_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) {m : ℕ} (hm : 2 ≤ m) :
    residualCoeff (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x)
      (artinSchreierExamplePoly k x p) U (fun _ => ((p - 1 : ℕ) : ℤ)) p m = 0 := by
  rw [residualCoeff, leastDominant_artinSchreierExample hx hU hf, zero_add, ite_eq_right_iff,
    dominantIndices_artinSchreierExample hx hU hf, Finset.mem_insert, Finset.mem_singleton]
  intro h
  exfalso
  have hp2 := hp.out.two_le
  rcases h with h | h
  · exact (Nat.mul_pos hp.out.pos (by omega)).ne' h
  · have : p * m = p * 1 := by rw [h, mul_one]
    have := Nat.eq_of_mul_eq_mul_left hp.out.pos this
    omega

omit [CharP κ p] in
/-- Example 16.5.5 of Volume 10: `ψ ≠ 0`, as it is monic of degree `p`. -/
theorem artinSchreierExamplePoly_ne_zero :
    artinSchreierExamplePoly k x p ≠ 0 :=
  (monic_X_pow_sub (degree_linear_le.trans_lt (by exact_mod_cast hp.out.one_lt))).ne_zero

/-- **Example 16.5.5 of Volume 10, step 7, the residual polynomial.** `ψ̄'(Z) = 1 - Z`. -/
theorem residualPoly_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    residualPoly (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x)
      (artinSchreierExamplePoly k x p) U (fun _ => ((p - 1 : ℕ) : ℤ)) p = 1 - X := by
  ext m
  rcases m with _ | _ | m
  · rw [residualPoly_coeff_zero artinSchreierExamplePoly_ne_zero]
    simp
  · rw [coeff_residualPoly hp.out.pos, residualCoeff_one_artinSchreierExample hx hU hf]
    simp [residue, HahnSeries.coeff_one, Polynomial.coeff_one, Polynomial.coeff_X]
  · rw [coeff_residualPoly hp.out.pos,
      residualCoeff_eq_zero_artinSchreierExample hx hU hf (by omega)]
    simp [residue, Polynomial.coeff_X, Polynomial.coeff_one]

/-- Example 16.5.5 of Volume 10, step 7: the residue `ζ̄ = 1` of `ζ = U^p / x^{p-1}` is a simple root of `ψ̄'(Z) = 1 - Z`. -/
theorem rootMultiplicity_residualPoly_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    (residualPoly (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x)
      (artinSchreierExamplePoly k x p) U (fun _ => ((p - 1 : ℕ) : ℤ)) p).rootMultiplicity
      (residue (U ^ p / x ^ (p - 1))) = 1 := by
  have h : (1 - X : Polynomial κ) = Polynomial.C (-1) * (X - Polynomial.C 1) := by
    rw [map_neg, map_one]
    ring
  rw [residualPoly_artinSchreierExample hx hU hf, residue_div_artinSchreierExample hx hU hf, h,
    rootMultiplicity_mul (mul_ne_zero (Polynomial.C_ne_zero.2 (neg_ne_zero.2 one_ne_zero))
      (X_sub_C_ne_zero 1)), rootMultiplicity_C, rootMultiplicity_X_sub_C_self, zero_add]

end Coeff

open scoped Classical in
/-- **Example 16.5.5 of Volume 10, step 7, the residual count.** `pot(l, U, ψ) = p mult_ζ̄(ψ̄')`, for `Ω` algebraically closed and `k` of characteristic `p`. With `rootMultiplicity_residualPoly_artinSchreierExample` this gives `p · 1 = p`, the potential of step 2 (`pot_artinSchreierExample`). -/
theorem pot_eq_mul_rootMultiplicity_artinSchreierExample [IsAlgClosed (HahnSeries ℝ κ)]
    [hp : Fact p.Prime] [CharP k p] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    pot (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
        (artinSchreierExamplePoly k x p) =
      p * (residualPoly (AbhyankarPoint.monomialChart k fun _ : Fin 1 => x)
        (artinSchreierExamplePoly k x p) U (fun _ => ((p - 1 : ℕ) : ℤ)) p).rootMultiplicity
          (residue (U ^ p / x ^ (p - 1))) := by
  have : CharP κ p := charP_of_injective_algebraMap (algebraMap k κ).injective p
  have hs0 : single (1 - (p : ℝ)⁻¹) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  have hU0 : U ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by
    rw [absVal_artinSchreierExample hx hU hf]
    exact (Valuation.ne_zero_iff absVal).2 hs0)
  have hv := absVal_not_mem_valueSet_artinSchreierExample (k := k) hx hU hf
  have hcomp : (artinSchreierExamplePoly k x p).comp (X + Polynomial.C 0) =
      artinSchreierExamplePoly k x p := by
    rw [map_zero, add_zero, comp_X]
  have h := pot_eq_mul_rootMultiplicity (isMonomialChart_rootExample (k := k) hx)
    (g := fun _ => ((p - 1 : ℕ) : ℤ)) (i := 1) (c₀ := 0) (fun h => hv ⟨U, h, hU0, rfl⟩)
    (by rw [ZeroMemClass.coe_zero, sub_zero]; exact hv)
    (by
      rw [ZeroMemClass.coe_zero, sub_zero]
      exact absVal_adjMonomial_eq_one_iff_artinSchreierExample hx hU hf)
    artinSchreierExamplePoly_ne_zero
    (by
      rw [hcomp]
      exact fun n hn => isMonomial_coeff_artinSchreierExample hn)
  rw [hcomp, ZeroMemClass.coe_zero, sub_zero, adjMonomial_artinSchreierExample, pow_one] at h
  exact h

end Singularity.Monomialization

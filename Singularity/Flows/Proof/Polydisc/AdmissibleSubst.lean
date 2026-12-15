/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.CoeffBound
import Singularity.Flows.Proof.Polydisc.NormEval

/-!
# Admissible substitutions over an ultrametric normed field

For the proof of Statement F (issue #1434), a family `τ` of `j` power series in `j` variables over
an ultrametric normed field `K` is admissible with radius `ρ` when each `τ_m` has coefficients of
norm at most `1` and constant term of norm at most `ρ`. Composition with such a family is
`Singularity.Polydisc.comp` for the norm valuation, whose coefficients are the sums
`∑' v, a_v (τ^v)_u`. This file shows that composition keeps the coefficient bounds
`‖a_u‖ ≤ C ρ^(n - |u|)` of `Singularity.Polydisc.IsCoeffBoundedPow`, hence maps bounded series to
bounded series without raising the sup norm, and that for `ρ < 1` over a complete field it is
additive, agrees with `MvPolynomial.aeval` on polynomials and is multiplicative on bounded series.

## Main results

* `Singularity.Polydisc.isAdmissibleSubst_iff`: admissibility is the bound with constant `1` and
  exponent `1` for every `τ_m`.
* `Singularity.Polydisc.isCoeffBoundedPow_comp`: composition keeps every coefficient bound.
* `Singularity.Polydisc.supNorm_comp_le`: `|f ∘ τ| ≤ |f|` for bounded `f`.
* `Singularity.Polydisc.comp_add_valuation`, `Singularity.Polydisc.comp_coe_valuation`: additivity,
  and composition of a polynomial is `MvPolynomial.aeval`.
* `Singularity.Polydisc.comp_mul_valuation`: composition is multiplicative on bounded series.

## Proof

The coefficient bound of `f ∘ τ` comes from the termwise estimate
`‖a_v (τ^v)_u‖ ≤ C ρ^(n - |v|) ρ^(|v| - |u|) ≤ C ρ^(n - |u|)` and the ultrametric bound for sums.
For the product rule, write `f = P + f₁` and `g = Q + g₁` with `P`, `Q` the truncations below total
degree `N`. The rule holds for the polynomials `P`, `Q` since composition is `aeval` there, and the
remaining terms involve `f₁` or `g₁`, so the difference of the two sides has the bound with
exponent `N`. As `N` is arbitrary and `ρ < 1` the difference is `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Polydisc

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {j : ℕ} {ρ : ℝ} {n : ℕ}
  {τ : Fin j → MvPowerSeries (Fin j) K} {f g : MvPowerSeries (Fin j) K}

/-- The family `τ` is admissible with radius `ρ` when every `τ_m` has coefficients of norm at most
`1` and constant term of norm at most `ρ`. -/
def IsAdmissibleSubst (ρ : ℝ) (τ : Fin j → MvPowerSeries (Fin j) K) : Prop :=
  ∀ m, (∀ u, ‖coeff u (τ m)‖ ≤ 1) ∧ ‖constantCoeff (τ m)‖ ≤ ρ

omit [IsUltrametricDist K] in
/-- For `0 ≤ ρ ≤ 1`, admissibility is the bound `‖(τ_m)_u‖ ≤ ρ^(1 - |u|)` for every `m`. -/
theorem isAdmissibleSubst_iff (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsAdmissibleSubst ρ τ ↔ ∀ m, IsCoeffBoundedPow ρ 1 1 (τ m) := by
  refine ⟨fun h m u => ?_, fun h m => ⟨fun u => ?_, by simpa using h m 0⟩⟩
  · rcases eq_or_ne u 0 with rfl | hu
    · simpa using (h m).2
    · have hdeg : 1 ≤ u.degree := Nat.one_le_iff_ne_zero.2 (by rwa [Ne, Finsupp.degree_eq_zero_iff])
      rw [Nat.sub_eq_zero_of_le hdeg, pow_zero, mul_one]
      exact (h m).1 u
  · exact (h m u).trans (by simpa using pow_le_one₀ hρ0 hρ1)

/-- The monomial `τ^v` in an admissible family satisfies the bound with constant `1` and exponent
`|v|`. -/
theorem IsAdmissibleSubst.isCoeffBoundedPow_prod (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (v : Fin j →₀ ℕ) :
    IsCoeffBoundedPow ρ 1 v.degree (v.prod fun i e => τ i ^ e) := by
  classical
  have hτ' := (isAdmissibleSubst_iff hρ0 hρ1).1 hτ
  rw [Finsupp.prod, Finsupp.degree_apply]
  induction v.support using Finset.induction_on with
  | empty =>
    simpa using (isCoeffBoundedPow_one : IsCoeffBoundedPow ρ 1 0 (1 : MvPowerSeries (Fin j) K))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha := (hτ' a).pow zero_le_one hρ0 hρ1 (v a)
    rw [one_pow, mul_one] at ha
    simpa using ha.mul zero_le_one zero_le_one hρ0 hρ1 ih

/-- Composition with an admissible family keeps every coefficient bound with `0 ≤ ρ ≤ 1`: the term
`a_v (τ^v)_u` has norm at most `C ρ^(n - |v|) ρ^(|v| - |u|) ≤ C ρ^(n - |u|)`. -/
theorem isCoeffBoundedPow_comp (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {C : ℝ}
    (hC : 0 ≤ C) (hf : IsCoeffBoundedPow ρ C n f) :
    IsCoeffBoundedPow ρ C n (comp NormedField.valuation τ f) := fun u => by
  rw [coeff_comp_valuation]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun v => ?_
  have hv := hτ.isCoeffBoundedPow_prod hρ0 hρ1 v u
  have hpow : ρ ^ (n - v.degree) * ρ ^ (v.degree - u.degree) ≤ ρ ^ (n - u.degree) := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one hρ0 hρ1 (by omega)
  calc ‖coeff v f * coeff u (v.prod fun i e => τ i ^ e)‖
      ≤ C * ρ ^ (n - v.degree) * (1 * ρ ^ (v.degree - u.degree)) := by
        rw [norm_mul]
        exact mul_le_mul (hf v) hv (norm_nonneg _) ((norm_nonneg _).trans (hf v))
    _ = C * (ρ ^ (n - v.degree) * ρ ^ (v.degree - u.degree)) := by ring
    _ ≤ C * ρ ^ (n - u.degree) := mul_le_mul_of_nonneg_left hpow hC

/-- The coefficients of `f ∘ τ` are bounded by the sup norm of `f`. -/
theorem norm_coeff_comp_le (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : IsBoundedSeries f) (u : Fin j →₀ ℕ) :
    ‖coeff u (comp NormedField.valuation τ f)‖ ≤ supNorm f :=
  isCoeffBoundedPow_zero_iff.1 (isCoeffBoundedPow_comp hτ hρ0 hρ1 (supNorm_nonneg f)
    (isCoeffBoundedPow_zero_iff.2 (norm_coeff_le_supNorm hf))) u

/-- Composition with an admissible family maps bounded series to bounded series. -/
theorem isBoundedSeries_comp (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : IsBoundedSeries f) : IsBoundedSeries (comp NormedField.valuation τ f) :=
  isBoundedSeries_iff.2 ⟨_, norm_coeff_comp_le hτ hρ0 hρ1 hf⟩

/-- Composition with an admissible family does not raise the sup norm. -/
theorem supNorm_comp_le (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hf : IsBoundedSeries f) : supNorm (comp NormedField.valuation τ f) ≤ supNorm f :=
  supNorm_le (supNorm_nonneg f) (norm_coeff_comp_le hτ hρ0 hρ1 hf)

/-- Composition commutes with multiplication by a constant. -/
theorem comp_C_mul_valuation (τ : Fin j → MvPowerSeries (Fin j) K) (a : K) (f) :
    comp NormedField.valuation τ (C a * f) = C a * comp NormedField.valuation τ f := by
  ext u
  simp_rw [coeff_C_mul, coeff_comp_valuation, coeff_C_mul, mul_assoc, tsum_mul_left]

/-- Composition commutes with negation. -/
theorem comp_neg_valuation (τ : Fin j → MvPowerSeries (Fin j) K) (f) :
    comp NormedField.valuation τ (-f) = -comp NormedField.valuation τ f := by
  ext u
  simp_rw [map_neg, coeff_comp_valuation, map_neg, neg_mul, tsum_neg]

/-- Composition fixes the constants. -/
theorem comp_C_valuation (τ : Fin j → MvPowerSeries (Fin j) K) (a : K) :
    comp NormedField.valuation τ (C a) = C a := by
  simpa [comp_one] using comp_C_mul_valuation τ a 1

/-- Over a complete field the terms of the coefficients of `f ∘ τ` are summable for an admissible
family with `ρ < 1` and bounded `f`. -/
theorem IsAdmissibleSubst.summable_coeff_comp [CompleteSpace K] (hτ : IsAdmissibleSubst ρ τ)
    (hρ1 : ρ < 1) (hf : IsBoundedSeries f) (u : Fin j →₀ ℕ) :
    Summable fun v : Fin j →₀ ℕ => coeff v f * coeff u (v.prod fun i e => τ i ^ e) :=
  Polydisc.summable_coeff_comp (fun m => hasIntegralCoeffs_valuation_iff.2 (hτ m).1)
    (fun m => (hτ m).2.trans_lt hρ1) hf u

variable [CompleteSpace K]

/-- Over a complete field composition with an admissible family with `ρ < 1` is additive on bounded
series. -/
theorem comp_add_valuation (hτ : IsAdmissibleSubst ρ τ) (hρ1 : ρ < 1) (hf : IsBoundedSeries f)
    (hg : IsBoundedSeries g) :
    comp NormedField.valuation τ (f + g) =
      comp NormedField.valuation τ f + comp NormedField.valuation τ g := by
  ext u
  simp_rw [map_add, coeff_comp_valuation, map_add, add_mul]
  exact (hτ.summable_coeff_comp hρ1 hf u).tsum_add (hτ.summable_coeff_comp hρ1 hg u)

/-- Over a complete field composition with an admissible family with `ρ < 1` commutes with
subtraction of bounded series. -/
theorem comp_sub_valuation (hτ : IsAdmissibleSubst ρ τ) (hρ1 : ρ < 1) (hf : IsBoundedSeries f)
    (hg : IsBoundedSeries g) :
    comp NormedField.valuation τ (f - g) =
      comp NormedField.valuation τ f - comp NormedField.valuation τ g := by
  rw [sub_eq_add_neg, comp_add_valuation hτ hρ1 hf hg.neg, comp_neg_valuation, sub_eq_add_neg]

omit [CompleteSpace K] in
/-- The composition of a polynomial `p` with any family `τ` is `MvPolynomial.aeval τ p`. -/
theorem comp_coe_valuation (τ : Fin j → MvPowerSeries (Fin j) K) (p : MvPolynomial (Fin j) K) :
    comp NormedField.valuation τ (p : MvPowerSeries (Fin j) K) = MvPolynomial.aeval τ p := by
  ext u
  rw [coeff_comp_valuation, tsum_eq_sum (s := p.support) fun v hv => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hv, zero_mul]]
  conv_rhs => rw [p.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.coeff_coe, MvPowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, coeff_C_mul]

omit [CompleteSpace K] in
/-- For `f` and `g` with bounds of exponents `n` and `n'`, the defect `(f g) ∘ τ - (f ∘ τ)(g ∘ τ)`
of the product rule has the bound of exponent `n + n'`. -/
theorem isCoeffBoundedPow_comp_mul_sub (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {C C' : ℝ} {n n' : ℕ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hf : IsCoeffBoundedPow ρ C n f)
    (hg : IsCoeffBoundedPow ρ C' n' g) :
    IsCoeffBoundedPow ρ (C * C') (n + n') (comp NormedField.valuation τ (f * g) -
      comp NormedField.valuation τ f * comp NormedField.valuation τ g) :=
  (isCoeffBoundedPow_comp hτ hρ0 hρ1 (by positivity) (hf.mul hC hC' hρ0 hρ1 hg)).sub
    ((isCoeffBoundedPow_comp hτ hρ0 hρ1 hC hf).mul hC hC' hρ0 hρ1
      (isCoeffBoundedPow_comp hτ hρ0 hρ1 hC' hg))

/-- Over a complete field composition with an admissible family with `ρ < 1` is multiplicative on
bounded series. With `P`, `Q` the truncations of `f`, `g` below total degree `N`, the defect of the
product rule is the sum of the defects for `(P, g - Q)` and `(f - P, g)`, of exponent `N`. -/
theorem comp_mul_valuation (hτ : IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) :
    comp NormedField.valuation τ (f * g) =
      comp NormedField.valuation τ f * comp NormedField.valuation τ g := by
  have hB := supNorm_nonneg f
  have hB' := supNorm_nonneg g
  refine sub_eq_zero.1 (IsCoeffBoundedPow.eq_zero_of_forall hρ0 hρ1 (C := supNorm f * supNorm g)
    fun N => ?_)
  obtain ⟨p, hp⟩ : ∃ p : MvPolynomial (Fin j) K, p = truncTotal N f := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : MvPolynomial (Fin j) K, q = truncTotal N g := ⟨_, rfl⟩
  obtain ⟨P, hPp⟩ : ∃ P : MvPowerSeries (Fin j) K, P = p := ⟨_, rfl⟩
  obtain ⟨Q, hQq⟩ : ∃ Q : MvPowerSeries (Fin j) K, Q = q := ⟨_, rfl⟩
  have hP : IsBoundedSeries P := hPp ▸ isBoundedSeries_coe p
  have hQ : IsBoundedSeries Q := hQq ▸ isBoundedSeries_coe q
  have hf₁ : IsBoundedSeries (f - P) := hf.sub hP
  have hg₁ : IsBoundedSeries (g - Q) := hg.sub hQ
  have bP : IsCoeffBoundedPow ρ (supNorm f) 0 P := by
    rw [hPp, hp]
    exact isCoeffBoundedPow_zero_iff.2 (norm_coeff_truncTotal_le hB (norm_coeff_le_supNorm hf) N)
  have bg₁ : IsCoeffBoundedPow ρ (supNorm g) N (g - Q) := by
    rw [hQq, hq]
    exact isCoeffBoundedPow_sub_truncTotal hB' hρ0 (norm_coeff_le_supNorm hg) N
  have bf₁ : IsCoeffBoundedPow ρ (supNorm f) N (f - P) := by
    rw [hPp, hp]
    exact isCoeffBoundedPow_sub_truncTotal hB hρ0 (norm_coeff_le_supNorm hf) N
  have bg : IsCoeffBoundedPow ρ (supNorm g) 0 g :=
    isCoeffBoundedPow_zero_iff.2 (norm_coeff_le_supNorm hg)
  have t1 := isCoeffBoundedPow_comp_mul_sub hτ hρ0 hρ1.le hB hB' bP bg₁
  have t2 := isCoeffBoundedPow_comp_mul_sub hτ hρ0 hρ1.le hB hB' bf₁ bg
  rw [zero_add] at t1
  rw [add_zero] at t2
  -- the product rule holds for polynomials, where composition is `aeval`
  have hpq : comp NormedField.valuation τ (P * Q) =
      comp NormedField.valuation τ P * comp NormedField.valuation τ Q := by
    rw [hPp, hQq, ← MvPolynomial.coe_mul, comp_coe_valuation, comp_coe_valuation,
      comp_coe_valuation, map_mul]
  have h1 : comp NormedField.valuation τ (f * g) =
      comp NormedField.valuation τ (P * Q) + comp NormedField.valuation τ (P * (g - Q)) +
        comp NormedField.valuation τ ((f - P) * g) := by
    rw [← comp_add_valuation hτ hρ1 (hP.mul hQ) (hP.mul hg₁),
      ← comp_add_valuation hτ hρ1 ((hP.mul hQ).add (hP.mul hg₁)) (hf₁.mul hg)]
    congr 1
    ring
  have h3 : comp NormedField.valuation τ f =
      comp NormedField.valuation τ P + comp NormedField.valuation τ (f - P) := by
    rw [← comp_add_valuation hτ hρ1 hP hf₁, add_sub_cancel]
  have h4 : comp NormedField.valuation τ g =
      comp NormedField.valuation τ Q + comp NormedField.valuation τ (g - Q) := by
    rw [← comp_add_valuation hτ hρ1 hQ hg₁, add_sub_cancel]
  convert t1.add t2 using 1
  linear_combination h1 + hpq - comp NormedField.valuation τ g * h3 -
    comp NormedField.valuation τ P * h4

end Singularity.Polydisc

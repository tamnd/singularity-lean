/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.LinearCombination

/-!
# One rise of the residual slope: the combinatorial core

This file proves parts of Volume 9, Section 3.40 of the handbook (research notes 110, 110a and
112). The target of that section is Conjecture 3.34.12: along each sequence of Rule 61.9', the
residual slope `ω` goes up at most once. The conjecture is open. This file does not state it, and
it does not prove it.

## The model

The handbook works with `f = z^(2p) + a_1 z^(2p-1) + ... + a_(2p)` over `k[[x_0, x_1, x_2]]`.
A step blows up the closed point, and the new point is in the chart of `x_j` at `x_k / x_j = λ_k`
for `k ∈ K = {k : λ_k ≠ 0}`. The coordinates `x̃_k = x_k - λ_k x_j` for `k ∈ K` and
`x̃_l = x_l` for the other `l` put the new point at the origin of the chart.

The file does not formalize the rule, the blowup or the slopes. It formalizes the parts of the
proofs that are statements about polynomials and real numbers.

1. **Step 2 of Theorem 3.40.3 (Corollary 110.2 of note 110).** Here `σ` is any type of variables,
   `k` is a field, and `chartShift K j λ` is the substitution `x_k ↦ x̃_k + λ_k x̃_j` for `k ∈ K`.
   Let `P` be a nonzero polynomial, and let each monomial `x^α` of `P` have `α_j ≥ m_j` and
   `α_k ≥ m_k` for `k ∈ K`. If `j ∉ K` and `λ_k ≠ 0` for each `k ∈ K`, then `P(x̃ + λ x̃_j)` has a
   monomial `x̃^α` with `α_j ≥ m_j + ∑_{k ∈ K} m_k` (`exists_mem_support_chartShift`). In the
   application, `P = in_(iδ) a_i^(z)`, the polynomial is homogeneous of degree `iδ`, and
   `m_k = ⌈i μ_k⌉`. So the monomial lies on the `δ`-face `F(z)` in `x̃`, and its normalized
   exponent `α_j / i` is at least `μ_j + ∑_{k ∈ K} μ_k`
   (`exists_isHomogeneous_mem_support_chartShift`). This is the bound
   `θ_j(z) ≥ μ_j + ∑_{k ∈ K} μ_k`. The proof is the one of the handbook: the lowest piece in
   the grading by the degree in the variables `x̃_k`, `k ∈ K`, of a product is the product of the
   lowest pieces. The grading is the map `gradeK K` to polynomials in one variable `T`, and the
   lowest piece is the trailing coefficient.
2. **Lemma 3.40.8 (Lemma 110a.3) and Proposition 112.5 (2).** These are consequences of the
   inequalities of Proposition 3.40.2 and of the integrality `δ ∈ ℤ` of Theorem 3.40.3. The file
   takes these inequalities as hypotheses, on real numbers `δ, δ', M, θ, μ_j, S_0, ω, ω'` that
   stand for `δ(ξ)`, `δ(ξ')`, `M`, `θ_j(c)`, `μ_j`, `∑_{k ∈ E_0} μ_k`, `ω(ξ)` and `ω(ξ')`.
   It proves the window `2δ - 1 - M < δ' ≤ 2δ - 1 - θ` (`window_of_rise`), the description of an
   integer `δ'` (`exists_int_iff_of_rise`), part (1) of Lemma 3.40.8
   (`not_isInt_of_rise`), part (2) of Lemma 3.40.8 (`isInt_of_rise_cases`), and the bound
   `δ' ≤ 2δ - 2` with `M > 1` of Proposition 112.5 (2) for `θ > 0` (`le_two_mul_sub_two_of_rise`).
   The inequalities of Proposition 3.40.2 and the bound `θ_j(c) > 0` of Proposition 112.5 are not
   proved here.
3. **Example 3.40.10.** For `p = 3` the germ is `f = (z^3 + F)^2 + 2 x_0^7 x_1^14 x_2^39` with
   `F = x_0 x_1 x_2^2 (x_1 x_2 + 2x_1^2 + x_0 x_2 + 2x_0 x_1 + 2x_0^2)`. The file proves, in every
   commutative ring of characteristic `3`: the identity (40.1) (`exampleF_eq`), the chart
   substitution in the chart of `x_0` at `(λ_1, λ_2) = (1, 1)` (`exampleF_chart`,
   `exampleGerm_chart`), the solvable vertex `z'^6 + x_0^3 z'^3 + x_0^6 = (z' - x_0)^6`
   (`example_vertex_solvable`), the strict transform after the lift `z = x_0 Z + x_0^2`
   (`exampleGerm_chart_lift`), and the divisorial step `Z = x_0 Z_1`
   (`exampleGerm_chart_lift_divisorial`). It also checks that no monomial of `F` is a cube
   (`exampleF_exponents_not_cube`), and the numbers of Lemma 3.40.8 for this germ
   (`example_window`). The values `δ = 2`, `μ = (1/3, 1/3, 2/3)`, `ω = 2/3`, `ω' = 1` of the
   handbook are suprema over all coordinates. They are not proved here.

## References

* [Hir67] H. Hironaka, *Characteristic polyhedra of singularities*, J. Math. Kyoto Univ. 7 (1967).
-/

open MvPolynomial

namespace Singularity.OneRise

/-! ### The chart substitution and the grading -/

section Shift

variable {k : Type*} [Field k] {σ : Type*} [DecidableEq σ]

/-- The linear change of coordinates of the chart of `x_j` at `λ`: the substitution
`x_i ↦ x_i + λ_i x_j` for `i ∈ K`, and `x_i ↦ x_i` for the other `i`. A polynomial `P` in the
original coordinates `x` becomes `chartShift K j λ P`, the same element written in the
coordinates `x̃`, with `x_i = x̃_i + λ_i x̃_j`. -/
noncomputable def chartShift (K : Finset σ) (j : σ) (lam : σ → k) :
    MvPolynomial σ k →ₐ[k] MvPolynomial σ k :=
  aeval fun i => if i ∈ K then X i + C (lam i) * X j else X i

theorem chartShift_X (K : Finset σ) (j : σ) (lam : σ → k) (i : σ) :
    chartShift K j lam (X i) = if i ∈ K then X i + C (lam i) * X j else X i :=
  aeval_X _ _

theorem chartShift_C (K : Finset σ) (j : σ) (lam : σ → k) (c : k) :
    chartShift K j lam (C c) = C c := by
  simp [chartShift]

/-- For `j ∉ K`, the substitution with `-λ` is a left inverse of the substitution with `λ`. -/
theorem chartShift_neg_comp {K : Finset σ} {j : σ} (hj : j ∉ K) (lam : σ → k) :
    (chartShift K j (-lam)).comp (chartShift K j lam) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, chartShift_X, AlgHom.id_apply]
  by_cases hi : i ∈ K
  · simp only [hi, ite_true, map_add, map_mul, chartShift_X, chartShift_C, hj, ite_false,
      Pi.neg_apply, map_neg]
    ring
  · simp [hi, chartShift_X]

theorem chartShift_injective {K : Finset σ} {j : σ} (hj : j ∉ K) (lam : σ → k) :
    Function.Injective (chartShift K j lam) := by
  intro a b h
  have e : ∀ g, chartShift K j (-lam) (chartShift K j lam g) = g := fun g => by
    simpa using DFunLike.congr_fun (chartShift_neg_comp hj lam) g
  rw [← e a, ← e b, h]

/-- The substitution keeps homogeneous polynomials homogeneous of the same degree, since it is
linear. -/
theorem isHomogeneous_chartShift {K : Finset σ} {j : σ} (lam : σ → k) {P : MvPolynomial σ k}
    {D : ℕ} (hP : P.IsHomogeneous D) : (chartShift K j lam P).IsHomogeneous D := by
  have h := hP.aeval (n := 1) (fun i => if i ∈ K then X i + C (lam i) * X j else X i) ?_
  · rw [one_mul] at h
    exact h
  · intro i
    split_ifs
    · exact (isHomogeneous_X k i).add ((isHomogeneous_X k j).C_mul (lam i))
    · exact isHomogeneous_X k i

/-- The degree of the exponent `α` in the variables of `K`. -/
def degK (K : Finset σ) (α : σ →₀ ℕ) : ℕ :=
  ∑ i ∈ α.support, if i ∈ K then α i else 0

/-- The grading by the degree in the variables of `K`. It sends `x_i` to `T x_i` for `i ∈ K` and
`x_i` to `x_i` for the other `i`, with values in the polynomials in one variable `T` over
`MvPolynomial σ k`. The coefficient of `T^d` of the image of `g` is the part of `g` of degree
`d` in the variables of `K` (`coeff_coeff_gradeK`). -/
noncomputable def gradeK (K : Finset σ) : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial σ k) :=
  aeval fun i => if i ∈ K then Polynomial.X * Polynomial.C (X i) else Polynomial.C (X i)

theorem gradeK_X (K : Finset σ) (i : σ) :
    gradeK (k := k) K (X i) =
      if i ∈ K then Polynomial.X * Polynomial.C (X i) else Polynomial.C (X i) :=
  aeval_X _ _

theorem gradeK_C (K : Finset σ) (c : k) :
    gradeK K (C c : MvPolynomial σ k) = Polynomial.C (C c) := by
  simp [gradeK, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

private theorem ite_pow_eq (K : Finset σ) (i : σ) (e : ℕ) :
    (if i ∈ K then Polynomial.X * Polynomial.C (X i : MvPolynomial σ k)
      else Polynomial.C (X i)) ^ e =
      Polynomial.X ^ (if i ∈ K then e else 0) * Polynomial.C (X i ^ e) := by
  split_ifs
  · rw [mul_pow, map_pow]
  · simp

theorem gradeK_monomial (K : Finset σ) (α : σ →₀ ℕ) (c : k) :
    gradeK K (monomial α c) = Polynomial.monomial (degK K α) (monomial α c) := by
  rw [monomial_eq, map_mul, gradeK_C, Finsupp.prod, map_prod]
  simp only [map_pow, gradeK_X, ite_pow_eq]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_mul_X_pow_eq_monomial,
    degK]
  simp only [map_mul, map_prod, map_pow]
  ring

/-- The coefficient of `T^d` of `gradeK K g` is the part of `g` of degree `d` in the variables of
`K`. -/
theorem coeff_coeff_gradeK (K : Finset σ) (g : MvPolynomial σ k) (d : ℕ) (β : σ →₀ ℕ) :
    ((gradeK K g).coeff d).coeff β = if degK K β = d then g.coeff β else 0 := by
  induction g using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [gradeK_monomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hαβ : α = β
    · subst hαβ
      by_cases h : degK K α = d <;> simp [h]
    · by_cases h : degK K α = d <;> simp [h, hαβ]
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add]
    by_cases h : degK K β = d <;> simp [hp, hq, h]

theorem mem_support_of_mem_support_coeff_gradeK {K : Finset σ} {g : MvPolynomial σ k} {d : ℕ}
    {β : σ →₀ ℕ} (h : β ∈ ((gradeK K g).coeff d).support) : β ∈ g.support := by
  rw [mem_support_iff, coeff_coeff_gradeK] at h
  rw [mem_support_iff]
  split_ifs at h
  · exact h
  · exact absurd rfl h

theorem gradeK_injective (K : Finset σ) : Function.Injective (gradeK (k := k) (σ := σ) K) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  ext β
  have h := coeff_coeff_gradeK K g (degK K β) β
  rw [hg] at h
  simpa using h.symm

/-! ### The lowest piece -/

/-- The property used in the proof of `exists_mem_support_chartShift_of_eq`: the image of `g` in
the grading is not `0`, and `x_j^N` divides its lowest piece. -/
private def LowGood (K : Finset σ) (j : σ) (lam : σ → k) (N : ℕ) (g : MvPolynomial σ k) :
    Prop :=
  gradeK K (chartShift K j lam g) ≠ 0 ∧
    X j ^ N ∣ (gradeK K (chartShift K j lam g)).trailingCoeff

private theorem lowGood_mul {K : Finset σ} {j : σ} {lam : σ → k} {a b : ℕ}
    {g h : MvPolynomial σ k} (hg : LowGood K j lam a g) (hh : LowGood K j lam b h) :
    LowGood K j lam (a + b) (g * h) := by
  refine ⟨?_, ?_⟩
  · rw [map_mul, map_mul]
    exact mul_ne_zero hg.1 hh.1
  · rw [map_mul, map_mul, Polynomial.trailingCoeff_mul, pow_add]
    exact mul_dvd_mul hg.2 hh.2

private theorem lowGood_one (K : Finset σ) (j : σ) (lam : σ → k) :
    LowGood K j lam 0 (1 : MvPolynomial σ k) := by
  refine ⟨?_, by simp⟩
  rw [map_one, map_one]
  exact one_ne_zero

private theorem lowGood_pow {K : Finset σ} {j : σ} {lam : σ → k} {a : ℕ}
    {g : MvPolynomial σ k} (hg : LowGood K j lam a g) (n : ℕ) :
    LowGood K j lam (a * n) (g ^ n) := by
  induction n with
  | zero => simpa using lowGood_one K j lam
  | succ n ih =>
    rw [pow_succ, mul_add, mul_one]
    exact lowGood_mul ih hg

private theorem lowGood_prod {K : Finset σ} {j : σ} {lam : σ → k} {ι : Type*}
    (s : Finset ι) {b : ι → ℕ} {g : ι → MvPolynomial σ k}
    (h : ∀ i ∈ s, LowGood K j lam (b i) (g i)) :
    LowGood K j lam (∑ i ∈ s, b i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lowGood_one K j lam
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact lowGood_mul (h i (Finset.mem_insert_self i s))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem lowGood_of_ne_zero {K : Finset σ} {j : σ} (hj : j ∉ K) (lam : σ → k)
    {Q : MvPolynomial σ k} (hQ : Q ≠ 0) : LowGood K j lam 0 Q := by
  refine ⟨?_, by simp⟩
  intro h
  apply hQ
  apply chartShift_injective hj lam
  apply gradeK_injective K
  rw [h, map_zero, map_zero]

private theorem lowGood_X_self {K : Finset σ} {j : σ} (hj : j ∉ K) (lam : σ → k) :
    LowGood K j lam 1 (X j : MvPolynomial σ k) := by
  have e : gradeK K (chartShift K j lam (X j : MvPolynomial σ k)) = Polynomial.C (X j) := by
    rw [chartShift_X, ite_eq_right hj, gradeK_X, ite_eq_right hj]
  refine ⟨?_, ?_⟩
  · rw [e, Ne, Polynomial.C_eq_zero]
    exact X_ne_zero j
  · rw [e, Polynomial.trailingCoeff, Polynomial.natTrailingDegree_C, Polynomial.coeff_C_zero,
      pow_one]

private theorem lowGood_X_mem {K : Finset σ} {j : σ} (hj : j ∉ K) {lam : σ → k} {i : σ}
    (hi : i ∈ K) (hl : lam i ≠ 0) : LowGood K j lam 1 (X i : MvPolynomial σ k) := by
  have e : gradeK K (chartShift K j lam (X i : MvPolynomial σ k)) =
      Polynomial.X * Polynomial.C (X i) + Polynomial.C (C (lam i) * X j) := by
    rw [chartShift_X, ite_eq_left hi, map_add, map_mul, gradeK_X, ite_eq_left hi, gradeK_C,
      gradeK_X, ite_eq_right hj, map_mul]
  have h0 : (gradeK K (chartShift K j lam (X i : MvPolynomial σ k))).coeff 0 = C (lam i) * X j := by
    rw [e, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C_zero, zero_add]
  have hne : C (lam i) * X j ≠ (0 : MvPolynomial σ k) :=
    mul_ne_zero (by rwa [Ne, C_eq_zero]) (X_ne_zero j)
  have hnz : gradeK K (chartShift K j lam (X i : MvPolynomial σ k)) ≠ 0 := by
    intro h
    rw [h, Polynomial.coeff_zero] at h0
    exact hne h0.symm
  refine ⟨hnz, ?_⟩
  have ht : Polynomial.natTrailingDegree
      (gradeK K (chartShift K j lam (X i : MvPolynomial σ k))) = 0 :=
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr (by rw [h0]; exact hne))
  rw [Polynomial.trailingCoeff, ht, h0, pow_one]
  exact dvd_mul_left _ _

/-- The lowest piece argument of Step 2 of Theorem 3.40.3, in product form. Let `j ∉ K`, let
`λ_i ≠ 0` for `i ∈ K`, and let `Q ≠ 0`. Then the polynomial `x_j^a ∏_{i ∈ K} x_i^(b_i) Q`,
written in the coordinates `x̃` with `x_i = x̃_i + λ_i x̃_j` for `i ∈ K`, has a monomial whose
exponent of `x̃_j` is at least `a + ∑_{i ∈ K} b_i`. -/
theorem exists_mem_support_chartShift_of_eq {K : Finset σ} {j : σ} (hj : j ∉ K) {lam : σ → k}
    (hlam : ∀ i ∈ K, lam i ≠ 0) {Q : MvPolynomial σ k} (hQ : Q ≠ 0) (a : ℕ) (b : σ → ℕ) :
    ∃ α ∈ (chartShift K j lam (X j ^ a * (∏ i ∈ K, X i ^ b i) * Q)).support,
      a + ∑ i ∈ K, b i ≤ α j := by
  have hg : LowGood K j lam ((1 * a + ∑ i ∈ K, 1 * b i) + 0)
      (X j ^ a * (∏ i ∈ K, X i ^ b i) * Q) :=
    lowGood_mul (lowGood_mul (lowGood_pow (lowGood_X_self hj lam) a)
      (lowGood_prod K fun i hi => lowGood_pow (lowGood_X_mem hj hi (hlam i hi)) (b i)))
      (lowGood_of_ne_zero hj lam hQ)
  simp only [one_mul, add_zero] at hg
  obtain ⟨hne, r, hr⟩ := hg
  set N := a + ∑ i ∈ K, b i
  set G := gradeK K (chartShift K j lam (X j ^ a * (∏ i ∈ K, X i ^ b i) * Q)) with hG
  have htcdef : G.trailingCoeff = G.coeff G.natTrailingDegree := rfl
  have htc : (gradeK K (chartShift K j lam (X j ^ a * (∏ i ∈ K, X i ^ b i) * Q))).trailingCoeff
      ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hne
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact htc hr
  obtain ⟨β, hβ⟩ := ne_zero_iff.mp hr0
  refine ⟨Finsupp.single j N + β, ?_, ?_⟩
  · apply mem_support_of_mem_support_coeff_gradeK (K := K) (d := G.natTrailingDegree)
    rw [mem_support_iff, ← htcdef, hr, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact hβ
  · simp

/-- Step 2 of Theorem 3.40.3 of the handbook (Step 2 of Corollary 110.2 of note 110), the lowest
piece. Let `j ∉ K`, let `λ_i ≠ 0` for `i ∈ K`, and let `P ≠ 0`. Suppose that each monomial `x^α`
of `P` has `α_j ≥ m_j` and `α_i ≥ m_i` for `i ∈ K`. Then `P`, written in the coordinates `x̃`
with `x_i = x̃_i + λ_i x̃_j` for `i ∈ K`, has a monomial `x̃^α` with
`α_j ≥ m_j + ∑_{i ∈ K} m_i`. -/
theorem exists_mem_support_chartShift {K : Finset σ} {j : σ} (hj : j ∉ K) {lam : σ → k}
    (hlam : ∀ i ∈ K, lam i ≠ 0) (m : σ → ℕ) {P : MvPolynomial σ k} (hP : P ≠ 0)
    (hm : ∀ α ∈ P.support, m j ≤ α j ∧ ∀ i ∈ K, m i ≤ α i) :
    ∃ α ∈ (chartShift K j lam P).support, m j + ∑ i ∈ K, m i ≤ α j := by
  set D : σ →₀ ℕ := Finsupp.single j (m j) + ∑ i ∈ K, Finsupp.single i (m i) with hDdef
  have hDle : ∀ α ∈ P.support, D ≤ α := by
    intro α hα l
    obtain ⟨h1, h2⟩ := hm α hα
    simp only [hDdef, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hl : l = j
    · subst hl
      simp [hj, h1]
    · by_cases hlK : l ∈ K
      · simp [Ne.symm hl, hlK, h2 l hlK]
      · simp [Ne.symm hl, hlK]
  set Q : MvPolynomial σ k := ∑ α ∈ P.support, monomial (α - D) (P.coeff α)
  have hPQ : P = monomial D 1 * Q := by
    conv_lhs => rw [P.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [monomial_mul_monomial, one_mul, add_tsub_cancel_of_le (hDle α hα)]
  have hD : (monomial D (1 : k)) = X j ^ m j * ∏ i ∈ K, X i ^ m i := by
    simp_rw [X_pow_eq_monomial]
    rw [← monomial_sum_one, monomial_mul_monomial, one_mul]
  have hQ : Q ≠ 0 := by
    rintro hQ
    rw [hQ, mul_zero] at hPQ
    exact hP hPQ
  rw [hPQ, hD]
  exact exists_mem_support_chartShift_of_eq hj hlam hQ (m j) m

/-- Step 2 of Theorem 3.40.3 of the handbook, the bound `θ_j(z) ≥ μ_j + ∑_{k ∈ K} μ_k`. Let
`P = in_(iδ) a_i^(z)` be the initial form, homogeneous of degree `D = iδ`, and let each monomial
`x^α` of `P` have `α_l ≥ i μ_l` for `l = j` and `l ∈ K` (this holds since `φ_z(e_l) = μ_l`).
Then `P`, written in `x̃`, has a monomial `x̃^α` of degree `D`, so a point `(i, α)` of the
`δ`-face `F(z)`, with `α_j ≥ i (μ_j + ∑_{k ∈ K} μ_k)`. -/
theorem exists_isHomogeneous_mem_support_chartShift {K : Finset σ} {j : σ} (hj : j ∉ K)
    {lam : σ → k} (hlam : ∀ i ∈ K, lam i ≠ 0) {P : MvPolynomial σ k} (hP : P ≠ 0) {D : ℕ}
    (hPD : P.IsHomogeneous D) (i : ℕ) (μ : σ → ℝ)
    (hμ : ∀ α ∈ P.support, (i : ℝ) * μ j ≤ α j ∧ ∀ l ∈ K, (i : ℝ) * μ l ≤ α l) :
    ∃ α ∈ (chartShift K j lam P).support,
      α.degree = D ∧ (i : ℝ) * (μ j + ∑ l ∈ K, μ l) ≤ α j := by
  obtain ⟨α, hα, hαj⟩ := exists_mem_support_chartShift hj hlam
    (fun l => ⌈(i : ℝ) * μ l⌉₊) hP fun β hβ =>
      ⟨Nat.ceil_le.mpr (hμ β hβ).1, fun l hl => Nat.ceil_le.mpr ((hμ β hβ).2 l hl)⟩
  refine ⟨α, hα, ?_, ?_⟩
  · rw [Finsupp.degree_eq_weight_one]
    exact (isHomogeneous_chartShift lam hPD) (mem_support_iff.mp hα)
  · have hc : ((⌈(i : ℝ) * μ j⌉₊ + ∑ l ∈ K, ⌈(i : ℝ) * μ l⌉₊ : ℕ) : ℝ) ≤ α j := by
      exact_mod_cast hαj
    push_cast at hc
    rw [mul_add, Finset.mul_sum]
    refine le_trans (add_le_add (Nat.le_ceil _) (Finset.sum_le_sum fun l _ => Nat.le_ceil _)) hc

end Shift

/-! ### The window for the new slope -/

section Window

variable {δ δ' M θ μj S₀ ω ω' : ℝ}

/-- The window of Lemma 3.40.8 of the handbook (Lemma 110a.3 of note 110a), from its inputs.
The hypotheses are `ω = δ - M - S_0` (the definition of `ω` with `S_0 = ∑_{k ∈ E_0} μ_k`), the
bound `ω' ≤ δ' - (δ - 1) - S_0` and the bound `δ' ≤ 2δ - 1 - θ` of the proof of
Proposition 3.40.2, and the rise `ω < ω'`. Then `2δ - 1 - M < δ' ≤ 2δ - 1 - θ`. -/
theorem window_of_rise (hω : ω = δ - M - S₀) (hω' : ω' ≤ δ' - (δ - 1) - S₀)
    (hup : δ' ≤ 2 * δ - 1 - θ) (hrise : ω < ω') : 2 * δ - 1 - M < δ' ∧ δ' ≤ 2 * δ - 1 - θ :=
  ⟨by linarith, hup⟩

/-- Lemma 3.40.8 of the handbook, the bound `δ' > δ - 1`, from the window and `M < δ`. -/
theorem sub_one_lt_of_rise (hω : ω = δ - M - S₀) (hω' : ω' ≤ δ' - (δ - 1) - S₀)
    (hrise : ω < ω') (hM : M < δ) : δ - 1 < δ' := by
  linarith

/-- Lemma 3.40.8 of the handbook (Lemma 110a.3 of note 110a), the integer case. Let `δ` be an
integer. Under the hypotheses of `window_of_rise`, the slope `δ'` is an integer if and only if
there is an integer `n` with `θ ≤ n < M` and `δ' = 2δ - 1 - n`. -/
theorem exists_int_iff_of_rise {d : ℤ} (hδ : δ = d) (hω : ω = δ - M - S₀)
    (hω' : ω' ≤ δ' - (δ - 1) - S₀) (hup : δ' ≤ 2 * δ - 1 - θ) (hrise : ω < ω') :
    (∃ e : ℤ, δ' = e) ↔ ∃ n : ℤ, θ ≤ n ∧ (n : ℝ) < M ∧ δ' = 2 * δ - 1 - n := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨2 * d - 1 - e, ?_, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨n, -, -, hn⟩
    exact ⟨2 * d - 1 - n, by rw [hn, hδ]; push_cast; ring⟩

/-- Lemma 3.40.8 (1) of the handbook. Under the hypotheses of `exists_int_iff_of_rise`, with
`μ_j ≤ θ` (Proposition 3.40.2), `μ_j > 0` and `M ≤ 1`, the slope `δ'` is not an integer. -/
theorem not_isInt_of_rise {d : ℤ} (hδ : δ = d) (hω : ω = δ - M - S₀)
    (hω' : ω' ≤ δ' - (δ - 1) - S₀) (hup : δ' ≤ 2 * δ - 1 - θ) (hrise : ω < ω')
    (hμθ : μj ≤ θ) (hμ : 0 < μj) (hM : M ≤ 1) : ∀ e : ℤ, δ' ≠ e := by
  intro e he
  obtain ⟨n, hθn, hnM, -⟩ := (exists_int_iff_of_rise hδ hω hω' hup hrise).mp ⟨e, he⟩
  have h0 : (0 : ℝ) < n := by linarith
  have h1 : (1 : ℤ) ≤ n := Int.cast_pos.mp h0
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  linarith

/-- Lemma 3.40.8 (2) of the handbook. Under the hypotheses of `exists_int_iff_of_rise`, with
`0 ≤ μ_j ≤ θ`, an integer `δ'` is `2δ - 1 - n` with an integer `1 ≤ n < M`, and then `M > 1`, or
`μ_j = θ = 0` and `δ' = 2δ - 1`. -/
theorem isInt_of_rise_cases {d e : ℤ} (hδ : δ = d) (he : δ' = e) (hω : ω = δ - M - S₀)
    (hω' : ω' ≤ δ' - (δ - 1) - S₀) (hup : δ' ≤ 2 * δ - 1 - θ) (hrise : ω < ω')
    (hμθ : μj ≤ θ) (hμ : 0 ≤ μj) :
    (∃ n : ℤ, 1 ≤ n ∧ (n : ℝ) < M ∧ δ' = 2 * δ - 1 - n ∧ 1 < M) ∨
      (μj = 0 ∧ θ = 0 ∧ δ' = 2 * δ - 1) := by
  obtain ⟨n, hθn, hnM, hn⟩ := (exists_int_iff_of_rise hδ hω hω' hup hrise).mp ⟨e, he⟩
  have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n by linarith)
  rcases hn0.lt_or_eq with h | h
  · have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h
    exact Or.inl ⟨n, h, hnM, hn, by linarith⟩
  · subst h
    push_cast at hθn hn
    exact Or.inr ⟨by linarith, by linarith, by linarith⟩

/-- Proposition 112.5 (2) of note 112, from its inputs. Under the hypotheses of
`exists_int_iff_of_rise`, with `θ > 0` (Proposition 112.5 (1), not proved here), an integer `δ'`
is `2δ - 1 - n` with an integer `1 ≤ n < M`. So `δ' ≤ 2δ - 2` and `M > 1`. -/
theorem le_two_mul_sub_two_of_rise {d e : ℤ} (hδ : δ = d) (he : δ' = e)
    (hω : ω = δ - M - S₀) (hω' : ω' ≤ δ' - (δ - 1) - S₀) (hup : δ' ≤ 2 * δ - 1 - θ)
    (hrise : ω < ω') (hθ : 0 < θ) :
    (∃ n : ℤ, 1 ≤ n ∧ (n : ℝ) < M ∧ δ' = 2 * δ - 1 - n) ∧ δ' ≤ 2 * δ - 2 ∧ 1 < M := by
  obtain ⟨n, hθn, hnM, hn⟩ := (exists_int_iff_of_rise hδ hω hω' hup hrise).mp ⟨e, he⟩
  have h1 : (1 : ℤ) ≤ n := Int.cast_pos.mp (show (0 : ℝ) < n by linarith)
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  exact ⟨⟨n, h1, hnM, hn⟩, by linarith, by linarith⟩

end Window

/-! ### Example 3.40.10 -/

section Example

variable {R : Type*} [CommRing R] [CharP R 3]

/-- The form `F = x_0 x_1 x_2^2 (x_1 x_2 + 2x_1^2 + x_0 x_2 + 2x_0 x_1 + 2x_0^2)` of
Example 3.40.10 of the handbook. -/
def exampleF (x₀ x₁ x₂ : R) : R :=
  x₀ * x₁ * x₂ ^ 2 * (x₁ * x₂ + 2 * x₁ ^ 2 + x₀ * x₂ + 2 * x₀ * x₁ + 2 * x₀ ^ 2)

/-- The germ `f = (z^3 + F)^2 + 2 x_0^7 x_1^14 x_2^39` of Example 3.40.10 of the handbook, for
`p = 3`. So `a_3 = 2F` and `a_6 = F^2 + 2 x_0^7 x_1^14 x_2^39`. -/
def exampleGerm (x₀ x₁ x₂ z : R) : R :=
  (z ^ 3 + exampleF x₀ x₁ x₂) ^ 2 + 2 * x₀ ^ 7 * x₁ ^ 14 * x₂ ^ 39

/-- The polynomial `T` of Example 3.40.10 of the handbook, in the chart coordinates `y_1, y_2`. -/
def exampleT (y₁ y₂ : R) : R :=
  2 * y₁ ^ 3 + y₁ ^ 2 * y₂ + 2 * y₂ ^ 3 + 2 * y₁ ^ 2 * y₂ ^ 2 + y₁ ^ 3 * y₂ + y₁ ^ 2 * y₂ ^ 3 +
    2 * y₁ ^ 3 * y₂ ^ 2

omit [CharP R 3] in
/-- The five monomials of `F`, each of degree `6`. -/
theorem exampleF_eq_sum (x₀ x₁ x₂ : R) :
    exampleF x₀ x₁ x₂ = x₀ * x₁ ^ 2 * x₂ ^ 3 + 2 * x₀ * x₁ ^ 3 * x₂ ^ 2 + x₀ ^ 2 * x₁ * x₂ ^ 3 +
      2 * x₀ ^ 2 * x₁ ^ 2 * x₂ ^ 2 + 2 * x₀ ^ 3 * x₁ * x₂ ^ 2 := by
  unfold exampleF
  ring

/-- No exponent of a monomial of `F` (see `exampleF_eq_sum`) is a multiple of `3` in each entry,
so no monomial of `F` is a cube. -/
theorem exampleF_exponents_not_cube :
    ∀ α ∈ ([(1, 2, 3), (1, 3, 2), (2, 1, 3), (2, 2, 2), (3, 1, 2)] : List (ℕ × ℕ × ℕ)),
      α.1 + α.2.1 + α.2.2 = 6 ∧ ¬ (3 ∣ α.1 ∧ 3 ∣ α.2.1 ∧ 3 ∣ α.2.2) := by
  decide

theorem three_eq_zero : (3 : R) = 0 := by
  exact_mod_cast CharP.cast_eq_zero R 3

/-- The identity (40.1) of the handbook: `F = x_0 x_2^2 (x_1 - x_0)^2 (x_2 - x_1) - (x_0 x_2)^3`
in characteristic `3`. -/
theorem exampleF_eq (x₀ x₁ x₂ : R) :
    exampleF x₀ x₁ x₂ = x₀ * x₂ ^ 2 * (x₁ - x₀) ^ 2 * (x₂ - x₁) - (x₀ * x₂) ^ 3 := by
  unfold exampleF
  linear_combination (x₀ * x₁ ^ 3 * x₂ ^ 2 + x₀ ^ 2 * x₁ * x₂ ^ 3 + x₀ ^ 3 * x₁ * x₂ ^ 2) *
    (three_eq_zero (R := R))

/-- The polynomial `T` is `y_1^2 (y_2 - y_1) (1 + y_2)^2 - y_2^3` in characteristic `3`. Its part
of degree `3` is `2y_1^3 + y_1^2 y_2 + 2y_2^3`, and it has no part of degree `0`, `1` or `2`. -/
theorem exampleT_eq (y₁ y₂ : R) :
    exampleT y₁ y₂ = y₁ ^ 2 * (y₂ - y₁) * (1 + y₂) ^ 2 - y₂ ^ 3 := by
  unfold exampleT
  linear_combination (y₂ ^ 3 + y₁ ^ 3 + y₁ ^ 3 * y₂ + y₁ ^ 3 * y₂ ^ 2) * (three_eq_zero (R := R))

/-- The chart of `x_0` at `(λ_1, λ_2) = (1, 1)` in Example 3.40.10 of the handbook:
`F(x_0, x_0 (1 + y_1), x_0 (1 + y_2)) = x_0^6 (2 + T)` in characteristic `3`. -/
theorem exampleF_chart (x₀ y₁ y₂ : R) :
    exampleF x₀ (x₀ * (1 + y₁)) (x₀ * (1 + y₂)) = x₀ ^ 6 * (2 + exampleT y₁ y₂) := by
  unfold exampleF exampleT
  linear_combination x₀ ^ 6 * (2 + 6 * y₂ + 4 * y₂ ^ 2 + 5 * y₁ + 11 * y₁ * y₂ +
    7 * y₁ * y₂ ^ 2 + y₁ * y₂ ^ 3 + 3 * y₁ ^ 2 + 6 * y₁ ^ 2 * y₂ + 3 * y₁ ^ 2 * y₂ ^ 2 +
    y₁ ^ 3 * y₂) * (three_eq_zero (R := R))

/-- The strict transform in the chart of `x_0` at `(1, 1)`, with `z = x_0 z'`:
`f = x_0^6 ((z'^3 + x_0^3 (2 + T))^2 + 2 x_0^54 u)` with the unit
`u = (1 + y_1)^14 (1 + y_2)^39`, in characteristic `3`. -/
theorem exampleGerm_chart (x₀ y₁ y₂ z' : R) :
    exampleGerm x₀ (x₀ * (1 + y₁)) (x₀ * (1 + y₂)) (x₀ * z') =
      x₀ ^ 6 * ((z' ^ 3 + x₀ ^ 3 * (2 + exampleT y₁ y₂)) ^ 2 +
        2 * x₀ ^ 54 * ((1 + y₁) ^ 14 * (1 + y₂) ^ 39)) := by
  unfold exampleGerm
  rw [exampleF_chart]
  ring

/-- The coefficient `b_3 = 2 x_0^3 (2 + T)` of the strict transform is `x_0^3 + 2 x_0^3 T` in
characteristic `3`. -/
theorem example_b₃ (x₀ t : R) : 2 * x₀ ^ 3 * (2 + t) = x₀ ^ 3 + 2 * x₀ ^ 3 * t := by
  linear_combination x₀ ^ 3 * (three_eq_zero (R := R))

/-- The vertex of `z'` for the weight `(1, 1, 1)` is solvable:
`z'^6 + x_0^3 z'^3 + x_0^6 = (z' - x_0)^6` in characteristic `3`. -/
theorem example_vertex_solvable (x₀ z' : R) :
    z' ^ 6 + x₀ ^ 3 * z' ^ 3 + x₀ ^ 6 = (z' - x₀) ^ 6 := by
  linear_combination (2 * z' * x₀ ^ 5 - 5 * z' ^ 2 * x₀ ^ 4 + 7 * z' ^ 3 * x₀ ^ 3 -
    5 * z' ^ 4 * x₀ ^ 2 + 2 * z' ^ 5 * x₀) * (three_eq_zero (R := R))

/-- The translation `Z = z' - x_0`: `(z'^3 + x_0^3 (2 + t))^2 = (Z^3 + x_0^3 t)^2` in
characteristic `3`. -/
theorem example_translate (z' x₀ t : R) :
    (z' ^ 3 + x₀ ^ 3 * (2 + t)) ^ 2 = ((z' - x₀) ^ 3 + x₀ ^ 3 * t) ^ 2 := by
  linear_combination (x₀ ^ 6 + 2 * x₀ ^ 6 * t + 2 * z' * x₀ ^ 5 - 2 * z' * x₀ ^ 5 * t -
    5 * z' ^ 2 * x₀ ^ 4 + 2 * z' ^ 2 * x₀ ^ 4 * t + 8 * z' ^ 3 * x₀ ^ 3 - 5 * z' ^ 4 * x₀ ^ 2 +
    2 * z' ^ 5 * x₀) * (three_eq_zero (R := R))

/-- The strict transform after the lift `H_0 = -x_0^2` of Example 3.40.10 of the handbook. With
`z = x_0 z'` and `z' = Z + x_0`, that is `z = x_0 Z + x_0^2`, the strict transform is
`(Z^3 + x_0^3 T)^2 + 2 x_0^54 u`, in characteristic `3`. -/
theorem exampleGerm_chart_lift (x₀ y₁ y₂ Z : R) :
    exampleGerm x₀ (x₀ * (1 + y₁)) (x₀ * (1 + y₂)) (x₀ * Z + x₀ ^ 2) =
      x₀ ^ 6 * ((Z ^ 3 + x₀ ^ 3 * exampleT y₁ y₂) ^ 2 +
        2 * x₀ ^ 54 * ((1 + y₁) ^ 14 * (1 + y₂) ^ 39)) := by
  rw [show x₀ * Z + x₀ ^ 2 = x₀ * (Z + x₀) by ring, exampleGerm_chart, example_translate,
    add_sub_cancel_right]

/-- The divisorial step `V(Z, x_0)` after the rise in Example 3.40.10 of the handbook. With
`Z = x_0 Z_1`, the strict transform is `(Z_1^3 + T)^2 + 2 x_0^48 u`, in characteristic `3`. -/
theorem exampleGerm_chart_lift_divisorial (x₀ y₁ y₂ Z₁ : R) :
    exampleGerm x₀ (x₀ * (1 + y₁)) (x₀ * (1 + y₂)) (x₀ * (x₀ * Z₁) + x₀ ^ 2) =
      x₀ ^ 12 * ((Z₁ ^ 3 + exampleT y₁ y₂) ^ 2 +
        2 * x₀ ^ 48 * ((1 + y₁) ^ 14 * (1 + y₂) ^ 39)) := by
  rw [exampleGerm_chart_lift]
  ring

end Example

/-- The numbers of Lemma 3.40.8 of the handbook in Example 3.40.10: `δ = 2`, `δ' = 2`,
`θ_0(c) = 1`, `μ_0 = 1/3` and `M = μ_0 + μ_1 + μ_2 = 4/3`. The new slope lies in the window
`(5/3, 2]`, and `n = 1` has `μ_0 ≤ θ_0(c) ≤ n < M` and `δ' = 2δ - 1 - n`. -/
theorem example_window :
    let δ : ℝ := 2
    let δ' : ℝ := 2
    let θ : ℝ := 1
    let μ₀ : ℝ := 1 / 3
    let M : ℝ := 1 / 3 + 1 / 3 + 2 / 3
    2 * δ - 1 - M < δ' ∧ δ' ≤ 2 * δ - 1 - θ ∧ μ₀ ≤ θ ∧ θ ≤ (1 : ℤ) ∧ ((1 : ℤ) : ℝ) < M ∧
      δ' = 2 * δ - 1 - (1 : ℤ) := by
  norm_num

end Singularity.OneRise

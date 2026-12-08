/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.LinearCombination.Lemmas

/-!
# Product valuations: the finite algebra of handbook Sections 12.47 to 12.51

This file is a part of the Lean work on Target T8 of milestone S16 (issue #686). It proves the
order arguments, the arithmetic and the identities of handbook Sections 12.47 (Abhyankar
valuations without condition (C)), 12.48 (punctual uniformization for product valuations), 12.49
(product models are not cofinal) and 12.51 (dense valuations and a valuation with value group
`ℤ[1/p]`).

**Lemma 12.47.2 and Remark 12.47.3.** For an order preserving additive map `λ` into an ordered
group, `0 = ∑ n_j w_j` with `n_j ∈ ℕ` and `w_j ≥ 0` forces `n_j = 0` when `w_j > 0`
(`exponent_zero_of_pos`). If `λ(n) = 0`, `λ(m_l) ≥ 0` and `n = ∑ c_l m_l` with `c_l ≥ 1`, then
every `λ(m_l) = 0` (`remark_47_3_part2`), and `λ = 0` when the `m_l` generate the group
(`remark_47_3_part2_eq_zero`, `eq_zero_of_closure_eq_top`, Lemma 12.47.2).

**Example 12.47.16 and Exercises 1 and 2 of Section 12.47.** With `z₁ = z/u` and `u₃ = u^3/z^2`:
`u = z₁^2 u₃`, `z = z₁^3 u₃` and `z^2 - u^3 = z₁^6 u₃^2 (1 - u₃)` (`cusp_identities`), the values
`2`, `3` and `6 + γ` (`cusp_values`), the three blowups of the cusp (`cusp_blowups`), and the fact
that a basis element of a free abelian group is not of the form `n β` with `n ≥ 2`
(`basis_ne_smul`).

**Lemma 12.48.2.** If `α` is linearly independent over `ℤ` modulo a group `V`, then
`c + ⟨I, α⟩ ≠ c' + ⟨I', α⟩` for `c, c' ∈ V` and `I ≠ I'` (`monomial_rule_ne`, part 1), and the
minimum over a finite set of exponents is attained at exactly one index
(`monomial_rule_unique_min`, part 2).

**Lemma 12.48.3, part 3, and Example 12.48.5.** The three identities for the denominators `H_j`
(`denominator_identities`); `H_j = u₁^(2^j - 1)` (`denominator_eq_pow`) and
`H_j e_{l,2} = u₂ u₁^(2^j - l - 2)` (`denominator_mul_e`); the values `p - (j+1)/p`
(`ex48_5_values`, `ex48_5_order`, `ex48_5_equal`), `v(e - 1) < 1/p` (`ex48_5_e_value`), the
factorizations of `g` (`ex48_5_g`) and the fact that `(2p - 1)/p^2` is not of the form `n/p`
(`ex48_5_not_monomial`).

**Proposition 12.49.1.** `v(z) = 2 - √2 > 0` and `v(z') = 2 - √3 > 0` (`prop49_1_values`);
an element of `ℤ^r` divisible by every power of `p` is `0` (`eq_zero_of_forall_pow_dvd`); two
elements of `ℕ^r` with sum `0` are `0` (`nonneg_add_eq_zero`); `γ + a√2 + b√3` with `γ` rational
is rational only if `a = b = 0` (`rat_add_sqrt_two_sqrt_three`); and the rank count `r ≤ 2`
(`prop49_1_rank`).

**Remark 12.49.3 and Example 12.49.6.** The two-parameter chart (`rem49_3_dual`,
`rem49_3_chart`, `rem49_3_values`) and the four-parameter chart: the regular cone
(`ex49_6_det`), the dual basis (`ex49_6_dual`), the pairings of `z` (`ex49_6_z_pairings`), the
exponents `(10, 11, 9, 1)` of `h` (`ex49_6_h_exponents`), the values of the chart parameters
(`ex49_6_values`, `ex49_6_values_pos`) and the inverse formulas (`ex49_6_inverse`, `ex49_6_h`).

**Construction 12.51.9, Lemma 12.51.10 and Proposition 12.51.11.** The moves M and T
(`move_M`, `move_T`), the first block (`first_block`, `first_block_Yp`), the values in block `b`
(`block_values_M`, `block_values_T`, `block_delta`), the sum `∑ δ_j = p/(p - 1)`
(`sum_delta_block`, `hasSum_delta`) with `p/(p-1) ≤ 2` (`sum_delta_le_two`), the group
`ℤ[1/p]` (`zInvP`, `mem_zInvP_iff`, `zInvP_eq_p_smul`, `not_fg_zInvP`) and the values
`v(Z_{j,i}) = v(z_i) - ∑_{l < j} δ_l` (`prop51_11_values`, `prop51_11_minimal`).

## What is not here

Valuations, product decompositions, quadratic sequences, punctual local rings, toric charts and
the rings `R_j` are not formalized. So the statements about rings and schemes of these sections,
and all of Section 12.50, are not here. The theorems below are the order arguments, the arithmetic
and the identities in fields that the proofs use. A valuation enters only through its values,
which are recorded as numbers.

## References

* The handbook, Sections 12.47 (Lemma 12.47.2, Remark 12.47.3, Example 12.47.16 and Exercises 1
  and 2), 12.48 (Lemmas 12.48.2 and 12.48.3, Example 12.48.5), 12.49 (Proposition 12.49.1,
  Remark 12.49.3, Example 12.49.6) and 12.51 (Construction 12.51.9, Lemma 12.51.10,
  Proposition 12.51.11 and Exercise 1).
-/

namespace Singularity.T8ProductValuations

open Finset Matrix

/-! ### Section 12.47 -/

section Exponents

variable {G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]

/-- **Remark 12.47.3, part 1.** If `0 = ∑_j n_j w_j` with `n_j ∈ ℕ` and every `w_j ≥ 0`, then
`n_j = 0` for each `j` with `w_j > 0`. Here `w_j = w(a_j)` and `n_j` is an exponent of `x_i`. -/
theorem exponent_zero_of_pos {ι : Type*} (s : Finset ι) (n : ι → ℕ) (w : ι → G)
    (hw : ∀ j ∈ s, 0 ≤ w j) (hsum : ∑ j ∈ s, n j • w j = 0) {j : ι} (hj : j ∈ s)
    (hpos : 0 < w j) : n j = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i hi => nsmul_nonneg (hw i hi) (n i))).1 hsum j hj
  by_contra hn
  exact (nsmul_pos hpos hn).ne' h

/-- **Remark 12.47.3, part 2, the order argument.** Let `λ` be additive with `λ(n) = 0` and
`λ(m_l) ≥ 0`, and let `n = ∑_l c_l m_l` with integers `c_l ≥ 1`. Then `λ(m_l) = 0` for each `l`. -/
theorem remark_47_3_part2 {A : Type*} [AddCommGroup A] (lam : A →+ G) {ι : Type*}
    (s : Finset ι) (m : ι → A) (c : ι → ℕ) (hc : ∀ l ∈ s, 1 ≤ c l)
    (hm : ∀ l ∈ s, 0 ≤ lam (m l)) (hn : lam (∑ l ∈ s, c l • m l) = 0) :
    ∀ l ∈ s, lam (m l) = 0 := by
  intro l hl
  rw [map_sum] at hn
  simp only [map_nsmul] at hn
  rcases (hm l hl).lt_or_eq with hlt | heq
  · have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i hi => nsmul_nonneg (hm i hi) (c i))).1 hn l hl
    exact absurd h (nsmul_pos hlt (by have := hc l hl; omega)).ne'
  · exact heq.symm

omit [LinearOrder G] [IsOrderedAddMonoid G] in
/-- **Lemma 12.47.2, the last step.** An additive map that vanishes on a set of generators is
`0`. In the lemma, the `w(a_j)` generate `wK`, so `wK = 0`. -/
theorem eq_zero_of_closure_eq_top {A : Type*} [AddGroup A] (lam : A →+ G) (S : Set A)
    (hS : AddSubgroup.closure S = ⊤) (h : ∀ x ∈ S, lam x = 0) : lam = 0 :=
  AddMonoidHom.eq_of_eqOn_dense hS h

/-- **Remark 12.47.3, part 2.** If moreover the `m_l` generate the group (they are a basis of
`ℤ^4` there), then `λ = 0`, which contradicts `wK ≠ 0`. -/
theorem remark_47_3_part2_eq_zero {A : Type*} [AddCommGroup A] (lam : A →+ G) {ι : Type*}
    (s : Finset ι) (m : ι → A) (hgen : AddSubgroup.closure (m '' s) = ⊤) (c : ι → ℕ)
    (hc : ∀ l ∈ s, 1 ≤ c l) (hm : ∀ l ∈ s, 0 ≤ lam (m l))
    (hn : lam (∑ l ∈ s, c l • m l) = 0) : lam = 0 := by
  refine eq_zero_of_closure_eq_top lam _ hgen ?_
  rintro x ⟨l, hl, rfl⟩
  exact remark_47_3_part2 lam s m c hc hm hn l hl

end Exponents

section Cusp

variable {K : Type*} [Field K]

/-- **Example 12.47.16, parts 1 and 2, and Exercise 1.** With `z₁ = z/u` and `u₃ = u^3/z^2`,
`u = z₁^2 u₃`, `z = z₁^3 u₃` and `z^2 - u^3 = z₁^6 u₃^2 (1 - u₃) = -z₁^6 u₃^2 σ` with
`σ = u₃ - 1`. -/
theorem cusp_identities (u z : K) (hu : u ≠ 0) (hz : z ≠ 0) :
    u = (z / u) ^ 2 * (u ^ 3 / z ^ 2) ∧ z = (z / u) ^ 3 * (u ^ 3 / z ^ 2) ∧
      z ^ 2 - u ^ 3 = (z / u) ^ 6 * (u ^ 3 / z ^ 2) ^ 2 * (1 - u ^ 3 / z ^ 2) ∧
      z ^ 2 - u ^ 3 = -((z / u) ^ 6 * (u ^ 3 / z ^ 2) ^ 2 * (u ^ 3 / z ^ 2 - 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp; ring

/-- **Example 12.47.16, part 2.** With `w(z₁) = 1`, `w(u₃) = w(1 + σ) = 0` and `w(σ) = γ`, the
identities of `cusp_identities` give `w(u) = 2`, `w(z) = 3` and `w(z^2 - u^3) = 6 + γ`. -/
theorem cusp_values (wz₁ wu₃ wσ γ : ℝ) (h1 : wz₁ = 1) (h2 : wu₃ = 0) (h3 : wσ = γ) :
    2 * wz₁ + wu₃ = 2 ∧ 3 * wz₁ + wu₃ = 3 ∧ 6 * wz₁ + 2 * wu₃ + wσ = 6 + γ := by
  subst h1 h2 h3
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Exercise 1 of Section 12.47, the three blowups.** In the chart `z = u z₁` the total
transform is `u^2 (z₁^2 - u)`; with `u = z₁ u₂` it is `z₁^3 u₂^2 (z₁ - u₂)`; with `u₂ = z₁ u₃` it is
`z₁^6 u₃^2 (1 - u₃)`. -/
theorem cusp_blowups {R : Type*} [CommRing R] (u z₁ u₂ u₃ : R) :
    (u * z₁) ^ 2 - u ^ 3 = u ^ 2 * (z₁ ^ 2 - u) ∧
      (z₁ * u₂) ^ 2 * (z₁ ^ 2 - z₁ * u₂) = z₁ ^ 3 * u₂ ^ 2 * (z₁ - u₂) ∧
      z₁ ^ 3 * (z₁ * u₃) ^ 2 * (z₁ - z₁ * u₃) = z₁ ^ 6 * u₃ ^ 2 * (1 - u₃) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Exercise 2 of Section 12.47.** In a free abelian group with a basis `β`, a basis element is
not of the form `n γ` with `n ≥ 2`. In Example 12.47.16, part 4, this excludes a regular parameter
of value `2 = 2 · 1`. -/
theorem basis_ne_smul {ι A : Type*} [AddCommGroup A] (b : Module.Basis ι ℤ A) (i : ι) {n : ℤ}
    (hn : 2 ≤ n) (γ : A) : b i ≠ n • γ := by
  intro h
  have h' := congrArg (fun x => b.repr x i) h
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same, map_zsmul, Finsupp.smul_apply,
    smul_eq_mul] at h'
  have := Int.eq_one_of_mul_eq_one_right (by omega) h'.symm
  omega

end Cusp

/-! ### Section 12.48 -/

section MonomialRule

variable {k : ℕ}

/-- **Lemma 12.48.2, part 1 (the monomial rule).** Let `α_{m+1}, …, α_n` be linearly independent
over `ℤ` modulo the group `V` (for `V = ℚ vE` this is condition 3 of Definition 12.48.1). For
`c, c' ∈ V` and exponents `I ≠ I'`, `c + ⟨I, α⟩ ≠ c' + ⟨I', α⟩`. -/
theorem monomial_rule_ne (V : AddSubgroup ℝ) (α : Fin k → ℝ)
    (hα : ∀ q : Fin k → ℤ, (∑ i, (q i : ℝ) * α i) ∈ V → q = 0) {c c' : ℝ} (hc : c ∈ V)
    (hc' : c' ∈ V) {I I' : Fin k → ℕ} (hII : I ≠ I') :
    c + ∑ i, (I i : ℝ) * α i ≠ c' + ∑ i, (I' i : ℝ) * α i := by
  intro h
  apply hII
  have hmem : (∑ i, (((I' i : ℤ) - I i : ℤ) : ℝ) * α i) ∈ V := by
    have : (∑ i, (((I' i : ℤ) - I i : ℤ) : ℝ) * α i) = c - c' := by
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib]
      linarith
    rw [this]
    exact V.sub_mem hc hc'
  have hq := hα _ hmem
  funext i
  have := congrFun hq i
  simp only [Pi.zero_apply] at this
  omega

/-- **Lemma 12.48.2, part 2, the minimum.** Over a finite nonempty set of exponents with
coefficient values in `V`, the minimum of `c_I + ⟨I, α⟩` is attained at exactly one index
`I_0`. -/
theorem monomial_rule_unique_min (V : AddSubgroup ℝ) (α : Fin k → ℝ)
    (hα : ∀ q : Fin k → ℤ, (∑ i, (q i : ℝ) * α i) ∈ V → q = 0) (S : Finset (Fin k → ℕ))
    (hS : S.Nonempty) (c : (Fin k → ℕ) → ℝ) (hc : ∀ I ∈ S, c I ∈ V) :
    ∃! I, I ∈ S ∧ ∀ J ∈ S, c I + ∑ i, (I i : ℝ) * α i ≤ c J + ∑ i, (J i : ℝ) * α i := by
  obtain ⟨I, hI, hmin⟩ := S.exists_min_image (fun J => c J + ∑ i, (J i : ℝ) * α i) hS
  refine ⟨I, ⟨hI, hmin⟩, ?_⟩
  rintro J ⟨hJ, hJmin⟩
  by_contra hne
  exact monomial_rule_ne V α hα (hc J hJ) (hc I hI) hne
    (le_antisymm (hJmin I hI) (hmin J hJ))

end MonomialRule

section Denominators

variable {K : Type*} [Field K]

/-- **Lemma 12.48.3, part 3, the three identities.** With `H' = H (H x₁)` and `e_i = x_i/x₁`:
`H' x₁ = (H x₁)^2`, `H' e_i = H (H x_i)` and `H' e = (H e)(H x₁)`. -/
theorem denominator_identities (H x₁ xᵢ e : K) (hx : x₁ ≠ 0) :
    H * (H * x₁) * x₁ = (H * x₁) ^ 2 ∧ H * (H * x₁) * (xᵢ / x₁) = H * (H * xᵢ) ∧
      H * (H * x₁) * e = (H * e) * (H * x₁) := by
  refine ⟨by ring, ?_, by ring⟩
  field_simp

/-- The denominators of Lemma 12.48.3 when `x_{j,1} = u₁` at every level: `H_0 = 1` and
`H_{j+1} = H_j (H_j u₁)`. -/
def denom {M : Type*} [Monoid M] (u : M) : ℕ → M
  | 0 => 1
  | j + 1 => denom u j * (denom u j * u)

/-- **Example 12.48.5, part 3.** `H_j = u₁^(2^j - 1)`. -/
theorem denominator_eq_pow {M : Type*} [CommMonoid M] (u : M) (j : ℕ) :
    denom u j = u ^ (2 ^ j - 1) := by
  induction j with
  | zero => simp [denom]
  | succ j ih =>
    rw [denom, ih]
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + (2 ^ j - 1) + 1 := by rw [pow_succ]; omega
    rw [this, pow_add, pow_add, pow_one, mul_assoc]

/-- **Example 12.48.5, part 3, the denominators.** `2^j ≥ j + 1`, and for `l < j`,
`H_j e_{l,2} = u₂ u₁^(2^j - l - 2)` with `e_{l,2} = u₂/u₁^(l+1)`, which lies in `D_0`. -/
theorem denominator_mul_e (u₁ u₂ : K) (hu : u₁ ≠ 0) {j l : ℕ} (hl : l < j) :
    j + 1 ≤ 2 ^ j ∧ denom u₁ j * (u₂ / u₁ ^ (l + 1)) = u₂ * u₁ ^ (2 ^ j - l - 2) := by
  have hj : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  refine ⟨hj, ?_⟩
  rw [denominator_eq_pow]
  have : 2 ^ j - 1 = (2 ^ j - l - 2) + (l + 1) := by omega
  rw [this, pow_add]
  field_simp

variable (p : ℚ) (hp : 0 < p)
include hp

/-- **Example 12.48.5, part 1.** The second parameter `u₂/u₁^j` has value
`(p - 1/p) - j/p = p - (j + 1)/p`. -/
theorem ex48_5_values (j : ℚ) : (p - 1 / p) - j * (1 / p) = p - (j + 1) / p := by
  field_simp
  ring

/-- **Example 12.48.5, part 1, the order.** `p - (j + 1)/p > 1/p` if and only if
`j + 2 < p^2`. -/
theorem ex48_5_order (j : ℚ) : 1 / p < p - (j + 1) / p ↔ j + 2 < p ^ 2 := by
  rw [div_lt_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
  constructor <;> intro h <;> nlinarith

/-- **Example 12.48.5, part 1, level `p^2 - 2`.** There the two values are equal to `1/p`. -/
theorem ex48_5_equal : p - ((p ^ 2 - 2) + 1) / p = 1 / p := by
  field_simp
  ring

/-- **Example 12.48.5, part 2.** `v(e - 1) = (p - 1)/p^2 < 1/p`. -/
theorem ex48_5_e_value : (p - 1) / p ^ 2 < 1 / p := by
  rw [div_lt_div_iff₀ (by positivity) hp]
  nlinarith

omit hp in
/-- **Example 12.48.5, part 4, the factorizations.** With `e = u₂/u₁^(N+1)` and `y = u₂/u₁^N`
(`N = p^2 - 2`), `g = u₂ - u₁^(N+1) = u₁^(N+1) (e - 1) = u₁^N (y - u₁)` and
`y - u₁ = u₁ (e - 1)`. -/
theorem ex48_5_g {K : Type*} [Field K] (u₁ u₂ : K) (hu : u₁ ≠ 0) (N : ℕ) :
    u₂ - u₁ ^ (N + 1) = u₁ ^ (N + 1) * (u₂ / u₁ ^ (N + 1) - 1) ∧
      u₂ - u₁ ^ (N + 1) = u₁ ^ N * (u₂ / u₁ ^ N - u₁) ∧
      u₂ / u₁ ^ N - u₁ = u₁ * (u₂ / u₁ ^ (N + 1) - 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

omit hp in
/-- **Example 12.48.5, part 4, the value.** `1/p + (p - 1)/p^2 = (2p - 1)/p^2`, and for an integer
`p ≥ 2` this is not `n/p` for an integer `n`: so `y - u₁` is not a unit times a monomial at level
`p^2 - 2`. -/
theorem ex48_5_not_monomial (p : ℕ) (hp : 2 ≤ p) (n : ℤ) :
    (1 / p + (p - 1) / p ^ 2 : ℚ) = (2 * p - 1) / p ^ 2 ∧ ((2 * p - 1) / p ^ 2 : ℚ) ≠ n / p := by
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  refine ⟨by field_simp; ring, ?_⟩
  intro h
  have h' : (2 * (p : ℤ) - 1 : ℤ) = n * p := by
    have : ((2 * p - 1 : ℚ)) = n * p := by
      field_simp at h
      linarith
    exact_mod_cast this
  have h2 : (p : ℤ) * (2 - n) = 1 := by linarith
  have := Int.eq_one_of_mul_eq_one_right (by positivity) h2
  omega

end Denominators

/-! ### Section 12.49 -/

section NotCofinal

/-- **Proposition 12.49.1, the values.** `v(u₁^(2p)) = 2p · (1/p) = 2`, so
`v(z) = 2 - √2 > 0` and `v(z') = 2 - √3 > 0`. -/
theorem prop49_1_values (p : ℕ) (hp : p ≠ 0) :
    (2 * p : ℝ) * (1 / p) = 2 ∧ 0 < 2 - √2 ∧ 0 < 2 - √3 := by
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  refine ⟨by field_simp, ?_, ?_⟩
  · have : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  · have : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith

/-- **Proposition 12.49.1, the map `π`.** If `π(x₃) + π(z) = π(u₁^(2p)) = 0` and both terms lie in
`ℕ^r`, then `π(x₃) = 0` (and `π(z) = 0`). -/
theorem nonneg_add_eq_zero {r : ℕ} (a b : Fin r → ℤ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (h : a + b = 0) : a = 0 ∧ b = 0 := by
  constructor <;> funext i <;> have := congrFun h i <;> have := ha i <;> have := hb i <;>
    simp only [Pi.add_apply, Pi.zero_apply] at * <;> omega

/-- **Proposition 12.49.1, the group `Γ_p` lies in `vE'`.** An element of `ℤ^r` that is divisible
by every power of `p ≥ 2` is `0`. -/
theorem eq_zero_of_forall_pow_dvd {r : ℕ} (p : ℕ) (hp : 2 ≤ p) (x : Fin r → ℤ)
    (h : ∀ j : ℕ, ∃ y : Fin r → ℤ, x = (p : ℤ) ^ j • y) : x = 0 := by
  funext i
  obtain ⟨y, hy⟩ := h (x i).natAbs
  have hdvd : (p : ℤ) ^ (x i).natAbs ∣ x i := ⟨y i, by simpa using congrFun hy i⟩
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd ?_
  rw [Int.natAbs_pow, Int.natAbs_natCast]
  exact Nat.lt_pow_self (by omega)

/-- **Proposition 12.49.1, part 1, the rank count.** `vF` has rational rank `3`, and `vE'` has
rational rank `3 - r ≥ 1`; so `r ≤ 2`. For `r = 1`, the rank of `vE'` is `2`, not `3`
(part 3). -/
theorem prop49_1_rank (r rkE : ℕ) (h : rkE + r = 3) (hE : 1 ≤ rkE) : r ≤ 2 ∧ (r = 1 → rkE ≠ 3) :=
  ⟨by omega, by omega⟩

/-- **Proposition 12.49.1, part 2.** An element `γ + a√2 + b√3` with `γ` rational and `a, b`
integers is rational only if `a = b = 0`. So `vF ∩ ℚ = Γ_p`. -/
theorem rat_add_sqrt_two_sqrt_three (γ q : ℚ) (a b : ℤ)
    (h : (γ : ℝ) + a * √2 + b * √3 = q) : a = 0 ∧ b = 0 := by
  have h2 : Irrational √2 := by simpa using Nat.prime_two.irrational_sqrt
  have h3 : Irrational √3 := by simpa using Nat.prime_three.irrational_sqrt
  have h6 : Irrational √6 := by
    have : ¬ IsSquare (6 : ℕ) := by
      rintro ⟨r, hr⟩
      have : r ≤ 3 := by nlinarith
      interval_cases r <;> omega
    simpa using irrational_sqrt_natCast_iff.mpr this
  have hs : (a : ℝ) * √2 + b * √3 = ((q - γ : ℚ) : ℝ) := by push_cast; linarith
  set s : ℚ := q - γ
  have h23 : √2 * √3 = √6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : (2 * a ^ 2 + 3 * b ^ 2 : ℝ) + 2 * a * b * √6 = (s : ℝ) ^ 2 := by
    rw [← hs, ← h23]
    linear_combination (-(a : ℝ) ^ 2) * hsq2 - (b : ℝ) ^ 2 * hsq3
  have hab : a * b = 0 := by
    by_contra hne
    have hne' : (2 * a * b : ℝ) ≠ 0 := by
      have : ((a * b : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast at this
      intro h0; apply this; linarith
    apply h6
    refine ⟨(s ^ 2 - 2 * a ^ 2 - 3 * b ^ 2) / (2 * a * b), ?_⟩
    push_cast
    rw [div_eq_iff hne']
    linarith
  rcases mul_eq_zero.1 hab with ha | hb
  · subst ha
    refine ⟨rfl, ?_⟩
    by_contra hb
    apply h3
    refine ⟨s / b, ?_⟩
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    push_cast
    field_simp
    simp at hs
    linarith
  · subst hb
    refine ⟨?_, rfl⟩
    by_contra ha
    apply h2
    refine ⟨s / a, ?_⟩
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    push_cast
    field_simp
    simp at hs
    linarith

/-- The exponents of `y'_1 = x₃/u₁^2` and `y'_2 = u₁^3/x₃` in the coordinates `(u₁, x₃)`. -/
def rem3Y : Matrix (Fin 2) (Fin 2) ℤ := !![-2, 1; 3, -1]

/-- The dual basis `(1, 3)`, `(1, 2)`, as columns. -/
def rem3B : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 3, 2]

/-- **Remark 12.49.3, part 2, the dual basis.** The exponent matrix of `y'_1, y'_2` times the
matrix with the columns `(1, 3)`, `(1, 2)` is the identity, in both orders. -/
theorem rem49_3_dual : rem3Y * rem3B = 1 ∧ rem3B * rem3Y = 1 := by
  constructor <;> decide

/-- **Remark 12.49.3, part 2, the chart.** With `y'_1 = x₃/u₁^2` and `y'_2 = u₁^3/x₃`:
`u₁ = y'_1 y'_2`, `x₃ = y'_1^3 y'_2^2` and `z = u₁^4/x₃ = y'_1 y'_2^2`. -/
theorem rem49_3_chart {K : Type*} [Field K] (u₁ x₃ : K) (hu : u₁ ≠ 0) (hx : x₃ ≠ 0) :
    u₁ = (x₃ / u₁ ^ 2) * (u₁ ^ 3 / x₃) ∧ x₃ = (x₃ / u₁ ^ 2) ^ 3 * (u₁ ^ 3 / x₃) ^ 2 ∧
      u₁ ^ 4 / x₃ = (x₃ / u₁ ^ 2) * (u₁ ^ 3 / x₃) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **Remark 12.49.3, part 2, the values.** `v(y'_1) = √2 - 1 > 0`, `v(y'_2) = 3/2 - √2 > 0`, and
`(1/2, √2) = (√2 - 1)(1, 3) + (3/2 - √2)(1, 2)`. -/
theorem rem49_3_values :
    0 < √2 - 1 ∧ 0 < 3 / 2 - √2 ∧ (√2 - 1) * 1 + (3 / 2 - √2) * 1 = 1 / 2 ∧
      (√2 - 1) * 3 + (3 / 2 - √2) * 2 = √2 := by
  have h1 : 1 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨by linarith, by linarith, by ring, by ring⟩

/-- The rows `b_1, b_2, b_3` of Example 12.49.6 in the basis `(1, 3, 0, 0), e_3, e_4` of
`W ∩ ℤ^4`. -/
def ex6C : Matrix (Fin 3) (Fin 3) ℤ := !![1, 3, 3; 1, 3, 4; 1, 2, 3]

/-- The rows `b_1, …, b_4` of Example 12.49.6. -/
def ex6B : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 3, 3, 3; 1, 3, 3, 4; 1, 3, 2, 3; 0, 1, 0, 0]

/-- The exponents of `y'_1 = u₁x₃/x₄`, `y'_2 = x₄/u₁^3`, `y'_3 = u₁^3/x₃`, `y'_4 = u₂/u₁^3` in
`X = (u₁, u₂, x₃, x₄)`, as rows. -/
def ex6Y : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 0, 1, -1; -3, 0, 0, 1; 3, 0, -1, 0; -3, 1, 0, 0]

/-- **Example 12.49.6, part 1, the cone.** The coordinates `(1, 3, 3)`, `(1, 3, 4)`, `(1, 2, 3)`
of `b_1, b_2, b_3` in the basis of `W ∩ ℤ^4` have the determinant `1`, and `b_j` is that
combination of `(1, 3, 0, 0)`, `e_3`, `e_4`. -/
theorem ex49_6_det : ex6C.det = 1 ∧
    ∀ j : Fin 3, ex6B j.castSucc = ![ex6C j 0, 3 * ex6C j 0, ex6C j 1, ex6C j 2] := by
  refine ⟨?_, ?_⟩
  · rw [ex6C, Matrix.det_fin_three]
    rfl
  · decide

/-- **Example 12.49.6, part 2, the dual basis.** The exponent vectors of `y'_1, …, y'_4` are the
dual basis of `b_1, …, b_4`: `⟨y'_i, b_j⟩ = δ_{ij}`, so `b_1, …, b_4` is a basis of `ℤ^4`. -/
theorem ex49_6_dual : ex6Y * ex6B.transpose = 1 ∧ ex6B.transpose * ex6Y = 1 := by
  constructor <;> decide

/-- **Example 12.49.6, part 1, the pairings of `z`.** The exponent `(4, 0, -1, 0)` of
`z = u₁^4/x₃` pairs to `1`, `1`, `2` and `0` with `b_1, …, b_4`. -/
theorem ex49_6_z_pairings : ex6B *ᵥ ![4, 0, -1, 0] = ![1, 1, 2, 0] := by
  decide

/-- **Example 12.49.6, parts 3 and 5, the exponents.** By `X^d = ∏_j y'_j^⟨d, b_j⟩`, the
exponents of `u₁, u₂, x₃, x₄` in `y'` are the columns of `B`, and `h = u₁u₂x₃x₄` has the exponents
`(10, 11, 9, 1)`. -/
theorem ex49_6_h_exponents :
    ex6B *ᵥ ![1, 0, 0, 0] = ![1, 1, 1, 0] ∧ ex6B *ᵥ ![0, 1, 0, 0] = ![3, 3, 3, 1] ∧
      ex6B *ᵥ ![0, 0, 1, 0] = ![3, 3, 2, 0] ∧ ex6B *ᵥ ![0, 0, 0, 1] = ![3, 4, 3, 0] ∧
      ex6B *ᵥ ![1, 1, 1, 1] = ![10, 11, 9, 1] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **Example 12.49.6, part 2, the values.** With `v(y'_1) = 1/2 + √2 - √3`,
`v(y'_2) = √3 - 3/2`, `v(y'_3) = 3/2 - √2` and `v(y'_4) = 0`, we get
`w = (1/2, 3/2, √2, √3) = ∑_{j ≤ 3} v(y'_j) b_j`. -/
theorem ex49_6_values :
    let c₁ := 1 / 2 + √2 - √3
    let c₂ := √3 - 3 / 2
    let c₃ := 3 / 2 - √2
    c₁ * 1 + c₂ * 1 + c₃ * 1 = 1 / 2 ∧ c₁ * 3 + c₂ * 3 + c₃ * 3 = 3 / 2 ∧
      c₁ * 3 + c₂ * 3 + c₃ * 2 = √2 ∧ c₁ * 3 + c₂ * 4 + c₃ * 3 = √3 := by
  intro c₁ c₂ c₃
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- **Example 12.49.6, part 2, positivity.** The three values `1/2 + √2 - √3`, `√3 - 3/2` and
`3/2 - √2` are positive, so `w` lies in the interior of the cone. -/
theorem ex49_6_values_pos : 0 < 1 / 2 + √2 - √3 ∧ 0 < √3 - 3 / 2 ∧ 0 < 3 / 2 - √2 := by
  have h2 : (141 / 100 : ℝ) < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2' : √2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3 : √3 < 174 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h3' : (3 / 2 : ℝ) < √3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨by linarith, by linarith, by linarith⟩

section Inverse

variable {K : Type*} [Field K] (u₁ u₂ x₃ x₄ : K)

/-- **Example 12.49.6, part 3, the inverse formulas.** With `y'_1 = u₁x₃/x₄`, `y'_2 = x₄/u₁^3`,
`y'_3 = u₁^3/x₃` and `y'_4 = u₂/u₁^3`: `u₁ = y'_1y'_2y'_3`, `u₂ = y'_1^3 y'_2^3 y'_3^3 y'_4`,
`x₃ = y'_1^3 y'_2^3 y'_3^2`, `x₄ = y'_1^3 y'_2^4 y'_3^3` and `z = u₁^4/x₃ = y'_1 y'_2 y'_3^2`. -/
theorem ex49_6_inverse (hu : u₁ ≠ 0) (hx₃ : x₃ ≠ 0) (hx₄ : x₄ ≠ 0) :
    let y₁ := u₁ * x₃ / x₄
    let y₂ := x₄ / u₁ ^ 3
    let y₃ := u₁ ^ 3 / x₃
    let y₄ := u₂ / u₁ ^ 3
    u₁ = y₁ * y₂ * y₃ ∧ u₂ = y₁ ^ 3 * y₂ ^ 3 * y₃ ^ 3 * y₄ ∧ x₃ = y₁ ^ 3 * y₂ ^ 3 * y₃ ^ 2 ∧
      x₄ = y₁ ^ 3 * y₂ ^ 4 * y₃ ^ 3 ∧ u₁ ^ 4 / x₃ = y₁ * y₂ * y₃ ^ 2 := by
  intro y₁ y₂ y₃ y₄
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [y₁, y₂, y₃, y₄] <;> field_simp

/-- **Example 12.49.6, part 5.** `h = u₁u₂x₃x₄ = y'_1^10 y'_2^11 y'_3^9 y'_4`, and
`(y'_1y'_2y'_3)^11 = h · y'_2^0 · y'_1 y'_3^2 / y'_4`; so `(y'_1y'_2y'_3)^11 ∈ h R'` when `y'_4`
is a unit. -/
theorem ex49_6_h (hu : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hx₃ : x₃ ≠ 0) (hx₄ : x₄ ≠ 0) :
    let y₁ := u₁ * x₃ / x₄
    let y₂ := x₄ / u₁ ^ 3
    let y₃ := u₁ ^ 3 / x₃
    let y₄ := u₂ / u₁ ^ 3
    u₁ * u₂ * x₃ * x₄ = y₁ ^ 10 * y₂ ^ 11 * y₃ ^ 9 * y₄ ∧
      (y₁ * y₂ * y₃) ^ 11 = (u₁ * u₂ * x₃ * x₄) * (y₁ * y₃ ^ 2 / y₄) := by
  intro y₁ y₂ y₃ y₄
  refine ⟨?_, ?_⟩ <;> simp only [y₁, y₂, y₃, y₄] <;> field_simp

end Inverse

end NotCofinal

/-! ### Section 12.51 -/

section Construction

variable {K : Type*} [Field K]

/-- **Construction 12.51.9, move M.** With `X' = X/Y` and `Y' = Y`, `X = X' Y'`. -/
theorem move_M (X Y : K) (hY : Y ≠ 0) : X = X / Y * Y := by
  field_simp

/-- **Construction 12.51.9, move T.** With `X' = X` and `Y' = Y/X - 1`, `Y = X' (Y' + 1)`. -/
theorem move_T (X Y : K) (hX : X ≠ 0) : Y = X * (Y / X - 1 + 1) := by
  field_simp
  ring

/-- The first block of Construction 12.51.9: `X_0 = x` and `X_{i+1} = X_i/Y_i` with `Y_i = y`. -/
def firstBlockX (x y : K) : ℕ → K
  | 0 => x
  | i + 1 => firstBlockX x y i / y

/-- **Lemma 12.51.10, part 3, the first block.** `X_i = x/y^i` in the first block, so
`X_{p-1} = x/y^(p-1)`. -/
theorem first_block (x y : K) (i : ℕ) : firstBlockX x y i = x / y ^ i := by
  induction i with
  | zero => simp [firstBlockX]
  | succ i ih => rw [firstBlockX, ih, pow_succ, div_div]

/-- **Lemma 12.51.10, part 3.** The move T after the first block gives
`Y_p = Y_{p-1}/X_{p-1} - 1 = y^p/x - 1`. -/
theorem first_block_Yp (x y : K) (hx : x ≠ 0) (_hy : y ≠ 0) (p : ℕ) (hp : 1 ≤ p) :
    y / firstBlockX x y (p - 1) - 1 = y ^ p / x - 1 := by
  rw [first_block]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  field_simp
  ring

/-- **Exercise 1 of Section 12.51.** For `p = 2`: `X_1 = x/y`, `Y_1 = y`, `X_2 = x/y` and
`Y_2 = y^2/x - 1`. -/
theorem exercise_one (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    firstBlockX x y 1 = x / y ∧ y / firstBlockX x y 1 - 1 = y ^ 2 / x - 1 := by
  refine ⟨by simp [firstBlockX], ?_⟩
  exact first_block_Yp x y hx hy 2 (by norm_num)

end Construction

section Values

variable (p : ℕ) (hp : 2 ≤ p)

/-- The value `v₂(X_j) = (p - i) p^(-b-1)` for `j = bp + i`. -/
noncomputable def valX (b i : ℕ) : ℝ := ((p : ℝ) - i) * (1 / p) ^ (b + 1)

/-- The value `v₂(Y_j) = p^(-b-1)` for `j = bp + i`. -/
noncomputable def valY (b : ℕ) : ℝ := (1 / (p : ℝ)) ^ (b + 1)

include hp

/-- **Lemma 12.51.10, part 2, move M.** A move M at `i ≤ p - 2` keeps `Y` and subtracts `v(Y)`
from the value of `X`. Also `v₂(x) = v₂(X_0) = 1`. -/
theorem block_values_M (b i : ℕ) : valX p b (i + 1) = valX p b i - valY p b ∧ valX p 0 0 = 1 := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨?_, ?_⟩
  · simp only [valX, valY]
    push_cast
    ring
  · simp only [valX]
    field_simp
    simp [hp0]

/-- **Lemma 12.51.10, part 2, move T.** At `i = p - 1` the values of `X` and `Y` agree, and the
next block starts with `v(X_{(b+1)p}) = v(Y_{bp+p-1}) = p · v(Y_{(b+1)p})`. -/
theorem block_values_T (b : ℕ) :
    valX p b (p - 1) = valY p b ∧ valX p (b + 1) 0 = valY p b ∧
      valY p b = p * valY p (b + 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcast : ((p - 1 : ℕ) : ℝ) = p - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  refine ⟨?_, ?_, ?_⟩
  · simp only [valX, valY, hcast]
    ring
  · simp only [valX, valY]
    rw [pow_succ]
    field_simp
    simp
  · simp only [valY]
    rw [pow_succ (1 / (p : ℝ)) (b + 1)]
    field_simp

/-- **Lemma 12.51.10, part 2, `δ_j`.** For `0 ≤ i ≤ p - 1`, `min(v(X_j), v(Y_j)) = p^(-b-1)`. -/
theorem block_delta (b i : ℕ) (hi : i ≤ p - 1) : min (valX p b i) (valY p b) = valY p b := by
  apply min_eq_right
  simp only [valX, valY]
  have hpos : 0 < (1 / (p : ℝ)) ^ (b + 1) := by
    apply pow_pos; apply div_pos one_pos; exact_mod_cast (by omega : 0 < p)
  have : (1 : ℝ) ≤ p - i := by
    have : (i : ℝ) + 1 ≤ p := by exact_mod_cast (by omega : i + 1 ≤ p)
    linarith
  nlinarith

/-- `δ_j = p^(-⌊j/p⌋ - 1)`. -/
noncomputable def delta (j : ℕ) : ℝ := (1 / (p : ℝ)) ^ (j / p + 1)

/-- **Lemma 12.51.10, part 2, the blocks.** The first `N` blocks contribute
`∑_{j < Np} δ_j = ∑_{b < N} p · p^(-b-1) = ∑_{b < N} p^(-b)`. -/
theorem sum_delta_block (N : ℕ) :
    ∑ j ∈ range (N * p), delta p j = ∑ b ∈ range N, (1 / (p : ℝ)) ^ b := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have : ∀ k ∈ range p, delta p (N * p + k) = (1 / (p : ℝ)) ^ (N + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [delta]
      congr 2
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hk, Nat.zero_add]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ]
    field_simp

/-- **Lemma 12.51.10, part 2, the sum.** `∑_{b ≥ 0} p · p^(-b-1) = ∑_{b ≥ 0} p^(-b) = p/(p - 1)`. -/
theorem hasSum_delta :
    HasSum (fun b : ℕ => (p : ℝ) * (1 / (p : ℝ)) ^ (b + 1)) (p / (p - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h := hasSum_geometric_of_lt_one (r := 1 / (p : ℝ)) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith)
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  convert h using 1
  · funext b
    rw [pow_succ]
    field_simp
  · field_simp

/-- **Proposition 12.51.11, after the proof.** `Σ₂ = p/(p - 1) ≤ 2`, and `≤ 3/2` for `p ≥ 3`. -/
theorem sum_delta_le_two : (p : ℝ) / (p - 1) ≤ 2 ∧ (3 ≤ p → (p : ℝ) / (p - 1) ≤ 3 / 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  refine ⟨?_, fun h3 => ?_⟩
  · rw [div_le_iff₀ (by linarith)]; linarith
  · have : (3 : ℝ) ≤ p := by exact_mod_cast h3
    rw [div_le_iff₀ (by linarith)]; linarith

end Values

section ZInvP

/-- The group `ℤ[1/p] ⊆ ℚ`, generated by the `p^(-b)`. -/
def zInvP (p : ℕ) : AddSubgroup ℚ := AddSubgroup.closure (Set.range fun b : ℕ => ((p : ℚ) ^ b)⁻¹)

variable {p : ℕ}

/-- **Lemma 12.51.10, part 1.** The elements of `ℤ[1/p]` are the `n/p^b`. -/
theorem mem_zInvP_iff (hp : p ≠ 0) (q : ℚ) : q ∈ zInvP p ↔ ∃ b : ℕ, ∃ n : ℤ, q = n / p ^ b := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  constructor
  · intro h
    induction h using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨b, hb⟩ := hx
      refine ⟨b, 1, ?_⟩
      rw [← hb]
      simp
    | zero => exact ⟨0, 0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, n, rfl⟩ := hx
      obtain ⟨c, m, rfl⟩ := hy
      refine ⟨b + c, n * p ^ c + m * p ^ b, ?_⟩
      push_cast
      rw [pow_add]
      field_simp
    | neg x _ hx =>
      obtain ⟨b, n, rfl⟩ := hx
      exact ⟨b, -n, by push_cast; ring⟩
  · rintro ⟨b, n, rfl⟩
    have : (n : ℚ) / p ^ b = n • ((p : ℚ) ^ b)⁻¹ := by rw [zsmul_eq_mul, div_eq_mul_inv]
    rw [this]
    have hb : ((p : ℚ) ^ b)⁻¹ ∈ zInvP p := AddSubgroup.subset_closure ⟨b, rfl⟩
    exact AddSubgroup.zsmul_mem _ hb n

/-- **Lemma 12.51.10, part 3.** `ℤ[1/p] = p ℤ[1/p]`: each element is `p` times an element, and
`p` times an element is an element. -/
theorem zInvP_eq_p_smul (hp : p ≠ 0) (q : ℚ) :
    (q ∈ zInvP p → ∃ r ∈ zInvP p, q = p * r) ∧ (q ∈ zInvP p → (p : ℚ) * q ∈ zInvP p) := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b, n, rfl⟩ := (mem_zInvP_iff hp q).1 h
    refine ⟨n / p ^ (b + 1), (mem_zInvP_iff hp _).2 ⟨b + 1, n, rfl⟩, ?_⟩
    rw [pow_succ]
    field_simp
  · obtain ⟨b, n, rfl⟩ := (mem_zInvP_iff hp q).1 h
    exact (mem_zInvP_iff hp _).2 ⟨b, n * p, by push_cast; ring⟩

/-- **Lemma 12.51.10, part 1.** For `p ≥ 2`, the group `ℤ[1/p]` is not finitely generated. -/
theorem not_fg_zInvP (hp : 2 ≤ p) :
    ¬ ∃ S : Finset ℚ, AddSubgroup.closure (S : Set ℚ) = zInvP p := by
  have hp0 : p ≠ 0 := by omega
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  rintro ⟨S, hS⟩
  -- every generator lies in `ℤ p^(-B)` for one `B`
  have hgen : ∀ s ∈ S, ∃ b : ℕ, ∃ n : ℤ, s = (n : ℚ) / (p : ℚ) ^ b := fun s hs =>
    (mem_zInvP_iff hp0 s).1 (hS ▸ AddSubgroup.subset_closure (Finset.mem_coe.2 hs))
  choose! bs ns hbs using hgen
  have key : ∀ b k : ℕ, ∀ n : ℤ,
      ((n * (p : ℤ) ^ k : ℤ) : ℚ) * ((p : ℚ) ^ (b + k))⁻¹ = (n : ℚ) / (p : ℚ) ^ b := by
    intro b k n
    push_cast
    rw [pow_add]
    field_simp
  set B := S.sup bs
  have hle : AddSubgroup.closure (S : Set ℚ) ≤ AddSubgroup.zmultiples (((p : ℚ) ^ B)⁻¹) := by
    rw [AddSubgroup.closure_le]
    intro s hs
    have hb : bs s ≤ B := Finset.le_sup (Finset.mem_coe.1 hs)
    have hs' := hbs s (Finset.mem_coe.1 hs)
    refine ⟨ns s * (p : ℤ) ^ (B - bs s), ?_⟩
    dsimp only
    rw [zsmul_eq_mul]
    conv_rhs => rw [hs']
    have h := key (bs s) (B - bs s) (ns s)
    rwa [Nat.add_sub_cancel' hb] at h
  have hmem : ((p : ℚ) ^ (B + 1))⁻¹ ∈ zInvP p := AddSubgroup.subset_closure ⟨B + 1, rfl⟩
  rw [← hS] at hmem
  obtain ⟨n, hn⟩ := hle hmem
  dsimp only at hn
  rw [zsmul_eq_mul] at hn
  have hpB : (p : ℚ) ^ B ≠ 0 := pow_ne_zero _ hp'
  have h1 : (n : ℚ) * p = 1 := by
    calc (n : ℚ) * p = (n * ((p : ℚ) ^ B)⁻¹) * (p : ℚ) ^ (B + 1) := by
          rw [pow_succ, ← mul_assoc, mul_assoc (n : ℚ), inv_mul_cancel₀ hpB, mul_one]
      _ = ((p : ℚ) ^ (B + 1))⁻¹ * (p : ℚ) ^ (B + 1) := by rw [hn]
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ hp')
  have h2 : n * (p : ℤ) = 1 := by exact_mod_cast h1
  have := Int.eq_one_of_mul_eq_one_left (by positivity) h2
  omega

/-- **Lemma 12.51.10, parts 1 and 2.** The values `p^(-b-1)` lie in `ℤ[1/p]`. -/
theorem valY_mem_zInvP (hp : p ≠ 0) (b : ℕ) : (1 / (p : ℚ)) ^ (b + 1) ∈ zInvP p :=
  (mem_zInvP_iff hp _).2 ⟨b + 1, 1, by simp⟩

end ZInvP

section Reaching

/-- **Proposition 12.51.11, the values.** If `v(Z_{0,i}) = v(z_i)` and
`v(Z_{j+1,i}) = v(Z_{j,i}) - δ_j`, then `v(Z_{j,i}) = v(z_i) - ∑_{l < j} δ_l`. -/
theorem prop51_11_values (Z δ : ℕ → ℝ) (hstep : ∀ j, Z (j + 1) = Z j - δ j)
    (j : ℕ) : Z j = Z 0 - ∑ l ∈ range j, δ l := by
  induction j with
  | zero => simp
  | succ j ih => rw [hstep, ih, Finset.sum_range_succ]; ring

/-- **Proposition 12.51.11, the induction.** If `δ ≥ 0` is summable and `v(z_i) > Σ₂ = ∑ δ_l`,
then `v(Z_{j,i}) > ∑_{l ≥ j} δ_l ≥ δ_j`. So `a_j` is `v`-minimal at every level. -/
theorem prop51_11_minimal (Z δ : ℕ → ℝ) (hδ : ∀ l, 0 ≤ δ l) (hsum : Summable δ)
    (hstep : ∀ j, Z (j + 1) = Z j - δ j) (hz : ∑' l, δ l < Z 0) (j : ℕ) :
    ∑' l, δ (l + j) < Z j ∧ δ j < Z j := by
  have hZ := prop51_11_values Z δ hstep j
  have hsplit := hsum.sum_add_tsum_nat_add j
  have htail : ∑' l, δ (l + j) < Z j := by rw [hZ]; linarith
  refine ⟨htail, ?_⟩
  have : δ j ≤ ∑' l, δ (l + j) := by
    have hs : Summable (fun l => δ (l + j)) := (summable_nat_add_iff j).2 hsum
    have := hs.le_tsum 0 (fun l _ => hδ (l + j))
    simpa using this
  linarith

end Reaching

end Singularity.T8ProductValuations

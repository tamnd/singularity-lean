/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.Valuation.Basic

/-!
# The algebra of the normalization by `p`-th powers

Let `R` be a commutative ring of characteristic `p`, with `p` prime. The handbook studies a step `z^p = f(x)` with `f ∈ R[X]`. The full normalization at a centre `c` replaces `f` by `f - Q^p` and `z` by `z - Q(x)`, where `Q ∈ R[X]` has `Q(c) = 0`. This file proves the algebra of this change. Write `f_k` for the `k`-th Hasse derivative `Polynomial.hasseDeriv k f`, so that `f_k(c)` is the Taylor coefficient of order `k` of `f` at `c`.

The valuations are multiplicative, as in the other files of the repository: `v : Valuation F Γ₀` with `Γ₀` a `LinearOrderedCommGroupWithZero`. A large additive value is a small multiplicative value, so "the smallest additive value" becomes "the largest multiplicative value".

## Main definitions

* `Singularity.pthNormalizer c n r`: the polynomial `∑_{1 ≤ j ≤ n} r_j (X - c)^j`.

## Main results

* `Singularity.hasseDeriv_pow_char_of_not_dvd`: if `p ∤ k`, then `(g^p)_k = 0`.
* `Singularity.hasseDeriv_mul_pow_char`: `(g^p)_{pj} = (g_j)^p`.
* `Singularity.hasseDeriv_sub_pow_char_of_not_dvd`: if `p ∤ k`, then `(f - g^p)_k = f_k`.
* `Singularity.hasseDeriv_mul_sub_pow_char` and `Singularity.eval_hasseDeriv_mul_sub_pow_char`: `(f - g^p)_{pj} = f_{pj} - (g_j)^p`, and the same after evaluation at `c`.
* `Singularity.eval_pthNormalizer` and `Singularity.eval_hasseDeriv_pthNormalizer`: the polynomial `Q = pthNormalizer c n r` has `Q(c) = 0`, and its Taylor coefficient of order `k` at `c` is `r_k` for `1 ≤ k ≤ n` and `0` otherwise.
* `Singularity.exists_pth_normalization`: for each family `r` there is `Q` with `Q(c) = 0` such that `(f - Q^p)_k = f_k` for each `k` with `p ∤ k`, and `(f - Q^p)_{pj}(c) = f_{pj}(c) - r_j^p` for each `1 ≤ j ≤ n`.
* `Singularity.sub_eval_pow_char`: the equation after the change. If `z^p = f(x)`, then `(z - Q(x))^p = (f - Q^p)(x)`.
* `Singularity.exists_valuation_sum_mul_pow_eq`: fact (V) in a general form. Let `t_e` be a finite family in a valued field such that the products `v(t_e) v(a)^p` and `v(t_{e'}) v(b)^p` are different for `e ≠ e'` and `a, b ≠ 0`. Then `v(∑_e t_e a_e^p)` is the largest of the values `v(t_e a_e^p)`.
* `Singularity.eq_zero_of_sum_mul_pow_eq_zero`: with the same hypothesis and `t_e ≠ 0` for each `e`, if `∑_e t_e a_e^p = 0`, then each `a_e = 0`.

## The proof

In characteristic `p` we have `g^p = φ(expand_p g)`, where `φ` is the Frobenius map on the coefficients (`Polynomial.map_frobenius_expand`), and the Hasse derivatives commute with `φ` (`Polynomial.hasseDeriv_map`). So it is sufficient to compute the Hasse derivatives of `expand_p g`. By linearity it is sufficient to do this on a monomial `X^{pi}`, whose Hasse derivative of order `k` is `C(pi, k) X^{pi - k}`. By the theorem of Lucas (`Choose.choose_modEq_choose_mod_mul_choose_div_nat`), `C(pi, k) ≡ 0` modulo `p` if `p ∤ k`, and `C(pi, pj) ≡ C(i, j)` modulo `p` (`Choose.choose_mul_mul_modEq_choose_nat`). This gives `(expand_p g)_k = 0` for `p ∤ k` and `(expand_p g)_{pj} = expand_p (g_j)`. The statements on `f - g^p` follow by linearity. The Taylor coefficients of `pthNormalizer c n r` come from `Polynomial.taylor_coeff`: the Taylor shift by `c` maps `X - c` to `X`. The equation after the change is `sub_pow_char`. For fact (V), the nonzero terms `t_e a_e^p` have pairwise different values, so a term of largest value is strictly larger than the other terms, and `Valuation.map_sum_eq_of_lt` applies.

## What is not proved

* The theorem that the linear term becomes dominant after the normalization is not in Lean.
* The file proves only the algebra of the change of variables. It does not prove the cone theorem (Theorem 4.5.14 of the handbook).
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 5, Chapter 4, Section 4.5 (the cone theorem is Theorem 4.5.14, and fact (V) is Lemma 4.5.2, part 1). The handbook section on the full normalization is in preparation.
* E. Lucas, "Théorie des fonctions numériques simplement périodiques", Amer. J. Math. 1 (1878), for the congruences of the binomial coefficients.
-/

open Finset Polynomial

namespace Singularity

section Algebra

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

variable (R) in
/-- If `p ∤ k`, then the binomial coefficient `C(pn, k)` is `0` in a ring of characteristic `p`. -/
theorem natCast_choose_mul_eq_zero (n : ℕ) {k : ℕ} (hk : ¬ p ∣ k) :
    (((p * n).choose k : ℕ) : R) = 0 := by
  rw [CharP.cast_eq_zero_iff R p, ← Nat.modEq_zero_iff_dvd]
  refine Choose.choose_modEq_choose_mod_mul_choose_div_nat.trans ?_
  have hpos : 0 < k % p := Nat.pos_of_ne_zero fun h => hk (Nat.dvd_of_mod_eq_zero h)
  rw [Nat.mul_mod_right, Nat.choose_eq_zero_of_lt hpos, zero_mul]

variable (R) in
/-- The binomial coefficient `C(pn, pj)` is equal to `C(n, j)` in a ring of characteristic `p`. -/
theorem natCast_choose_mul_mul (n j : ℕ) :
    (((p * n).choose (p * j) : ℕ) : R) = (n.choose j : R) :=
  CharP.natCast_eq_natCast' R p Choose.choose_mul_mul_modEq_choose_nat

/-- If `p ∤ k`, then the Hasse derivative of order `k` of `expand_p g` is `0`. -/
theorem hasseDeriv_expand_of_not_dvd (g : R[X]) {k : ℕ} (hk : ¬ p ∣ k) :
    hasseDeriv k (expand R p g) = 0 := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | monomial n a =>
    rw [expand_monomial, hasseDeriv_monomial, mul_comm n p,
      natCast_choose_mul_eq_zero R n hk, zero_mul, monomial_zero_right]

/-- The Hasse derivative of order `pj` of `expand_p g` is `expand_p` of the Hasse derivative of order `j` of `g`. -/
theorem hasseDeriv_mul_expand (g : R[X]) (j : ℕ) :
    hasseDeriv (p * j) (expand R p g) = expand R p (hasseDeriv j g) := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, hf, hg]
  | monomial n a =>
    rw [expand_monomial, hasseDeriv_monomial, hasseDeriv_monomial, expand_monomial,
      mul_comm n p, natCast_choose_mul_mul, ← Nat.mul_sub, mul_comm p]

/-- **The Hasse derivatives of a `p`-th power, orders prime to `p`.** If `p ∤ k`, then `(g^p)_k = 0`. -/
theorem hasseDeriv_pow_char_of_not_dvd (g : R[X]) {k : ℕ} (hk : ¬ p ∣ k) :
    hasseDeriv k (g ^ p) = 0 := by
  rw [← map_frobenius_expand, hasseDeriv_map, hasseDeriv_expand_of_not_dvd g hk,
    Polynomial.map_zero]

/-- **The Hasse derivatives of a `p`-th power, orders divisible by `p`.** `(g^p)_{pj} = (g_j)^p`. -/
theorem hasseDeriv_mul_pow_char (g : R[X]) (j : ℕ) :
    hasseDeriv (p * j) (g ^ p) = (hasseDeriv j g) ^ p := by
  rw [← map_frobenius_expand, hasseDeriv_map, hasseDeriv_mul_expand, map_frobenius_expand]

/-- The normalization does not change the Hasse derivatives of order prime to `p`: if `p ∤ k`, then `(f - g^p)_k = f_k`. -/
theorem hasseDeriv_sub_pow_char_of_not_dvd (f g : R[X]) {k : ℕ} (hk : ¬ p ∣ k) :
    hasseDeriv k (f - g ^ p) = hasseDeriv k f := by
  rw [map_sub, hasseDeriv_pow_char_of_not_dvd g hk, sub_zero]

/-- The Hasse derivatives of order divisible by `p` after the normalization: `(f - g^p)_{pj} = f_{pj} - (g_j)^p`. -/
theorem hasseDeriv_mul_sub_pow_char (f g : R[X]) (j : ℕ) :
    hasseDeriv (p * j) (f - g ^ p) = hasseDeriv (p * j) f - (hasseDeriv j g) ^ p := by
  rw [map_sub, hasseDeriv_mul_pow_char]

/-- The Taylor coefficients of order divisible by `p` at `c` after the normalization: `(f - g^p)_{pj}(c) = f_{pj}(c) - g_j(c)^p`. -/
theorem eval_hasseDeriv_mul_sub_pow_char (f g : R[X]) (j : ℕ) (c : R) :
    (hasseDeriv (p * j) (f - g ^ p)).eval c =
      (hasseDeriv (p * j) f).eval c - ((hasseDeriv j g).eval c) ^ p := by
  rw [hasseDeriv_mul_sub_pow_char, eval_sub, eval_pow]

/-- **The equation after the change.** If `z^p = f(x)`, then `(z - g(x))^p = (f - g^p)(x)`. -/
theorem sub_eval_pow_char {f : R[X]} (g : R[X]) {x z : R} (h : z ^ p = f.eval x) :
    (z - g.eval x) ^ p = (f - g ^ p).eval x := by
  rw [sub_pow_char, h, eval_sub, eval_pow]

end Algebra

section Normalizer

variable {R : Type*} [CommRing R]

/-- The normalizing polynomial `∑_{1 ≤ j ≤ n} r_j (X - c)^j` at the centre `c`. -/
noncomputable def pthNormalizer (c : R) (n : ℕ) (r : ℕ → R) : R[X] :=
  ∑ j ∈ Icc 1 n, C (r j) * (X - C c) ^ j

/-- The Taylor shift by `c` of `pthNormalizer c n r` is `∑_{1 ≤ j ≤ n} r_j X^j`. -/
theorem taylor_pthNormalizer (c : R) (n : ℕ) (r : ℕ → R) :
    taylor c (pthNormalizer c n r) = ∑ j ∈ Icc 1 n, C (r j) * X ^ j := by
  simp [pthNormalizer, taylor_mul, taylor_pow, taylor_X, taylor_C]

/-- The Taylor coefficient of order `k` at `c` of `pthNormalizer c n r` is `r_k` if `1 ≤ k ≤ n` and `0` otherwise. -/
theorem eval_hasseDeriv_pthNormalizer (c : R) (n : ℕ) (r : ℕ → R) (k : ℕ) :
    (hasseDeriv k (pthNormalizer c n r)).eval c = if k ∈ Icc 1 n then r k else 0 := by
  rw [← taylor_coeff, taylor_pthNormalizer, finsetSum_coeff]
  simp [coeff_C_mul, coeff_X_pow]

/-- The normalizing polynomial vanishes at the centre: `pthNormalizer c n r` has value `0` at `c`. -/
theorem eval_pthNormalizer (c : R) (n : ℕ) (r : ℕ → R) : (pthNormalizer c n r).eval c = 0 := by
  simpa using eval_hasseDeriv_pthNormalizer c n r 0

/-- **The full normalization at a centre.** Let `R` have characteristic `p`, let `f ∈ R[X]`, `c ∈ R`, `n ∈ ℕ` and let `r` be a family in `R`. Then there is `Q ∈ R[X]` with `Q(c) = 0`, with Taylor coefficients `Q_j(c) = r_j` for `1 ≤ j ≤ n` and `Q_j(c) = 0` for `j > n`, such that `(f - Q^p)_k = f_k` for each `k` with `p ∤ k`, and `(f - Q^p)_{pj}(c) = f_{pj}(c) - r_j^p` for each `1 ≤ j ≤ n`. -/
theorem exists_pth_normalization {p : ℕ} [Fact p.Prime] [CharP R p] (f : R[X]) (c : R)
    (n : ℕ) (r : ℕ → R) :
    ∃ Q : R[X], Q.eval c = 0 ∧
      (∀ j ∈ Icc 1 n, (hasseDeriv j Q).eval c = r j) ∧
      (∀ j, n < j → (hasseDeriv j Q).eval c = 0) ∧
      (∀ k, ¬ p ∣ k → hasseDeriv k (f - Q ^ p) = hasseDeriv k f) ∧
      ∀ j ∈ Icc 1 n,
        (hasseDeriv (p * j) (f - Q ^ p)).eval c = (hasseDeriv (p * j) f).eval c - r j ^ p := by
  refine ⟨pthNormalizer c n r, eval_pthNormalizer c n r, fun j hj => ?_, fun j hj => ?_,
    fun k hk => hasseDeriv_sub_pow_char_of_not_dvd f _ hk, fun j hj => ?_⟩
  · rw [eval_hasseDeriv_pthNormalizer]
    simp only [hj, ↓reduceIte]
  · rw [eval_hasseDeriv_pthNormalizer]
    exact ite_eq_right_iff.mpr fun h => absurd (mem_Icc.mp h).2 (by omega)
  · rw [eval_hasseDeriv_mul_sub_pow_char, eval_hasseDeriv_pthNormalizer]
    simp only [hj, ↓reduceIte]

end Normalizer

section Values

variable {F Γ₀ ι : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀)
  [Fintype ι] {p : ℕ} [Fact p.Prime]

/-- **Fact (V)**, a general form of Volume 5, Lemma 4.5.2, part 1, of the handbook. Let `t_e` be a finite nonempty family in `F` such that `v(t_e) v(x)^p ≠ v(t_{e'}) v(y)^p` for `e ≠ e'` and `x, y ≠ 0`. Then for each family `a_e` there is an index `e₀` such that `v(∑_e t_e a_e^p) = v(t_{e₀} a_{e₀}^p)` and `v(t_e a_e^p) ≤ v(t_{e₀} a_{e₀}^p)` for each `e`. In additive notation: the value of the sum is the minimum of the values of the terms. -/
theorem exists_valuation_sum_mul_pow_eq [Nonempty ι] (t a : ι → F)
    (ht : ∀ e e', e ≠ e' → ∀ x y : F, x ≠ 0 → y ≠ 0 → v (t e) * v x ^ p ≠ v (t e') * v y ^ p) :
    ∃ e₀, v (∑ e, t e * a e ^ p) = v (t e₀ * a e₀ ^ p) ∧
      ∀ e, v (t e * a e ^ p) ≤ v (t e₀ * a e₀ ^ p) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨e₀, -, he₀⟩ :=
    Finset.exists_max_image univ (fun e => v (t e * a e ^ p)) univ_nonempty
  refine ⟨e₀, ?_, fun e => he₀ e (mem_univ e)⟩
  by_cases h0 : v (t e₀ * a e₀ ^ p) = 0
  · have hz : ∀ e, t e * a e ^ p = 0 := fun e =>
      (Valuation.zero_iff v).mp (le_antisymm (h0 ▸ he₀ e (mem_univ e)) zero_le)
    rw [h0, Finset.sum_eq_zero (fun e _ => hz e), map_zero]
  rw [v.map_sum_eq_of_lt (mem_univ e₀)]
  intro e he
  rw [mem_sdiff, mem_singleton] at he
  refine lt_of_le_of_ne (he₀ e (mem_univ e)) fun heq => ?_
  have h0' : t e₀ * a e₀ ^ p ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have h1 : t e * a e ^ p ≠ 0 := fun h => h0 (by rw [← heq, h, map_zero])
  have ha₀ : a e₀ ≠ 0 := fun h => h0' (by rw [h, zero_pow hp, mul_zero])
  have ha : a e ≠ 0 := fun h => h1 (by rw [h, zero_pow hp, mul_zero])
  apply ht e e₀ he.2 (a e) (a e₀) ha ha₀
  simpa only [map_mul, map_pow] using heq

/-- A consequence of fact (V). Under the hypothesis of `exists_valuation_sum_mul_pow_eq`, if each `t_e ≠ 0` and `∑_e t_e a_e^p = 0`, then each `a_e = 0`. -/
theorem eq_zero_of_sum_mul_pow_eq_zero (t a : ι → F)
    (ht : ∀ e e', e ≠ e' → ∀ x y : F, x ≠ 0 → y ≠ 0 → v (t e) * v x ^ p ≠ v (t e') * v y ^ p)
    (ht0 : ∀ e, t e ≠ 0) (hsum : ∑ e, t e * a e ^ p = 0) (e : ι) : a e = 0 := by
  have : Nonempty ι := ⟨e⟩
  obtain ⟨e₀, h1, h2⟩ := exists_valuation_sum_mul_pow_eq v t a ht
  rw [hsum, map_zero] at h1
  have he := h2 e
  rw [← h1] at he
  have h := (Valuation.zero_iff v).mp (le_antisymm he zero_le)
  exact (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero).mp
    ((mul_eq_zero.mp h).resolve_left (ht0 e))

end Values

end Singularity

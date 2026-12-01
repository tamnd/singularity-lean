/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Singularity.Valuation.PthPowerNormalization

/-!
# The step `z^p = f(x)` when `f' = 0`

Let `K` be a field of characteristic `p`, with `p` prime, and let `F` be a field extension of `K`. Let `f ∈ K[X]` with `f' = 0`, and let `x, z ∈ F` with `z^p = f(x)`. The handbook shows that `z = g_0(x)` for a polynomial `g_0 ∈ K[X]`. The proof uses two facts. Fact (P) says that each `β ∈ K` is a sum `∑_e t_e β_e^p` with `β_e ∈ K`, for a fixed finite family `t_e` in `K` with `t_{e₀} = 1`. Fact (V) says that in `F` a sum `∑_e t_e φ_e^p` is zero only if each `φ_e` is zero. This file proves the statement from these two facts.

## Main definitions

None.

## Main results

* `Singularity.exists_expand_eq_sum_mul_pow`: under (P), for each `q ∈ K[X]` there are `g_e ∈ K[X]` with `q(X^p) = ∑_e t_e g_e^p`.
* `Singularity.eq_aeval_of_derivative_eq_zero`: under (P) and (V), if `f' = 0` and `z^p = f(x)`, then `z = g(x)` for a polynomial `g ∈ K[X]`.
* `Singularity.eq_aeval_of_derivative_eq_zero_of_valuation`: the same statement, with (V) replaced by the valuation hypothesis of `Singularity.eq_zero_of_sum_mul_pow_eq_zero`.

## The proof

Since `f' = 0`, `f = q(X^p)` with `q = contract p f` (`Polynomial.expand_contract`). By induction on `q` and fact (P), `q(X^p) = ∑_e t_e g_e^p`. For a monomial `a X^n` write `a = ∑_e t_e b_e^p`; then `a X^{pn} = ∑_e t_e (b_e X^n)^p`. A sum of two such expressions is again of this form, because `(g + g')^p = g^p + g'^p` in characteristic `p`. So `z^p = f(x) = ∑_e t_e g_e(x)^p`. Put `φ_{e₀} = z - g_{e₀}(x)` and `φ_e = -g_e(x)` for `e ≠ e₀`. Since `t_{e₀} = 1` and `(a - b)^p = a^p - b^p`, the sum `∑_e t_e φ_e^p` is `z^p - f(x) = 0`. By (V), `φ_{e₀} = 0`, so `z = g_{e₀}(x)`.

## The choices

The family `u^e` of the handbook is a family `t : ι → K` over a finite type `ι`, with an index `e₀` such that `t e₀ = 1`. Fact (P) is the hypothesis `hP`, and fact (V) is the hypothesis `hV` on families in `F`. The last theorem gets (V) from `Singularity.eq_zero_of_sum_mul_pow_eq_zero`, which needs that the values `v(t_e) v(a)^p` are pairwise different.

## What is not proved

* The file does not prove facts (P) and (V) for the field `K_0` of the handbook. They are hypotheses here.
* The step of degree `p` over `K_0(x)` (Theorem 4.8.6 of the handbook) is not proved here.

## References

* Volume 5, Chapter 4, Section 4.8 of the singularity handbook (Lemma 4.8.5).
* Mathlib, `Mathlib.Algebra.Polynomial.Expand` (`Polynomial.expand` and `Polynomial.contract`).
-/

open Polynomial

namespace Singularity

variable {K F ι : Type*} [Field K] [Field F] [Algebra K F] [Fintype ι] {p : ℕ} [Fact p.Prime]
  [CharP K p]

/-- **A polynomial in `X^p` as a sum `∑_e t_e g_e^p`.** Let `K` have characteristic `p`, and let `t_e` be a finite family in `K` such that each `β ∈ K` is a sum `∑_e t_e b_e^p` with `b_e ∈ K`. Then for each `q ∈ K[X]` there are `g_e ∈ K[X]` with `q(X^p) = ∑_e t_e g_e^p`. -/
theorem exists_expand_eq_sum_mul_pow (t : ι → K)
    (hP : ∀ β : K, ∃ b : ι → K, β = ∑ e, t e * b e ^ p) (q : K[X]) :
    ∃ g : ι → K[X], expand K p q = ∑ e, C (t e) * g e ^ p := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨g₁, hg₁⟩ := h₁
    obtain ⟨g₂, hg₂⟩ := h₂
    refine ⟨g₁ + g₂, ?_⟩
    rw [map_add, hg₁, hg₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Pi.add_apply, add_pow_char, mul_add]
  | monomial n a =>
    obtain ⟨b, hb⟩ := hP a
    have key : ∀ e, C (t e) * (C (b e) * X ^ n) ^ p = monomial (n * p) (t e * b e ^ p) := by
      intro e
      rw [mul_pow, ← pow_mul, ← C_pow, ← mul_assoc, ← C_mul, C_mul_X_pow_eq_monomial]
    refine ⟨fun e => C (b e) * X ^ n, ?_⟩
    rw [expand_monomial, hb, map_sum]
    exact Finset.sum_congr rfl fun e _ => (key e).symm

/-- **Volume 5, Lemma 4.8.5 of the handbook (the case `f' = 0`).** Let `K` have characteristic `p`, and let `t_e` be a finite family in `K` with `t_{e₀} = 1`. Assume fact (P): each `β ∈ K` is a sum `∑_e t_e b_e^p` with `b_e ∈ K`. Assume fact (V) in `F`: if `∑_e t_e φ_e^p = 0` with `φ_e ∈ F`, then each `φ_e = 0`. Let `f ∈ K[X]` with `f' = 0`, and let `x, z ∈ F` with `z^p = f(x)`. Then `z = g(x)` for a polynomial `g ∈ K[X]`. -/
theorem eq_aeval_of_derivative_eq_zero (t : ι → K) (e₀ : ι) (ht₀ : t e₀ = 1)
    (hP : ∀ β : K, ∃ b : ι → K, β = ∑ e, t e * b e ^ p)
    (hV : ∀ φ : ι → F, ∑ e, algebraMap K F (t e) * φ e ^ p = 0 → ∀ e, φ e = 0)
    {f : K[X]} (hf : derivative f = 0) {x z : F} (hz : z ^ p = aeval x f) :
    ∃ g : K[X], z = aeval x g := by
  classical
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨g, hg⟩ := exists_expand_eq_sum_mul_pow t hP (contract p f)
  rw [expand_contract p hf hp] at hg
  refine ⟨g e₀, ?_⟩
  have hf' : aeval x f = ∑ e, algebraMap K F (t e) * aeval x (g e) ^ p := by
    rw [hg, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, aeval_C, map_pow]
  have h1 : ∀ e, algebraMap K F (t e) * ((if e = e₀ then z else 0) - aeval x (g e)) ^ p =
      (if e = e₀ then z ^ p else 0) - algebraMap K F (t e) * aeval x (g e) ^ p := by
    intro e
    by_cases he : e = e₀
    · rw [if_pos he, if_pos he, he, ht₀, map_one, one_mul, one_mul, sub_pow_char]
    · rw [if_neg he, if_neg he, sub_pow_char, zero_pow hp, mul_sub, mul_zero]
  have hsum : ∑ e, algebraMap K F (t e) * ((if e = e₀ then z else 0) - aeval x (g e)) ^ p =
      0 := by
    simp only [h1]
    rw [Finset.sum_sub_distrib, Fintype.sum_ite_eq', ← hf', ← hz, sub_self]
  have h0 : (if e₀ = e₀ then z else 0) - aeval x (g e₀) = 0 := hV _ hsum e₀
  rw [if_pos rfl, sub_eq_zero] at h0
  exact h0

/-- **Lemma 4.8.5 with fact (V) from the values.** The statement of `eq_aeval_of_derivative_eq_zero`, where fact (V) comes from a valuation `v` on `F`: the elements `t_e` are not zero, and `v(t_e) v(a)^p ≠ v(t_{e'}) v(b)^p` for `e ≠ e'` and `a, b ≠ 0`. -/
theorem eq_aeval_of_derivative_eq_zero_of_valuation {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation F Γ₀) (t : ι → K) (e₀ : ι)
    (ht₀ : t e₀ = 1) (hP : ∀ β : K, ∃ b : ι → K, β = ∑ e, t e * b e ^ p)
    (ht : ∀ e e', e ≠ e' → ∀ a b : F, a ≠ 0 → b ≠ 0 →
      v (algebraMap K F (t e)) * v a ^ p ≠ v (algebraMap K F (t e')) * v b ^ p)
    (ht0 : ∀ e, t e ≠ 0) {f : K[X]} (hf : derivative f = 0) {x z : F}
    (hz : z ^ p = aeval x f) :
    ∃ g : K[X], z = aeval x g :=
  eq_aeval_of_derivative_eq_zero t e₀ ht₀ hP
    (fun φ hsum e => eq_zero_of_sum_mul_pow_eq_zero v (fun e => algebraMap K F (t e)) φ ht
      (fun e => (map_ne_zero (algebraMap K F)).mpr (ht0 e)) hsum e) hf hz

end Singularity

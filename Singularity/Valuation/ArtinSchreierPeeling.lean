/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.Tactic.Linarith

/-!
# The peeling step of the Artin-Schreier step

Let `R` be a commutative ring of characteristic `p`, with `p` prime, and write `℘(y) = y^p - y`. In Volume 5, Lemma 4.7.13 of the handbook, the generator `θ` of an Artin-Schreier equation `℘(θ) = f(x)` is replaced by `θ₁ = θ - δ x^{p^b}`, and the polynomial `f` is replaced by `f⁽¹⁾ = f - δ^p X^{p^{b+1}} + δ X^{p^b}`. Here `p^{b+1} = p^a` is the dominant index of the handbook, so `b = a - 1`. This file proves the algebra of this step: the new equation, the equality of the fields, the Hasse derivatives of `X^{p^b}` and of `f⁽¹⁾`, and the bound for the value of the new term.

## Main definitions

* `Singularity.artinSchreierPeel p b δ f`: the polynomial `f⁽¹⁾ = f - C(δ^p) X^{p^{b+1}} + C(δ) X^{p^b}`.

## Main results

* `Singularity.pow_char_sub_self_sub_mul_pow`: `℘(θ - δ x^{p^b}) = ℘(θ) - δ^p x^{p^{b+1}} + δ x^{p^b}`.
* `Singularity.eval_artinSchreierPeel`: `f⁽¹⁾(x) = f(x) - δ^p x^{p^{b+1}} + δ x^{p^b}`.
* `Singularity.pow_char_sub_self_eq_eval_artinSchreierPeel`: if `℘(θ) = f(x)`, then `℘(θ₁) = f⁽¹⁾(x)`.
* `Singularity.adjoin_pair_sub_mul_pow_eq`: `K(x, θ - δ x^n) = K(x, θ)` for `δ ∈ K`.
* `Singularity.hasseDeriv_X_pow_char_pow`: for `k ≠ 0`, the Hasse derivative of order `k` of `X^{p^b}` is `1` if `k = p^b` and `0` otherwise.
* `Singularity.hasseDeriv_artinSchreierPeel`: for `k ≠ 0`, the Hasse derivatives of `f⁽¹⁾` in one formula.
* `Singularity.pow_succ_ne_pow_of_prime`: `q^{b+1} ≠ q^b` for a prime `q`.
* `Singularity.hasseDeriv_artinSchreierPeel_pow_succ`, `Singularity.hasseDeriv_artinSchreierPeel_pow` and `Singularity.hasseDeriv_artinSchreierPeel_of_ne`: `f⁽¹⁾_{p^{b+1}} = f_{p^{b+1}} - δ^p`, `f⁽¹⁾_{p^b} = f_{p^b} + δ`, and `f⁽¹⁾_k = f_k` for the other `k ≠ 0`.
* `Singularity.le_add_pow_mul_of_mul_eq`: the bound of the value of the new term. If `p ψ = φ`, `φ + p^{b+1} Λ = M` and `M ≤ 0`, then `M ≤ ψ + p^b Λ`.

## The proof

The map `y ↦ y^p` is additive in characteristic `p` (`sub_pow_char`), and `(x^{p^b})^p = x^{p^{b+1}}`. This gives the new equation. The element `δ x^n` lies in each intermediate field that contains `x`, so the two pairs generate the same field (`IntermediateField.adjoin_le_iff`). The Hasse derivative of order `k` of `X^{p^b} = monomial (p^b) 1` is `binom(p^b, k) X^{p^b - k}` (`Polynomial.hasseDeriv_monomial`). By the theorem of Lucas, `p` divides `binom(p^b, k)` for `0 < k` and `k ≠ p^b` (`Nat.Prime.dvd_choose_pow`). The Hasse derivatives are `R`-linear, so the formulas for `f⁽¹⁾` follow. The bound is `ψ + p^b Λ = M / p ≥ M`, because `M ≤ 0` and `p ≥ 1`.

## What is not proved

* The file does not prove that `δ` exists. In the handbook `δ^p` is the leading term of `f_{p^{b+1}}(x)`, by Theorem 4.7.11. The file takes `δ` as a given element.
* The file does not prove the statement `M⁽¹⁾_* ≥ M_*` on the numbers of the handbook. It proves the algebra of the Hasse derivatives and the bound for the value of the new term, from which the handbook concludes. The values and the dominant index of Section 4.5 are not defined in Lean.
* The file does not prove that `θ₁ ∈ K` if `f⁽¹⁾` is constant. This needs that the henselian field `K` is algebraically maximal.
* The file proves only the algebra of one step. It does not prove that the peeling stops. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 5, Chapter 4, Lemma 4.7.13 (the peeling step).
* E. Lucas, "Théorie des fonctions numériques simplement périodiques", Amer. J. Math. 1 (1878).
-/

open Polynomial

namespace Singularity

section Equation

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **The new equation** (Volume 5, Lemma 4.7.13 of the handbook). In characteristic `p`, `℘(θ - δ x^{p^b}) = ℘(θ) - δ^p x^{p^{b+1}} + δ x^{p^b}`, where `℘(y) = y^p - y`. -/
theorem pow_char_sub_self_sub_mul_pow (θ δ x : R) (b : ℕ) :
    (θ - δ * x ^ p ^ b) ^ p - (θ - δ * x ^ p ^ b) =
      (θ ^ p - θ) - δ ^ p * x ^ p ^ (b + 1) + δ * x ^ p ^ b := by
  have hx : (x ^ p ^ b) ^ p = x ^ p ^ (b + 1) := by
    rw [← pow_mul, ← pow_succ]
  rw [sub_pow_char, mul_pow, hx]
  ring

end Equation

/-- For a prime `q`, `q^{b+1} ≠ q^b`. -/
theorem pow_succ_ne_pow_of_prime {q : ℕ} (hq : q.Prime) (b : ℕ) : q ^ (b + 1) ≠ q ^ b := by
  intro h
  have := Nat.pow_right_injective hq.two_le h
  omega

section Peel

variable {R : Type*} [CommRing R]

/-- The polynomial `f⁽¹⁾ = f - C(δ^p) X^{p^{b+1}} + C(δ) X^{p^b}` of the peeling step (Volume 5, Lemma 4.7.13 of the handbook, with `a = b + 1`). -/
noncomputable def artinSchreierPeel (p b : ℕ) (δ : R) (f : R[X]) : R[X] :=
  f - C (δ ^ p) * X ^ p ^ (b + 1) + C δ * X ^ p ^ b

/-- The value of `f⁽¹⁾` at `x` is `f(x) - δ^p x^{p^{b+1}} + δ x^{p^b}`. -/
theorem eval_artinSchreierPeel (p b : ℕ) (δ : R) (f : R[X]) (x : R) :
    (artinSchreierPeel p b δ f).eval x = f.eval x - δ ^ p * x ^ p ^ (b + 1) + δ * x ^ p ^ b := by
  simp only [artinSchreierPeel, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **The peeling step changes the equation** (Volume 5, Lemma 4.7.13 of the handbook). If `℘(θ) = f(x)`, then `℘(θ - δ x^{p^b}) = f⁽¹⁾(x)`. -/
theorem pow_char_sub_self_eq_eval_artinSchreierPeel {f : R[X]} {θ x : R} (δ : R) (b : ℕ)
    (h : θ ^ p - θ = f.eval x) :
    (θ - δ * x ^ p ^ b) ^ p - (θ - δ * x ^ p ^ b) = (artinSchreierPeel p b δ f).eval x := by
  rw [pow_char_sub_self_sub_mul_pow, h, eval_artinSchreierPeel]

/-- **The Hasse derivatives of `X^{p^b}`.** In characteristic `p`, for `k ≠ 0`, the Hasse derivative of order `k` of `X^{p^b}` is `1` if `k = p^b`, and `0` otherwise. This is the theorem of Lucas for `binom(p^b, k)`. -/
theorem hasseDeriv_X_pow_char_pow {k : ℕ} (hk : k ≠ 0) (b : ℕ) :
    hasseDeriv k ((X : R[X]) ^ p ^ b) = if k = p ^ b then 1 else 0 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial]
  split_ifs with h
  · subst h
    rw [Nat.choose_self, Nat.sub_self, Nat.cast_one, mul_one, monomial_zero_left, map_one]
  · have hc : (((p ^ b).choose k : ℕ) : R) = 0 :=
      (CharP.cast_eq_zero_iff R p _).mpr ((Fact.out : p.Prime).dvd_choose_pow hk h)
    rw [hc, zero_mul, monomial_zero_right]

/-- **The Hasse derivatives of `f⁽¹⁾`** (Volume 5, Lemma 4.7.13 of the handbook). For `k ≠ 0`, `f⁽¹⁾_k = f_k - [k = p^{b+1}] δ^p + [k = p^b] δ`. -/
theorem hasseDeriv_artinSchreierPeel (f : R[X]) (δ : R) (b : ℕ) {k : ℕ} (hk : k ≠ 0) :
    hasseDeriv k (artinSchreierPeel p b δ f) =
      hasseDeriv k f - (if k = p ^ (b + 1) then C (δ ^ p) else 0) +
        (if k = p ^ b then C δ else 0) := by
  have hCm : ∀ (a : R) (g : R[X]), hasseDeriv k (C a * g) = C a * hasseDeriv k g := by
    intro a g
    rw [← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
  rw [artinSchreierPeel, map_add, map_sub, hCm, hCm, hasseDeriv_X_pow_char_pow hk,
    hasseDeriv_X_pow_char_pow hk]
  split_ifs <;> simp

/-- The Hasse derivative of order `p^{b+1}` of `f⁽¹⁾` is `f_{p^{b+1}} - δ^p`. -/
theorem hasseDeriv_artinSchreierPeel_pow_succ (f : R[X]) (δ : R) (b : ℕ) :
    hasseDeriv (p ^ (b + 1)) (artinSchreierPeel p b δ f) =
      hasseDeriv (p ^ (b + 1)) f - C (δ ^ p) := by
  rw [hasseDeriv_artinSchreierPeel f δ b (pow_ne_zero (b + 1) (Fact.out : p.Prime).ne_zero),
    if_pos rfl, if_neg (pow_succ_ne_pow_of_prime (Fact.out : p.Prime) b), add_zero]

/-- The Hasse derivative of order `p^b` of `f⁽¹⁾` is `f_{p^b} + δ`. -/
theorem hasseDeriv_artinSchreierPeel_pow (f : R[X]) (δ : R) (b : ℕ) :
    hasseDeriv (p ^ b) (artinSchreierPeel p b δ f) = hasseDeriv (p ^ b) f + C δ := by
  rw [hasseDeriv_artinSchreierPeel f δ b (pow_ne_zero b (Fact.out : p.Prime).ne_zero),
    if_neg (pow_succ_ne_pow_of_prime (Fact.out : p.Prime) b).symm, if_pos rfl, sub_zero]

/-- For `k ≠ 0` with `k ≠ p^{b+1}` and `k ≠ p^b`, the Hasse derivative of order `k` of `f⁽¹⁾` is `f_k`. -/
theorem hasseDeriv_artinSchreierPeel_of_ne (f : R[X]) (δ : R) (b : ℕ) {k : ℕ} (hk : k ≠ 0)
    (h1 : k ≠ p ^ (b + 1)) (h2 : k ≠ p ^ b) :
    hasseDeriv k (artinSchreierPeel p b δ f) = hasseDeriv k f := by
  rw [hasseDeriv_artinSchreierPeel f δ b hk, if_neg h1, if_neg h2, sub_zero, add_zero]

end Peel

section Fields

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **The fields do not change** (Volume 5, Lemma 4.7.13 of the handbook). For `δ ∈ K`, `K(x, θ - δ x^n) = K(x, θ)`. -/
theorem adjoin_pair_sub_mul_pow_eq (δ : K) (x θ : L) (n : ℕ) :
    IntermediateField.adjoin K {x, θ - algebraMap K L δ * x ^ n} =
      IntermediateField.adjoin K {x, θ} := by
  have key : ∀ E : IntermediateField K L, x ∈ E →
      (θ - algebraMap K L δ * x ^ n ∈ E ↔ θ ∈ E) := by
    intro E hx
    have hm : algebraMap K L δ * x ^ n ∈ E := mul_mem (E.algebraMap_mem δ) (pow_mem hx n)
    constructor
    · intro h
      have := add_mem h hm
      rwa [sub_add_cancel] at this
    · intro h
      exact sub_mem h hm
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    have hx : x ∈ IntermediateField.adjoin K {x, θ} :=
      IntermediateField.subset_adjoin K {x, θ} (Set.mem_insert x {θ})
    have hθ : θ ∈ IntermediateField.adjoin K {x, θ} :=
      IntermediateField.subset_adjoin K {x, θ} (Set.mem_insert_of_mem x (Set.mem_singleton θ))
    rintro y (rfl | rfl)
    · exact hx
    · exact (key _ hx).2 hθ
  · rw [IntermediateField.adjoin_le_iff]
    have hx : x ∈ IntermediateField.adjoin K {x, θ - algebraMap K L δ * x ^ n} :=
      IntermediateField.subset_adjoin K {x, θ - algebraMap K L δ * x ^ n}
        (Set.mem_insert x {θ - algebraMap K L δ * x ^ n})
    have hθ : θ - algebraMap K L δ * x ^ n ∈
        IntermediateField.adjoin K {x, θ - algebraMap K L δ * x ^ n} :=
      IntermediateField.subset_adjoin K {x, θ - algebraMap K L δ * x ^ n}
        (Set.mem_insert_of_mem x (Set.mem_singleton _))
    rintro y (rfl | rfl)
    · exact hx
    · exact (key _ hx).1 hθ

end Fields

/-- **The value of the new term** (Volume 5, Lemma 4.7.13 of the handbook). Let `p ≥ 1`. If `p ψ = φ`, `φ + p^{b+1} Λ = M` and `M ≤ 0`, then `M ≤ ψ + p^b Λ`. In the handbook `φ = φ_*`, `ψ = ν(δ)`, `p^{b+1}` is the dominant index, and the right side is `M_*/p`. -/
theorem le_add_pow_mul_of_mul_eq {p : ℕ} (hp : 1 ≤ p) {φ ψ Λ M : ℝ} (b : ℕ)
    (hψ : (p : ℝ) * ψ = φ) (hM : φ + (p : ℝ) ^ (b + 1) * Λ = M) (hM0 : M ≤ 0) :
    M ≤ ψ + (p : ℝ) ^ b * Λ := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hX : (p : ℝ) * (ψ + (p : ℝ) ^ b * Λ) = M := by
    rw [← hM, ← hψ]
    ring
  have hX0 : ψ + (p : ℝ) ^ b * Λ ≤ 0 := by
    by_contra h
    push_neg at h
    have := mul_pos (lt_of_lt_of_le one_pos hp1) h
    linarith
  have := mul_le_mul_of_nonpos_right hp1 hX0
  linarith

end Singularity

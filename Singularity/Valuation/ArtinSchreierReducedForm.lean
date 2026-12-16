/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.PthPowerNormalization
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The reduced form of an Artin-Schreier step

Let `R` be a commutative ring of characteristic `p`, with `p` prime. For `r ∈ R[X]` write `r_k` for the `k`-th Hasse derivative `Polynomial.hasseDeriv k r`, and write `℘(r) = r^p - r`. The Artin-Schreier step of the handbook replaces a polynomial `f` by `f - ℘(r)`. This file proves the algebra of this change: an invariant of the change, the reduction of one term `C(t) (X - c)^{p^a n}` to the term `C(t_a) (X - c)^n` with a `p^a`-th root `t_a` of `t`, and the reduced form of `f` at a centre `c`, in which each exponent of `X - c` is prime to `p`.

## Main definitions

* `Singularity.artinSchreierInvariant p n A h`: the polynomial `Ψ_{n,A}(h) = ∑_{0 ≤ a ≤ A} (h_{p^a n})^{p^{A-a}}`.
* `Singularity.artinSchreierCorrector p c n a t`: the polynomial `∑_{1 ≤ i ≤ a} C(t_i) (X - c)^{p^{a-i} n}`.

## Main results

* `Singularity.hasseDeriv_pow_mul_pow_char_pow`: `(r^{p^a})_{p^a j} = (r_j)^{p^a}`.
* `Singularity.hasseDeriv_pow_char_pow_of_not_dvd`: if `a ≥ 1` and `p ∤ k`, then `(r^{p^a})_k = 0`.
* `Singularity.hasseDeriv_pow_char_sub_of_not_dvd` and `Singularity.hasseDeriv_mul_pow_char_sub`: `℘(r)_k = -r_k` for `p ∤ k`, and `℘(r)_{pj} = (r_j)^p - r_{pj}`.
* `Singularity.artinSchreierInvariant_add` and `Singularity.artinSchreierInvariant_sub`: `Ψ_{n,A}` is additive.
* `Singularity.artinSchreierInvariant_pow_char_sub`: if `p ∤ n`, then `Ψ_{n,A}(℘(r)) = -r_{p^A n}`.
* `Singularity.artinSchreierInvariant_pow_char_sub_eq_zero` and `Singularity.artinSchreierInvariant_sub_pow_char_sub`: if `p ∤ n` and `deg r < p^A n`, then `Ψ_{n,A}(℘(r)) = 0` and `Ψ_{n,A}(f - ℘(r)) = Ψ_{n,A}(f)`.
* `Singularity.artinSchreierCorrector_pow_char_sub`: the reduction of one term. If `t_{i+1}^p = t_i` for `i < a`, then `℘(∑_{1 ≤ i ≤ a} C(t_i) (X - c)^{p^{a-i} n}) = C(t_0) (X - c)^{p^a n} - C(t_a) (X - c)^n`.
* `Singularity.eq_C_eval_add_sum_hasseDeriv`: the Taylor expansion `f = C(f(c)) + ∑_{1 ≤ k ≤ deg f} C(f_k(c)) (X - c)^k`.
* `Singularity.exists_artinSchreier_reducedForm`: the reduced form. Write `k = p^{v_k} m_k` with `p ∤ m_k` for `k ≥ 1`. Let `t_{k,i}` be a family with `t_{k,0} = f_k(c)` and `t_{k,i+1}^p = t_{k,i}` for `i < v_k`. Then there is `r` with `f - ℘(r) = C(f(c)) + ∑_{1 ≤ k ≤ deg f} C(t_{k,v_k}) (X - c)^{m_k}`.
* `Singularity.exists_artinSchreier_reducedForm_fiberwise`: the same reduced form with the terms of equal exponent `n` collected, `f - ℘(r) = C(f(c)) + ∑_n C(B_n) (X - c)^n`, where `B_n = ∑_{m_k = n} t_{k,v_k}` and each exponent `n` is prime to `p`.

## The proof

The Hasse derivatives of a `p`-th power are in `Singularity.Valuation.PthPowerNormalization`. The statements for `p^a`-th powers follow by induction on `a`. For the invariant, write `u_a = r_{p^a n}`. Then `℘(r)_n = -u_0` because `p ∤ n`, and `℘(r)_{p^a n} = u_{a-1}^p - u_a` for `a ≥ 1`. The map `x ↦ x^{p^{A-a}}` is additive in characteristic `p` (`sub_pow_char_pow`). So with `w_a = u_a^{p^{A-a}}` the term of index `a ≥ 1` of `Ψ_{n,A}(℘(r))` is `w_{a-1} - w_a`, and the term of index `0` is `-w_0`. The sum telescopes (`Finset.sum_range_sub'`) to `-w_A = -u_A`. If `deg r < p^A n`, then `u_A = 0` (`Polynomial.hasseDeriv_eq_zero_of_lt_natDegree`). For the reduction of one term, write `g_j = C(t_j) (X - c)^{p^{a-j} n}`. The `p`-th power is additive (`sum_pow_char`), and `g_{i+1}^p = g_i` for `i < a`. So `℘(∑_{i < a} g_{i+1}) = ∑_{i < a} (g_i - g_{i+1}) = g_0 - g_a`. The Taylor expansion comes from `Polynomial.sum_taylor_eq` and `Polynomial.taylor_coeff`. For the reduced form, take `r = ∑_k r_k`, where `r_k` is the corrector of the term of order `k`, with `a = v_k` and `n = m_k`. Then `℘(r) = ∑_k ℘(r_k)`, and `p^{v_k} m_k = k` (`Nat.ordProj_mul_ordCompl_eq_self`), so each term `C(f_k(c)) (X - c)^k` of the Taylor expansion becomes `C(t_{k,v_k}) (X - c)^{m_k}`. The exponent `m_k` is prime to `p` (`Nat.not_dvd_ordCompl`). The collected form comes from `Finset.sum_fiberwise_of_maps_to`.

## What is not proved

* The file does not prove the existence of the roots `t_{k,i}`. This is a hypothesis of the reduced form. The roots exist if `R` is a perfect field.
* The file does not prove that the reduced form is unique. The invariant `Ψ_{n,A}` is a tool for this, but the uniqueness statement is not in Lean.
* The file proves only the algebra of the Artin-Schreier step. It does not prove a statement on valuations. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 5, Chapter 4, the Artin-Schreier step.
* E. Artin and O. Schreier, "Eine Kennzeichnung der reell abgeschlossenen Körper", Abh. Math. Sem. Hamburg 5 (1927).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Finset Polynomial

namespace Singularity

section HasseDeriv

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **The Hasse derivatives of a `p^a`-th power.** `(r^{p^a})_{p^a j} = (r_j)^{p^a}`. -/
theorem hasseDeriv_pow_mul_pow_char_pow (r : R[X]) (a j : ℕ) :
    hasseDeriv (p ^ a * j) (r ^ p ^ a) = (hasseDeriv j r) ^ p ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h1 : p ^ (a + 1) * j = p * (p ^ a * j) := by ring
    have h2 : r ^ p ^ (a + 1) = (r ^ p ^ a) ^ p := by rw [pow_succ, pow_mul]
    rw [h1, h2, hasseDeriv_mul_pow_char, ih, ← pow_mul, ← pow_succ]

/-- If `a ≥ 1` and `p ∤ k`, then the Hasse derivative of order `k` of `r^{p^a}` is `0`. -/
theorem hasseDeriv_pow_char_pow_of_not_dvd (r : R[X]) {a k : ℕ} (ha : 0 < a) (hk : ¬ p ∣ k) :
    hasseDeriv k (r ^ p ^ a) = 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt ha
  rw [zero_add, pow_succ, pow_mul]
  exact hasseDeriv_pow_char_of_not_dvd _ hk

/-- The Hasse derivatives of `℘(r) = r^p - r` of order prime to `p`: if `p ∤ k`, then `℘(r)_k = -r_k`. -/
theorem hasseDeriv_pow_char_sub_of_not_dvd (r : R[X]) {k : ℕ} (hk : ¬ p ∣ k) :
    hasseDeriv k (r ^ p - r) = -hasseDeriv k r := by
  rw [map_sub, hasseDeriv_pow_char_of_not_dvd r hk, zero_sub]

/-- The Hasse derivatives of `℘(r) = r^p - r` of order divisible by `p`: `℘(r)_{pj} = (r_j)^p - r_{pj}`. -/
theorem hasseDeriv_mul_pow_char_sub (r : R[X]) (j : ℕ) :
    hasseDeriv (p * j) (r ^ p - r) = (hasseDeriv j r) ^ p - hasseDeriv (p * j) r := by
  rw [map_sub, hasseDeriv_mul_pow_char]

end HasseDeriv

section Invariant

variable {R : Type*} [CommRing R]

/-- The invariant `Ψ_{n,A}(h) = ∑_{0 ≤ a ≤ A} (h_{p^a n})^{p^{A-a}}` of the Artin-Schreier step, where `h_k` is the Hasse derivative of order `k` of `h`. -/
noncomputable def artinSchreierInvariant (p n A : ℕ) (h : R[X]) : R[X] :=
  ∑ a ∈ range (A + 1), (hasseDeriv (p ^ a * n) h) ^ p ^ (A - a)

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- The invariant `Ψ_{n,A}` is additive: `Ψ_{n,A}(f + g) = Ψ_{n,A}(f) + Ψ_{n,A}(g)`. -/
theorem artinSchreierInvariant_add (n A : ℕ) (f g : R[X]) :
    artinSchreierInvariant p n A (f + g) =
      artinSchreierInvariant p n A f + artinSchreierInvariant p n A g := by
  simp only [artinSchreierInvariant, map_add, add_pow_char_pow, sum_add_distrib]

/-- The invariant `Ψ_{n,A}` respects differences: `Ψ_{n,A}(f - g) = Ψ_{n,A}(f) - Ψ_{n,A}(g)`. -/
theorem artinSchreierInvariant_sub (n A : ℕ) (f g : R[X]) :
    artinSchreierInvariant p n A (f - g) =
      artinSchreierInvariant p n A f - artinSchreierInvariant p n A g := by
  simp only [artinSchreierInvariant, map_sub, sub_pow_char_pow, sum_sub_distrib]

/-- **The telescopic identity.** If `p ∤ n`, then `Ψ_{n,A}(r^p - r) = -r_{p^A n}`. -/
theorem artinSchreierInvariant_pow_char_sub {n : ℕ} (hn : ¬ p ∣ n) (A : ℕ) (r : R[X]) :
    artinSchreierInvariant p n A (r ^ p - r) = -hasseDeriv (p ^ A * n) r := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  let w : ℕ → R[X] := fun a => (hasseDeriv (p ^ a * n) r) ^ p ^ (A - a)
  have h0 : (hasseDeriv (p ^ 0 * n) (r ^ p - r)) ^ p ^ (A - 0) = 0 - w 0 := by
    rw [pow_zero, one_mul, map_sub, hasseDeriv_pow_char_of_not_dvd r hn, sub_pow_char_pow,
      zero_pow (pow_ne_zero _ hp)]
    simp [w]
  have hs : ∀ b ∈ range A,
      (hasseDeriv (p ^ (b + 1) * n) (r ^ p - r)) ^ p ^ (A - (b + 1)) = w b - w (b + 1) := by
    intro b hb
    have hb : b < A := mem_range.mp hb
    have h1 : p ^ (b + 1) * n = p * (p ^ b * n) := by ring
    have h2 : p * p ^ (A - (b + 1)) = p ^ (A - b) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h1, hasseDeriv_mul_pow_char_sub, sub_pow_char_pow, ← pow_mul, h2, ← h1]
  rw [artinSchreierInvariant, sum_range_succ', sum_congr rfl hs, sum_range_sub', h0]
  simp only [w, pow_zero, one_mul, Nat.sub_zero, Nat.sub_self, pow_one]
  ring

/-- If `p ∤ n` and `deg r < p^A n`, then `Ψ_{n,A}(r^p - r) = 0`. -/
theorem artinSchreierInvariant_pow_char_sub_eq_zero {n A : ℕ} (hn : ¬ p ∣ n) {r : R[X]}
    (hr : r.natDegree < p ^ A * n) : artinSchreierInvariant p n A (r ^ p - r) = 0 := by
  rw [artinSchreierInvariant_pow_char_sub hn, hasseDeriv_eq_zero_of_lt_natDegree r _ hr,
    neg_zero]

/-- **The invariance under the Artin-Schreier step.** If `p ∤ n` and `deg r < p^A n`, then `Ψ_{n,A}(f - (r^p - r)) = Ψ_{n,A}(f)`. -/
theorem artinSchreierInvariant_sub_pow_char_sub {n A : ℕ} (hn : ¬ p ∣ n) (f : R[X]) {r : R[X]}
    (hr : r.natDegree < p ^ A * n) :
    artinSchreierInvariant p n A (f - (r ^ p - r)) = artinSchreierInvariant p n A f := by
  rw [artinSchreierInvariant_sub, artinSchreierInvariant_pow_char_sub_eq_zero hn hr, sub_zero]

end Invariant

section Reduction

variable {R : Type*} [CommRing R]

/-- The corrector `∑_{1 ≤ i ≤ a} C(t_i) (X - c)^{p^{a-i} n}` of the term of order `p^a n` at the centre `c`. The index `i` of the sum runs over `0 ≤ i < a` and the term of index `i` uses `t_{i+1}`. -/
noncomputable def artinSchreierCorrector (p : ℕ) (c : R) (n a : ℕ) (t : ℕ → R) : R[X] :=
  ∑ i ∈ range a, C (t (i + 1)) * (X - C c) ^ (p ^ (a - (i + 1)) * n)

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **The reduction of one term.** If `t_{i+1}^p = t_i` for each `i < a`, then `℘(∑_{1 ≤ i ≤ a} C(t_i) (X - c)^{p^{a-i} n}) = C(t_0) (X - c)^{p^a n} - C(t_a) (X - c)^n`. -/
theorem artinSchreierCorrector_pow_char_sub (c : R) (n a : ℕ) (t : ℕ → R)
    (ht : ∀ i < a, t (i + 1) ^ p = t i) :
    artinSchreierCorrector p c n a t ^ p - artinSchreierCorrector p c n a t =
      C (t 0) * (X - C c) ^ (p ^ a * n) - C (t a) * (X - C c) ^ n := by
  let g : ℕ → R[X] := fun j => C (t j) * (X - C c) ^ (p ^ (a - j) * n)
  have hg : ∀ i ∈ range a, (C (t (i + 1)) * (X - C c) ^ (p ^ (a - (i + 1)) * n)) ^ p = g i := by
    intro i hi
    have hi : i < a := mem_range.mp hi
    have h1 : p ^ (a - (i + 1)) * n * p = p ^ (a - i) * n := by
      rw [mul_right_comm, ← pow_succ]
      congr 2
      omega
    rw [mul_pow, ← C_pow, ht i hi, ← pow_mul, h1]
  rw [artinSchreierCorrector, sum_pow_char, sum_congr rfl hg, ← sum_sub_distrib, sum_range_sub']
  simp

end Reduction

section ReducedForm

variable {R : Type*} [CommRing R]

/-- **The Taylor expansion at a centre.** `f = C(f(c)) + ∑_{1 ≤ k ≤ deg f} C(f_k(c)) (X - c)^k`. -/
theorem eq_C_eval_add_sum_hasseDeriv (f : R[X]) (c : R) :
    f = C (f.eval c) +
      ∑ k ∈ Icc 1 f.natDegree, C ((hasseDeriv k f).eval c) * (X - C c) ^ k := by
  conv_lhs => rw [← sum_taylor_eq f c]
  rw [sum_over_range _ (fun n => by simp), natDegree_taylor, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
  simp [taylor_coeff, Ico_add_one_right_eq_Icc]

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **The reduced form at a centre.** Write `k = p^{v_k} m_k` with `v_k = k.factorization p` and `m_k = ordCompl[p] k`, so that `p ∤ m_k` for `k ≥ 1`. Let `t_{k,i}` be a family with `t_{k,0} = f_k(c)` and `t_{k,i+1}^p = t_{k,i}` for `1 ≤ k ≤ deg f` and `i < v_k`. Then there is `r` with `f - (r^p - r) = C(f(c)) + ∑_{1 ≤ k ≤ deg f} C(t_{k,v_k}) (X - c)^{m_k}`. -/
theorem exists_artinSchreier_reducedForm (f : R[X]) (c : R) (t : ℕ → ℕ → R)
    (ht0 : ∀ k ∈ Icc 1 f.natDegree, t k 0 = (hasseDeriv k f).eval c)
    (ht : ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, t k (i + 1) ^ p = t k i) :
    ∃ r : R[X], f - (r ^ p - r) = C (f.eval c) +
      ∑ k ∈ Icc 1 f.natDegree, C (t k (k.factorization p)) * (X - C c) ^ (ordCompl[p] k) := by
  refine ⟨∑ k ∈ Icc 1 f.natDegree,
    artinSchreierCorrector p c (ordCompl[p] k) (k.factorization p) (t k), ?_⟩
  have hk : ∀ k ∈ Icc 1 f.natDegree,
      C ((hasseDeriv k f).eval c) * (X - C c) ^ k -
        (artinSchreierCorrector p c (ordCompl[p] k) (k.factorization p) (t k) ^ p -
          artinSchreierCorrector p c (ordCompl[p] k) (k.factorization p) (t k)) =
      C (t k (k.factorization p)) * (X - C c) ^ (ordCompl[p] k) := by
    intro k hk
    rw [artinSchreierCorrector_pow_char_sub c _ _ (t k) (ht k hk),
      Nat.ordProj_mul_ordCompl_eq_self, ht0 k hk]
    ring
  rw [sum_pow_char, ← sum_sub_distrib]
  conv_lhs => arg 1; rw [eq_C_eval_add_sum_hasseDeriv f c]
  rw [add_sub_assoc, ← sum_sub_distrib, sum_congr rfl hk]

/-- **The reduced form with the terms of equal exponent collected.** Under the hypotheses of `exists_artinSchreier_reducedForm`, with `S = {m_k : 1 ≤ k ≤ deg f}`, there is `r` with `f - (r^p - r) = C(f(c)) + ∑_{n ∈ S} C(B_n) (X - c)^n`, where `B_n = ∑_{1 ≤ k ≤ deg f, m_k = n} t_{k,v_k}`. Each `n ∈ S` is prime to `p`. -/
theorem exists_artinSchreier_reducedForm_fiberwise (f : R[X]) (c : R) (t : ℕ → ℕ → R)
    (ht0 : ∀ k ∈ Icc 1 f.natDegree, t k 0 = (hasseDeriv k f).eval c)
    (ht : ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, t k (i + 1) ^ p = t k i) :
    (∀ n ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k), ¬ p ∣ n) ∧
    ∃ r : R[X], f - (r ^ p - r) = C (f.eval c) +
      ∑ n ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
        C (∑ k ∈ Icc 1 f.natDegree with ordCompl[p] k = n, t k (k.factorization p)) *
          (X - C c) ^ n := by
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    exact Nat.not_dvd_ordCompl (Fact.out : p.Prime) (by have := (mem_Icc.mp hk).1; omega)
  obtain ⟨r, hr⟩ := exists_artinSchreier_reducedForm f c t ht0 ht
  refine ⟨r, ?_⟩
  rw [hr, ← sum_fiberwise_of_maps_to (g := fun k => ordCompl[p] k)
    (t := (Icc 1 f.natDegree).image (fun k => ordCompl[p] k)) (fun k hk => mem_image_of_mem _ hk)]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [map_sum, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  rw [(mem_filter.mp hk).2]

end ReducedForm

end Singularity

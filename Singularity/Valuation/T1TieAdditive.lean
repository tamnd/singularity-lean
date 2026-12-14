/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.LinearCombination

/-!
# The additive factorization and the Hensel step of the tie theorem

This file proves the two algebraic parts of Step 4 of the tie theorem of the proof of Target T1 (A9.10 of the transcript, Lemma 4.4.1 of Volume 9 of the handbook).

Let `k` be an algebraically closed field of characteristic `p` and let `A ∈ k[X]` have its nonzero coefficients only at the indices `p ^ i`. Then `A` is additive. If the coefficient of `X` is not zero and the degree of `A` is `p ^ r` with `r ≥ 1`, then there are a polynomial `G` and an element `b ≠ 0` of `k` with `A = c (G ^ p - b ^ (p - 1) G)` for the leading coefficient `c` of `A`. So for each `z` in a field `N` that contains `k`, the element `Y = G(z) / b` satisfies `Y ^ p - Y = A(z) / (c b ^ p)`. This is the additive factorization of the tie theorem.

The Hensel step: in a henselian local ring of characteristic `p`, each element `E` of the maximal ideal is `y ^ p - y` for some `y`. For a valued field `N` whose valuation ring is henselian, each `E` with `w(E) < 1` is `y ^ p - y` for some `y ∈ N`.

## Main results

* `Singularity.eval_add_of_coeff_ne_zero`: if each nonzero coefficient of `A` has an index `p ^ i`, then `A(x + y) = A(x) + A(y)`.
* `Singularity.derivative_eq_C_coeff_one`: under the same hypothesis, the derivative of `A` is the constant `A.coeff 1`.
* `Singularity.exists_eq_C_mul_pow_sub_C_mul`: the additive factorization `A = c (G ^ p - b ^ (p - 1) G)` with `b ≠ 0`.
* `Singularity.pow_sub_self_eq_of_eq_C_mul`: the Artin-Schreier form `Y ^ p - Y = A(z) / (c b ^ p)` with `Y = G(z) / b`, after a ring homomorphism from `k` to a field `N`.
* `Singularity.exists_pow_sub_self_eq_of_mem_maximalIdeal`: the Hensel step in a henselian local ring.
* `Singularity.exists_pow_sub_self_eq_of_valuation_lt_one`: the Hensel step in a valued field whose valuation ring is henselian.

## The proof

Additivity is the identity `(x + y) ^ (p ^ i) = x ^ (p ^ i) + y ^ (p ^ i)` in characteristic `p`, term by term. The derivative of `X ^ (p ^ i)` is `p ^ i X ^ (p ^ i - 1) = 0` for `i ≥ 1`, so only the linear term is left.

For the factorization we build the polynomials `G_0 = X` and `G_{i+1} = G_i ^ p - G_i(u_i) ^ (p - 1) G_i` with a root `u_i` of `A` that is not a root of `G_i`. By induction, `G_i` is monic of degree `p ^ i`, additive, its derivative is a nonzero constant, and each root of `G_i` is a root of `A`. The last claim uses that `Y ^ p - c ^ (p - 1) Y = 0` gives `Y / c ∈ 𝔽_p` (`Subfield.mem_bot_iff_pow_eq_self`), so `Y = n c` and `z - n u_i` is a root of `G_i`. The root `u_i` exists for `i < r`, because `A` is separable with `p ^ r` distinct roots and `G_i` has at most `p ^ i` roots. For `i = r - 1` the next polynomial `G_r` is separable and its roots are roots of `A`, so `G_r` divides `A` (`IsAlgClosed.dvd_iff_roots_le_roots`). Both have degree `p ^ r`, so `A = c G_r`. The handbook builds the same polynomial as `∏_{u ∈ U} (Z - u)` for a hyperplane `U` of the roots of `A`. Here the subspace is not needed.

The Hensel step applies `HenselianLocalRing.is_henselian` to `X ^ p - X - E` at `0`. The derivative at `0` is `-1`, a unit.

## What is not proved

* The rest of the tie theorem is in `Singularity/Valuation/T1TieUniformGain.lean` and `Singularity/Valuation/T1TieTheorem.lean`.
* Target T1 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.4, Lemma 4.4.1.
* D. Goss, Basic Structures of Function Field Arithmetic, Springer (1996), Chapter 1 (additive polynomials).
-/

open Polynomial

namespace Singularity

section CommRing

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **eval_add_of_coeff_ne_zero.** Let `R` be a commutative ring of characteristic `p`, and let each nonzero coefficient of `A` have an index `p ^ i`. Then `A(x + y) = A(x) + A(y)`. -/
theorem eval_add_of_coeff_ne_zero {A : R[X]} (hA : ∀ n, A.coeff n ≠ 0 → ∃ i, n = p ^ i)
    (x y : R) : A.eval (x + y) = A.eval x + A.eval y := by
  simp only [eval_eq_sum_range]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : A.coeff n = 0
  · rw [h, zero_mul, zero_mul, zero_mul, add_zero]
  · obtain ⟨i, rfl⟩ := hA n h
    rw [add_pow_char_pow, mul_add]

end CommRing

section Additive

variable {k : Type*} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
/-- **derivative_eq_C_coeff_one.** Let each nonzero coefficient of `A` have an index `p ^ i`. Then the derivative of `A` is the constant `A.coeff 1`. -/
theorem derivative_eq_C_coeff_one {A : k[X]} (hA : ∀ n, A.coeff n ≠ 0 → ∃ i, n = p ^ i) :
    derivative A = C (A.coeff 1) := by
  ext n
  rw [coeff_derivative, coeff_C]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne']
    by_cases h : A.coeff (n + 1) = 0
    · rw [h, zero_mul]
    · obtain ⟨i, hi⟩ := hA _ h
      have hi0 : i ≠ 0 := by
        rintro rfl
        rw [pow_zero] at hi
        omega
      have h0 : ((n : k) + 1) = 0 := by
        rw [← Nat.cast_add_one, hi, Nat.cast_pow, CharP.cast_eq_zero, zero_pow hi0]
      rw [h0, mul_zero]

/-- An additive map sends `0` to `0`. -/
theorem eval_zero_of_additive {G : k[X]} (hG : ∀ x y, G.eval (x + y) = G.eval x + G.eval y) :
    G.eval 0 = 0 := by
  have h := hG 0 0
  rw [add_zero] at h
  linear_combination -h

/-- An additive map commutes with the multiplication by a natural number. -/
theorem eval_natCast_mul_of_additive {G : k[X]}
    (hG : ∀ x y, G.eval (x + y) = G.eval x + G.eval y) (n : ℕ) (x : k) :
    G.eval (n * x) = n * G.eval x := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_mul, zero_mul, eval_zero_of_additive hG]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hG, ih, add_mul, one_mul]

/-- An additive map commutes with the subtraction. -/
theorem eval_sub_of_additive {G : k[X]} (hG : ∀ x y, G.eval (x + y) = G.eval x + G.eval y)
    (x y : k) : G.eval (x - y) = G.eval x - G.eval y := by
  have h := hG (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- If `y ^ p = c ^ (p - 1) * y` and `c ≠ 0`, then `y = n * c` for a natural number `n`. -/
theorem exists_natCast_mul_of_pow_eq {c y : k} (hc : c ≠ 0) (h : y ^ p = c ^ (p - 1) * y) :
    ∃ n : ℕ, y = n * c := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  have hfix : (y / c) ^ p = y / c := by
    have hcp : c ^ p = c ^ (p - 1) * c := by rw [← pow_succ, hp1]
    rw [div_pow, h, hcp, mul_div_mul_left y c (pow_ne_zero _ hc)]
  have hbot : y / c ∈ (⊥ : Subfield k) := (Subfield.mem_bot_iff_pow_eq_self k p).2 hfix
  rw [← ZMod.fieldRange_castHom_eq_bot p] at hbot
  obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 hbot
  have hval : ((a.val : ℕ) : k) = y / c := by
    rw [ZMod.natCast_val, ← ha]
    rfl
  exact ⟨a.val, by rw [hval, div_mul_cancel₀ y hc]⟩

/-- The roots of the next polynomial. Let `A` and `G` be additive, let `A(u) = 0`, let `G(u) ≠ 0`, and let each root of `G` be a root of `A`. Then each root of `G ^ p - G(u) ^ (p - 1) G` is a root of `A`. -/
theorem eval_eq_zero_of_eval_pow_sub_eq_zero {A G : k[X]}
    (hA : ∀ x y, A.eval (x + y) = A.eval x + A.eval y)
    (hG : ∀ x y, G.eval (x + y) = G.eval x + G.eval y) (hGA : ∀ z, G.eval z = 0 → A.eval z = 0)
    {u : k} (hAu : A.eval u = 0) (hGu : G.eval u ≠ 0) (z : k)
    (hz : (G ^ p - C (G.eval u ^ (p - 1)) * G).eval z = 0) : A.eval z = 0 := by
  rw [eval_sub, eval_pow, eval_mul, eval_C, sub_eq_zero] at hz
  obtain ⟨n, hn⟩ := exists_natCast_mul_of_pow_eq hGu hz
  have h1 : G.eval (z - n * u) = 0 := by
    rw [eval_sub_of_additive hG, eval_natCast_mul_of_additive hG, hn, sub_self]
  have h2 := hGA _ h1
  rw [eval_sub_of_additive hA, eval_natCast_mul_of_additive hA, hAu, mul_zero, sub_zero] at h2
  exact h2

/-- The invariant of the induction. For each `i ≤ r` there is a monic additive `G` of degree `p ^ i` whose derivative is a nonzero constant and whose roots are roots of `A`. -/
theorem exists_additive_of_le [IsAlgClosed k] {A : k[X]}
    (hA : ∀ x y, A.eval (x + y) = A.eval x + A.eval y) {e : k} (he : e ≠ 0)
    (hder : derivative A = C e) {r : ℕ} (hdeg : A.natDegree = p ^ r) :
    ∀ i ≤ r, ∃ G : k[X], G.Monic ∧ G.natDegree = p ^ i ∧
      (∀ x y, G.eval (x + y) = G.eval x + G.eval y) ∧ (∃ d : k, d ≠ 0 ∧ derivative G = C d) ∧
      ∀ z, G.eval z = 0 → A.eval z = 0 := by
  have hp := (Fact.out : p.Prime)
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact (pow_ne_zero r hp.ne_zero) hdeg.symm
  have hsep : A.Separable := by
    rw [separable_def', hder]
    exact ⟨0, C e⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ he, C_1]⟩
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨X, monic_X, by rw [natDegree_X, pow_zero], fun x y => by simp only [eval_X],
      ⟨1, one_ne_zero, by rw [derivative_X, C_1]⟩, fun z hz => ?_⟩
    rw [eval_X] at hz
    rw [hz]
    exact eval_zero_of_additive hA
  | succ i ih =>
    intro hi
    obtain ⟨G, hGm, hGdeg, hGadd, ⟨d, hd, hGder⟩, hGA⟩ := ih (by omega)
    -- a root of `A` that is not a root of `G`
    obtain ⟨u, hAu, hGu⟩ : ∃ u, A.eval u = 0 ∧ G.eval u ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hle : A.roots ≤ G.roots := by
        rw [Multiset.le_iff_subset (nodup_roots hsep)]
        intro x hx
        rw [mem_roots hGm.ne_zero]
        exact hcon x ((mem_roots hA0).1 hx)
      have h1 := Multiset.card_le_card hle
      rw [IsAlgClosed.card_roots_eq_natDegree, hdeg] at h1
      have h2 := (card_roots' G).trans_eq hGdeg
      have h3 : p ^ i < p ^ r := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    set c := G.eval u ^ (p - 1) with hc
    have hc0 : c ≠ 0 := pow_ne_zero _ hGu
    have hlt : (C c * G).natDegree < (G ^ p).natDegree := by
      rw [natDegree_pow, hGdeg]
      refine (natDegree_C_mul_le c G).trans_lt ?_
      rw [hGdeg, ← pow_succ']
      exact Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self i)
    refine ⟨G ^ p - C c * G, (hGm.pow p).sub_of_left (degree_lt_degree hlt), ?_, ?_, ?_,
      eval_eq_zero_of_eval_pow_sub_eq_zero hA hGadd hGA hAu hGu⟩
    · rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_pow, hGdeg, ← pow_succ']
    · intro x y
      simp only [eval_sub, eval_pow, eval_mul, eval_C]
      rw [hGadd, add_pow_char]
      ring
    · refine ⟨-(c * d), neg_ne_zero.2 (mul_ne_zero hc0 hd), ?_⟩
      rw [derivative_sub, derivative_pow, derivative_C_mul, hGder, CharP.cast_eq_zero, C_0,
        zero_mul, zero_mul, zero_sub, ← C_mul, C_neg]

/-- **exists_eq_C_mul_pow_sub_C_mul.** The additive factorization of Lemma 4.4.1 of Volume 9 of the handbook. Let `k` be algebraically closed of characteristic `p`, let `A` be additive with derivative a nonzero constant, and let the degree of `A` be `p ^ r` with `r ≥ 1`. Then there are `G` and `b ≠ 0` with `A = c (G ^ p - b ^ (p - 1) G)` for the leading coefficient `c` of `A`. -/
theorem exists_eq_C_mul_pow_sub_C_mul [IsAlgClosed k] {A : k[X]}
    (hA : ∀ x y, A.eval (x + y) = A.eval x + A.eval y) {e : k} (he : e ≠ 0)
    (hder : derivative A = C e) {r : ℕ} (hdeg : A.natDegree = p ^ r) (hr : 1 ≤ r) :
    ∃ G : k[X], ∃ b : k, b ≠ 0 ∧
      A = C A.leadingCoeff * (G ^ p - C (b ^ (p - 1)) * G) := by
  have hp := (Fact.out : p.Prime)
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hdeg
    exact (pow_ne_zero r hp.ne_zero) hdeg.symm
  have hsep : A.Separable := by
    rw [separable_def', hder]
    exact ⟨0, C e⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ he, C_1]⟩
  obtain ⟨G', hGm', hGdeg', hGadd', hGder', hGA'⟩ :=
    exists_additive_of_le hA he hder hdeg (r - 1 + 1) (by omega)
  -- the polynomial of the last step, and the element `b`
  obtain ⟨G, hGm, hGdeg, hGadd, ⟨d, hd, hGder⟩, hGA⟩ :=
    exists_additive_of_le hA he hder hdeg (r - 1) (by omega)
  obtain ⟨u, hAu, hGu⟩ : ∃ u, A.eval u = 0 ∧ G.eval u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : A.roots ≤ G.roots := by
      rw [Multiset.le_iff_subset (nodup_roots hsep)]
      intro x hx
      rw [mem_roots hGm.ne_zero]
      exact hcon x ((mem_roots hA0).1 hx)
    have h1 := Multiset.card_le_card hle
    rw [IsAlgClosed.card_roots_eq_natDegree, hdeg] at h1
    have h2 := (card_roots' G).trans_eq hGdeg
    have h3 : p ^ (r - 1) < p ^ r := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  clear G' hGm' hGdeg' hGadd' hGder' hGA'
  set b := G.eval u with hb
  set H := G ^ p - C (b ^ (p - 1)) * G with hH
  have hc0 : b ^ (p - 1) ≠ 0 := pow_ne_zero _ hGu
  have hlt : (C (b ^ (p - 1)) * G).natDegree < (G ^ p).natDegree := by
    rw [natDegree_pow, hGdeg]
    refine (natDegree_C_mul_le _ G).trans_lt ?_
    rw [hGdeg, ← pow_succ']
    exact Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)
  have hHm : H.Monic := (hGm.pow p).sub_of_left (degree_lt_degree hlt)
  have hHdeg : H.natDegree = p ^ r := by
    rw [hH, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_pow, hGdeg, ← pow_succ']
    congr 1
    omega
  have hHsep : H.Separable := by
    have hder' : derivative H = C (-(b ^ (p - 1) * d)) := by
      rw [hH, derivative_sub, derivative_pow, derivative_C_mul, hGder, CharP.cast_eq_zero, C_0,
        zero_mul, zero_mul, zero_sub, ← C_mul, C_neg]
    rw [separable_def', hder']
    refine ⟨0, C (-(b ^ (p - 1) * d))⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (neg_ne_zero.2 (mul_ne_zero hc0 hd)), C_1]
  have hHA : ∀ z, H.eval z = 0 → A.eval z = 0 :=
    eval_eq_zero_of_eval_pow_sub_eq_zero hA hGadd hGA hAu hGu
  -- `H` divides `A`
  have hdvd : H ∣ A := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots hHm.ne_zero hA0, Multiset.le_iff_subset (nodup_roots hHsep)]
    intro x hx
    rw [mem_roots hA0]
    exact hHA x ((mem_roots hHm.ne_zero).1 hx)
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hq
    exact hA0 hq
  have hqdeg : q.natDegree = 0 := by
    have h := congrArg natDegree hq
    rw [natDegree_mul hHm.ne_zero hq0, hHdeg, hdeg] at h
    omega
  have hqC : q = C (q.coeff 0) := eq_C_of_natDegree_eq_zero hqdeg
  have hlead : A.leadingCoeff = q.coeff 0 := by
    rw [hq, leadingCoeff_mul, hHm.leadingCoeff, one_mul]
    exact congrArg q.coeff hqdeg
  refine ⟨G, b, hGu, ?_⟩
  rw [hlead]
  calc A = H * q := hq
    _ = H * C (q.coeff 0) := by rw [← hqC]
    _ = C (q.coeff 0) * H := mul_comm _ _

omit [CharP k p] in
/-- **pow_sub_self_eq_of_eq_C_mul.** The Artin-Schreier form of the additive factorization. Let `A = c (G ^ p - b ^ (p - 1) G)` over `k`, with `c ≠ 0` and `b ≠ 0`, and let `ι : k →+* N` with `N` a field of characteristic `p`. For `z ∈ N` put `Y = G(z) / b`. Then `Y ^ p - Y = A(z) / (c b ^ p)`. -/
theorem pow_sub_self_eq_of_eq_C_mul {N : Type*} [Field N] [CharP N p] (ι : k →+* N)
    {A G : k[X]} {b c : k} (hb : b ≠ 0) (hc : c ≠ 0)
    (hA : A = C c * (G ^ p - C (b ^ (p - 1)) * G)) (z : N) :
    (G.eval₂ ι z * (ι b)⁻¹) ^ p - G.eval₂ ι z * (ι b)⁻¹ =
      (ι (c * b ^ p))⁻¹ * A.eval₂ ι z := by
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel (Fact.out : p.Prime).one_le
  have hιb : ι b ≠ 0 := (map_ne_zero ι).2 hb
  have hιc : ι c ≠ 0 := (map_ne_zero ι).2 hc
  rw [hA, eval₂_mul, eval₂_C, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_C, map_mul, map_pow,
    map_pow]
  set g := G.eval₂ ι z
  set β := ι b
  set q := p - 1
  rw [← hp1]
  have h1 : (ι c)⁻¹ * ι c = 1 := inv_mul_cancel₀ hιc
  have h2 : (β ^ q)⁻¹ * β ^ q = 1 := inv_mul_cancel₀ (pow_ne_zero q hιb)
  linear_combination (g * β⁻¹ - g ^ (q + 1) * (β ^ q)⁻¹ * β⁻¹) * h1 +
    g * β⁻¹ * (ι c)⁻¹ * ι c * h2

end Additive

section Hensel

/-- **exists_pow_sub_self_eq_of_mem_maximalIdeal.** The Hensel step. Let `R` be a henselian local ring with `p = 0` in `R` for a prime `p`. Each `E` in the maximal ideal is `y ^ p - y` for some `y ∈ R`. -/
theorem exists_pow_sub_self_eq_of_mem_maximalIdeal {R : Type*} [CommRing R]
    [HenselianLocalRing R] {p : ℕ} (hp : p.Prime) (hp0 : (p : R) = 0) {E : R}
    (hE : E ∈ IsLocalRing.maximalIdeal R) : ∃ y : R, y ^ p - y = E := by
  have hmon : (X ^ p - (X + C E) : R[X]).Monic := by
    refine monic_X_pow_sub ?_
    refine (degree_add_le _ _).trans_lt ?_
    refine max_lt (degree_X_le.trans_lt ?_) (degree_C_le.trans_lt ?_)
    · exact_mod_cast hp.one_lt
    · exact_mod_cast hp.pos
  have h1 : (X ^ p - (X + C E) : R[X]).eval 0 ∈ IsLocalRing.maximalIdeal R := by
    rw [eval_sub, eval_pow, eval_X, eval_add, eval_X, eval_C, zero_pow hp.ne_zero, zero_add,
      zero_sub]
    exact (Ideal.neg_mem_iff _).2 hE
  have h2 : IsUnit ((derivative (X ^ p - (X + C E) : R[X])).eval 0) := by
    rw [derivative_sub, derivative_X_pow, derivative_add, derivative_X, derivative_C, add_zero,
      hp0, C_0, zero_mul, zero_sub, eval_neg, eval_one]
    exact isUnit_one.neg
  obtain ⟨a, ha, -⟩ := HenselianLocalRing.is_henselian _ hmon 0 h1 h2
  refine ⟨a, ?_⟩
  rw [IsRoot, eval_sub, eval_pow, eval_X, eval_add, eval_X, eval_C] at ha
  rw [← sub_eq_zero, ← ha]
  ring

/-- **exists_pow_sub_self_eq_of_valuation_lt_one.** The Hensel step in a valued field. Let `N` be a field of characteristic `p` with a valuation `w` whose valuation ring is henselian. Each `E ∈ N` with `w E < 1` is `y ^ p - y` for some `y ∈ N`. -/
theorem exists_pow_sub_self_eq_of_valuation_lt_one {N Γ₀ : Type*} [Field N]
    [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation N Γ₀)
    [HenselianLocalRing w.valuationSubring] {p : ℕ} [Fact p.Prime] [CharP N p] {E : N}
    (hE : w E < 1) : ∃ y : N, y ^ p - y = E := by
  set A := w.valuationSubring
  have hEq := Valuation.isEquiv_valuation_valuationSubring w
  have hlt : A.valuation E < 1 := by
    have h := (hEq 1 E).not
    rw [map_one, map_one, not_le, not_le] at h
    exact h.1 hE
  have hmem : E ∈ A := (A.valuation_le_one_iff E).1 hlt.le
  have hmax : (⟨E, hmem⟩ : A) ∈ IsLocalRing.maximalIdeal A :=
    (ValuationSubring.valuation_lt_one_iff A _).2 hlt
  have hp0 : (p : A) = 0 := by
    apply Subtype.ext
    simp
  obtain ⟨y, hy⟩ :=
    exists_pow_sub_self_eq_of_mem_maximalIdeal (Fact.out : p.Prime) hp0 hmax
  refine ⟨y, ?_⟩
  have h := congrArg (fun a : A => (a : N)) hy
  simpa using h

end Hensel

end Singularity

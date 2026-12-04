/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5OneStep
import Singularity.Valuation.TranscendenceDefectTwo

/-!
# Towers of isoclinic additive moves

This file is part of the Lean work on Target T5 of the milestone HR3 (milestone S13, issue #678), block (a) of box G8. It proves Definition 9.5.30, Lemma 9.5.31 and Theorem 9.5.32, parts 1 to 3, of Volume 9 of the handbook. An isoclinic additive move adjoins a root of an additive polynomial whose nonzero roots all have the same value. Such a move divides the value of the generator by a power of `p`, so the number of moves in a tower is bounded.

All fields are intermediate fields of an algebraically closed field `Ω` of characteristic `p` with a valuation `w`. The values are in multiplicative notation. So the additive statement `ν(a) < ν(b)` is `w b < w a`, and the additive value `q ν(s)` is `w s ^ q`.

1. **The additive polynomial** (`additivePoly`, `eval_add_additivePoly`, `derivative_additivePoly`, `separable_additivePoly_sub_C`). The polynomial `A = X ^ q + a (e - 1) X ^ (p ^ (e - 1)) + ... + a 0 X` with `q = p ^ e` is additive, because `Y ↦ Y ^ (p ^ i)` is additive in characteristic `p`. For `e ≥ 1` its derivative is the constant `a 0`. So for `a 0 ≠ 0` each polynomial `A - c` is separable. The polynomial is monic of degree `q`.
2. **The coefficients** (`IsIsoclinicAdditive.valuation_coeff_zero`, `IsIsoclinicAdditive.valuation_coeff_le`, Lemma 9.5.31, part 1). Let all nonzero roots of `A` have the value `κ`. The polynomial `A` is separable, so it has `q` distinct roots, and `0` is one of them. The coefficient `a 0` is, up to the sign, the product of the `q - 1` nonzero roots, so `w (a 0) = κ ^ (q - 1)`. The coefficient `a i` is, up to the sign, the elementary symmetric function of degree `q - p ^ i` of the roots. Each product of `q - p ^ i` roots is `0` or has the value `κ ^ (q - p ^ i)`, so `w (a i) ≤ κ ^ (q - p ^ i)`.
3. **The value of the root** (`IsIsoclinicAdditive.slope_lt_valuation`, Lemma 9.5.31, part 2). Let `L` be henselian, let `A` have its coefficients in `L`, and let `A(s) ∈ L` with `s ∉ L`. Let `s` have no best approximation in `L`. Then `κ < w s`. The roots of `A(X) - A(s)` are the elements `s + z` for the roots `z` of `A`. If `w s ≤ κ`, then an element `y ∈ L` with `w (s - y) < w s` is nearer to `s` than each other root of `A(X) - A(s)`, and Krasner's lemma (`Singularity.T5OneStep.mem_of_krasner_of_isHenselianIn`) gives `s ∈ L`.
4. **The value of `A(s)`** (`IsIsoclinicAdditive.valuation_eval_eq`, Lemma 9.5.31, part 3). If `κ < w s`, then each term `a i s ^ (p ^ i)` with `i < e` has a value smaller than `w s ^ q`, so `w (A(s)) = w s ^ q`.
5. **Towers** (`IsIsoclinicTower`, Theorem 9.5.32, parts 1 to 3). Along a tower of moves with `A n (s (n + 1)) = s n`, part 1 gives `κ n < w (s (n + 1))` and `w (s 0) = w (s n) ^ (p ^ (e 0 + ... + e (n - 1)))`. Part 2 shows that the `p`-divisibility of the value goes down by `e n` at each step, so the number of moves is less than each `N` such that `w (s 0)` is not a `p ^ N`-th power of a value of a field `M` that contains `s r`. Part 3 shows that `w (s 0) = 1` gives `w (s n) = 1` and `κ n < 1`.

## Main results

* `IsIsoclinicAdditive`: Definition 9.5.30, an isoclinic additive polynomial over `L` with the slope `κ`.
* `IsIsoclinicAdditive.valuation_coeff_zero` and `IsIsoclinicAdditive.valuation_coeff_le`: Lemma 9.5.31, part 1.
* `IsIsoclinicAdditive.slope_lt_valuation` and `IsIsoclinicAdditive.slope_lt_valuation_of_isImmediateOver`: Lemma 9.5.31, part 2.
* `IsIsoclinicAdditive.valuation_eval_eq`: Lemma 9.5.31, part 3.
* `IsIsoclinicMove` and `IsIsoclinicTower`: an isoclinic additive move and a tower of such moves.
* `IsIsoclinicTower.slope_lt`, `IsIsoclinicTower.valuation_eq`, `IsIsoclinicTower.valuation_zero_eq` and `IsIsoclinicTower.ne_zero`: Theorem 9.5.32, part 1.
* `IsIsoclinicTower.exists_pow_iff`, `IsIsoclinicTower.sum_lt` and `IsIsoclinicTower.length_lt`: Theorem 9.5.32, part 2.
* `IsIsoclinicTower.valuation_eq_one` and `IsIsoclinicTower.slope_lt_one`: Theorem 9.5.32, part 3.

## The choices

* The handbook writes the slope as an additive value `κ`. The file uses the multiplicative value `κ : Γ₀`, and `IsIsoclinicAdditive w L p e a κ` says that `A` is isoclinic with the slope `κ`. The coefficients are a function `a : ℕ → Ω`, and only the values `a i` with `i < e` are used.
* The handbook asks that `L(s)/L` is immediate. Lemma 9.5.31, part 2, uses this only to find `y ∈ L` with `w (s - y) < w s`. So the main form asks that `s` has no best approximation in `L` (`HasNoBestApprox`). The lemma `hasNoBestApprox_of_isImmediateOver` gives this from an immediate extension `L'` of `L` that contains `s`, in the form `Singularity.IsImmediateOver` of the data of Target T5.
* The handbook states the moves for the fields `N(U)` inside `F^h`, where `F^h` is immediate over `K_0`. The file states a move for an arbitrary henselian intermediate field `L` (`IsIsoclinicMove`), with the condition that the new generator has no best approximation in `L`. So a later file can use it for `L = N(U)` and for other fields.
* Part 2 of Theorem 9.5.32 uses the `p`-order `ord_p` in the value group `Γ` of `F`, which is free of finite rank by Lemma 9.1.2 of the handbook. This lemma is not in Lean. So the file states part 2 without `ord_p`. The `p`-order of a value `g` in the values of a field `M` is described by the statements `∃ z ∈ M, w z ^ (p ^ j) = g`. `IsIsoclinicTower.exists_pow_iff` says that `w (s 0)` is a `p ^ (j + e 0 + ... + e (n - 1))`-th power if and only if `w (s n)` is a `p ^ j`-th power. This is the formula `ord_p(ν(s n)) = ord_p(ν(s 0)) - (e 0 + ... + e (n - 1))`. `IsIsoclinicTower.length_lt` gives the bound `r < N` from the hypothesis that `w (s 0)` is not a `p ^ N`-th power. In a value group that is free of finite rank this hypothesis holds for `N = ord_p(ν(s 0)) + 1` when `ν(s 0) ≠ 0`.

## What is not proved

* Theorem 9.5.32, part 4, Corollary 9.5.33 (alternating towers) and Remark 9.5.34 are not proved here. Part 4 uses Theorem 9.13.1 of the handbook, which is not in Lean.
* Lemma 9.1.2 (the value group of `F` is free of finite rank) is not in Lean. So the file does not prove that the hypothesis of `IsIsoclinicTower.length_lt` holds in the data of Target T5.
* The file does not show that the moves of the alternating exchange of Section 3.59 are isoclinic additive moves. The general termination of the alternating exchange, block (a) of box G8, stays open. Box G8, Target T5 and `Res(p, 4)` are not proved.

## References

* The handbook, Volume 9, Definition 9.5.30, Lemma 9.5.31 and Theorem 9.5.32.
* The handbook, Volume 9, Lemma 9.5.27 (Krasner's lemma over a henselian field).
* The plan of Target T5 (issue #678): block (a) of box G8.
-/

open Polynomial IntermediateField

namespace Singularity

namespace T5Isoclinic

/-! ### The additive polynomial -/

section Additive

variable {R : Type*} [CommRing R]

/-- **The additive polynomial** `X ^ (p ^ e) + a (e - 1) X ^ (p ^ (e - 1)) + ... + a 1 X ^ p + a 0 X` (Volume 9, Definition 9.5.30). Only the values `a i` with `i < e` are used. -/
noncomputable def additivePoly (p e : ℕ) (a : ℕ → R) : R[X] :=
  X ^ (p ^ e) + ∑ i ∈ Finset.range e, C (a i) * X ^ (p ^ i)

/-- The value of the additive polynomial at `z`. -/
theorem eval_additivePoly (p e : ℕ) (a : ℕ → R) (z : R) :
    (additivePoly p e a).eval z = z ^ (p ^ e) + ∑ i ∈ Finset.range e, a i * z ^ (p ^ i) := by
  simp [additivePoly, eval_finsetSum]

/-- The additive polynomial depends only on the values `a i` with `i < e`. -/
theorem additivePoly_congr {p e : ℕ} {a b : ℕ → R} (h : ∀ i < e, a i = b i) :
    additivePoly p e a = additivePoly p e b := by
  unfold additivePoly
  congr 1
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

/-- The image of the additive polynomial under a ring map is the additive polynomial of the images of the coefficients. -/
theorem map_additivePoly {S : Type*} [CommRing S] (f : R →+* S) (p e : ℕ) (a : ℕ → R) :
    (additivePoly p e a).map f = additivePoly p e (fun i => f (a i)) := by
  simp [additivePoly, Polynomial.map_sum]

/-- The value of the additive polynomial at `0` is `0`. -/
theorem eval_zero_additivePoly {p : ℕ} (hp : p ≠ 0) (e : ℕ) (a : ℕ → R) :
    (additivePoly p e a).eval 0 = 0 := by
  simp [eval_additivePoly, hp]

/-- The sum of the lower terms has a degree less than `p ^ e`. -/
theorem degree_sum_lt {p : ℕ} (hp : 1 < p) (e : ℕ) (a : ℕ → R) :
    (∑ i ∈ Finset.range e, C (a i) * X ^ (p ^ i)).degree < ((p ^ e : ℕ) : WithBot ℕ) := by
  refine (degree_sum_le (Finset.range e) fun i => C (a i) * X ^ (p ^ i)).trans_lt ?_
  refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast Nat.pow_lt_pow_right hp (Finset.mem_range.1 hi)

/-- The additive polynomial is monic. -/
theorem monic_additivePoly {p : ℕ} (hp : 1 < p) (e : ℕ) (a : ℕ → R) :
    (additivePoly p e a).Monic :=
  monic_X_pow_add (degree_sum_lt hp e a)

/-- The additive polynomial has the degree `p ^ e`. -/
theorem natDegree_additivePoly [Nontrivial R] {p : ℕ} (hp : 1 < p) (e : ℕ) (a : ℕ → R) :
    (additivePoly p e a).natDegree = p ^ e := by
  unfold additivePoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_lt hp e a

/-- The coefficient of `X ^ (p ^ i)` for `i < e` is `a i`. -/
theorem coeff_additivePoly {p : ℕ} (hp : 1 < p) {e i : ℕ} (hi : i < e) (a : ℕ → R) :
    (additivePoly p e a).coeff (p ^ i) = a i := by
  have hinj : Function.Injective (fun j : ℕ => p ^ j) := Nat.pow_right_injective hp
  rw [additivePoly, coeff_add, coeff_X_pow, ite_eq_right (fun h => (Nat.pow_lt_pow_right hp hi).ne h),
    zero_add, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left rfl]
  · intro j _ hj
    rw [ite_eq_right fun h => hj (hinj h.symm)]
  · intro h
    exact absurd (Finset.mem_range.2 hi) h

variable {p : ℕ} [Fact p.Prime] [CharP R p]

/-- **The additive polynomial is additive** (Volume 9, Definition 9.5.30). In characteristic `p` the map `Y ↦ Y ^ (p ^ i)` is additive, so `A(y + z) = A(y) + A(z)`. -/
theorem eval_add_additivePoly (e : ℕ) (a : ℕ → R) (y z : R) :
    (additivePoly p e a).eval (y + z) =
      (additivePoly p e a).eval y + (additivePoly p e a).eval z := by
  simp only [eval_additivePoly, add_pow_expChar_pow, mul_add, Finset.sum_add_distrib]
  ring

/-- The additive polynomial takes differences to differences. -/
theorem eval_sub_additivePoly (e : ℕ) (a : ℕ → R) (y z : R) :
    (additivePoly p e a).eval (y - z) =
      (additivePoly p e a).eval y - (additivePoly p e a).eval z := by
  rw [eq_sub_iff_add_eq, ← eval_add_additivePoly, sub_add_cancel]

omit [Fact p.Prime] in
/-- **The derivative of the additive polynomial** is the constant `a 0`, for `e ≥ 1`. -/
theorem derivative_additivePoly {e : ℕ} (he : 1 ≤ e) (a : ℕ → R) :
    derivative (additivePoly p e a) = C (a 0) := by
  have hz : ∀ j, 1 ≤ j → ((p ^ j : ℕ) : R) = 0 := fun j hj => by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow (by omega)]
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  rw [additivePoly, derivative_add, derivative_X_pow, hz (e + 1) he, C_0, zero_mul, zero_add,
    derivative_sum, Finset.sum_range_succ']
  simp only [derivative_C_mul_X_pow]
  rw [Finset.sum_eq_zero fun i _ => by rw [hz (i + 1) (by omega), mul_zero, C_0, zero_mul],
    zero_add, pow_zero, Nat.cast_one, mul_one, Nat.sub_self, pow_zero, mul_one]

end Additive

section Separable

variable {F : Type*} [Field F] {p : ℕ} [CharP F p]

/-- **The additive polynomial is separable.** For `e ≥ 1` and `a 0 ≠ 0` the derivative of `A - c` is the unit `a 0`, so `A - c` is separable. -/
theorem separable_additivePoly_sub_C {e : ℕ} (he : 1 ≤ e) {a : ℕ → F} (ha : a 0 ≠ 0) (c : F) :
    (additivePoly p e a - C c).Separable := by
  rw [separable_def, derivative_sub, derivative_C, sub_zero, derivative_additivePoly he]
  exact ⟨0, C (a 0)⁻¹, by rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ ha, C_1]⟩

/-- The additive polynomial is separable. -/
theorem separable_additivePoly {e : ℕ} (he : 1 ≤ e) {a : ℕ → F} (ha : a 0 ≠ 0) :
    (additivePoly p e a).Separable := by
  simpa using separable_additivePoly_sub_C (p := p) he ha 0

end Separable

/-! ### Isoclinic additive polynomials -/

section Valuation

variable {Ω Γ₀ : Type*} [Field Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- An element of `Γ₀` is determined by its power of exponent `m ≠ 0`. -/
theorem pow_left_inj_of_ne_zero {x y : Γ₀} {m : ℕ} (hm : m ≠ 0) (h : x ^ m = y ^ m) : x = y :=
  (pow_left_inj₀ zero_le zero_le hm).1 h

/-- The value of a finite sum is at most `g` if the value of each term is at most `g`. -/
theorem valuation_multiset_sum_le (w : Valuation Ω Γ₀) {s : Multiset Ω} {g : Γ₀}
    (h : ∀ x ∈ s, w x ≤ g) : w s.sum ≤ g := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.sum_zero, w.map_zero]; exact zero_le
  | cons x s ih =>
    rw [Multiset.sum_cons]
    exact (w.map_add _ _).trans (max_le (h x (Multiset.mem_cons.2 (Or.inl rfl)))
      (ih fun y hy => h y (Multiset.mem_cons.2 (Or.inr hy))))

/-- The value of a finite product of elements that are `0` or of value `κ` is at most `κ ^ n`, for the number `n` of the factors. -/
theorem valuation_multiset_prod_le (w : Valuation Ω Γ₀) {s : Multiset Ω} {κ : Γ₀}
    (h : ∀ x ∈ s, x = 0 ∨ w x = κ) : w s.prod ≤ κ ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.prod_cons, w.map_mul, Multiset.card_cons, pow_succ']
    have hx : w x ≤ κ := by
      rcases h x (Multiset.mem_cons.2 (Or.inl rfl)) with h0 | h1
      · rw [h0, w.map_zero]; exact zero_le
      · exact h1.le
    exact mul_le_mul' hx (ih fun y hy => h y (Multiset.mem_cons.2 (Or.inr hy)))

end Valuation

section Isoclinic

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]

/-- **An isoclinic additive polynomial** (Volume 9, Definition 9.5.30). The polynomial `A = X ^ (p ^ e) + a (e - 1) X ^ (p ^ (e - 1)) + ... + a 0 X` has `e ≥ 1`, its coefficients in the intermediate field `L`, and `a 0 ≠ 0`, and all nonzero roots of `A` in `Ω` have the value `κ`. The value `κ` is the slope of `A`. -/
structure IsIsoclinicAdditive (w : Valuation Ω Γ₀) (L : IntermediateField K Ω) (p e : ℕ)
    (a : ℕ → Ω) (κ : Γ₀) : Prop where
  /-- The exponent `e` is at least `1`. -/
  one_le : 1 ≤ e
  /-- The coefficients lie in `L`. -/
  mem : ∀ i < e, a i ∈ L
  /-- The coefficient of `X` is not `0`. -/
  ne_zero : a 0 ≠ 0
  /-- Each nonzero root has the value `κ`. -/
  valuation_eq : ∀ z : Ω, (additivePoly p e a).eval z = 0 → z ≠ 0 → w z = κ

/-- **No best approximation.** For each `y ∈ L` there is `y' ∈ L` nearer to `s`. For `s ∉ L` this holds if `L(s)/L` is immediate (`hasNoBestApprox_of_isImmediateOver`). -/
def HasNoBestApprox (w : Valuation Ω Γ₀) (L : IntermediateField K Ω) (s : Ω) : Prop :=
  ∀ y ∈ L, ∃ y' ∈ L, w (s - y') < w (s - y)

/-- **An immediate extension has no best approximation.** Let `L'` be an immediate extension of `L` in the form `Singularity.IsImmediateOver`, and let `s ∈ L'` with `s ∉ L`. Then `s` has no best approximation in `L`. -/
theorem hasNoBestApprox_of_isImmediateOver (W : ValuationSubring Ω) {L L' : IntermediateField K Ω}
    (hLL' : L ≤ L') (h : IsImmediateOver W L L') {s : Ω} (hs : s ∈ L') (hsL : s ∉ L) :
    HasNoBestApprox W.valuation L s := by
  intro y hy
  have hz : s - y ∈ L' := L'.sub_mem hs (hLL' hy)
  have hz0 : s - y ≠ 0 := fun h0 => hsL (by rw [sub_eq_zero.1 h0]; exact hy)
  obtain ⟨c, hc, hvc⟩ := h.1 (s - y) hz
  have hvz : W.valuation (s - y) ≠ 0 := (Valuation.ne_zero_iff _).2 hz0
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvc
    exact hvz hvc
  have hzc : W.valuation ((s - y) / c) = 1 := by
    rw [map_div₀, hvc, div_self ((Valuation.ne_zero_iff _).2 hc0)]
  obtain ⟨d, hd, hvd⟩ := h.2 ((s - y) / c) (L'.div_mem hz (hLL' hc)) hzc
  refine ⟨y + d * c, L.add_mem hy (L.mul_mem hd hc), ?_⟩
  have e : s - (y + d * c) = c * ((s - y) / c - d) := by
    field_simp
    ring
  rw [e, map_mul, hvc]
  calc W.valuation c * W.valuation ((s - y) / c - d) < W.valuation c * 1 :=
        mul_lt_mul_of_pos_left hvd
          (lt_of_le_of_ne zero_le (Ne.symm ((Valuation.ne_zero_iff _).2 hc0)))
    _ = W.valuation c := mul_one _

/-! ### Towers of moves -/

/-- **An isoclinic additive move** (Volume 9, Section 9.5, before Theorem 9.5.32). The move goes from the generator `s` in the henselian field `L` to a new generator `s' ∉ L` with `A(s') = s`, for an isoclinic additive polynomial `A` over `L` with the slope `κ`. The element `s'` has no best approximation in `L`. In the handbook `L = N(U)` is the henselization of a field `U` inside `F^h`, and `F^h` is immediate over `K_0`. -/
structure IsIsoclinicMove (w : Valuation Ω Γ₀) (p : ℕ) (L : IntermediateField K Ω) (e : ℕ)
    (a : ℕ → Ω) (κ : Γ₀) (s s' : Ω) : Prop where
  /-- The field `L` is henselian. -/
  isHenselianIn : IsHenselianIn w L
  /-- The polynomial is isoclinic additive over `L` with the slope `κ`. -/
  isIsoclinicAdditive : IsIsoclinicAdditive w L p e a κ
  /-- The old generator lies in `L`. -/
  mem : s ∈ L
  /-- The new generator is a root of `A(X) - s`. -/
  eval_eq : (additivePoly p e a).eval s' = s
  /-- The new generator is not in `L`. -/
  not_mem : s' ∉ L
  /-- The new generator has no best approximation in `L`. -/
  hasNoBestApprox : HasNoBestApprox w L s'

/-- **A tower of isoclinic additive moves** (Volume 9, Theorem 9.5.32). For each `n < r` the step from `s n` to `s (n + 1)` is an isoclinic additive move over the henselian field `L n`, with the polynomial of the coefficients `a n`, of degree `p ^ (e n)` and with the slope `κ n`. -/
def IsIsoclinicTower (w : Valuation Ω Γ₀) (p r : ℕ) (L : ℕ → IntermediateField K Ω) (e : ℕ → ℕ)
    (a : ℕ → ℕ → Ω) (κ : ℕ → Γ₀) (s : ℕ → Ω) : Prop :=
  ∀ n < r, IsIsoclinicMove w p (L n) (e n) (a n) (κ n) (s n) (s (n + 1))

variable [IsAlgClosed Ω] {p : ℕ} [Fact p.Prime] [CharP Ω p]
  {w : Valuation Ω Γ₀} {L : IntermediateField K Ω} {e : ℕ} {a : ℕ → Ω} {κ : Γ₀}

namespace IsIsoclinicAdditive

omit [IsAlgClosed Ω] [CharP Ω p] in
/-- Each root of `A` is `0` or has the value `κ`. -/
theorem eq_zero_or_valuation_eq (hA : IsIsoclinicAdditive w L p e a κ) {z : Ω}
    (hz : z ∈ (additivePoly p e a).roots) : z = 0 ∨ w z = κ := by
  have hz' := (mem_roots (monic_additivePoly (Fact.out : p.Prime).one_lt e a).ne_zero).1 hz
  by_cases h0 : z = 0
  · exact Or.inl h0
  · exact Or.inr (hA.valuation_eq z hz' h0)

/-- **The coefficient of `X`** (Volume 9, Lemma 9.5.31, part 1). The coefficient `a 0` is, up to the sign, the product of the `q - 1` nonzero roots, so `w (a 0) = κ ^ (q - 1)` with `q = p ^ e`. -/
theorem valuation_coeff_zero (hA : IsIsoclinicAdditive w L p e a κ) :
    w (a 0) = κ ^ (p ^ e - 1) := by
  classical
  set A := additivePoly p e a with hAdef
  have hmon : A.Monic := monic_additivePoly (Fact.out : p.Prime).one_lt e a
  have hcard : Multiset.card A.roots = A.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hnd : A.roots.Nodup := nodup_roots (separable_additivePoly hA.one_le hA.ne_zero)
  have h0 : (0 : Ω) ∈ A.roots :=
    (mem_roots hmon.ne_zero).2 (eval_zero_additivePoly (Fact.out : p.Prime).ne_zero e a)
  have hfac : A = X * ((A.roots.erase 0).map fun z => X - C z).prod := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hcard,
      ← Multiset.cons_erase h0]
    rw [Multiset.map_cons, Multiset.prod_cons, C_0, sub_zero]
  have hdeg : A.natDegree = p ^ e := natDegree_additivePoly (Fact.out : p.Prime).one_lt e a
  have hcoeff : a 0 = ((A.roots.erase 0).map fun z => -z).prod := by
    have h1 : A.coeff 1 = a 0 := by
      have h := coeff_additivePoly (Fact.out : p.Prime).one_lt
        (Nat.lt_of_lt_of_le Nat.zero_lt_one hA.one_le) a
      rwa [pow_zero] at h
    rw [← h1]
    conv_lhs => rw [hfac, show (1 : ℕ) = 0 + 1 from rfl, coeff_X_mul, coeff_zero_eq_eval_zero,
      eval_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun z _ => ?_
    simp
  rw [hcoeff, map_multiset_prod, Multiset.map_map]
  have hval : ∀ z ∈ A.roots.erase 0, (w ∘ fun z => -z) z = κ := fun z hz => by
    rw [hnd.mem_erase_iff] at hz
    simp only [Function.comp_apply, Valuation.map_neg]
    exact hA.valuation_eq z ((mem_roots hmon.ne_zero).1 hz.2) hz.1
  rw [Multiset.map_congr rfl hval, Multiset.map_const', Multiset.prod_replicate,
    Multiset.card_erase_of_mem h0, hcard, hdeg, Nat.pred_eq_sub_one]

/-- The slope is not `0`. -/
theorem slope_ne_zero (hA : IsIsoclinicAdditive w L p e a κ) : κ ≠ 0 := by
  intro h
  have h1 := hA.valuation_coeff_zero
  rw [h, zero_pow] at h1
  · exact hA.ne_zero ((Valuation.zero_iff _).1 h1)
  · have he : e ≠ 0 := Nat.one_le_iff_ne_zero.1 hA.one_le
    have h1 : 1 < p ^ e := Nat.one_lt_pow he (Fact.out : p.Prime).one_lt
    omega

omit [CharP Ω p] in
/-- **The other coefficients** (Volume 9, Lemma 9.5.31, part 1). For `i < e`, the coefficient `a i` is, up to the sign, the elementary symmetric function of degree `q - p ^ i` of the roots, so `w (a i) ≤ κ ^ (q - p ^ i)` with `q = p ^ e`. -/
theorem valuation_coeff_le (hA : IsIsoclinicAdditive w L p e a κ) {i : ℕ} (hi : i < e) :
    w (a i) ≤ κ ^ (p ^ e - p ^ i) := by
  classical
  set A := additivePoly p e a with hAdef
  have hmon : A.Monic := monic_additivePoly (Fact.out : p.Prime).one_lt e a
  have hcard : Multiset.card A.roots = A.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hdeg : A.natDegree = p ^ e := natDegree_additivePoly (Fact.out : p.Prime).one_lt e a
  have hle : p ^ i ≤ A.natDegree := by
    rw [hdeg]
    exact (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hi).le
  rw [← coeff_additivePoly (Fact.out : p.Prime).one_lt hi a, ← hAdef, coeff_eq_esymm_roots_of_card hcard hle,
    hmon.leadingCoeff, one_mul, map_mul, Valuation.map_pow, Valuation.map_neg, Valuation.map_one,
    one_pow, one_mul, hdeg, Multiset.esymm]
  refine valuation_multiset_sum_le w fun x hx => ?_
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨htle, htcard⟩ := Multiset.mem_powersetCard.1 ht
  rw [← htcard]
  exact valuation_multiset_prod_le w fun z hz =>
    hA.eq_zero_or_valuation_eq (Multiset.mem_of_le htle hz)

omit [CharP Ω p] in
/-- **The value of `A(s)`** (Volume 9, Lemma 9.5.31, part 3). If `κ < w s`, then `w (A(s)) = w s ^ q` with `q = p ^ e`. Each term `a i s ^ (p ^ i)` with `i < e` has a value at most `κ ^ (q - p ^ i) w s ^ (p ^ i)`, which is smaller than `w s ^ q`. -/
theorem valuation_eval_eq (hA : IsIsoclinicAdditive w L p e a κ) {s : Ω} (hs : κ < w s) :
    w ((additivePoly p e a).eval s) = w s ^ (p ^ e) := by
  rw [eval_additivePoly]
  have hs0 : w s ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hs)
  have hlt : w (∑ i ∈ Finset.range e, a i * s ^ (p ^ i)) < w (s ^ (p ^ e)) := by
    rw [Valuation.map_pow]
    refine w.map_sum_lt (pow_ne_zero _ hs0) fun i hi => ?_
    have hi' : p ^ i < p ^ e := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Finset.mem_range.1 hi)
    rw [map_mul, Valuation.map_pow]
    calc w (a i) * w s ^ p ^ i ≤ κ ^ (p ^ e - p ^ i) * w s ^ p ^ i :=
          mul_le_mul_of_nonneg_right (hA.valuation_coeff_le (Finset.mem_range.1 hi)) zero_le
      _ < w s ^ (p ^ e - p ^ i) * w s ^ p ^ i :=
          mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hs zero_le (Nat.sub_ne_zero_of_lt hi'))
            (lt_of_le_of_ne zero_le (Ne.symm (pow_ne_zero _ hs0)))
      _ = w s ^ p ^ e := by rw [← pow_add, Nat.sub_add_cancel hi'.le]
  rw [Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_pow]

/-- **The value of the root lies above the slope** (Volume 9, Lemma 9.5.31, part 2). Let `L` be henselian, let `A(s) ∈ L` and `s ∉ L`, and let `s` have no best approximation in `L`. Then `κ < w s`, that is `ν(s) < κ` in additive notation. Otherwise an element `y ∈ L` with `w (s - y) < w s ≤ κ` is nearer to `s` than each other root `s + z` of `A(X) - A(s)`, and Krasner's lemma gives `s ∈ L`. -/
theorem slope_lt_valuation (hA : IsIsoclinicAdditive w L p e a κ) (hL : IsHenselianIn w L)
    {s : Ω} (hAs : (additivePoly p e a).eval s ∈ L) (hs : s ∉ L) (hnb : HasNoBestApprox w L s) :
    κ < w s := by
  classical
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨y, hyL, hy⟩ := hnb 0 L.zero_mem
  rw [sub_zero] at hy
  -- The polynomial `A(X) - A(s)` over `L`.
  let aL : ℕ → L := fun i => if h : i < e then ⟨a i, hA.mem i h⟩ else 0
  let g : L[X] := additivePoly p e aL - C ⟨_, hAs⟩
  have hmap : g.map (algebraMap L Ω) = additivePoly p e a - C ((additivePoly p e a).eval s) := by
    simp only [g, Polynomial.map_sub, map_additivePoly, map_C]
    congr 1
    · exact additivePoly_congr fun i hi => by simp [aL, hi]
  have haeval : ∀ z : Ω, aeval z g = (additivePoly p e a).eval z - (additivePoly p e a).eval s :=
    fun z => by rw [aeval_def, eval₂_eq_eval_map, hmap, eval_sub, eval_C]
  have hsep : g.Separable := by
    rw [← separable_map (algebraMap L Ω), hmap]
    exact separable_additivePoly_sub_C hA.one_le hA.ne_zero _
  refine hs (T5OneStep.mem_of_krasner_of_isHenselianIn w hL le_rfl hsep
    (by rw [haeval, sub_self]) hyL fun η' hη' hne => ?_)
  rw [haeval, sub_eq_zero] at hη'
  have hroot : (additivePoly p e a).eval (η' - s) = 0 := by
    rw [eval_sub_additivePoly, hη', sub_self]
  rw [hA.valuation_eq _ hroot (sub_ne_zero.2 hne), Valuation.map_sub_swap]
  exact lt_of_lt_of_le hy hle

/-- **The value of the root lies above the slope, immediate form** (Volume 9, Lemma 9.5.31, part 2). The same as `slope_lt_valuation`, with an immediate extension `L'` of `L` that contains `s` in place of the condition on best approximations. -/
theorem slope_lt_valuation_of_isImmediateOver {W : ValuationSubring Ω} {κ : W.ValueGroup}
    (hA : IsIsoclinicAdditive W.valuation L p e a κ) (hL : IsHenselianIn W.valuation L)
    {L' : IntermediateField K Ω} (hLL' : L ≤ L') (himm : IsImmediateOver W L L') {s : Ω}
    (hsL' : s ∈ L') (hAs : (additivePoly p e a).eval s ∈ L) (hs : s ∉ L) : κ < W.valuation s :=
  hA.slope_lt_valuation hL hAs hs (hasNoBestApprox_of_isImmediateOver W hLL' himm hsL' hs)

end IsIsoclinicAdditive

namespace IsIsoclinicMove

variable {s s' : Ω}

/-- **A move lowers the value** (Volume 9, Lemma 9.5.31, parts 2 and 3). After an isoclinic additive move, `κ < w s'`. -/
theorem slope_lt (h : IsIsoclinicMove w p L e a κ s s') : κ < w s' := by
  have hA : (additivePoly p e a).eval s' ∈ L := by
    rw [h.eval_eq]
    exact h.mem
  exact h.isIsoclinicAdditive.slope_lt_valuation h.isHenselianIn hA h.not_mem h.hasNoBestApprox

/-- **A move divides the value by a power of `p`** (Volume 9, Lemma 9.5.31, part 3). After an isoclinic additive move, `w s = w s' ^ (p ^ e)`. -/
theorem valuation_eq (h : IsIsoclinicMove w p L e a κ s s') : w s = w s' ^ (p ^ e) := by
  rw [← h.eval_eq]
  exact h.isIsoclinicAdditive.valuation_eval_eq h.slope_lt

end IsIsoclinicMove

omit [IsAlgClosed Ω] [CharP Ω p] in
/-- The `p`-divisibility of a value goes down by `E` along `g = g' ^ (p ^ E)`: the value `g` is a `p ^ (j + E)`-th power of a value of `M` if and only if `g'` is a `p ^ j`-th power of a value of `M`. -/
theorem exists_pow_iff_of_eq_pow {M : Set Ω} {g g' : Γ₀} {E : ℕ} (hg : g = g' ^ (p ^ E)) (j : ℕ) :
    (∃ z ∈ M, w z ^ (p ^ (j + E)) = g) ↔ ∃ z ∈ M, w z ^ (p ^ j) = g' := by
  have hp0 : p ^ E ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨z, hz, hzg⟩
    refine ⟨z, hz, pow_left_inj_of_ne_zero hp0 ?_⟩
    rw [← pow_mul, ← pow_add, hzg, hg]
  · rintro ⟨z, hz, hzg⟩
    refine ⟨z, hz, ?_⟩
    rw [hg, ← hzg, ← pow_mul, ← pow_add]

namespace IsIsoclinicTower

variable {r : ℕ} {L : ℕ → IntermediateField K Ω} {e : ℕ → ℕ} {a : ℕ → ℕ → Ω} {κ : ℕ → Γ₀}
  {s : ℕ → Ω}

/-- **The value lies below the slope** (Volume 9, Theorem 9.5.32, part 1). For each move, `κ n < w (s (n + 1))`, that is `ν(s (n + 1)) < κ n` in additive notation. -/
theorem slope_lt (h : IsIsoclinicTower w p r L e a κ s) {n : ℕ} (hn : n < r) :
    κ n < w (s (n + 1)) :=
  (h n hn).slope_lt

/-- **One step** (Volume 9, Theorem 9.5.32, part 1). For each move, `w (s n) = w (s (n + 1)) ^ (p ^ (e n))`. -/
theorem valuation_eq (h : IsIsoclinicTower w p r L e a κ s) {n : ℕ} (hn : n < r) :
    w (s n) = w (s (n + 1)) ^ (p ^ e n) :=
  (h n hn).valuation_eq

/-- **The value of the first generator** (Volume 9, Theorem 9.5.32, part 1). For each `n ≤ r`, `w (s 0) = w (s n) ^ (p ^ (e 0 + ... + e (n - 1)))`, that is `ν(s 0) = q 1 ⋯ q n ν(s n)` in additive notation. -/
theorem valuation_zero_eq (h : IsIsoclinicTower w p r L e a κ s) {n : ℕ} (hn : n ≤ r) :
    w (s 0) = w (s n) ^ (p ^ ∑ j ∈ Finset.range n, e j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ih (by omega), h.valuation_eq (n := n) (by omega), ← pow_mul, ← pow_add, Finset.sum_range_succ,
      add_comm (e n)]

/-- **The first generator is not `0`** (Volume 9, Theorem 9.5.32, part 1). If the tower has at least one move, then `s 0 ≠ 0`. -/
theorem ne_zero (h : IsIsoclinicTower w p r L e a κ s) (hr : 0 < r) : s 0 ≠ 0 := by
  have hsr : s r ≠ 0 := by
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    intro h0
    refine (h r (by omega)).not_mem ?_
    rw [h0]
    exact (L r).zero_mem
  intro h0
  have h1 := h.valuation_zero_eq le_rfl
  rw [h0, map_zero] at h1
  exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hsr) h1.symm

/-- **The `p`-order goes down** (Volume 9, Theorem 9.5.32, part 2). Let `M` be a set of elements of `Ω`. For each `n ≤ r` and each `j`, the value `w (s 0)` is a `p ^ (j + e 0 + ... + e (n - 1))`-th power of a value of `M` if and only if `w (s n)` is a `p ^ j`-th power of a value of `M`. So the `p`-order of the value goes down by `e n ≥ 1` at each move. -/
theorem exists_pow_iff (h : IsIsoclinicTower w p r L e a κ s) (M : Set Ω) {n : ℕ} (hn : n ≤ r)
    (j : ℕ) :
    (∃ z ∈ M, w z ^ (p ^ (j + ∑ i ∈ Finset.range n, e i)) = w (s 0)) ↔
      ∃ z ∈ M, w z ^ (p ^ j) = w (s n) :=
  exists_pow_iff_of_eq_pow (h.valuation_zero_eq hn) j

omit [IsAlgClosed Ω] [Fact p.Prime] [CharP Ω p] in
/-- The number of moves is at most the sum of the exponents, because each `e n ≥ 1`. -/
theorem le_sum (h : IsIsoclinicTower w p r L e a κ s) : r ≤ ∑ i ∈ Finset.range r, e i := by
  calc r = ∑ _i ∈ Finset.range r, 1 := by simp
    _ ≤ ∑ i ∈ Finset.range r, e i :=
        Finset.sum_le_sum fun i hi => (h i (Finset.mem_range.1 hi)).isIsoclinicAdditive.one_le

/-- **The sum of the exponents is bounded** (Volume 9, Theorem 9.5.32, part 2). Let `M` be an intermediate field that contains `s r`, and let `w (s 0)` not be a `p ^ N`-th power of a value of `M`. Then `e 0 + ... + e (r - 1) < N`. -/
theorem sum_lt (h : IsIsoclinicTower w p r L e a κ s) (M : IntermediateField K Ω) (hM : s r ∈ M)
    {N : ℕ} (hN : ∀ z ∈ M, w z ^ (p ^ N) ≠ w (s 0)) : ∑ i ∈ Finset.range r, e i < N := by
  by_contra hle
  rw [not_lt] at hle
  refine hN (s r ^ (p ^ (∑ i ∈ Finset.range r, e i - N))) (pow_mem hM _) ?_
  rw [Valuation.map_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hle, h.valuation_zero_eq le_rfl]

/-- **The number of moves is bounded** (Volume 9, Theorem 9.5.32, part 2). Let `M` be an intermediate field that contains `s r`, and let `w (s 0)` not be a `p ^ N`-th power of a value of `M`. Then `r < N`. In the data of Target T5 with `ν(s 0) ≠ 0` and `M = F^h`, the value group is free of finite rank (Lemma 9.1.2 of the handbook, not in Lean), and the hypothesis holds for `N = ord_p(ν(s 0)) + 1`. -/
theorem length_lt (h : IsIsoclinicTower w p r L e a κ s) (M : IntermediateField K Ω)
    (hM : s r ∈ M) {N : ℕ} (hN : ∀ z ∈ M, w z ^ (p ^ N) ≠ w (s 0)) : r < N :=
  lt_of_le_of_lt h.le_sum (h.sum_lt M hM hN)

/-- **The value `0`** (Volume 9, Theorem 9.5.32, part 3). If `w (s 0) = 1`, that is `ν(s 0) = 0`, then `w (s n) = 1` for each `n ≤ r`. -/
theorem valuation_eq_one (h : IsIsoclinicTower w p r L e a κ s) (h1 : w (s 0) = 1) {n : ℕ}
    (hn : n ≤ r) : w (s n) = 1 := by
  have h2 := h.valuation_zero_eq hn
  rw [h1] at h2
  exact pow_left_inj_of_ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
    (by rw [← h2, one_pow])

/-- **The slopes in the case of the value `0`** (Volume 9, Theorem 9.5.32, part 3). If `w (s 0) = 1`, then `κ n < 1` for each `n < r`, that is `κ n > 0` in additive notation. -/
theorem slope_lt_one (h : IsIsoclinicTower w p r L e a κ s) (h1 : w (s 0) = 1) {n : ℕ}
    (hn : n < r) : κ n < 1 := by
  have h2 := h.slope_lt hn
  rwa [h.valuation_eq_one h1 (n := n + 1) hn] at h2

end IsIsoclinicTower

end Isoclinic

end T5Isoclinic

end Singularity

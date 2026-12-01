/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.Monotone.Basic

/-!
# The dyadic data of the tower

This file proves the properties (AB1) and (AB2) of Lemma 6.31.8 of Volume 9 of the handbook
for the dyadic data. For a natural number `l`, let `v₂(l)` be the exponent of `2` in `l`.
The data are `g 0 = 1` and `g l = 1 + v₂(l)` for `l ≥ 1`, and the letter `z l` is `x₁` for
`l = 0` and for `v₂(l)` even, and `x₂` for `v₂(l)` odd. The letter `x₁` is `true` and the
letter `x₂` is `false`.

In Mathlib `padicValNat 2 0 = 0`. So the definitions `dyadicG l = 1 + padicValNat 2 l` and
`dyadicZ l = decide (Even (padicValNat 2 l))` give the data for each `l` with no case split.

## Main results

* `Singularity.padicValNat_two_pow_add`: if `0 < l < 2 ^ K`, then
  `v₂(2 ^ K + l) = v₂(l)`. This is the key step.
* `Singularity.padicValNat_two_pow_self`: `v₂(2 ^ K) = K`.
* `Singularity.exists_dyadicZ_true_lt_dyadicG` and
  `Singularity.exists_dyadicZ_false_lt_dyadicG`: the property (AB1). Each letter comes with
  arbitrarily large values of `g`.
* `Singularity.exists_dyadic_period`: the property (AB2). For each `M` there is `j ≥ 1` with
  `z j = z 0`, `g 0 < g j`, and `g (j + l) = g l`, `z (j + l) = z l` for `1 ≤ l ≤ M`.
* `Singularity.dyadicN`: the partial sums `N r = g 0 + ... + g (r - 1)`, with
  `dyadicN_succ`, `le_dyadicN` and `dyadicN_strictMono`.

## The proof

Let `0 < l < 2 ^ K`. Write `l = 2 ^ a * b` with `b` odd. Then `2 ^ a ≤ l < 2 ^ K`, so
`a < K`, and `2 ^ K + l = 2 ^ a * (2 ^ (K - a) + b)`. The number `2 ^ (K - a)` is even and `b`
is odd, so `2 ^ (K - a) + b` is odd. Both sides have the exponent `a`.

For (AB1) take `l = 2 ^ (2 N)` for the letter `x₁` and `l = 2 ^ (2 N + 1)` for the letter
`x₂`. For (AB2) take `j = 2 ^ K` with `K = 2 (M + 1)`. Then `K` is even, `g j = 1 + K > 1`,
and `l ≤ M < K < 2 ^ K`, so the key step applies to each `l` with `1 ≤ l ≤ M`.

## The choices

* The letters `x₁` and `x₂` are the values `true` and `false` of `Bool`.
* The data are defined for each natural number, with the value at `0` from
  `padicValNat 2 0 = 0`.

## What is not proved

* The file has only the arithmetic of the data. It does not construct the tower, the
  valuation or the field of Lemma 6.31.8, and it does not prove the other parts of the lemma.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does
  not prove it.

## References

* The handbook, Volume 9, Lemma 6.31.8, parts (AB1) and (AB2).
-/

namespace Singularity

/-- The value `g l = 1 + v₂(l)` of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook.
Since `padicValNat 2 0 = 0`, the value at `0` is `1`. -/
def dyadicG (l : ℕ) : ℕ := 1 + padicValNat 2 l

/-- The letter `z l` of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook. It is
`true` (the letter `x₁`) if `v₂(l)` is even and `false` (the letter `x₂`) if `v₂(l)` is odd.
Since `padicValNat 2 0 = 0`, the letter at `0` is `x₁`. -/
def dyadicZ (l : ℕ) : Bool := decide (Even (padicValNat 2 l))

/-- The value of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook at `0` is `1`. -/
@[simp]
theorem dyadicG_zero : dyadicG 0 = 1 := by
  have h : padicValNat 2 0 = 0 := padicValNat_zero_right 2
  show 1 + padicValNat 2 0 = 1
  omega

/-- The letter of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook at `0` is `x₁`. -/
@[simp]
theorem dyadicZ_zero : dyadicZ 0 = true := by
  have h0 : padicValNat 2 0 = 0 := padicValNat_zero_right 2
  have h : Even (padicValNat 2 0) := Nat.even_iff.mpr (by omega)
  show decide (Even (padicValNat 2 0)) = true
  exact decide_eq_true h

/-- Each value of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook is positive. -/
theorem dyadicG_pos (l : ℕ) : 0 < dyadicG l := by
  show 0 < 1 + padicValNat 2 l
  omega

/-- Two numbers with the same exponent of `2` have the same value in the dyadic data of
Volume 9, Lemma 6.31.8 of the handbook. -/
theorem dyadicG_eq_of_padicValNat_eq {l m : ℕ} (h : padicValNat 2 l = padicValNat 2 m) :
    dyadicG l = dyadicG m := by
  show 1 + padicValNat 2 l = 1 + padicValNat 2 m
  rw [h]

/-- Two numbers with the same exponent of `2` have the same letter in the dyadic data of
Volume 9, Lemma 6.31.8 of the handbook. -/
theorem dyadicZ_eq_of_padicValNat_eq {l m : ℕ} (h : padicValNat 2 l = padicValNat 2 m) :
    dyadicZ l = dyadicZ m := by
  show decide (Even (padicValNat 2 l)) = decide (Even (padicValNat 2 m))
  rw [h]

/-- The exponent of `2` in `2 ^ K` is `K`. This gives the values of the dyadic data of
Volume 9, Lemma 6.31.8 of the handbook at the powers of `2`. -/
theorem padicValNat_two_pow_self (K : ℕ) : padicValNat 2 (2 ^ K) = K :=
  padicValNat.prime_pow (p := 2) K

/-- The key step for Volume 9, Lemma 6.31.8 of the handbook: if `0 < l < 2 ^ K`, then the
exponent of `2` in `2 ^ K + l` is the exponent of `2` in `l`. -/
theorem padicValNat_two_pow_add {K l : ℕ} (hl : 0 < l) (hlK : l < 2 ^ K) :
    padicValNat 2 (2 ^ K + l) = padicValNat 2 l := by
  obtain ⟨a, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := l) (by omega) 2 (by omega)
  have hb0 : 0 < b := by omega
  have hb0' : b ≠ 0 := by omega
  have hpa : 0 < 2 ^ a := Nat.two_pow_pos a
  have hpa0 : 2 ^ a ≠ 0 := by omega
  have hle : 2 ^ a ≤ 2 ^ a * b := Nat.le_mul_of_pos_right (2 ^ a) hb0
  have hlt : 2 ^ a < 2 ^ K := by omega
  have hab : a < K := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).mp hlt
  have hsplit : 2 ^ K + 2 ^ a * b = 2 ^ a * (2 ^ (K - a) + b) := by
    rw [Nat.mul_add, ← Nat.pow_add, Nat.add_sub_cancel' (by omega : a ≤ K)]
  have h2 : 2 ∣ 2 ^ (K - a) := dvd_pow_self 2 (by omega)
  have hodd : ¬ 2 ∣ 2 ^ (K - a) + b := fun h => hb ((Nat.dvd_add_right h2).mp h)
  have hne : 2 ^ (K - a) + b ≠ 0 := by omega
  rw [hsplit, padicValNat.mul (p := 2) hpa0 hne, padicValNat.mul (p := 2) hpa0 hb0',
    padicValNat.prime_pow (p := 2) a, padicValNat.eq_zero_of_not_dvd hodd,
    padicValNat.eq_zero_of_not_dvd hb]

/-- The value of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook at `2 ^ K` is
`1 + K`. -/
theorem dyadicG_two_pow (K : ℕ) : dyadicG (2 ^ K) = 1 + K := by
  show 1 + padicValNat 2 (2 ^ K) = 1 + K
  rw [padicValNat_two_pow_self]

/-- The letter of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook at `2 ^ K` is `x₁`
if `K` is even and `x₂` if `K` is odd. -/
theorem dyadicZ_two_pow (K : ℕ) : dyadicZ (2 ^ K) = decide (Even K) := by
  show decide (Even (padicValNat 2 (2 ^ K))) = decide (Even K)
  rw [padicValNat_two_pow_self]

/-- The value of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook does not change
from `l` to `2 ^ K + l` if `0 < l < 2 ^ K`. -/
theorem dyadicG_two_pow_add {K l : ℕ} (hl : 0 < l) (hlK : l < 2 ^ K) :
    dyadicG (2 ^ K + l) = dyadicG l :=
  dyadicG_eq_of_padicValNat_eq (padicValNat_two_pow_add hl hlK)

/-- The letter of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook does not change
from `l` to `2 ^ K + l` if `0 < l < 2 ^ K`. -/
theorem dyadicZ_two_pow_add {K l : ℕ} (hl : 0 < l) (hlK : l < 2 ^ K) :
    dyadicZ (2 ^ K + l) = dyadicZ l :=
  dyadicZ_eq_of_padicValNat_eq (padicValNat_two_pow_add hl hlK)

/-- Volume 9, Lemma 6.31.8 of the handbook, property (AB1) for the letter `x₁` of the dyadic
data: for each `N` there is `l` with the letter `x₁` and `N < g l`. -/
theorem exists_dyadicZ_true_lt_dyadicG (N : ℕ) : ∃ l, dyadicZ l = true ∧ N < dyadicG l := by
  refine ⟨2 ^ (2 * N), ?_, ?_⟩
  · have h : Even (2 * N) := Nat.even_iff.mpr (by omega)
    exact (dyadicZ_two_pow (2 * N)).trans (decide_eq_true h)
  · rw [dyadicG_two_pow (2 * N)]
    omega

/-- Volume 9, Lemma 6.31.8 of the handbook, property (AB1) for the letter `x₂` of the dyadic
data: for each `N` there is `l` with the letter `x₂` and `N < g l`. -/
theorem exists_dyadicZ_false_lt_dyadicG (N : ℕ) : ∃ l, dyadicZ l = false ∧ N < dyadicG l := by
  refine ⟨2 ^ (2 * N + 1), ?_, ?_⟩
  · have h : ¬ Even (2 * N + 1) := by
      intro h
      have h' : (2 * N + 1) % 2 = 0 := Nat.even_iff.mp h
      omega
    exact (dyadicZ_two_pow (2 * N + 1)).trans (decide_eq_false h)
  · rw [dyadicG_two_pow (2 * N + 1)]
    omega

/-- Volume 9, Lemma 6.31.8 of the handbook, property (AB2) for the dyadic data: for each `M`
there is `j ≥ 1` with `z j = z 0` and `g 0 < g j` such that `g (j + l) = g l` and
`z (j + l) = z l` for each `l` with `1 ≤ l ≤ M`. The number `j` is `2 ^ (2 (M + 1))`. -/
theorem exists_dyadic_period (M : ℕ) :
    ∃ j, 1 ≤ j ∧ dyadicZ j = dyadicZ 0 ∧ dyadicG 0 < dyadicG j ∧
      ∀ l, 1 ≤ l → l ≤ M → dyadicG (j + l) = dyadicG l ∧ dyadicZ (j + l) = dyadicZ l := by
  have hK : 2 * (M + 1) < 2 ^ (2 * (M + 1)) := Nat.lt_pow_self (by omega)
  refine ⟨2 ^ (2 * (M + 1)), Nat.one_le_two_pow, ?_, ?_, ?_⟩
  · have h : Even (2 * (M + 1)) := Nat.even_iff.mpr (by omega)
    exact (dyadicZ_two_pow (2 * (M + 1))).trans ((decide_eq_true h).trans dyadicZ_zero.symm)
  · rw [dyadicG_zero, dyadicG_two_pow (2 * (M + 1))]
    omega
  · intro l hl1 hlM
    have hl : 0 < l := by omega
    have hlK : l < 2 ^ (2 * (M + 1)) := by omega
    exact ⟨dyadicG_two_pow_add hl hlK, dyadicZ_two_pow_add hl hlK⟩

/-- The partial sums `N r = g 0 + ... + g (r - 1)` of the dyadic data of Volume 9,
Lemma 6.31.8 of the handbook. -/
def dyadicN (r : ℕ) : ℕ := ∑ i ∈ Finset.range r, dyadicG i

/-- The partial sum of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook with no
term is `0`. -/
@[simp]
theorem dyadicN_zero : dyadicN 0 = 0 := by
  show ∑ i ∈ Finset.range 0, dyadicG i = 0
  exact Finset.sum_range_zero _

/-- The recursion of the partial sums of the dyadic data of Volume 9, Lemma 6.31.8 of the
handbook: `N (r + 1) = N r + g r`. -/
theorem dyadicN_succ (r : ℕ) : dyadicN (r + 1) = dyadicN r + dyadicG r := by
  show ∑ i ∈ Finset.range (r + 1), dyadicG i = (∑ i ∈ Finset.range r, dyadicG i) + dyadicG r
  exact Finset.sum_range_succ _ r

/-- The partial sums of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook grow at
each step: `N r < N (r + 1)`. -/
theorem dyadicN_lt_succ (r : ℕ) : dyadicN r < dyadicN (r + 1) := by
  have h := dyadicN_succ r
  have hg := dyadicG_pos r
  omega

/-- The partial sums of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook are
strictly increasing. -/
theorem dyadicN_strictMono : StrictMono dyadicN :=
  strictMono_nat_of_lt_succ dyadicN_lt_succ

/-- The partial sum `N r` of the dyadic data of Volume 9, Lemma 6.31.8 of the handbook is at
least `r`, since each value of the data is at least `1`. -/
theorem le_dyadicN (r : ℕ) : r ≤ dyadicN r := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have h := dyadicN_succ r
    have hg := dyadicG_pos r
    omega

end Singularity

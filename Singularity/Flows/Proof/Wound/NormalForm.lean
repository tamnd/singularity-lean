/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.Defs

/-!
# Normal form of additive polynomials

This file is part of item F32b-B of the plan for the proof of Statement F (issue #1434). It proves the input `Singularity.Wound.AdditiveNormalForm`: a nonzero additive polynomial `∑ l, P l (y l)` in `s` variables, with `P l t = ∑ i ≤ d l, α l i * t ^ p ^ i`, is, after an invertible additive change of the variables, an additive polynomial in the first `r > 0` new variables whose principal part is anisotropic.

The proof follows the reduction of Tits. Call a variable live if its polynomial `P l` is not zero, and lower `d l` to the degree of `P l`. If the principal part `∑ l, α l (d l) * y l ^ p ^ d l` vanishes at a point `c` of `κ` that is not zero on the live variables, choose `l₀` with `c l₀ ≠ 0` and `d l₀ = D` largest. The substitution `y l = x l + c l * x l₀ ^ p ^ (D - d l)` for `l ≠ l₀` and `y l₀ = c l₀ * x l₀` is invertible and additive. It keeps the polynomials of the variables `l ≠ l₀`, and replaces `P l₀` by `∑ l, P l (c l * t ^ p ^ (D - d l))`, whose coefficient of `t ^ p ^ D` is the value of the principal part at `c`, that is zero. So the weight `∑ (d l + 1)` over the live variables drops, and an induction on it ends at a form whose principal part is anisotropic on the live variables. A permutation then puts the live variables first.

## Main definitions

* `Singularity.Wound.IsAddChange`: an invertible change of variables by additive polynomials.
* `Singularity.Wound.Reduces`: one diagonal additive form is another after such a change.

## Main results

* `Singularity.Wound.exists_reduces_isReduced`: every diagonal additive form with a live variable reduces to a form that is anisotropic on its live variables.
* `Singularity.Wound.additiveNormalForm`: the input `AdditiveNormalForm p` holds.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity

namespace Wound

/-- In an algebra over a field of characteristic `p`, `(a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k`. -/
theorem add_pow_char_pow_of_algebra {p : ℕ} [Fact p.Prime] (κ : Type*) [Field κ] [CharP κ p]
    {R : Type*} [CommRing R] [Algebra κ R] (a b : R) (k : ℕ) :
    (a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact Subsingleton.elim _ _
  · have := charP_of_injective_algebraMap (algebraMap κ R).injective p
    rw [add_pow_char_pow]

/-- The additive polynomial `∑ i ≤ D, a i * t ^ p ^ i` in one variable, evaluated at `t`. -/
noncomputable def pPolyEval (p : ℕ) {κ R : Type*} [Field κ] [CommRing R] [Algebra κ R] (D : ℕ)
    (a : ℕ → κ) (t : R) : R :=
  ∑ i ∈ Finset.range (D + 1), algebraMap κ R (a i) * t ^ p ^ i

/-- The coefficients `a i` with `i ≤ D` are not all zero. -/
def IsLive {κ : Type*} [Field κ] (D : ℕ) (a : ℕ → κ) : Prop :=
  ∃ i ≤ D, a i ≠ 0

section Diagonal

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]

omit [Fact p.Prime] [CharP κ p] in
theorem additivePolyEval_eq_sum {R : Type*} [CommRing R] [Algebra κ R] {s : ℕ} (d : Fin s → ℕ)
    (α : Fin s → ℕ → κ) (y : Fin s → R) :
    additivePolyEval p d α y = ∑ l, pPolyEval p (d l) (α l) (y l) := rfl

section OneVariable

variable {R : Type*} [CommRing R] [Algebra κ R] {D : ℕ} {a : ℕ → κ}

theorem pPolyEval_add (s t : R) :
    pPolyEval p D a (s + t) = pPolyEval p D a s + pPolyEval p D a t := by
  simp only [pPolyEval, add_pow_char_pow_of_algebra κ, mul_add, Finset.sum_add_distrib]

omit [CharP κ p] in
theorem pPolyEval_zero : pPolyEval p D a (0 : R) = 0 := by
  have hp : p.Prime := Fact.out
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]

omit [Fact p.Prime] [CharP κ p] in
theorem eq_zero_of_not_isLive (h : ¬IsLive D a) {i : ℕ} (hi : i ≤ D) : a i = 0 := by
  by_contra h'
  exact h ⟨i, hi, h'⟩

omit [Fact p.Prime] [CharP κ p] in
theorem pPolyEval_of_not_isLive (h : ¬IsLive D a) (t : R) : pPolyEval p D a t = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [eq_zero_of_not_isLive h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), map_zero, zero_mul]

end OneVariable

section TopDegree

/-- The degree of `∑ i ≤ D, a i * t ^ p ^ i`, and `0` if it is zero. -/
def topDeg [DecidableEq κ] (D : ℕ) (a : ℕ → κ) : ℕ :=
  Nat.findGreatest (fun i => a i ≠ 0) D

variable [DecidableEq κ] {D : ℕ} {a : ℕ → κ}

omit [Fact p.Prime] [CharP κ p] in
theorem topDeg_le : topDeg D a ≤ D := Nat.findGreatest_le D

omit [Fact p.Prime] [CharP κ p] in
theorem topDeg_ne_zero (h : IsLive D a) : a (topDeg D a) ≠ 0 := by
  obtain ⟨i, hi, hai⟩ := h
  exact Nat.findGreatest_spec (P := fun i => a i ≠ 0) hi hai

omit [Fact p.Prime] [CharP κ p] in
theorem isLive_topDeg_iff : IsLive (topDeg D a) a ↔ IsLive D a := by
  constructor
  · rintro ⟨i, hi, hai⟩
    exact ⟨i, hi.trans topDeg_le, hai⟩
  · intro h
    exact ⟨_, le_rfl, topDeg_ne_zero h⟩

omit [Fact p.Prime] [CharP κ p] in
theorem pPolyEval_topDeg {R : Type*} [CommRing R] [Algebra κ R] (t : R) :
    pPolyEval p (topDeg D a) a t = pPolyEval p D a t := by
  refine Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ topDeg_le))
    fun i hi hni => ?_
  have hlt : topDeg D a < i := by
    simp only [Finset.mem_range, not_lt] at hi hni
    omega
  have h0 : a i = 0 := by
    by_contra h
    exact Nat.findGreatest_is_greatest (P := fun i => a i ≠ 0) hlt
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) h
  rw [h0, map_zero, zero_mul]

end TopDegree

section Weight

/-- The weight `D + 1` of a live variable, and `0` for a variable that is not live. -/
noncomputable def weightTerm (D : ℕ) (a : ℕ → κ) : ℕ :=
  open Classical in if IsLive D a then D + 1 else 0

omit [Fact p.Prime] [CharP κ p] in
theorem weightTerm_of_isLive {D : ℕ} {a : ℕ → κ} (h : IsLive D a) : weightTerm D a = D + 1 := by
  rw [weightTerm, ite_eq_left h]

omit [Fact p.Prime] [CharP κ p] in
theorem weightTerm_of_not_isLive {D : ℕ} {a : ℕ → κ} (h : ¬IsLive D a) : weightTerm D a = 0 := by
  rw [weightTerm, ite_eq_right h]

/-- The weight `∑ (d l + 1)` over the live variables. -/
noncomputable def weight {s : ℕ} (d : Fin s → ℕ) (α : Fin s → ℕ → κ) : ℕ :=
  ∑ l, weightTerm (d l) (α l)

end Weight

/-- An invertible change of `s` variables by polynomials that are additive over every algebra. -/
structure IsAddChange {s : ℕ} (ψ ψ' : Fin s → MvPolynomial (Fin s) κ) : Prop where
  left : ∀ i, aeval ψ' (ψ i) = X i
  right : ∀ i, aeval ψ (ψ' i) = X i
  additive : ∀ (R : Type u) [CommRing R] [Algebra κ R] (y z : Fin s → R) (i : Fin s),
    aeval (y + z) (ψ i) = aeval y (ψ i) + aeval z (ψ i)

/-- The diagonal additive form `(d, α)` is the form `(d₂, α₂)` after an invertible additive change
of the variables. -/
def Reduces (p : ℕ) {s : ℕ} (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (d₂ : Fin s → ℕ)
    (α₂ : Fin s → ℕ → κ) : Prop :=
  ∃ ψ ψ' : Fin s → MvPolynomial (Fin s) κ, IsAddChange ψ ψ' ∧
    ∀ (R : Type u) [CommRing R] [Algebra κ R] (y : Fin s → R),
      additivePolyEval p d α y = additivePolyEval p d₂ α₂ fun l => aeval y (ψ l)

/-- The form `(d, α)` is reduced: the top coefficients of the live variables are not zero, and the
principal part vanishes only at points that vanish on the live variables. -/
def IsReduced (p : ℕ) {s : ℕ} (d : Fin s → ℕ) (α : Fin s → ℕ → κ) : Prop :=
  (∀ l, IsLive (d l) (α l) → α l (d l) ≠ 0) ∧
    ∀ y : Fin s → κ, ∑ l, α l (d l) * y l ^ p ^ d l = 0 → ∀ l, IsLive (d l) (α l) → y l = 0

section Changes

variable {s : ℕ}

omit [Fact p.Prime] [CharP κ p] in
theorem aeval_aeval {S : Type*} [CommRing S] [Algebra κ S] (y : Fin s → S)
    (ψ : Fin s → MvPolynomial (Fin s) κ) (q : MvPolynomial (Fin s) κ) :
    aeval y (aeval ψ q) = aeval (fun j => aeval y (ψ j)) q :=
  comp_aeval_apply ψ (aeval y) q

omit [Fact p.Prime] [CharP κ p] in
theorem IsAddChange.refl : IsAddChange (κ := κ) (s := s) X X :=
  ⟨fun i => by rw [aeval_X], fun i => by rw [aeval_X], fun R _ _ y z i => by simp⟩

omit [Fact p.Prime] [CharP κ p] in
theorem IsAddChange.trans {ψ₁ ψ₁' ψ₂ ψ₂' : Fin s → MvPolynomial (Fin s) κ}
    (h₁ : IsAddChange ψ₁ ψ₁') (h₂ : IsAddChange ψ₂ ψ₂') :
    IsAddChange (fun l => aeval ψ₁ (ψ₂ l)) fun l => aeval ψ₂' (ψ₁' l) := by
  refine ⟨fun i => ?_, fun i => ?_, fun R _ _ y z i => ?_⟩
  · have h : (fun j => aeval (fun l => aeval ψ₂' (ψ₁' l)) (ψ₁ j)) = ψ₂' := by
      funext j
      rw [← aeval_aeval, h₁.left, aeval_X]
    rw [aeval_aeval, h, h₂.left]
  · have h : (fun j => aeval (fun l => aeval ψ₁ (ψ₂ l)) (ψ₂' j)) = ψ₁ := by
      funext j
      rw [← aeval_aeval, h₂.right, aeval_X]
    rw [aeval_aeval, h, h₁.right]
  · have h : (fun j => aeval (y + z) (ψ₁ j)) =
        (fun j => aeval y (ψ₁ j)) + fun j => aeval z (ψ₁ j) := by
      funext j
      exact h₁.additive R y z j
    rw [aeval_aeval, h, h₂.additive R, ← aeval_aeval, ← aeval_aeval]

omit [Fact p.Prime] [CharP κ p] in
theorem Reduces.refl (d : Fin s → ℕ) (α : Fin s → ℕ → κ) : Reduces p d α d α :=
  ⟨X, X, IsAddChange.refl, fun R _ _ y => by simp only [aeval_X]⟩

omit [Fact p.Prime] [CharP κ p] in
theorem Reduces.trans {d d₁ d₂ : Fin s → ℕ} {α α₁ α₂ : Fin s → ℕ → κ}
    (h₁ : Reduces p d α d₁ α₁) (h₂ : Reduces p d₁ α₁ d₂ α₂) : Reduces p d α d₂ α₂ := by
  obtain ⟨ψ₁, ψ₁', hc₁, hF₁⟩ := h₁
  obtain ⟨ψ₂, ψ₂', hc₂, hF₂⟩ := h₂
  refine ⟨_, _, hc₁.trans hc₂, fun R _ _ y => ?_⟩
  rw [hF₁, hF₂]
  simp only [aeval_aeval]

omit [Fact p.Prime] [CharP κ p] in
/-- A change of variables that turns `(d, α)` into `(d₂, α₂)` gives a reduction. -/
theorem Reduces.of_comp {d d₂ : Fin s → ℕ} {α α₂ : Fin s → ℕ → κ}
    {ψ ψ' : Fin s → MvPolynomial (Fin s) κ} (hc : IsAddChange ψ ψ')
    (h : ∀ (R : Type u) [CommRing R] [Algebra κ R] (x : Fin s → R),
      additivePolyEval p d α (fun l => aeval x (ψ' l)) = additivePolyEval p d₂ α₂ x) :
    Reduces p d α d₂ α₂ := by
  refine ⟨ψ, ψ', hc, fun R _ _ y => ?_⟩
  rw [← h]
  congr 1
  funext l
  rw [← aeval_aeval, hc.right, aeval_X]

omit [Fact p.Prime] [CharP κ p] in
/-- Lowering each `d l` to the degree of `P l` is a reduction. -/
theorem reduces_topDeg [DecidableEq κ] (d : Fin s → ℕ) (α : Fin s → ℕ → κ) :
    Reduces p d α (fun l => topDeg (d l) (α l)) α :=
  Reduces.of_comp IsAddChange.refl fun R _ _ x => by
    simp only [aeval_X]
    rw [additivePolyEval_eq_sum, additivePolyEval_eq_sum]
    exact Finset.sum_congr rfl fun l _ => (pPolyEval_topDeg _).symm

end Changes

section Step

variable {s : ℕ}

omit [CharP κ p] in
/-- The coefficients of `∑ l, P l (c l * t ^ p ^ (D - d l))`. -/
theorem sum_pPolyEval_mul_pow {R : Type*} [CommRing R] [Algebra κ R] (d : Fin s → ℕ)
    (α : Fin s → ℕ → κ) (c : Fin s → κ) (D : ℕ) (hD : ∀ l, c l ≠ 0 → d l ≤ D) (t : R) :
    ∑ l, pPolyEval p (d l) (α l) (algebraMap κ R (c l) * t ^ p ^ (D - d l)) =
      ∑ j ∈ Finset.range (D + 1), algebraMap κ R (∑ l, ∑ i ∈ Finset.range (d l + 1),
        if i + (D - d l) = j then α l i * c l ^ p ^ i else 0) * t ^ p ^ j := by
  have hp : p.Prime := Fact.out
  simp only [pPolyEval, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [apply_ite (algebraMap κ R), map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  by_cases hc : c l = 0
  · have h0 : (0 : κ) ^ p ^ i = 0 := zero_pow (pow_ne_zero _ hp.ne_zero)
    have h0' : (0 : R) ^ p ^ i = 0 := zero_pow (pow_ne_zero _ hp.ne_zero)
    simp [hc, h0, h0']
  · have hdl := hD l hc
    have hil := Finset.mem_range.mp hi
    rw [ite_eq_left (Finset.mem_range.mpr (by omega)), mul_pow, ← pow_mul, ← pow_add,
      add_comm (D - d l)]
    simp only [map_mul, map_pow]
    ring

omit [CharP κ p] in
/-- The coefficient of `t ^ p ^ D` in `∑ l, P l (c l * t ^ p ^ (D - d l))` is the value of the
principal part at `c`. -/
theorem sum_coeff_top (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (c : Fin s → κ) (D : ℕ)
    (hD : ∀ l, c l ≠ 0 → d l ≤ D) :
    (∑ l, ∑ i ∈ Finset.range (d l + 1), if i + (D - d l) = D then α l i * c l ^ p ^ i else 0) =
      ∑ l, α l (d l) * c l ^ p ^ d l := by
  have hp : p.Prime := Fact.out
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hc : c l = 0
  · have h0 : ∀ i, (0 : κ) ^ p ^ i = 0 := fun i => zero_pow (pow_ne_zero _ hp.ne_zero)
    simp [hc, h0]
  · have hdl := hD l hc
    rw [Finset.sum_eq_single (d l)]
    · rw [ite_eq_left (by omega)]
    · intro i _ hi
      exact ite_eq_right_iff.mpr fun h => absurd (by omega) hi
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h

/-- **The reduction step.** If the principal part vanishes at `c`, with `c l₀ ≠ 0` and `d l₀`
largest among the `l` with `c l ≠ 0`, the substitution `y l = x l + c l * x l₀ ^ p ^ (d l₀ - d l)`
for `l ≠ l₀` and `y l₀ = c l₀ * x l₀` lowers the degree of the variable `l₀`. -/
theorem reduces_step (d : Fin s → ℕ) (α : Fin s → ℕ → κ) (c : Fin s → κ) (l₀ : Fin s)
    (hc₀ : c l₀ ≠ 0) (hD : ∀ l, c l ≠ 0 → d l ≤ d l₀)
    (hsum : ∑ l, α l (d l) * c l ^ p ^ d l = 0) :
    Reduces p d α (Function.update d l₀ (d l₀ - 1)) (Function.update α l₀ fun j =>
      ∑ l, ∑ i ∈ Finset.range (d l + 1),
        if i + (d l₀ - d l) = j then α l i * c l ^ p ^ i else 0) := by
  classical
  set D := d l₀ with hDdef
  set β : ℕ → κ := fun j => ∑ l, ∑ i ∈ Finset.range (d l + 1),
    if i + (D - d l) = j then α l i * c l ^ p ^ i else 0 with hβ
  have hβD : β D = 0 := by
    rw [hβ]
    dsimp only
    rw [sum_coeff_top d α c D hD, hsum]
  set φ : Fin s → MvPolynomial (Fin s) κ :=
    fun l => (if l = l₀ then 0 else X l) + C (c l) * X l₀ ^ p ^ (D - d l) with hφ
  set φ' : Fin s → MvPolynomial (Fin s) κ := fun l => if l = l₀ then C (c l₀)⁻¹ * X l₀ else
    X l - C (c l) * (C (c l₀)⁻¹ * X l₀) ^ p ^ (D - d l) with hφ'
  have hφ₀ : φ l₀ = C (c l₀) * X l₀ := by
    rw [hφ]
    dsimp only
    rw [ite_eq_left rfl, ← hDdef, Nat.sub_self, pow_zero, pow_one, zero_add]
  have hCC : C (c l₀)⁻¹ * C (c l₀) = (1 : MvPolynomial (Fin s) κ) := by
    rw [← C_mul, inv_mul_cancel₀ hc₀, C_1]
  have hcc : C (c l₀)⁻¹ * (C (c l₀) * X l₀) = (X l₀ : MvPolynomial (Fin s) κ) := by
    rw [← mul_assoc, hCC, one_mul]
  have hcc' : C (c l₀) * (C (c l₀)⁻¹ * X l₀) = (X l₀ : MvPolynomial (Fin s) κ) := by
    rw [← mul_assoc, mul_comm (C (c l₀)), hCC, one_mul]
  have hchange : IsAddChange φ' φ := by
    refine ⟨fun i => ?_, fun i => ?_, fun R _ _ y z i => ?_⟩
    · by_cases hi : i = l₀
      · subst hi
        rw [hφ']
        dsimp only
        rw [ite_eq_left rfl, map_mul, aeval_C, algebraMap_eq, aeval_X, hφ₀, hcc]
      · rw [hφ']
        dsimp only
        rw [ite_eq_right hi, map_sub, map_mul, map_pow, map_mul, aeval_C, aeval_C, algebraMap_eq,
          aeval_X, aeval_X, hφ₀, hcc, hφ]
        dsimp only
        rw [ite_eq_right hi, add_sub_cancel_right]
    · by_cases hi : i = l₀
      · subst hi
        rw [hφ₀, map_mul, aeval_C, algebraMap_eq, aeval_X, hφ']
        dsimp only
        rw [ite_eq_left rfl, hcc']
      · rw [hφ]
        dsimp only
        rw [ite_eq_right hi, map_add, map_mul, map_pow, aeval_C, algebraMap_eq, aeval_X, aeval_X,
          hφ']
        dsimp only
        rw [ite_eq_right hi, ite_eq_left rfl, sub_add_cancel]
    · rw [hφ']
      dsimp only
      by_cases hi : i = l₀
      · simp only [hi, ite_eq_left, map_mul, aeval_C, aeval_X, Pi.add_apply, mul_add]
      · simp only [hi, ite_eq_right, not_false_eq_true, map_sub, map_mul, map_pow, aeval_C,
          aeval_X, Pi.add_apply, mul_add, add_pow_char_pow_of_algebra κ]
        ring
  refine Reduces.of_comp hchange fun R _ _ x => ?_
  have hφx : ∀ l, aeval x (φ l) =
      (if l = l₀ then 0 else x l) + algebraMap κ R (c l) * x l₀ ^ p ^ (D - d l) := by
    intro l
    rw [hφ]
    dsimp only
    rw [map_add, map_mul, map_pow, aeval_C, aeval_X, apply_ite (aeval x), map_zero, aeval_X]
  have hsplit : ∀ (A : R) (B : Fin s → R),
      ∑ l, (if l = l₀ then A else B l) = (∑ l, if l = l₀ then 0 else B l) + A := by
    intro A B
    calc ∑ l, (if l = l₀ then A else B l)
        = ∑ l, ((if l = l₀ then 0 else B l) + if l = l₀ then A else 0) :=
          Finset.sum_congr rfl fun l _ => by split_ifs <;> simp
      _ = (∑ l, if l = l₀ then 0 else B l) + A := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
  have htrunc : pPolyEval p (D - 1) β (x l₀) =
      ∑ j ∈ Finset.range (D + 1), algebraMap κ R (β j) * x l₀ ^ p ^ j := by
    rw [pPolyEval]
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · rw [h0]
    · rw [Finset.sum_range_succ _ D, hβD, map_zero, zero_mul, add_zero, Nat.sub_add_cancel hpos]
  rw [additivePolyEval_eq_sum, additivePolyEval_eq_sum]
  simp only [hφx, pPolyEval_add]
  rw [Finset.sum_add_distrib, sum_pPolyEval_mul_pow d α c D hD, ← htrunc]
  have hrhs : ∀ l, pPolyEval p (Function.update d l₀ (D - 1) l) (Function.update α l₀ β l) (x l) =
      if l = l₀ then pPolyEval p (D - 1) β (x l₀) else pPolyEval p (d l) (α l) (x l) := by
    intro l
    by_cases hl : l = l₀
    · subst hl
      rw [Function.update_self, Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl, ite_eq_right hl]
  rw [Finset.sum_congr rfl fun l _ => hrhs l, hsplit]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : l = l₀
  · rw [ite_eq_left hl, ite_eq_left hl, pPolyEval_zero]
  · rw [ite_eq_right hl, ite_eq_right hl]

end Step

/-- **Reduction to an anisotropic form.** Every diagonal additive form with a live variable is,
after an invertible additive change of variables, a reduced form with a live variable. -/
theorem exists_reduces_isReduced {s : ℕ} : ∀ (N : ℕ) (d : Fin s → ℕ) (α : Fin s → ℕ → κ),
    weight d α ≤ N → (∃ l, IsLive (d l) (α l)) →
    ∃ d₂ α₂, Reduces p d α d₂ α₂ ∧ IsReduced p d₂ α₂ ∧ ∃ l, IsLive (d₂ l) (α₂ l) := by
  have hp : p.Prime := Fact.out
  intro N
  induction N with
  | zero =>
    rintro d α hw ⟨l, hl⟩
    have h1 : weightTerm (d l) (α l) ≤ weight d α :=
      Finset.single_le_sum (f := fun l => weightTerm (d l) (α l)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)
    rw [weightTerm_of_isLive hl] at h1
    omega
  | succ N ih =>
  intro d₀ α hw hlive
  classical
  -- Lower the degrees first.
  set d : Fin s → ℕ := fun l => topDeg (d₀ l) (α l) with hd
  have hred₀ : Reduces p d₀ α d α := reduces_topDeg d₀ α
  have hliveiff : ∀ l, IsLive (d l) (α l) ↔ IsLive (d₀ l) (α l) := fun l => isLive_topDeg_iff
  have hw' : weight d α ≤ N + 1 := by
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) hw
    by_cases hl : IsLive (d₀ l) (α l)
    · rw [weightTerm_of_isLive hl, weightTerm_of_isLive ((hliveiff l).mpr hl)]
      exact Nat.succ_le_succ topDeg_le
    · rw [weightTerm_of_not_isLive hl, weightTerm_of_not_isLive (mt (hliveiff l).mp hl)]
  have hnorm : ∀ l, IsLive (d l) (α l) → α l (d l) ≠ 0 :=
    fun l hl => topDeg_ne_zero ((hliveiff l).mp hl)
  obtain ⟨l₁, hl₁⟩ := hlive
  by_cases hred : IsReduced p d α
  · exact ⟨d, α, hred₀, hred, l₁, (hliveiff l₁).mpr hl₁⟩
  -- An isotropic vector supported on the live variables.
  obtain ⟨y, hy, hyl⟩ : ∃ y : Fin s → κ, ∑ l, α l (d l) * y l ^ p ^ d l = 0 ∧
      ∃ l, IsLive (d l) (α l) ∧ y l ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and] at h
    exact hred ⟨hnorm, fun y hy l hl => by_contra fun h' => h y hy l hl h'⟩
  set c : Fin s → κ := fun l => if IsLive (d l) (α l) then y l else 0 with hcdef
  have hclive : ∀ l, c l ≠ 0 → IsLive (d l) (α l) := by
    intro l hcl
    by_contra h
    exact hcl (by rw [hcdef]; exact ite_eq_right h)
  have hcsum : ∑ l, α l (d l) * c l ^ p ^ d l = 0 := by
    rw [← hy]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : IsLive (d l) (α l)
    · rw [hcdef]
      dsimp only
      rw [ite_eq_left hl]
    · rw [eq_zero_of_not_isLive hl le_rfl, zero_mul, zero_mul]
  obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun l => c l ≠ 0) d (by
    obtain ⟨l, hl, hyl⟩ := hyl
    refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [hcdef]
    dsimp only
    rwa [ite_eq_left hl])
  have hc₀ : c l₀ ≠ 0 := (Finset.mem_filter.mp hl₀).2
  have hD : ∀ l, c l ≠ 0 → d l ≤ d l₀ :=
    fun l hl => hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
  -- Another variable where `c` is not zero.
  obtain ⟨l₂, hl₂, hc₂⟩ : ∃ l, l ≠ l₀ ∧ c l ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    rw [Fintype.sum_eq_single l₀ fun l hl => by
      rw [h l hl, zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]] at hcsum
    exact mul_ne_zero (hnorm l₀ (hclive l₀ hc₀)) (pow_ne_zero _ hc₀) hcsum
  have hstep := reduces_step d α c l₀ hc₀ hD hcsum
  set β : ℕ → κ := fun j => ∑ l, ∑ i ∈ Finset.range (d l + 1),
    if i + (d l₀ - d l) = j then α l i * c l ^ p ^ i else 0 with hβ
  have hβD : β (d l₀) = 0 := by
    rw [hβ]
    dsimp only
    rw [sum_coeff_top d α c (d l₀) hD, hcsum]
  set d₁ := Function.update d l₀ (d l₀ - 1) with hd₁
  set α₁ := Function.update α l₀ β with hα₁
  have hw₁ : weight d₁ α₁ ≤ N := by
    have hlt : weight d₁ α₁ < weight d α := by
      refine Finset.sum_lt_sum (fun l _ => ?_) ⟨l₀, Finset.mem_univ _, ?_⟩
      · by_cases hl : l = l₀
        · subst hl
          rw [hd₁, hα₁, Function.update_self, Function.update_self,
            weightTerm_of_isLive (hclive _ hc₀)]
          by_cases hl' : IsLive (d l - 1) β
          · rw [weightTerm_of_isLive hl']
            omega
          · rw [weightTerm_of_not_isLive hl']
            omega
        · rw [hd₁, hα₁, Function.update_of_ne hl, Function.update_of_ne hl]
      · rw [hd₁, hα₁, Function.update_self, Function.update_self,
          weightTerm_of_isLive (hclive _ hc₀)]
        by_cases hl' : IsLive (d l₀ - 1) β
        · rw [weightTerm_of_isLive hl']
          obtain ⟨j, hj, hβj⟩ := hl'
          rcases Nat.eq_zero_or_pos (d l₀) with h0 | hpos
          · have hj0 : j = 0 := by omega
            rw [hj0, ← h0] at hβj
            exact absurd hβD hβj
          · omega
        · rw [weightTerm_of_not_isLive hl']
          omega
    omega
  have hlive₁ : IsLive (d₁ l₂) (α₁ l₂) := by
    rw [hd₁, hα₁, Function.update_of_ne hl₂, Function.update_of_ne hl₂]
    exact hclive _ hc₂
  obtain ⟨d₂, α₂, hred₂, hreduced, hlive₂⟩ := ih d₁ α₁ hw₁ ⟨l₂, hlive₁⟩
  exact ⟨d₂, α₂, hred₀.trans (hstep.trans hred₂), hreduced, hlive₂⟩

end Diagonal

/-- **The input `AdditiveNormalForm p` holds.** -/
theorem additiveNormalForm {p : ℕ} [Fact p.Prime] : AdditiveNormalForm.{u} p := by
  intro κ _ _ s d α hα
  have hp : p.Prime := Fact.out
  obtain ⟨d₂, α₂, ⟨ψ, ψ', hψ, hF⟩, ⟨-, hred⟩, ⟨l₁, hl₁⟩⟩ :=
    exists_reduces_isReduced (p := p) _ d α le_rfl hα
  classical
  set P : Fin s → Prop := fun l => IsLive (d₂ l) (α₂ l) with hP
  let σ : Fin (Fintype.card {l // P l} + Fintype.card {l // ¬P l}) ≃ Fin s :=
    finSumFinEquiv.symm.trans (((Fintype.equivFin {l // P l}).symm.sumCongr
      (Fintype.equivFin {l // ¬P l}).symm).trans (Equiv.sumCompl P))
  have hσl : ∀ l, P (σ (Fin.castAdd _ l)) := fun l => by
    simp only [σ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.sumCompl_apply_inl]
    exact ((Fintype.equivFin _).symm l).property
  have hσr : ∀ l, ¬P (σ (Fin.natAdd _ l)) := fun l => by
    simp only [σ, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
      Sum.map_inr, Equiv.sumCompl_apply_inr]
    exact ((Fintype.equivFin _).symm l).property
  refine ⟨Fintype.card {l // P l}, Fintype.card {l // ¬P l}, fun i => ψ (σ i),
    fun j => rename σ.symm (ψ' j), fun l => d₂ (σ (Fin.castAdd _ l)),
    fun l => α₂ (σ (Fin.castAdd _ l)),
    Fintype.card_pos_iff.mpr ⟨⟨l₁, hl₁⟩⟩, by simpa using Fintype.card_congr σ, ?_, ?_, ?_, ?_⟩
  · intro y hy
    funext l
    set Y : Fin s → κ := fun j => Fin.addCases y (fun _ => 0) (σ.symm j) with hY
    have hY0 : ∑ j, α₂ j (d₂ j) * Y j ^ p ^ d₂ j = 0 := by
      rw [← Equiv.sum_comp σ, Fin.sum_univ_add]
      simp only [hY, Equiv.symm_apply_apply, Fin.addCases_left, Fin.addCases_right]
      rw [hy, zero_add]
      exact Finset.sum_eq_zero fun l _ => by
        rw [zero_pow (pow_ne_zero _ hp.ne_zero), mul_zero]
    have := hred Y hY0 _ (hσl l)
    simpa [hY] using this
  · intro i
    have h := congrArg (rename σ.symm) (hψ.left (σ i))
    rw [comp_aeval_apply, rename_X, Equiv.symm_apply_apply] at h
    exact h
  · intro j
    rw [aeval_rename]
    have h : ((fun i => ψ (σ i)) ∘ σ.symm) = ψ := by
      funext k
      simp
    rw [h, hψ.right]
  · intro R _ _ y z
    refine ⟨fun i => hψ.additive R y z (σ i), ?_⟩
    have h0 : ∑ l, pPolyEval p (d₂ (σ (Fin.natAdd _ l))) (α₂ (σ (Fin.natAdd _ l)))
        (aeval y (ψ (σ (Fin.natAdd _ l)))) = 0 :=
      Finset.sum_eq_zero fun l _ => pPolyEval_of_not_isLive (hσr l) _
    rw [hF R y, additivePolyEval_eq_sum, additivePolyEval_eq_sum, ← Equiv.sum_comp σ,
      Fin.sum_univ_add, h0, add_zero]

end Wound

end Singularity

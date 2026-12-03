/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1DistanceNegative
import Singularity.Valuation.T1HenselizationDense

/-!
# The Frobenius reduction and the negative distance descent with cut weights

This file is part of the Lean proof of Target T1 (milestone S10). Target T1 is a case of local uniformization in characteristic `p`: a function field of transcendence degree `m + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ m`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`.

The files `Singularity.Valuation.T1DistanceFrobenius` (kernel 10) and `Singularity.Valuation.T1DistanceNegative` (kernel 11) state the dominant index theorem (DI) with an endpoint `ℓ` in the value group: the weight of the index `j` of `f` is `w (f^[j](t)) * ℓ ^ j`. In the irrational case of Case 1 (Volume 9, Theorem 4.4.4), the distance `λ = sup_{b ∈ B} ν(t - b)` is not in `QΓ`, and no such `ℓ` exists. This file states and proves kernels 10 and 11 with cut weights. It uses the lemmas of the two kernel files and does not copy them.

## The cut

Let `S ⊆ L` be the set of the approximation points (the image of the base `B`). The cut is the set of the values `w (t - b)` with `b ∈ S`. The weight of the index `j` at the point `b` is `w (f^[j](t)) * w (t - b) ^ j`, that is `Singularity.endpointWeight w t (w (t - b)) f j`. The valuations are multiplicative, so a large additive weight is a small value.

* `Singularity.CutWeightLT w t S u i u' i'`: the cut weight `u ℓ ^ i` is strictly smaller than the cut weight `u' ℓ ^ i'`. There is `a ∈ S` such that `u * w (t - b₁) ^ i < u' * w (t - b) ^ i'` for all `b₁, b ∈ S` with `w (t - b₁) ≤ w (t - a)`. In additive notation, `β + i λ > β' + i' λ`, and the point `b₁` shows the gap.
* `Singularity.CutWeightLE w t S u i u' i'`: for each `b ∈ S` some `b₁ ∈ S` has `u * w (t - b₁) ^ i ≤ u' * w (t - b) ^ i'`. In additive notation, `β + i λ ≥ β' + i' λ`.
* `Singularity.IsCutDominantAt w t S f J`: for each index `j ≥ 1` with `j ≠ J`, the cut weight of `j` is strictly smaller than the cut weight of `J`. This is condition (D) of the proof of Lemma X: the index `J` is the unique dominant index.
* `Singularity.IsCutLinearlyDominant w t S f`: `IsCutDominantAt w t S f 1`. In additive notation, `M(f) = {1}`.
* `Singularity.IsDistanceCut w t S`: the set `S` is not empty, no value `w (t - b)` is the smallest, and for each `ρ < 1` some `b₁ ∈ S` has `ρ * w (t - b₁) ≤ w (t - b)` for each `b ∈ S`. The last property is the approximation lemma of rank one.
* `Singularity.IsTieFreeCut w t S`: two cut weights `u ℓ ^ i` and `u' ℓ ^ i'` with `u, u' ≠ 0` and `i ≠ i'` are never equal: one is strictly smaller than the other. In additive notation, this is fact (F1) of the irrational case: `β + i λ ≠ β' + i' λ` because `λ ∉ QΓ`.

## Main results

* `Singularity.IsDistanceCut.of_lowerBound`, `Singularity.IsDistanceCut.of_not_isGLB`: an archimedean value group gives the approximation lemma.
* `Singularity.IsDistanceCut.isTieFreeCut`: if the value group is divisible and the cut has no greatest lower bound, then the cut is tie free.
* `Singularity.isDistanceCut_of_comap_eq`, `Singularity.isTieFreeCut_of_comap_eq`: the two properties in the setting of Target T1, from the hypothesis of `Singularity.T1CaseOne.CaseOneIrrational` that the values `w (θ₀ - b)` have no greatest lower bound.
* `Singularity.IsDistanceCut.exists_near_pow_lt`: if `g` is larger than some value of the cut and `j ≥ 2`, then a point `a ∈ S` has `w (t - b₁) ^ j < w (t - b) * g ^ (j - 1)` for all `b ∈ S` and all `b₁` nearer to `t` than `a`.
* `Singularity.isCutLinearlyDominant_reducedForm`: a reduced form `A + ∑_{q ∈ Q} b_q (X - a)^q` at a centre `a` farther from `t` than some point of `S`, with pairwise different values `w (b_q) * w (t - a) ^ q`, has `M = {1}` in the cut form.
* `Singularity.exists_frobeniusReduction_isCutLinearlyDominant`: the Frobenius reduction (kernel 10) with cut weights.
* `Singularity.cutWeightLT_of_descent`, `Singularity.isCutLinearlyDominant_of_negativeDescent`: the negative distance descent (kernel 11) with cut weights, for a tie free cut. It needs no grading and no tie theorem.
* `Singularity.IsCutLinearlyDominant.exists_aeval_mul_pow_lt`: `M(g) = {1}` in the cut form gives the conclusion of `Singularity.T1CaseOne.CaseOneIrrational` for `g`.
* `Singularity.IsCutDominantAt.forall_aeval`, `Singularity.IsCutLinearlyDominant.exists_oddDominant`: the cut form of this file is the cut form of `Singularity.T1CaseOneIrrational.OddDominantRepresentative`, and `M(g) = {1}` gives its first alternative `J = 1`.
* `Singularity.isCutDominantAt_iff`: the cut form of condition (D) for all indices `j ≥ 1` is equivalent to the form for the indices `1 ≤ j ≤ deg f`.

## The proofs

Kernel 10. `Singularity.exists_top_reducedForm` gives the top term `W = w (F'(t)) * g` with `g = w (t - a)`, and `w (F^[j](t)) * g ^ j ≤ W` for `j ≥ 1`. So the weight of `j ≥ 2` at `b₁` is at most `W * w (t - b₁) ^ j / g ^ j`, and the weight of `1` at `b` is `W * w (t - b) / g`. Let `b₀ ∈ S` be nearer to `t` than `a`, and let `ρ = w (t - b₀) / g < 1`. The approximation lemma gives `b₂` with `ρ * w (t - b₂) ≤ w (t - b)` for each `b`. For `b₁` strictly nearer to `t` than `b₀` and `b₂`, `w (t - b₁) ^ j < w (t - b₀) * w (t - b₂) * g ^ (j - 2) ≤ w (t - b) * g ^ (j - 1)`. This is the inequality that the endpoint form gets from `ℓ < g`.

Kernel 11. Let `f₀ = F + ∑_{a ∈ D} (C_a ^ p - C_a)`, let `m = w (F'(t))`, and let `1 < m * w (t - b)` for each `b ∈ S` (the case `μ' < 0` in the cut form). The hypothesis on the components is the cut form of `x ^ p ≤ m` of `Singularity.isLinearlyDominant_of_negativeDescent`. As in the endpoint form, `f₀^[j](t)` is the sum of `F^[j](t)`, of `-C_a^[j](t)` and, for `j = p i`, of `(C_a^[i](t)) ^ p`. Each term has a cut weight strictly smaller than the weight of `1`:

* the term of `F`, because `M(F) = {1}`;
* the terms of `C_a`: the cut is tie free, so otherwise the weight `x` of the term is strictly larger than `m`, and `x ^ p ≤ m` with `1 < m` contradicts the strict separation `Singularity.lt_of_pow_le_of_one_lt`;
* the `p`-th powers: the cut is tie free, so otherwise the weight is strictly larger than `m`, against `x ^ p ≤ m`.

The same argument for the index `1` gives `w (C_a'(t)) < m`, so `w (f₀'(t)) = m`. In the endpoint form a tie between the weight of `j = p i` and `m` is possible, and the proof needs the tie theorem and the grading. In the irrational case a tie is impossible, so the cut form needs neither.

## Use in Case 1

In the irrational case, `Singularity.isDistanceCut_of_comap_eq` and `Singularity.isTieFreeCut_of_comap_eq` give the two properties of the cut of the points of `B` from the hypothesis of `CaseOneIrrational`. Kernel 10 over the radical base `K_E` at a good centre gives `F` with `M(F) = {1}` in the cut form. The bound `1 < m * w (θ₀ - b)` is fact (F2) for `F`. With the component bound `hCw`, kernel 11 gives `M(f^0) = {1}` in the cut form. Then `Singularity.IsCutLinearlyDominant.exists_oddDominant` gives the first alternative `J = 1` of `Singularity.T1CaseOneIrrational.OddDominantRepresentative` for `f^0`, and `Singularity.IsCutLinearlyDominant.exists_aeval_mul_pow_lt` gives the conclusion of `CaseOneIrrational` for `f^0` directly.

## What is not proved

* The good centre (Definition 4.3.10 of the handbook): the hypothesis that the values `w (b_q) * w (t - a) ^ q` are pairwise different is an input of kernel 10, as in `Singularity.exists_frobeniusReduction_isLinearlyDominant`.
* The component bound `hCw` of kernel 11 (Corollary 4.3.11 (5) of the handbook) and the bound `1 < m * w (t - b)` (fact (F2) over `K_E`) are inputs.
* `Singularity.T1CaseOne.CaseOneIrrational` is not proved here.
* Target T1 is not proved here. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.3 (Lemma 4.3.9, Definition 4.3.10, Corollary 4.3.11) and Section 4.4 (Theorem 4.4.4, the proof, Case 1, and the paragraph after Example 4.4.14).
-/

open Finset Polynomial

namespace Singularity

section Cut

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀)
  (t : L) (S : Set L)

/-- **A strict comparison of two cut weights.** There is `a ∈ S` such that `u * w (t - b₁) ^ i < u' * w (t - b) ^ i'` for all `b₁, b ∈ S` with `w (t - b₁) ≤ w (t - a)`. In additive notation, with the distance `λ = sup_{b ∈ S} ν(t - b)`, this is `β + i λ > β' + i' λ`. -/
def CutWeightLT (u : Γ₀) (i : ℕ) (u' : Γ₀) (i' : ℕ) : Prop :=
  ∃ a ∈ S, ∀ b₁ ∈ S, w (t - b₁) ≤ w (t - a) → ∀ b ∈ S,
    u * w (t - b₁) ^ i < u' * w (t - b) ^ i'

/-- **A weak comparison of two cut weights.** For each `b ∈ S` some `b₁ ∈ S` has `u * w (t - b₁) ^ i ≤ u' * w (t - b) ^ i'`. In additive notation, this is `β + i λ ≥ β' + i' λ`. -/
def CutWeightLE (u : Γ₀) (i : ℕ) (u' : Γ₀) (i' : ℕ) : Prop :=
  ∀ b ∈ S, ∃ b₁ ∈ S, u * w (t - b₁) ^ i ≤ u' * w (t - b) ^ i'

/-- **The unique dominant index in the cut form.** For each index `j ≥ 1` with `j ≠ J`, the cut weight of `j` is strictly smaller than the cut weight of `J`. This is condition (D) of the proof of Lemma X: for each `j ≠ J` some `a ∈ S` has `β_j w (t - b₁) ^ j < β_J w (t - b) ^ J` for all `b₁, b ∈ S` with `b₁` nearer to `t` than `a`. -/
def IsCutDominantAt (f : L[X]) (J : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j ≠ J →
    CutWeightLT w t S (w ((hasseDeriv j f).eval t)) j (w ((hasseDeriv J f).eval t)) J

/-- **Strict linear dominance in the cut form.** The index `1` is the unique dominant index. In additive notation, `M(f) = {1}`. -/
def IsCutLinearlyDominant (f : L[X]) : Prop :=
  IsCutDominantAt w t S f 1

/-- **A cut of distance type.** The set `S` is not empty, no value `w (t - b)` with `b ∈ S` is the smallest, and for each `ρ < 1` some `b₁ ∈ S` has `ρ * w (t - b₁) ≤ w (t - b)` for each `b ∈ S`. In Target T1, `S` is the image of the base `B`, and the last property is the approximation lemma of rank one. -/
structure IsDistanceCut : Prop where
  /-- The set of the approximation points is not empty. -/
  nonempty : S.Nonempty
  /-- No value `w (t - b)` is the smallest. -/
  exists_lt : ∀ b₀ ∈ S, ∃ b ∈ S, w (t - b) < w (t - b₀)
  /-- The approximation lemma. -/
  exists_mul_le : ∀ ρ : Γ₀, ρ < 1 → ∃ b₁ ∈ S, ∀ b ∈ S, ρ * w (t - b₁) ≤ w (t - b)

/-- **A tie free cut.** Two cut weights `u ℓ ^ i` and `u' ℓ ^ i'` with `u, u' ≠ 0` and `i ≠ i'` are not equal: one is strictly smaller than the other. In additive notation, `β + i λ ≠ β' + i' λ`. This holds when `λ ∉ QΓ` (fact (F1) of the irrational case). -/
def IsTieFreeCut : Prop :=
  ∀ u u' : Γ₀, u ≠ 0 → u' ≠ 0 → ∀ i i' : ℕ, i ≠ i' →
    CutWeightLT w t S u i u' i' ∨ CutWeightLT w t S u' i' u i

variable {w t S}

/-- No value `w (t - b)` of a cut of distance type is `0`. -/
theorem IsDistanceCut.ne_zero (hcut : IsDistanceCut w t S) {b : L} (hb : b ∈ S) :
    w (t - b) ≠ 0 := by
  obtain ⟨b', -, hlt⟩ := hcut.exists_lt b hb
  exact (zero_le.trans_lt hlt).ne'

/-- Of two points of `S`, one is at least as near to `t` as both. -/
theorem exists_mem_le_le (w : Valuation L Γ₀) (t : L) {a₁ a₂ : L} (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S) :
    ∃ a ∈ S, w (t - a) ≤ w (t - a₁) ∧ w (t - a) ≤ w (t - a₂) := by
  rcases le_total (w (t - a₁)) (w (t - a₂)) with h | h
  · exact ⟨a₁, ha₁, le_rfl, h⟩
  · exact ⟨a₂, ha₂, h, le_rfl⟩

/-- A strict comparison stays true for a smaller left side. -/
theorem CutWeightLT.mono {u v u' : Γ₀} {i i' : ℕ} (h : CutWeightLT w t S u i u' i') (hv : v ≤ u) :
    CutWeightLT w t S v i u' i' := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun b₁ hb₁ hle b hb => (mul_le_mul' hv le_rfl).trans_lt (h b₁ hb₁ hle b hb)⟩

/-- The zero weight is strictly smaller than a weight that is positive at each point. -/
theorem cutWeightLT_zero (hS : S.Nonempty) {u' : Γ₀} {i i' : ℕ}
    (hpos : ∀ b ∈ S, 0 < u' * w (t - b) ^ i') : CutWeightLT w t S 0 i u' i' := by
  obtain ⟨a, ha⟩ := hS
  exact ⟨a, ha, fun b₁ _ _ b hb => by rw [zero_mul]; exact hpos b hb⟩

/-- If two weights are strictly smaller than a third one, their maximum is strictly smaller. -/
theorem CutWeightLT.max {u v u' : Γ₀} {i i' : ℕ} (hu : CutWeightLT w t S u i u' i')
    (hv : CutWeightLT w t S v i u' i') : CutWeightLT w t S (max u v) i u' i' := by
  obtain ⟨a₁, ha₁, h₁⟩ := hu
  obtain ⟨a₂, ha₂, h₂⟩ := hv
  obtain ⟨a, ha, hle₁, hle₂⟩ := exists_mem_le_le w t ha₁ ha₂
  refine ⟨a, ha, fun b₁ hb₁ hle b hb => ?_⟩
  rcases le_total u v with huv | huv
  · rw [max_eq_right huv]
    exact h₂ b₁ hb₁ (hle.trans hle₂) b hb
  · rw [max_eq_left huv]
    exact h₁ b₁ hb₁ (hle.trans hle₁) b hb

/-- **The weight of a sum.** If each term of a finite sum has a weight strictly smaller than `u' ℓ ^ i'`, then the sum has. -/
theorem cutWeightLT_valuation_sum {ι : Type*} (hS : S.Nonempty) {u' : Γ₀} {i i' : ℕ}
    (hpos : ∀ b ∈ S, 0 < u' * w (t - b) ^ i') (s : Finset ι) (x : ι → L)
    (h : ∀ k ∈ s, CutWeightLT w t S (w (x k)) i u' i') :
    CutWeightLT w t S (w (∑ k ∈ s, x k)) i u' i' := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, map_zero]; exact cutWeightLT_zero hS hpos
  | insert k s hk ih =>
    rw [sum_insert hk]
    exact ((h k (mem_insert_self k s)).max (ih fun j hj => h j (mem_insert_of_mem hj))).mono
      (Valuation.map_add w _ _)

/-- A strict comparison excludes the weak comparison in the other direction. -/
theorem CutWeightLT.not_cutWeightLE {u u' : Γ₀} {i i' : ℕ} (h : CutWeightLT w t S u i u' i') :
    ¬ CutWeightLE w t S u' i' u i := by
  intro hle
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b₁, hb₁, h₁⟩ := hle a ha
  exact absurd (h a ha le_rfl b₁ hb₁) (not_lt.2 h₁)

end Cut

section Approximation

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation L Γ₀}
  {t : L} {S : Set L}

/-- **The approximation lemma** (rank one). Let the value group be archimedean, let `y ≠ 0` be a lower bound of the values `w (t - b)` with `b ∈ S`, and let none of them be the smallest. Then the cut is of distance type. For `ρ < 1`, if no `b₁` has `ρ * w (t - b₁) ≤ w (t - b)` for each `b`, then there are points `b` with `w (t - b) ≤ ρ ^ n * w (t - b₀)` for each `n`, and this contradicts the lower bound `y`. -/
theorem IsDistanceCut.of_lowerBound (harch : ∀ ρ x : Γ₀, ρ < 1 → x ≠ 0 → ∃ n : ℕ, ρ ^ n < x)
    (hne : S.Nonempty) {y : Γ₀} (hy : y ≠ 0) (hlow : ∀ b ∈ S, y ≤ w (t - b))
    (hmin : ∀ b₀ ∈ S, ∃ b ∈ S, w (t - b) < w (t - b₀)) : IsDistanceCut w t S := by
  refine ⟨hne, hmin, fun ρ hρ => ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨b₀, hb₀⟩ := hne
  have hiter : ∀ n : ℕ, ∃ b ∈ S, w (t - b) ≤ ρ ^ n * w (t - b₀) := by
    intro n
    induction n with
    | zero => exact ⟨b₀, hb₀, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
      obtain ⟨b, hb, hbn⟩ := ih
      obtain ⟨b', hb', hlt⟩ := hno b hb
      refine ⟨b', hb', hlt.le.trans ?_⟩
      rw [pow_succ, mul_comm (ρ ^ n) ρ, mul_assoc]
      exact mul_le_mul' le_rfl hbn
  have h0 : w (t - b₀) ≠ 0 := (zero_lt_iff.2 hy).trans_le (hlow b₀ hb₀) |>.ne'
  obtain ⟨n, hn⟩ := harch ρ (y * (w (t - b₀))⁻¹) hρ (mul_ne_zero hy (inv_ne_zero h0))
  rw [lt_mul_inv_iff₀ (zero_lt_iff.2 h0)] at hn
  obtain ⟨b, hb, hbn⟩ := hiter n
  exact absurd ((hlow b hb).trans hbn) (not_le.2 hn)

/-- **The approximation lemma without a greatest lower bound.** Let the value group be archimedean, let `S` be not empty, and let the values `w (t - b)` with `b ∈ S` have no greatest lower bound. Then the cut is of distance type. The bound `0` is not the greatest lower bound, so some `y ≠ 0` is a lower bound, and a smallest value would be the greatest lower bound. -/
theorem IsDistanceCut.of_not_isGLB (harch : ∀ ρ x : Γ₀, ρ < 1 → x ≠ 0 → ∃ n : ℕ, ρ ^ n < x)
    (hne : S.Nonempty) (hglb : ∀ ℓ : Γ₀, ¬ IsGLB ((fun b => w (t - b)) '' S) ℓ) :
    IsDistanceCut w t S := by
  obtain ⟨y, hy, hlow⟩ : ∃ y : Γ₀, y ≠ 0 ∧ ∀ b ∈ S, y ≤ w (t - b) := by
    by_contra hno
    push Not at hno
    refine hglb 0 ⟨?_, fun y hy => ?_⟩
    · rintro _ ⟨b, -, rfl⟩
      exact zero_le
    · by_contra hy0
      push Not at hy0
      obtain ⟨b, hb, hlt⟩ := hno y hy0.ne'
      exact absurd (hy ⟨b, hb, rfl⟩) (not_le.2 hlt)
  refine IsDistanceCut.of_lowerBound harch hne hy hlow fun b₀ hb₀ => ?_
  by_contra hno
  push Not at hno
  exact hglb _ (IsLeast.isGLB ⟨⟨b₀, hb₀, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hno b hb⟩)

/-- **A uniform gap near `t`.** Let the cut be of distance type, let `g` be larger than some value `w (t - b₀)`, and let `j ≥ 2`. Then some `a ∈ S` has `w (t - b₁) ^ j < w (t - b) * g ^ (j - 1)` for all `b ∈ S` and all `b₁ ∈ S` with `w (t - b₁) ≤ w (t - a)`. In additive notation, with `γ = ν(t - a₀) < λ`, the point `b₁` has `j ν(t - b₁) > λ + (j - 1) γ`. -/
theorem IsDistanceCut.exists_near_pow_lt (hcut : IsDistanceCut w t S) {g : Γ₀}
    (hg : ∃ b₀ ∈ S, w (t - b₀) < g) {j : ℕ} (hj : 2 ≤ j) :
    ∃ a ∈ S, ∀ b₁ ∈ S, w (t - b₁) ≤ w (t - a) → ∀ b ∈ S,
      w (t - b₁) ^ j < w (t - b) * g ^ (j - 1) := by
  obtain ⟨b₀, hb₀, hb₀g⟩ := hg
  have hg0 : g ≠ 0 := (zero_le.trans_lt hb₀g).ne'
  have hρ : w (t - b₀) * g⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (zero_lt_iff.2 hg0), one_mul]
    exact hb₀g
  obtain ⟨b₂, hb₂, hρb⟩ := hcut.exists_mul_le _ hρ
  obtain ⟨e, he, he₀, he₂⟩ := exists_mem_le_le w t hb₀ hb₂
  obtain ⟨a, ha, hae⟩ := hcut.exists_lt e he
  refine ⟨a, ha, fun b₁ _ hle b hb => ?_⟩
  have h₀ : w (t - b₁) < w (t - b₀) := hle.trans_lt (hae.trans_le he₀)
  have h₂ : w (t - b₁) < w (t - b₂) := hle.trans_lt (hae.trans_le he₂)
  have h1g : w (t - b₁) ≤ g := (h₀.trans hb₀g).le
  have hsq : w (t - b₁) * w (t - b₁) < w (t - b₀) * w (t - b₂) :=
    calc w (t - b₁) * w (t - b₁) ≤ w (t - b₁) * w (t - b₂) := mul_le_mul' le_rfl h₂.le
      _ < w (t - b₀) * w (t - b₂) :=
        mul_lt_mul_of_pos_right h₀ (zero_le.trans_lt h₂)
  have hj1 : j - 1 = (j - 2) + 1 := by omega
  calc w (t - b₁) ^ j = w (t - b₁) ^ (j - 2) * (w (t - b₁) * w (t - b₁)) := by
        rw [← pow_two, ← pow_add, Nat.sub_add_cancel hj]
    _ ≤ g ^ (j - 2) * (w (t - b₁) * w (t - b₁)) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le h1g _) le_rfl
    _ < g ^ (j - 2) * (w (t - b₀) * w (t - b₂)) :=
        mul_lt_mul_of_pos_left hsq (zero_lt_iff.2 (pow_ne_zero _ hg0))
    _ = w (t - b₀) * g⁻¹ * w (t - b₂) * g ^ (j - 1) := by
        rw [hj1, pow_succ, show w (t - b₀) * g⁻¹ * w (t - b₂) * (g ^ (j - 2) * g) =
          g ^ (j - 2) * (w (t - b₀) * w (t - b₂)) * (g⁻¹ * g) by ac_rfl, inv_mul_cancel₀ hg0,
          mul_one]
    _ ≤ w (t - b) * g ^ (j - 1) := mul_le_mul' (hρb b hb) le_rfl

/-- **A uniform gap with a factor.** Let the cut be of distance type, let the value group have `k`-th roots, and let `δ < 1`. Then some `a ∈ S` has `δ * w (t - b₁) ^ k < w (t - b) ^ k` for all `b ∈ S` and all `b₁ ∈ S` with `w (t - b₁) ≤ w (t - a)`. The proof takes a `k`-th root `σ` of `δ` and applies the approximation lemma to `σ`. -/
theorem IsDistanceCut.exists_near_mul_pow_lt (hcut : IsDistanceCut w t S)
    (hroot : ∀ (x : Γ₀) (n : ℕ), n ≠ 0 → ∃ y : Γ₀, y ^ n = x) {δ : Γ₀} (hδ : δ < 1) (k : ℕ) :
    ∃ a ∈ S, ∀ b₁ ∈ S, w (t - b₁) ≤ w (t - a) → ∀ b ∈ S, δ * w (t - b₁) ^ k < w (t - b) ^ k := by
  obtain ⟨a₀, ha₀⟩ := hcut.nonempty
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨a₀, ha₀, fun b₁ _ _ b _ => by rw [pow_zero, pow_zero, mul_one]; exact hδ⟩
  by_cases hδ0 : δ = 0
  · refine ⟨a₀, ha₀, fun b₁ _ _ b hb => ?_⟩
    rw [hδ0, zero_mul]
    exact zero_lt_iff.2 (pow_ne_zero k (hcut.ne_zero hb))
  obtain ⟨σ, hσ⟩ := hroot δ k hk.ne'
  have hσ0 : σ ≠ 0 := by
    rintro rfl
    exact hδ0 (by rw [← hσ, zero_pow hk.ne'])
  have hσ1 : σ < 1 := by
    by_contra h
    push Not at h
    exact absurd (hσ ▸ one_le_pow₀ h) (not_le.2 hδ)
  obtain ⟨c, hc, hσc⟩ := hcut.exists_mul_le σ hσ1
  obtain ⟨a, ha, hac⟩ := hcut.exists_lt c hc
  refine ⟨a, ha, fun b₁ _ hle b hb => ?_⟩
  have h1 : σ * w (t - b₁) < σ * w (t - c) :=
    mul_lt_mul_of_pos_left (hle.trans_lt hac) (zero_lt_iff.2 hσ0)
  calc δ * w (t - b₁) ^ k = (σ * w (t - b₁)) ^ k := by rw [mul_pow, hσ]
    _ < (σ * w (t - c)) ^ k := pow_lt_pow_left₀ h1 zero_le hk.ne'
    _ ≤ w (t - b) ^ k := pow_le_pow_left₀ zero_le (hσc b hb) k

/-- **No tie in one order.** Let the cut be of distance type, let the value group have roots, let the values `w (t - b)` have no greatest lower bound, and let `i' < i` and `u, u' ≠ 0`. Then one of the cut weights `u ℓ ^ i` and `u' ℓ ^ i'` is strictly smaller than the other. Let `ρ ^ (i - i') = u' / u`. If some `w (t - b₀)` is smaller than `ρ`, then `u ℓ ^ i` is smaller. Otherwise `ρ` is a lower bound, it is not the greatest one, and `u' ℓ ^ i'` is smaller. -/
theorem IsDistanceCut.cutWeightLT_or_of_lt (hcut : IsDistanceCut w t S)
    (hroot : ∀ (x : Γ₀) (n : ℕ), n ≠ 0 → ∃ y : Γ₀, y ^ n = x)
    (hglb : ∀ ℓ : Γ₀, ¬ IsGLB ((fun b => w (t - b)) '' S) ℓ) {u u' : Γ₀} (hu : u ≠ 0)
    (hu' : u' ≠ 0) {i i' : ℕ} (hii : i' < i) :
    CutWeightLT w t S u i u' i' ∨ CutWeightLT w t S u' i' u i := by
  obtain ⟨n, rfl⟩ : ∃ n, i = i' + n := ⟨i - i', by omega⟩
  have hn : n ≠ 0 := by omega
  have hpu : 0 < u := zero_lt_iff.2 hu
  have hpu' : 0 < u' := zero_lt_iff.2 hu'
  obtain ⟨ρ, hρ⟩ := hroot (u' * u⁻¹) n hn
  have huρ : u * ρ ^ n = u' := by rw [hρ, mul_comm u', ← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  by_cases hlow : ∀ b ∈ S, ρ ≤ w (t - b)
  · -- `ρ` is a lower bound but not the greatest one.
    obtain ⟨x, hx, hρx⟩ : ∃ x ∈ lowerBounds ((fun b => w (t - b)) '' S), ρ < x := by
      by_contra hno
      push Not at hno
      exact hglb ρ ⟨by rintro _ ⟨b, hb, rfl⟩; exact hlow b hb, fun x hx => hno x hx⟩
    have hux : u' < u * x ^ n := by
      rw [← huρ]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hρx zero_le hn) hpu
    have hux0 : u * x ^ n ≠ 0 := (zero_le.trans_lt hux).ne'
    have hδ : u' * (u * x ^ n)⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (zero_lt_iff.2 hux0), one_mul]
      exact hux
    obtain ⟨a, ha, h⟩ := hcut.exists_near_mul_pow_lt hroot hδ i'
    refine Or.inr ⟨a, ha, fun b₁ hb₁ hle b hb => ?_⟩
    have hxb : x ≤ w (t - b) := hx ⟨b, hb, rfl⟩
    calc u' * w (t - b₁) ^ i' = u * x ^ n * (u' * (u * x ^ n)⁻¹ * w (t - b₁) ^ i') := by
          rw [← mul_assoc, ← mul_assoc, mul_comm (u * x ^ n) u', mul_assoc u',
            mul_inv_cancel₀ hux0, mul_one]
      _ < u * x ^ n * w (t - b) ^ i' :=
          mul_lt_mul_of_pos_left (h b₁ hb₁ hle b hb) (zero_lt_iff.2 hux0)
      _ ≤ u * w (t - b) ^ n * w (t - b) ^ i' :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hxb n)) le_rfl
      _ = u * w (t - b) ^ (i' + n) := by rw [mul_assoc, ← pow_add, add_comm n i']
  · -- Some value is smaller than `ρ`.
    push Not at hlow
    obtain ⟨b₀, hb₀, hb₀ρ⟩ := hlow
    have hub : u * w (t - b₀) ^ n < u' := by
      rw [← huρ]
      exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hb₀ρ zero_le hn) hpu
    have hδ : u * w (t - b₀) ^ n * u'⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ hpu', one_mul]
      exact hub
    obtain ⟨a₁, ha₁, h⟩ := hcut.exists_near_mul_pow_lt hroot hδ i'
    obtain ⟨a, ha, hle₁, hle₀⟩ := exists_mem_le_le w t ha₁ hb₀
    refine Or.inl ⟨a, ha, fun b₁ hb₁ hle b hb => ?_⟩
    calc u * w (t - b₁) ^ (i' + n) = u * w (t - b₁) ^ n * w (t - b₁) ^ i' := by
          rw [mul_assoc, ← pow_add, add_comm n i']
      _ ≤ u * w (t - b₀) ^ n * w (t - b₁) ^ i' :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (hle.trans hle₀) n)) le_rfl
      _ = u' * (u * w (t - b₀) ^ n * u'⁻¹ * w (t - b₁) ^ i') := by
          rw [← mul_assoc, ← mul_assoc, mul_comm u' (u * w (t - b₀) ^ n), mul_assoc _ u',
            mul_inv_cancel₀ hu', mul_one]
      _ < u' * w (t - b) ^ i' := mul_lt_mul_of_pos_left (h b₁ hb₁ (hle.trans hle₁) b hb) hpu'

/-- **The cut is tie free** (fact (F1)). Let the cut be of distance type, let the value group have roots, and let the values `w (t - b)` with `b ∈ S` have no greatest lower bound. Then the cut is tie free. In additive notation, `λ ∉ QΓ`, so `β + i λ ≠ β' + i' λ` for `i ≠ i'`. -/
theorem IsDistanceCut.isTieFreeCut (hcut : IsDistanceCut w t S)
    (hroot : ∀ (x : Γ₀) (n : ℕ), n ≠ 0 → ∃ y : Γ₀, y ^ n = x)
    (hglb : ∀ ℓ : Γ₀, ¬ IsGLB ((fun b => w (t - b)) '' S) ℓ) : IsTieFreeCut w t S := by
  intro u u' hu hu' i i' hii
  rcases lt_or_gt_of_ne hii with h | h
  · exact (hcut.cutWeightLT_or_of_lt hroot hglb hu' hu h).symm
  · exact hcut.cutWeightLT_or_of_lt hroot hglb hu hu' h

end Approximation

section T1

variable {K Ω F : Type*} [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] [Field F]
  [Algebra F Ω] {V : ValuationSubring K} {W : ValuationSubring Ω}

omit [Algebra.IsAlgebraic K Ω] in
/-- The values `w (t - b)` with `b` in the image of `F` are the values `w (t - algebraMap F Ω b)` with `b ∈ F`. -/
theorem image_valuation_sub_range (t : Ω) :
    (fun b => W.valuation (t - b)) '' Set.range (algebraMap F Ω) =
      Set.range fun b : F => W.valuation (t - algebraMap F Ω b) := by
  rw [← Set.range_comp]
  rfl

/-- **The cut in the setting of Target T1.** Let `Ω/K` be algebraic, let `W ∩ K = V` with `V` of dimension 1, and let the values `w (t - b)` with `b ∈ F` have no greatest lower bound. Then the cut of the image of `F` is of distance type. In Target T1, the hypotheses `hW` and `hV` are `hS.comap_eq` and `hS.data.ringKrullDim_eq` for `hS : IsT1Setting r k K Ω V W`, and `F` is the base `B`. -/
theorem isDistanceCut_of_comap_eq (hW : W.comap (algebraMap K Ω) = V) (hV : ringKrullDim V = 1)
    {t : Ω} (hglb : ∀ ℓ : W.ValueGroup,
      ¬ IsGLB (Set.range fun b : F => W.valuation (t - algebraMap F Ω b)) ℓ) :
    IsDistanceCut W.valuation t (Set.range (algebraMap F Ω)) := by
  refine IsDistanceCut.of_not_isGLB (fun ρ x hρ hx => ?_) (Set.range_nonempty _)
    (by rw [image_valuation_sub_range]; exact hglb)
  obtain ⟨e, rfl⟩ := W.valuation_surjective ρ
  obtain ⟨y, rfl⟩ := W.valuation_surjective x
  exact exists_valuation_pow_lt_of_comap_eq hW hV hρ ((W.valuation.ne_zero_iff).1 hx)

/-- **The cut of Target T1 is tie free** (fact (F1)). With the hypotheses of `isDistanceCut_of_comap_eq` and `Ω` algebraically closed, the cut of the image of `F` is tie free. -/
theorem isTieFreeCut_of_comap_eq [IsAlgClosed Ω] (hW : W.comap (algebraMap K Ω) = V)
    (hV : ringKrullDim V = 1) {t : Ω} (hglb : ∀ ℓ : W.ValueGroup,
      ¬ IsGLB (Set.range fun b : F => W.valuation (t - algebraMap F Ω b)) ℓ) :
    IsTieFreeCut W.valuation t (Set.range (algebraMap F Ω)) := by
  refine (isDistanceCut_of_comap_eq hW hV hglb).isTieFreeCut (fun x n hn => ?_)
    (by rw [image_valuation_sub_range]; exact hglb)
  obtain ⟨u, rfl⟩ := W.valuation_surjective x
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq u (Nat.pos_of_ne_zero hn)
  exact ⟨W.valuation y, by rw [← map_pow, hy]⟩

end T1

section Reduced

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation L Γ₀}
  {t : L} {S : Set L}

/-- **A reduced form is linearly dominant in the cut form.** Let `F = A + ∑_{q ∈ Q} b_q (X - a)^q` with `1 ≤ q` and `p ∤ q` for `q ∈ Q`, and let some `b_q` be nonzero. Let the nonzero values `w (b_q) * w (t - a) ^ q` be pairwise different, and let the centre `a` be farther from `t` than some point of `S`. Then `M(F) = {1}` in the cut form. This is `Singularity.isLinearlyDominant_reducedForm` with the cut in place of the endpoint `ℓ`. -/
theorem isCutLinearlyDominant_reducedForm (hcut : IsDistanceCut w t S) {p : ℕ} [Fact p.Prime]
    [CharP L p] (A : L) {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 1 ≤ q ∧ ¬ p ∣ q) (b : ℕ → L) (a : L)
    (ha : ∃ c ∈ S, w (t - c) < w (t - a)) (hne : ∃ q ∈ Q, b q ≠ 0)
    (hdist : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → b q ≠ 0 → b q' ≠ 0 →
      w (b q) * w (t - a) ^ q ≠ w (b q') * w (t - a) ^ q') :
    IsCutLinearlyDominant w t S (C A + ∑ q ∈ Q, C (b q) * (X - C a) ^ q) := by
  set F := C A + ∑ q ∈ Q, C (b q) * (X - C a) ^ q with hF
  set g := w (t - a) with hg
  have hg0 : g ≠ 0 := by
    obtain ⟨c, -, hc⟩ := ha
    exact (zero_le.trans_lt hc).ne'
  obtain ⟨q₀, _, hb₀, h1, hjle⟩ := exists_top_reducedForm w A hQ b a t hg0 hne hdist
  rw [← hF, ← hg] at h1 hjle
  set d := w ((hasseDeriv 1 F).eval t) with hd
  have hW0 : w (b q₀) * g ^ q₀ ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff w).2 hb₀) (pow_ne_zero _ hg0)
  have hdg0 : d * g ≠ 0 := by rw [h1]; exact hW0
  intro j hj1 hj
  have hj2 : 2 ≤ j := by omega
  obtain ⟨a', ha', hnear⟩ := hcut.exists_near_pow_lt ha hj2
  refine ⟨a', ha', fun b₁ hb₁ hle c hc => ?_⟩
  have hgj : g ^ j = g * g ^ (j - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have key : w ((hasseDeriv j F).eval t) * w (t - b₁) ^ j * g ^ j <
      d * w (t - c) ^ 1 * g ^ j :=
    calc w ((hasseDeriv j F).eval t) * w (t - b₁) ^ j * g ^ j
        = (w ((hasseDeriv j F).eval t) * g ^ j) * w (t - b₁) ^ j := mul_right_comm _ _ _
      _ ≤ (w (b q₀) * g ^ q₀) * w (t - b₁) ^ j := mul_le_mul' (hjle j (by omega)) le_rfl
      _ = d * g * w (t - b₁) ^ j := by rw [h1]
      _ < d * g * (w (t - c) * g ^ (j - 1)) :=
          mul_lt_mul_of_pos_left (hnear b₁ hb₁ hle c hc) (zero_lt_iff.2 hdg0)
      _ = d * w (t - c) ^ 1 * g ^ j := by
          rw [hgj, pow_one]
          ac_rfl
  exact lt_of_mul_lt_mul_right' key

end Reduced

section Reduction

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  {w : Valuation L Γ₀} {t : L} {S : Set L} {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]

/-- **The Frobenius reduction with cut weights (kernel 10).** Let `f ∈ K[X]`, `a ∈ K` and `t ∈ L`, and let `s` be a family of iterated `p`-th roots in `K` of the Taylor coefficients of `f` at `a`. Let `b_n = frobeniusReducedCoeff p f s n`, let some `b_n` be nonzero, and let the nonzero values `w (b_n) * w (t - a) ^ n` be pairwise different (a good centre). Let the cut of `S` be of distance type, and let the centre `a` be farther from `t` than some point of `S`. Then there is `r ∈ K[X]` such that `F = f - (r ^ p - r)` has `M(F) = {1}` in the cut form. This is `Singularity.exists_frobeniusReduction_isLinearlyDominant` with the cut in place of the endpoint `ℓ`. -/
theorem exists_frobeniusReduction_isCutLinearlyDominant (hcut : IsDistanceCut w t S) (f : K[X])
    (a : K) (s : ℕ → ℕ → K) (hs0 : ∀ k ∈ Icc 1 f.natDegree, s k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s k (i + 1) ^ p = s k i)
    (ha : ∃ c ∈ S, w (t - c) < w (t - algebraMap K L a))
    (hne : ∃ n ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      frobeniusReducedCoeff p f s n ≠ 0)
    (hdist : ∀ n ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      ∀ n' ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k), n ≠ n' →
      frobeniusReducedCoeff p f s n ≠ 0 → frobeniusReducedCoeff p f s n' ≠ 0 →
      w (algebraMap K L (frobeniusReducedCoeff p f s n)) * w (t - algebraMap K L a) ^ n ≠
        w (algebraMap K L (frobeniusReducedCoeff p f s n')) * w (t - algebraMap K L a) ^ n') :
    ∃ r : K[X], IsCutLinearlyDominant w t S ((f - (r ^ p - r)).map (algebraMap K L)) := by
  obtain ⟨hndvd, r, hr⟩ := exists_artinSchreier_reducedForm_fiberwise f a s hs0 hs
  refine ⟨r, ?_⟩
  set Q := (Icc 1 f.natDegree).image (fun k => ordCompl[p] k) with hQdef
  have hQ : ∀ q ∈ Q, 1 ≤ q ∧ ¬ p ∣ q := by
    intro q hq
    refine ⟨?_, hndvd q hq⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    exact Nat.ordCompl_pos p (by have := (mem_Icc.mp hk).1; omega)
  have hmap : (f - (r ^ p - r)).map (algebraMap K L) =
      C (algebraMap K L (f.eval a)) +
        ∑ q ∈ Q, C (algebraMap K L (frobeniusReducedCoeff p f s q)) *
          (X - C (algebraMap K L a)) ^ q := by
    rw [hr]
    simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, map_C, map_X, frobeniusReducedCoeff]
  rw [hmap]
  have hinj : ∀ c : K, algebraMap K L c ≠ 0 ↔ c ≠ 0 := fun c =>
    not_congr (map_eq_zero_iff _ (algebraMap K L).injective)
  refine isCutLinearlyDominant_reducedForm hcut _ hQ _ _ ha ?_ ?_
  · obtain ⟨n, hn, hn0⟩ := hne
    exact ⟨n, hn, (hinj _).2 hn0⟩
  · intro q hq q' hq' hqq' hb hb'
    exact hdist q hq q' hq' hqq' ((hinj _).1 hb) ((hinj _).1 hb')

end Reduction

section Descent

variable {L Γ₀ G : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation L Γ₀}
  {t : L} {S : Set L} {p : ℕ}

/-- **A component term against the index `1`.** Let `1 < c * w (t - b)` for each `b ∈ S`, let the cut weight `(u ℓ ^ j) ^ p` be at most `c ℓ` (`hle`), and let `p ≥ 2` and `j ≠ 1`. If the cut is tie free, then the cut weight `u ℓ ^ j` is strictly smaller than `c ℓ`. In additive notation, `p (β + j λ) ≥ μ'` and `μ' < 0` give `β + j λ > μ'`. -/
theorem cutWeightLT_of_cutWeightLE_pow (hS : S.Nonempty) (htf : IsTieFreeCut w t S)
    (hp : 2 ≤ p) {u c : Γ₀} (hN : ∀ b ∈ S, 1 < c * w (t - b) ^ 1) {j : ℕ} (hj : j ≠ 1)
    (hle : CutWeightLE w t S (u ^ p) (p * j) c 1) : CutWeightLT w t S u j c 1 := by
  have hpos : ∀ b ∈ S, 0 < c * w (t - b) ^ 1 := fun b hb => zero_lt_one.trans (hN b hb)
  by_cases hu : u = 0
  · rw [hu]
    exact cutWeightLT_zero hS hpos
  have hc : c ≠ 0 := by
    obtain ⟨b, hb⟩ := hS
    exact left_ne_zero_of_mul (hpos b hb).ne'
  refine (htf u c hu hc j 1 hj).resolve_right fun ⟨a, ha, h⟩ => ?_
  obtain ⟨b₁, hb₁, h₁⟩ := hle a ha
  have hm := h a ha le_rfl b₁ hb₁
  have hx : (u * w (t - b₁) ^ j) ^ p ≤ c * w (t - a) ^ 1 := by
    rwa [mul_pow, ← pow_mul, mul_comm j p]
  exact absurd hm (not_lt.2 (lt_of_pow_le_of_one_lt hp (hN a ha) hx).le)

/-- **A `p`-th power term against the index `1`.** Let the cut weight `u ^ p ℓ ^ (p i)` be at most `c ℓ` (`hle`), with `p i ≠ 1`, and let `c * w (t - b)` be positive for each `b ∈ S`. If the cut is tie free, then it is strictly smaller. -/
theorem cutWeightLT_pow_of_cutWeightLE (hS : S.Nonempty) (htf : IsTieFreeCut w t S)
    {u c : Γ₀} (hpos : ∀ b ∈ S, 0 < c * w (t - b) ^ 1) {i : ℕ} (hpi : p * i ≠ 1) (hp : p ≠ 0)
    (hle : CutWeightLE w t S (u ^ p) (p * i) c 1) : CutWeightLT w t S (u ^ p) (p * i) c 1 := by
  by_cases hu : u = 0
  · rw [hu, zero_pow hp]
    exact cutWeightLT_zero hS hpos
  have hc : c ≠ 0 := by
    obtain ⟨b, hb⟩ := hS
    exact left_ne_zero_of_mul (hpos b hb).ne'
  exact (htf _ c (pow_ne_zero p hu) hc _ 1 hpi).resolve_right fun h => h.not_cutWeightLE hle

/-- **The derivative of a component** (the index `1`). Let `1 < c * w (t - b)` for each `b ∈ S`, let the cut weight `(u ℓ) ^ p` be at most `c ℓ`, and let `p ≥ 2`. If the cut is tie free, then `u < c`. In additive notation, `p (β + λ) ≥ μ' = β' + λ` and `μ' < 0` give `β > β'`. -/
theorem lt_of_cutWeightLE_pow (hS : S.Nonempty) (htf : IsTieFreeCut w t S) (hp : 2 ≤ p)
    {u c : Γ₀} (hN : ∀ b ∈ S, 1 < c * w (t - b) ^ 1)
    (hle : CutWeightLE w t S (u ^ p) (p * 1) c 1) : u < c := by
  have hpos : ∀ b ∈ S, 0 < c * w (t - b) ^ 1 := fun b hb => zero_lt_one.trans (hN b hb)
  obtain ⟨a, ha, h⟩ := cutWeightLT_pow_of_cutWeightLE hS htf hpos (by omega) (by omega) hle
  have h1 := h a ha le_rfl a ha
  rw [mul_one, ← mul_pow] at h1
  by_contra hcu
  push Not at hcu
  have hx : (u * w (t - a)) ^ p ≤ c * w (t - a) ^ 1 := h1.le
  have hlt := lt_of_pow_le_of_one_lt hp (hN a ha) hx
  rw [pow_one] at hlt
  exact absurd hlt (not_lt.2 (mul_le_mul' hcu le_rfl))

variable [Fact p.Prime] [CharP L p]

/-- **The weights after the descent with cut weights.** Let `f₀ = F + ∑_{a ∈ D} (C_a ^ p - C_a)`, let `c = w (F'(t))` with `1 < c * w (t - b)` for each `b ∈ S`, and let `M(F) = {1}` in the cut form. Let the cut be tie free, and let each cut weight `x` of each `C_a` have `x ^ p ≤ c ℓ` in the cut form (`hCw`). Then for each `j ≥ 2` the cut weight of the index `j` of `f₀` is strictly smaller than `c ℓ`. This is the cut form of `Singularity.endpointWeight_le_of_descent`, with a strict inequality because there is no tie. -/
theorem cutWeightLT_of_descent (hS : S.Nonempty) (htf : IsTieFreeCut w t S) {F : L[X]}
    {D : Finset G} {C : G → L[X]} (hF : IsCutLinearlyDominant w t S F)
    (hN : ∀ b ∈ S, 1 < endpointWeight w t (w (t - b)) F 1)
    (hCw : ∀ a ∈ D, ∀ i, 1 ≤ i → ∀ b ∈ S, ∃ b₁ ∈ S,
      endpointWeight w t (w (t - b₁)) (C a) i ^ p ≤ endpointWeight w t (w (t - b)) F 1)
    {j : ℕ} (hj : 2 ≤ j) :
    CutWeightLT w t S (w ((hasseDeriv j (F + ∑ a ∈ D, (C a ^ p - C a))).eval t)) j
      (w ((hasseDeriv 1 F).eval t)) 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpos : ∀ b ∈ S, 0 < w ((hasseDeriv 1 F).eval t) * w (t - b) ^ 1 :=
    fun b hb => zero_lt_one.trans (hN b hb)
  have hCle : ∀ a ∈ D, ∀ i, 1 ≤ i → CutWeightLE w t S (w ((hasseDeriv i (C a)).eval t) ^ p)
      (p * i) (w ((hasseDeriv 1 F).eval t)) 1 := by
    intro a ha i hi b hb
    obtain ⟨b₁, hb₁, h⟩ := hCw a ha i hi b hb
    refine ⟨b₁, hb₁, ?_⟩
    rwa [endpointWeight, endpointWeight, mul_pow, ← pow_mul, mul_comm i p] at h
  rw [eval_hasseDeriv_descent]
  refine (((hF j (by omega) (by omega)).max ?_).max ?_).mono
    ((Valuation.map_add w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl))
  · -- The terms `C_a^[j](t)`.
    refine cutWeightLT_valuation_sum hS hpos _ _ fun a ha => ?_
    exact cutWeightLT_of_cutWeightLE_pow hS htf hp2 hN (by omega) (hCle a ha j (by omega))
  · -- The terms `((C_a ^ p)^[j])(t)`.
    refine cutWeightLT_valuation_sum hS hpos _ _ fun a ha => ?_
    by_cases hpj : p ∣ j
    · obtain ⟨i, rfl⟩ := hpj
      have hi : 1 ≤ i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · subst h
          omega
        · exact h
      rw [hasseDeriv_mul_pow_char, eval_pow, map_pow]
      exact cutWeightLT_pow_of_cutWeightLE hS htf hpos (by omega) hp0 (hCle a ha i hi)
    · rw [hasseDeriv_pow_char_of_not_dvd _ hpj, eval_zero, map_zero]
      exact cutWeightLT_zero hS hpos

/-- **The negative distance descent with cut weights (kernel 11).** Let `f₀ = F + ∑_{a ∈ D} (C_a ^ p - C_a)`. Let `M(F) = {1}` in the cut form, and let the weight of the index `1` of `F` satisfy `1 < w (F'(t)) * w (t - b)` for each `b ∈ S` (the case `μ' < 0`). Let the cut be tie free, and assume `hCw`, the cut form of the bound on the weights of the components `C_a`. Then `M(f₀) = {1}` in the cut form, and `w (f₀'(t)) = w (F'(t))`.

This is `Singularity.isLinearlyDominant_of_negativeDescent` with the cut in place of the endpoint `ℓ`. Because the cut is tie free (the irrational case), the proof needs no grading and no tie theorem. The hypothesis `hCw` comes from the component distance (Corollary 4.3.11 (5)), and `hN` is fact (F2) for `F`. -/
theorem isCutLinearlyDominant_of_negativeDescent (hS : S.Nonempty) (htf : IsTieFreeCut w t S)
    {F f₀ : L[X]} {D : Finset G} {C : G → L[X]} (hf₀ : f₀ = F + ∑ a ∈ D, (C a ^ p - C a))
    (hF : IsCutLinearlyDominant w t S F)
    (hN : ∀ b ∈ S, 1 < endpointWeight w t (w (t - b)) F 1)
    (hCw : ∀ a ∈ D, ∀ i, 1 ≤ i → ∀ b ∈ S, ∃ b₁ ∈ S,
      endpointWeight w t (w (t - b₁)) (C a) i ^ p ≤ endpointWeight w t (w (t - b)) F 1) :
    IsCutLinearlyDominant w t S f₀ ∧
      w ((hasseDeriv 1 f₀).eval t) = w ((hasseDeriv 1 F).eval t) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set c := w ((hasseDeriv 1 F).eval t) with hc
  have hc0 : c ≠ 0 := by
    obtain ⟨b, hb⟩ := hS
    exact left_ne_zero_of_mul (zero_lt_one.trans (hN b hb)).ne'
  -- The index `1`.
  have h1 : w ((hasseDeriv 1 f₀).eval t) = c := by
    have hlt : ∀ a ∈ D, w ((hasseDeriv 1 (C a)).eval t) < w ((hasseDeriv 1 F).eval t) := by
      intro a ha
      refine lt_of_cutWeightLE_pow hS htf hp2 hN fun b hb => ?_
      obtain ⟨b₁, hb₁, h⟩ := hCw a ha 1 le_rfl b hb
      refine ⟨b₁, hb₁, ?_⟩
      rwa [endpointWeight, endpointWeight, mul_pow, ← pow_mul, mul_comm 1 p] at h
    have hsum : w (∑ a ∈ D, (hasseDeriv 1 (C a)).eval t) < w ((hasseDeriv 1 F).eval t) :=
      Valuation.map_sum_lt w hc0 hlt
    have hP : ∑ a ∈ D, (hasseDeriv 1 (C a ^ p)).eval t = 0 := by
      refine sum_eq_zero fun a _ => ?_
      rw [hasseDeriv_pow_char_of_not_dvd _ (Nat.Prime.not_dvd_one Fact.out), eval_zero]
    rw [hf₀, eval_hasseDeriv_descent, hP, add_zero, Valuation.map_sub_eq_of_lt_left w hsum]
  refine ⟨fun j hj1 hj => ?_, h1⟩
  rw [h1, hf₀]
  exact cutWeightLT_of_descent hS htf hF hN hCw (by omega)

end Descent

section CaseOne

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation L Γ₀}
  {t : L} {S : Set L}

/-- **Dominance at one point.** If `M(f) = {1}` in the cut form, then `f'(t) ≠ 0`, and for each `j ≥ 2` some `a ∈ S` has `w (f^[j](t)) * w (t - a) ^ (j - 1) < w (f'(t))`. -/
theorem IsCutLinearlyDominant.exists_mul_pow_lt {f : L[X]} (h : IsCutLinearlyDominant w t S f) :
    (hasseDeriv 1 f).eval t ≠ 0 ∧ ∀ j, 2 ≤ j →
      ∃ a ∈ S, w ((hasseDeriv j f).eval t) * w (t - a) ^ (j - 1) < w ((hasseDeriv 1 f).eval t) := by
  have hpt : ∀ j, 2 ≤ j → ∃ a ∈ S, w ((hasseDeriv j f).eval t) * w (t - a) ^ j <
      w ((hasseDeriv 1 f).eval t) * w (t - a) := by
    intro j hj
    obtain ⟨a, ha, h⟩ := h j (by omega) (by omega)
    exact ⟨a, ha, by simpa only [pow_one] using h a ha le_rfl a ha⟩
  refine ⟨fun h0 => ?_, fun j hj => ?_⟩
  · obtain ⟨a, -, ha⟩ := hpt 2 le_rfl
    rw [h0, map_zero, zero_mul] at ha
    exact not_lt.2 zero_le ha
  · obtain ⟨a, ha, h⟩ := hpt j hj
    refine ⟨a, ha, lt_of_mul_lt_mul_right' (a := w (t - a)) ?_⟩
    rwa [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]

/-- **The conclusion of Case 1 from the cut form.** Let `g ∈ K[X]`, and let `M(g) = {1}` in the cut form for the points of the image of `K`. Then `g'(t) ≠ 0`, and for each `2 ≤ j ≤ deg g` some `a ∈ K` has `w (g^[j](t)) * w (t - a) ^ (j - 1) < w (g'(t))`. For `K = B`, `t = θ₀` and the representative `g = f^0`, this is the conclusion of `Singularity.T1CaseOne.CaseOneIrrational`. -/
theorem IsCutLinearlyDominant.exists_aeval_mul_pow_lt {K : Type*} [Field K] [Algebra K L]
    {g : K[X]} (h : IsCutLinearlyDominant w t (Set.range (algebraMap K L)) (g.map (algebraMap K L))) :
    aeval t (hasseDeriv 1 g) ≠ 0 ∧ ∀ j ∈ Icc 2 g.natDegree, ∃ a : K,
      w (aeval t (hasseDeriv j g)) * w (t - algebraMap K L a) ^ (j - 1) <
        w (aeval t (hasseDeriv 1 g)) := by
  have hG : ∀ j, (hasseDeriv j (g.map (algebraMap K L))).eval t = aeval t (hasseDeriv j g) :=
    fun j => by rw [hasseDeriv_map, eval_map_algebraMap]
  obtain ⟨h1, hj⟩ := h.exists_mul_pow_lt
  refine ⟨by rwa [hG] at h1, fun j hjm => ?_⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hj j (mem_Icc.1 hjm).1
  exact ⟨a, by rwa [hG, hG] at ha⟩

/-- **The cut form of condition (D) on the indices up to the degree.** Let `S` be not empty, let `w (t - b) ≠ 0` for `b ∈ S`, and let `f^[J](t) ≠ 0`. Then `IsCutDominantAt w t S f J` holds if and only if the condition holds for the indices `1 ≤ j ≤ deg f` with `j ≠ J`. The right side is the form of condition (D) in `Singularity.T1CaseOneIrrational`. -/
theorem isCutDominantAt_iff (hS : S.Nonempty) (hne : ∀ b ∈ S, w (t - b) ≠ 0) {f : L[X]} {J : ℕ}
    (hJ : (hasseDeriv J f).eval t ≠ 0) :
    IsCutDominantAt w t S f J ↔ ∀ j ∈ (Icc 1 f.natDegree).erase J,
      CutWeightLT w t S (w ((hasseDeriv j f).eval t)) j (w ((hasseDeriv J f).eval t)) J := by
  refine ⟨fun h j hj => ?_, fun h j hj1 hjJ => ?_⟩
  · obtain ⟨hjJ, hjm⟩ := mem_erase.1 hj
    exact h j (mem_Icc.1 hjm).1 hjJ
  · by_cases hjd : j ≤ f.natDegree
    · exact h j (mem_erase.2 ⟨hjJ, mem_Icc.2 ⟨hj1, hjd⟩⟩)
    · rw [hasseDeriv_eq_zero_of_lt_natDegree f j (by omega), eval_zero, map_zero]
      exact cutWeightLT_zero hS fun b hb =>
        zero_lt_iff.2 (mul_ne_zero ((Valuation.ne_zero_iff w).2 hJ) (pow_ne_zero J (hne b hb)))

/-- **Condition (D) over a base field.** Let `g ∈ K[X]`, and let the index `J` be dominant in the cut form for the points of the image of `K`. Then for each index `1 ≤ j ≤ deg g` with `j ≠ J` some `a ∈ K` has `w (g^[j](t)) * w (t - b₁) ^ j < w (g^[J](t)) * w (t - b) ^ J` for all `b₁, b ∈ K` with `w (t - b₁) ≤ w (t - a)`. For `K = B` and `t = θ₀`, this is the form of the dominance in `Singularity.T1CaseOneIrrational.OddDominantRepresentative`. -/
theorem IsCutDominantAt.forall_aeval {K : Type*} [Field K] [Algebra K L] {g : K[X]} {J : ℕ}
    (h : IsCutDominantAt w t (Set.range (algebraMap K L)) (g.map (algebraMap K L)) J) :
    ∀ j ∈ (Icc 1 g.natDegree).erase J, ∃ a : K, ∀ b₁ : K,
      w (t - algebraMap K L b₁) ≤ w (t - algebraMap K L a) → ∀ b : K,
        w (aeval t (hasseDeriv j g)) * w (t - algebraMap K L b₁) ^ j <
          w (aeval t (hasseDeriv J g)) * w (t - algebraMap K L b) ^ J := by
  have hG : ∀ j, (hasseDeriv j (g.map (algebraMap K L))).eval t = aeval t (hasseDeriv j g) :=
    fun j => by rw [hasseDeriv_map, eval_map_algebraMap]
  intro j hj
  obtain ⟨hjJ, hjm⟩ := mem_erase.1 hj
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h j (mem_Icc.1 hjm).1 hjJ
  refine ⟨a, fun b₁ hle b => ?_⟩
  rw [← hG, ← hG]
  exact ha _ ⟨b₁, rfl⟩ hle _ ⟨b, rfl⟩

/-- **The dominant index `1` in the form of `OddDominantRepresentative`.** Let `g ∈ K[X]`, and let `M(g) = {1}` in the cut form for the points of the image of `K`. Then the index `J = 1` has `1 ≤ J ≤ deg g` and `g^[J](t) ≠ 0`, and it is dominant in the cut form for the indices `j ≤ deg g`. For `K = B` and `t = θ₀`, this is the first alternative of `Singularity.T1CaseOneIrrational.OddDominantRepresentative` for `g`. -/
theorem IsCutLinearlyDominant.exists_oddDominant {K : Type*} [Field K] [Algebra K L] {g : K[X]}
    (h : IsCutLinearlyDominant w t (Set.range (algebraMap K L)) (g.map (algebraMap K L))) :
    ∃ J ∈ Icc 1 g.natDegree, aeval t (hasseDeriv J g) ≠ 0 ∧
      (∀ j ∈ (Icc 1 g.natDegree).erase J, ∃ a : K, ∀ b₁ : K,
        w (t - algebraMap K L b₁) ≤ w (t - algebraMap K L a) → ∀ b : K,
          w (aeval t (hasseDeriv j g)) * w (t - algebraMap K L b₁) ^ j <
            w (aeval t (hasseDeriv J g)) * w (t - algebraMap K L b) ^ J) ∧ J = 1 := by
  obtain ⟨h1, -⟩ := h.exists_aeval_mul_pow_lt
  have hdeg : 1 ≤ g.natDegree := by
    by_contra hd
    rw [hasseDeriv_eq_zero_of_lt_natDegree g 1 (by omega), map_zero] at h1
    exact h1 rfl
  exact ⟨1, mem_Icc.2 ⟨le_rfl, hdeg⟩, h1, IsCutDominantAt.forall_aeval h, rfl⟩

end CaseOne

end Singularity

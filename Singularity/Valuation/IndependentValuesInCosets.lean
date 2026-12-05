/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Linearly independent values in cosets of `n Γ`

Let `W` be a vector space over `ℚ`, let `Γ` be an additive subgroup of `W` and let `n ≠ 0` be a natural number. This file proves that elements `c_1, ..., c_d` of `W` can be moved inside their cosets `c_i + n Γ` to elements that are linearly independent over `ℚ`, when `Γ` is not contained in the span of fewer than `d` vectors. This is true for example when `Γ` contains `m` elements that are linearly independent over `ℚ` and `d ≤ m`.

This is the combinatorial step of the lemma of the handbook on a `p`-basis of the completion with independent values (Volume 9, Section 6.8). There a `p`-basis `c_1, ..., c_d` is replaced by the elements `c_i w_i ^ p`. Their values are `ν(c_i) + p ν(w_i)`, so they are in the cosets `ν(c_i) + p Γ` of the value group `Γ`. The statement is a step for the milestone HR2. This file does not prove Target T3 of the milestone HR2. It is proved in Lean in `Singularity/Valuation/T3Main.lean`.

## Main definitions

None.

## Main results

* `Singularity.exists_mem_add_nsmul_notMem`: if `Γ` is not contained in a subspace `V`, then each coset `c + n Γ` has an element that is not in `V`.
* `Singularity.exists_linearIndependent_add_nsmul`: if `Γ` is not contained in the span of `k` vectors for each `k < d`, then for each family `c : Fin d → W` there is a family `g` in `Γ` such that the family `c i + n • g i` is linearly independent over `ℚ`.
* `Singularity.not_subset_span_of_linearIndependent`: if `Γ` contains `m` elements that are linearly independent over `ℚ` and `k < m`, then `Γ` is not contained in the span of `k` vectors.
* `Singularity.exists_linearIndependent_add_nsmul_of_linearIndependent`: the main result when `Γ` contains `m` elements that are linearly independent over `ℚ` and `d ≤ m`.
* `Singularity.exists_linearIndependent_add_nsmul_real`: the same statement for a subgroup `Γ` of `ℝ`, with `ℝ` as a vector space over `ℚ`.

## The proof

Take `g₀ ∈ Γ` that is not in `V`. If `c ∉ V`, then `g = 0` is a solution. If `c ∈ V` and `c + n • g₀ ∈ V`, then `n • g₀ ∈ V`, so `g₀ = n⁻¹ • (n • g₀) ∈ V`. This is a contradiction, so `g = g₀` is a solution. The main result follows by induction on `d`. The induction gives `g_1, ..., g_d` for `c_1, ..., c_d`. Then the first statement, with `V` the span of the elements `c_i + n • g_i`, gives `g_0` for `c_0` such that `c_0 + n • g_0` is not in `V`. The family is then linearly independent (`linearIndependent_finCons`). For the sufficient condition, a linearly independent family in the span of `k` vectors has at most `k` elements (`linearIndependent_le_span_aux'`).

## The choices

The hypothesis on `Γ` is written with families `v : Fin k → W` for `k < d`, and not with the rational rank of `Γ`. This is the form that the induction uses. The multiple `n • g` is the multiple by a natural number. In the application `n` is the characteristic exponent `p`. The families are indexed by `Fin d`, and the induction adds the element with the index `0` (`Fin.cons`).

## What is not proved

* The lemma of the handbook on a `p`-basis of the completion with independent values is not proved here. This file gives only its combinatorial step in the value group. The step from the values to the elements `c_i w_i ^ p` of the field is not formalized.
* This file does not prove Target T3 of the milestone HR2. It is proved in Lean in `Singularity/Valuation/T3Main.lean`.

## References

* Volume 9, Section 6.8 of the singularity handbook.
* Mathlib, `Mathlib.LinearAlgebra.LinearIndependent.Lemmas` (`linearIndependent_finCons`).
* Mathlib, `Mathlib.LinearAlgebra.Dimension.StrongRankCondition` (a linearly independent family in a finite span).
-/

namespace Singularity

variable {W : Type*} [AddCommGroup W] [Module ℚ W] {Γ : AddSubgroup W} {n : ℕ}

/-- **A coset outside a subspace.** Let `n ≠ 0`. If the subgroup `Γ` is not contained in the subspace `V` over `ℚ`, then for each `c` there is `g ∈ Γ` with `c + n • g ∉ V`. -/
theorem exists_mem_add_nsmul_notMem (hn : n ≠ 0) {V : Submodule ℚ W}
    (hΓ : ¬ ((Γ : Set W) ⊆ V)) (c : W) : ∃ g ∈ Γ, c + n • g ∉ V := by
  obtain ⟨g₀, hg₀, hg₀V⟩ := Set.not_subset.mp hΓ
  by_cases hc : c ∈ V
  · refine ⟨g₀, hg₀, fun h => hg₀V ?_⟩
    have h1 : n • g₀ ∈ V := (V.add_mem_iff_right hc).mp h
    have h2 : (n : ℚ) • g₀ ∈ V := by
      rw [Nat.cast_smul_eq_nsmul ℚ]
      exact h1
    have hq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have h3 := V.smul_mem (n : ℚ)⁻¹ h2
    rw [smul_smul, inv_mul_cancel₀ hq, one_smul] at h3
    exact h3
  · refine ⟨0, Γ.zero_mem, ?_⟩
    simpa using hc

/-- **Linearly independent elements in cosets.** Let `n ≠ 0` and let `Γ` be a subgroup of `W` that is not contained in the span over `ℚ` of `k` vectors for each `k < d`. Then for each family `c : Fin d → W` there is a family `g : Fin d → W` of elements of `Γ` such that the elements `c i + n • g i` are linearly independent over `ℚ`. -/
theorem exists_linearIndependent_add_nsmul (hn : n ≠ 0) {d : ℕ} (c : Fin d → W)
    (h : ∀ k < d, ∀ v : Fin k → W, ¬ ((Γ : Set W) ⊆ Submodule.span ℚ (Set.range v))) :
    ∃ g : Fin d → W, (∀ i, g i ∈ Γ) ∧ LinearIndependent ℚ (fun i => c i + n • g i) := by
  revert c h
  induction d with
  | zero =>
    intro _ _
    exact ⟨fun _ => 0, fun _ => Γ.zero_mem, linearIndependent_empty_type⟩
  | succ d ih =>
    intro c h
    obtain ⟨g, hg, hli⟩ := ih (fun j => c j.succ) (fun k hk v => h k (by omega) v)
    obtain ⟨g₀, hg₀, hnot⟩ :=
      exists_mem_add_nsmul_notMem hn (h d (by omega) (fun j => c j.succ + n • g j)) (c 0)
    refine ⟨Fin.cons g₀ g, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => simpa using hg₀
      | succ j => simpa using hg j
    · have key : LinearIndependent ℚ
          (Fin.cons (c 0 + n • g₀) (fun j => c j.succ + n • g j) : Fin (d + 1) → W) :=
        linearIndependent_finCons.mpr ⟨hli, hnot⟩
      convert key using 1
      funext i
      cases i using Fin.cases <;> simp

/-- **A bound by the rational rank.** If `Γ` contains a family `e : Fin m → W` that is linearly independent over `ℚ` and `k < m`, then `Γ` is not contained in the span over `ℚ` of a family `v : Fin k → W`. -/
theorem not_subset_span_of_linearIndependent {m : ℕ} {e : Fin m → W} (he : ∀ i, e i ∈ Γ)
    (hli : LinearIndependent ℚ e) {k : ℕ} (hk : k < m) (v : Fin k → W) :
    ¬ ((Γ : Set W) ⊆ Submodule.span ℚ (Set.range v)) := by
  classical
  intro hsub
  have hle : Set.range e ≤ (Submodule.span ℚ (Set.range v) : Set W) := by
    rintro _ ⟨i, rfl⟩
    exact hsub (he i)
  have h1 := linearIndependent_le_span_aux' e hli (Set.range v) hle
  have h2 := Fintype.card_range_le v
  have h3 := h1.trans h2
  simp only [Fintype.card_fin] at h3
  omega

/-- **Linearly independent elements in cosets, by the rational rank.** Let `n ≠ 0`. If `Γ` contains `m` elements that are linearly independent over `ℚ` and `d ≤ m`, then for each family `c : Fin d → W` there is a family `g : Fin d → W` of elements of `Γ` such that the elements `c i + n • g i` are linearly independent over `ℚ`. -/
theorem exists_linearIndependent_add_nsmul_of_linearIndependent (hn : n ≠ 0) {m d : ℕ}
    {e : Fin m → W} (he : ∀ i, e i ∈ Γ) (hli : LinearIndependent ℚ e) (hdm : d ≤ m)
    (c : Fin d → W) :
    ∃ g : Fin d → W, (∀ i, g i ∈ Γ) ∧ LinearIndependent ℚ (fun i => c i + n • g i) :=
  exists_linearIndependent_add_nsmul hn c fun k hk v =>
    not_subset_span_of_linearIndependent he hli (by omega) v

/-- **Real values in cosets.** Let `Γ` be a subgroup of `ℝ` that contains `m` elements that are linearly independent over `ℚ`, let `n ≠ 0` and let `d ≤ m`. Then for each family `c : Fin d → ℝ` there is a family `g : Fin d → ℝ` of elements of `Γ` such that the numbers `c i + n • g i` are linearly independent over `ℚ`. This is the form for the value group of a valuation of rank 1. -/
theorem exists_linearIndependent_add_nsmul_real {Γ : AddSubgroup ℝ} (hn : n ≠ 0) {m d : ℕ}
    {e : Fin m → ℝ} (he : ∀ i, e i ∈ Γ) (hli : LinearIndependent ℚ e) (hdm : d ≤ m)
    (c : Fin d → ℝ) :
    ∃ g : Fin d → ℝ, (∀ i, g i ∈ Γ) ∧ LinearIndependent ℚ (fun i => c i + n • g i) :=
  exists_linearIndependent_add_nsmul_of_linearIndependent hn he hli hdm c

end Singularity

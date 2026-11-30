/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DerivationGradings
import Mathlib.RingTheory.Valuation.Basic

/-!
# Derivations that do not lower the value and orthogonal gradings

Let `R` be a commutative ring of characteristic `p`, with `p` prime. Let `δ` be a derivation of `R` with `δ^p = δ`, and let `v` be a valuation on `R`. The file `Singularity/Algebra/DerivationGradings.lean` gives the weight spaces `R_i = {g | δ g = i g}` for `i : ZMod p`, the projections `π_i = 1 - (δ - i)^(p-1)` and the decomposition `g = Σ_i π_i g`. This file proves that `δ` does not lower the value of an element if and only if the decomposition is orthogonal for `v`.

The valuations are multiplicative, as in the other files of the repository. So "the derivation does not lower the value" is the condition `v (δ g) ≤ v g` for each `g`. The decomposition is orthogonal if the value of a sum `Σ_i g_i` with `g_i ∈ R_i` is the largest value of a term.

This is the algebraic core of the grading of a ramified purely inseparable extension of degree `p` (Volume 9, Section 6.7 of the handbook treats the purely inseparable step of degree `p`).

## Main results

* `Singularity.valuation_natCast_le_one'`, `Singularity.valuation_intCast_le_one`, `Singularity.valuation_zmodCast_le_one`: the value of the image of an integer or of an element of `ZMod p` is at most `1`.
* `Singularity.valuation_pow_apply_le`: if an endomorphism `f` satisfies `v (f g) ≤ v g` for each `g`, then so does each power of `f`.
* `Singularity.valuation_gradingProj_apply_le`: if `v (δ g) ≤ v g` for each `g`, then `v (π_i g) ≤ v g` for each `i` and `g`.
* `Singularity.valuation_apply_le_of_gradingProj`: if `δ^p = δ` and `v (π_i g) ≤ v g` for each `i` and `g`, then `v (δ g) ≤ v g` for each `g`.
* `Singularity.forall_valuation_apply_le_iff`: the equivalence of the two conditions if `δ^p = δ`.
* `Singularity.valuation_le_valuation_sum_weightSpace`, `Singularity.valuation_sum_weightSpace_eq_sup'`, `Singularity.exists_valuation_sum_weightSpace_eq`: if `v (δ g) ≤ v g` for each `g` and `c i ∈ R_i` for each `i`, then `v (c i) ≤ v (Σ_j c j)` for each `i`, and `v (Σ_i c i)` is the largest of the values `v (c i)`.
* `Singularity.valuation_add_eq_max_of_mem_weightSpace`: under the same hypothesis, if `g ∈ R_i`, `h ∈ R_j` and `i ≠ j`, then `v (g + h) = max (v g) (v h)`.

## The proof

The value of `1` is `1`, so the ultrametric inequality gives `v n ≤ 1` for each natural number `n` by induction. The image of `i : ZMod p` in `R` is the image of the natural number `i.val`. So `v (i g) ≤ v g`.

If `v (δ g) ≤ v g` for each `g`, then `v ((δ - i) g) ≤ max (v (δ g)) (v (i g)) ≤ v g`. By induction the same holds for `(δ - i)^(p-1)`, and so for `π_i = 1 - (δ - i)^(p-1)`.

Conversely, `π_i g ∈ R_i` if `δ^p = δ`, so `δ (π_i g) = i π_i g`. Then `δ g = Σ_i i π_i g`, and each term has value at most `v (π_i g) ≤ v g`.

For the orthogonality, let `c i ∈ R_i`. The uniqueness of the decomposition gives `c i = π_i (Σ_j c j)`, so `v (c i) ≤ v (Σ_j c j)`. The ultrametric inequality gives the other inequality. For `g ∈ R_i` and `h ∈ R_j` with `i ≠ j`, the same argument with `π_i (g + h) = g` and `π_j (g + h) = h` gives `v (g + h) = max (v g) (v h)`.

## What is not proved

* The file proves the algebraic statement for one derivation. It does not prove the statement for a family of commuting derivations and the common weight spaces.
* The file does not construct the derivation of a purely inseparable extension of degree `p`, and it does not prove the grading statement of the handbook for such an extension. The hypothesis `v (δ g) ≤ v g` is not derived from a ramification condition.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 6.7 (the purely inseparable step of degree `p`).
-/

namespace Singularity

section Cast

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)

/-- The value of the image of a natural number is at most `1`. -/
theorem valuation_natCast_le_one' (n : ℕ) : v (n : R) ≤ 1 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, v.map_zero]
    exact zero_le
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one]
    exact v.map_add_le ih (le_of_eq v.map_one)

/-- The value of the image of an integer is at most `1`. -/
theorem valuation_intCast_le_one (n : ℤ) : v (n : R) ≤ 1 := by
  rcases Int.natAbs_eq n with h | h
  · rw [h, Int.cast_natCast]
    exact valuation_natCast_le_one' v _
  · rw [h, Int.cast_neg, Int.cast_natCast, v.map_neg]
    exact valuation_natCast_le_one' v _

/-- The value of the image of an element of `ZMod p` is at most `1`. -/
theorem valuation_zmodCast_le_one {p : ℕ} [NeZero p] (i : ZMod p) : v (ZMod.cast i : R) ≤ 1 := by
  rw [← ZMod.natCast_val]
  exact valuation_natCast_le_one' v _

/-- Multiplication by the image of an element of `ZMod p` does not make the value larger. -/
theorem valuation_zmodCast_mul_le {p : ℕ} [NeZero p] (i : ZMod p) (g : R) :
    v ((ZMod.cast i : R) * g) ≤ v g := by
  rw [v.map_mul]
  exact mul_le_of_le_one_left' (valuation_zmodCast_le_one v i)

end Cast

section Contraction

variable {k R Γ₀ : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)

/-- If `v (f g) ≤ v g` for each `g`, then `v ((f ^ n) g) ≤ v g` for each `n` and `g`. -/
theorem valuation_pow_apply_le {f : Module.End k R} (hf : ∀ g, v (f g) ≤ v g) (n : ℕ) (g : R) :
    v ((f ^ n) g) ≤ v g := by
  induction n with
  | zero => exact le_of_eq (by rw [pow_zero, Module.End.one_apply])
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact (hf _).trans ih

variable {p : ℕ} [Fact p.Prime] [CharP R p]

attribute [local instance] charP_moduleEnd

variable (δ : Derivation k R R)

/-- If the derivation `δ` does not make the value larger, then neither does each projection `π_i = 1 - (δ - i)^(p-1)`. -/
theorem valuation_gradingProj_apply_le (hv : ∀ g, v (δ g) ≤ v g) (i : ZMod p) (g : R) :
    v (gradingProj δ i g) ≤ v g := by
  have hD : ∀ x : R,
      v ((δ.toLinearMap - ZMod.castHom (dvd_refl p) (Module.End k R) i) x) ≤ v x := by
    intro x
    rw [LinearMap.sub_apply, castHom_moduleEnd_apply]
    exact v.map_sub_le (hv x) (valuation_zmodCast_mul_le v i x)
  unfold gradingProj
  rw [LinearMap.sub_apply, Module.End.one_apply]
  exact v.map_sub_le le_rfl (valuation_pow_apply_le v hD (p - 1) g)

/-- Let `δ^p = δ`. If no projection `π_i` makes the value larger, then `δ` does not make the value larger. -/
theorem valuation_apply_le_of_gradingProj (hδ : δ.toLinearMap ^ p = δ.toLinearMap)
    (hπ : ∀ i g, v (gradingProj δ i g) ≤ v g) (g : R) : v (δ g) ≤ v g := by
  have h1 : δ g = δ (∑ i : ZMod p, gradingProj δ i g) := by
    rw [sum_gradingProj_apply δ g]
  have h2 : δ g = ∑ i : ZMod p, (ZMod.cast i : R) * gradingProj δ i g := by
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun i _ => mem_weightSpace.mp (gradingProj_mem δ hδ i g)
  rw [h2]
  exact v.map_sum_le fun i _ => (valuation_zmodCast_mul_le v i _).trans (hπ i g)

/-- Let `δ^p = δ`. Then `δ` does not make the value larger if and only if no projection `π_i` makes the value larger. -/
theorem forall_valuation_apply_le_iff (hδ : δ.toLinearMap ^ p = δ.toLinearMap) :
    (∀ g, v (δ g) ≤ v g) ↔ ∀ i g, v (gradingProj δ i g) ≤ v g :=
  ⟨fun h => valuation_gradingProj_apply_le v δ h,
    fun h => valuation_apply_le_of_gradingProj v δ hδ h⟩

/-- If `δ` does not make the value larger and `c i ∈ R_i` for each `i`, then each term `c i` has value at most the value of the sum `Σ_j c j`. -/
theorem valuation_le_valuation_sum_weightSpace (hv : ∀ g, v (δ g) ≤ v g) {c : ZMod p → R}
    (hc : ∀ i, c i ∈ weightSpace δ i) (i : ZMod p) : v (c i) ≤ v (∑ j, c j) := by
  have h := eq_gradingProj_of_sum δ hc (rfl : ∑ j, c j = ∑ j, c j) i
  rw [h]
  exact valuation_gradingProj_apply_le v δ hv i _

/-- If `δ` does not make the value larger and `c i ∈ R_i` for each `i`, then the value of the sum `Σ_i c i` is the largest value of a term. -/
theorem valuation_sum_weightSpace_eq_sup' (hv : ∀ g, v (δ g) ≤ v g) {c : ZMod p → R}
    (hc : ∀ i, c i ∈ weightSpace δ i) :
    v (∑ i, c i) =
      (Finset.univ : Finset (ZMod p)).sup' ⟨0, Finset.mem_univ _⟩ fun i => v (c i) := by
  refine le_antisymm
    (v.map_sum_le fun i _ => Finset.le_sup' (fun j => v (c j)) (Finset.mem_univ i)) ?_
  exact Finset.sup'_le _ _ fun i _ => valuation_le_valuation_sum_weightSpace v δ hv hc i

/-- If `δ` does not make the value larger and `c i ∈ R_i` for each `i`, then the value of the sum `Σ_i c i` is the value of one of the terms. -/
theorem exists_valuation_sum_weightSpace_eq (hv : ∀ g, v (δ g) ≤ v g) {c : ZMod p → R}
    (hc : ∀ i, c i ∈ weightSpace δ i) : ∃ j, v (∑ i, c i) = v (c j) := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_max_image Finset.univ (fun i => v (c i)) ⟨(0 : ZMod p), Finset.mem_univ _⟩
  exact ⟨j, le_antisymm (v.map_sum_le fun i _ => hj i (Finset.mem_univ i))
    (valuation_le_valuation_sum_weightSpace v δ hv hc j)⟩

/-- If `δ` does not make the value larger, `g ∈ R_i`, `h ∈ R_j` and `i ≠ j`, then `v (g + h) = max (v g) (v h)`. -/
theorem valuation_add_eq_max_of_mem_weightSpace (hv : ∀ g, v (δ g) ≤ v g) {i j : ZMod p}
    (hij : i ≠ j) {g h : R} (hg : g ∈ weightSpace δ i) (hh : h ∈ weightSpace δ j) :
    v (g + h) = max (v g) (v h) := by
  have hgi : gradingProj δ i (g + h) = g := by
    rw [map_add, gradingProj_apply_of_mem δ hg i, gradingProj_apply_of_mem δ hh i,
      ite_eq_left (rfl : i = i), ite_eq_right (Ne.symm hij), add_zero]
  have hhj : gradingProj δ j (g + h) = h := by
    rw [map_add, gradingProj_apply_of_mem δ hg j, gradingProj_apply_of_mem δ hh j, ite_eq_right hij,
      ite_eq_left (rfl : j = j), zero_add]
  have h1 : v g ≤ v (g + h) := by
    have h3 := valuation_gradingProj_apply_le v δ hv i (g + h)
    rwa [hgi] at h3
  have h2 : v h ≤ v (g + h) := by
    have h3 := valuation_gradingProj_apply_le v δ hv j (g + h)
    rwa [hhj] at h3
  exact le_antisymm (v.map_add g h) (max_le h1 h2)

end Contraction

end Singularity

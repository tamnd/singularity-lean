/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Splits
import Singularity.Monomialization.Induction.GaussNorm

/-!
# Continuity of roots

Item (H9) of Proposition 14.1.4 of Volume 10 of the handbook, for a field `K` with a valuation `v` to `ℝ≥0`, written multiplicatively as an absolute value. Let `g, h ∈ K[Y]` be monic of degree `m ≥ 1`, with `h` split over `K`, and let `α` be a root of `g`. Then `h` has a root `β` with `|β - α|^m ≤ ‖g - h‖ max(1, |α|)^m`, where `‖g - h‖` is the Gauss norm `‖g - h‖_1`, the largest absolute value of a coefficient.

## Main results

* `valuation_eval_le_gaussNorm_mul`: if `g(α) = 0` and `h - g` has degree less than `m`, then `|h(α)| ≤ ‖g - h‖ max(1, |α|)^m`.
* `exists_isRoot_valuation_sub_pow_le`: item (H9).

## Choices

The book takes `g` and `h` in `Ω[Y]` with `Ω` algebraically closed, and states the bound with an `m`-th root. Here `h` is assumed to split over `K`, which holds for every `h` when `K` is algebraically closed (`IsAlgClosed.splits`). The bound is stated for the `m`-th powers, which is the same in `ℝ≥0`.

## The proof

The proof is the book's. Since `g(α) = 0` and `h - g` has degree less than `m`, `|h(α)| = |(h - g)(α)| ≤ ‖g - h‖ max(1, |α|)^m`. Write `h = ∏_i (Y - β_i)`. Then `|h(α)| = ∏_i |α - β_i| ≥ min_i |α - β_i|^m`, and the root `β_i` nearest to `α` does it.
-/

open Polynomial NNReal

namespace Singularity.Monomialization

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

/-- **Proposition 14.1.4 (H9)**, the bound on the value at the root. Let `g, h ∈ K[Y]` with `h - g` of degree less than `m`, and let `α` be a root of `g`. Then `|h(α)| ≤ ‖g - h‖ max(1, |α|)^m`, where `‖g - h‖` is the Gauss norm `‖g - h‖_1`. -/
theorem valuation_eval_le_gaussNorm_mul {g h : K[X]} {m : ℕ} (hlt : (h - g).natDegree < m)
    {α : K} (hα : g.IsRoot α) :
    v (h.eval α) ≤ gaussNorm v 1 (g - h) * max 1 (v α) ^ m := by
  have he : h.eval α = (h - g).eval α := by rw [eval_sub, hα.eq_zero, sub_zero]
  rw [he, eval_eq_sum_range' hlt]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [map_mul, map_pow]
  have hc : (h - g).coeff i = -(g - h).coeff i := by rw [← coeff_neg, neg_sub]
  have h1 : v ((h - g).coeff i) ≤ gaussNorm v 1 (g - h) := by
    rw [hc, Valuation.map_neg]
    simpa using le_gaussNorm (v := v) (r := 1) (g - h) i
  have h2 : v α ^ i ≤ max 1 (v α) ^ m :=
    (pow_le_pow_left₀ (by simp) (le_max_right _ _) i).trans
      (pow_le_pow_right₀ (le_max_left _ _) (Finset.mem_range.1 hi).le)
  exact mul_le_mul' h1 h2

/-- **Proposition 14.1.4 (H9)**, continuity of roots. Let `g, h ∈ K[Y]` be monic of degree `m ≥ 1`, with `h` split over `K`, and let `α` be a root of `g`. Then `h` has a root `β` with `|β - α|^m ≤ ‖g - h‖ max(1, |α|)^m`, where `‖g - h‖` is the Gauss norm `‖g - h‖_1`. -/
theorem exists_isRoot_valuation_sub_pow_le {g h : K[X]} (hg : g.Monic) (hh : h.Monic)
    (hdeg : g.natDegree = h.natDegree) (hm : h.natDegree ≠ 0) (hs : h.Splits) {α : K}
    (hα : g.IsRoot α) :
    ∃ β, h.IsRoot β ∧
      v (β - α) ^ h.natDegree ≤ gaussNorm v 1 (g - h) * max 1 (v α) ^ h.natDegree := by
  classical
  have hlt : (h - g).natDegree < h.natDegree := by
    rcases eq_or_ne (h - g) 0 with h0 | h0
    · rw [h0, natDegree_zero]
      exact Nat.pos_of_ne_zero hm
    rw [natDegree_lt_iff_degree_lt h0, ← degree_eq_natDegree hh.ne_zero]
    refine degree_sub_lt_left ?_ hh.ne_zero (by rw [hh.leadingCoeff, hg.leadingCoeff])
    rw [degree_eq_natDegree hh.ne_zero, degree_eq_natDegree hg.ne_zero, hdeg]
  have hcard : h.roots.card = h.natDegree := hs.natDegree_eq_card_roots.symm
  have hne : h.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    rintro h0
    rw [h0, Multiset.card_zero] at hcard
    exact hm hcard.symm
  obtain ⟨β, hβ, hmin⟩ := h.roots.toFinset.exists_min_image (fun b => v (α - b)) hne
  rw [Multiset.mem_toFinset] at hβ
  refine ⟨β, (mem_roots hh.ne_zero).1 hβ, ?_⟩
  calc v (β - α) ^ h.natDegree = (h.roots.map fun _ => v (α - β)).prod := by
        rw [Multiset.map_const', Multiset.prod_replicate, hcard, ← Valuation.map_neg, neg_sub]
    _ ≤ (h.roots.map fun b => v (α - b)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by simp)
          fun b hb => hmin b (Multiset.mem_toFinset.2 hb)
    _ = v (h.eval α) := by
        rw [hs.eval_eq_prod_roots, hh.leadingCoeff, one_mul, map_multiset_prod, Multiset.map_map]
        rfl
    _ ≤ _ := valuation_eval_le_gaussNorm_mul v hlt hα

end Singularity.Monomialization

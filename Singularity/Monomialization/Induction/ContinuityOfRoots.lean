/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Singularity.Monomialization.Induction.GaussNorm

/-!
# Continuity of roots

Item (H9) of Proposition 14.1.4 of Volume 10 of the handbook, for a field `K` with a valuation `v` to `ℝ≥0`, written multiplicatively as an absolute value. Let `g, h ∈ K[Y]` be monic of degree `m ≥ 1`, with `h` split over `K`, and let `α` be a root of `g`. Then `h` has a root `β` with `|β - α|^m ≤ ‖g - h‖ max(1, |α|)^m`, where `‖g - h‖` is the Gauss norm `‖g - h‖_1`, the largest absolute value of a coefficient.

## Main results

* `valuation_eval_le_gaussNorm_mul`: if `g(α) = 0` and `h - g` has degree less than `m`, then `|h(α)| ≤ ‖g - h‖ max(1, |α|)^m`.
* `exists_isRoot_valuation_sub_pow_le`: item (H9).
* `exists_isSeparable_valuation_sub_lt`: item (H7), density. If the absolute value is nontrivial on a subfield `F` of an algebraically closed field `K`, every element of `K` algebraic over `F` is a limit of elements separable over `F`.

## Choices

The book takes `g` and `h` in `Ω[Y]` with `Ω` algebraically closed, and states the bound with an `m`-th root. Here `h` is assumed to split over `K`, which holds for every `h` when `K` is algebraically closed (`IsAlgClosed.splits`). The bound is stated for the `m`-th powers, which is the same in `ℝ≥0`.

## The proof

The proof is the book's. Since `g(α) = 0` and `h - g` has degree less than `m`, `|h(α)| = |(h - g)(α)| ≤ ‖g - h‖ max(1, |α|)^m`. Write `h = ∏_i (Y - β_i)`. Then `|h(α)| = ∏_i |α - β_i| ≥ min_i |α - β_i|^m`, and the root `β_i` nearest to `α` does it.

For (H7) the proof is also the book's. Let `g` be the minimal polynomial of `α` over `F`. If `g` is not separable, then `g' = 0` and `g` has degree at least `2`. Choose `c ∈ F` with `0 < |c| < 1`. The polynomial `g + c^N Y` is monic of the degree of `g`, with derivative `c^N ≠ 0`, so it is separable, and by (H9) it has a root `β` with `|β - α|^m ≤ |c|^N max(1, |α|)^m`, which is small for `N` large.

## Choices for (H7)

The book takes `F ⊆ Ω`. Here `F` is any field with a map to the algebraically closed field `K`, and the absolute value is nontrivial on `F` when some nonzero `c ∈ F` has `|c| ≠ 1`. Density is stated with an `ε`: for every `ε > 0` there is `β` separable over `F` with `|β - α| < ε`.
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

/-- The Gauss norm `‖c Y‖_1` is at most `|c|`. -/
theorem gaussNorm_C_mul_X_le (c : K) : gaussNorm v 1 (C c * X) ≤ v c :=
  Finset.sup_le fun j _ => by
    rw [one_pow, mul_one, coeff_C_mul_X]
    split_ifs
    · exact le_rfl
    · rw [map_zero]
      exact zero_le

/-- **Proposition 14.1.4 (H7)**, density. Let `F` be a field with a map to an algebraically closed field `K`, and let the absolute value be nontrivial on `F`. Then the elements of `K` separable over `F` are dense in the elements algebraic over `F`: for `α` algebraic over `F` and `ε > 0` there is `β` separable over `F` with `|β - α| < ε`. -/
theorem exists_isSeparable_valuation_sub_lt [IsAlgClosed K] {F : Type*} [Field F] [Algebra F K]
    (hF : ∃ c : F, c ≠ 0 ∧ v (algebraMap F K c) ≠ 1) {α : K} (hα : IsAlgebraic F α)
    {ε : ℝ≥0} (hε : 0 < ε) : ∃ β, IsSeparable F β ∧ v (β - α) < ε := by
  -- A constant `c ∈ F` with `0 < |c| < 1`.
  obtain ⟨c, hc0, hc1⟩ : ∃ c : F, c ≠ 0 ∧ v (algebraMap F K c) < 1 := by
    obtain ⟨c, hc0, hc⟩ := hF
    rcases hc.lt_or_gt with h | h
    · exact ⟨c, hc0, h⟩
    · refine ⟨c⁻¹, inv_ne_zero hc0, ?_⟩
      rw [map_inv₀, map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
  set g := minpoly F α
  by_cases hsep : g.Separable
  · exact ⟨α, hsep, by rwa [sub_self, map_zero]⟩
  have hg := minpoly.monic hα.isIntegral
  have hder : derivative g = 0 := by
    by_contra h
    exact hsep ((separable_iff_derivative_ne_zero (minpoly.irreducible hα.isIntegral)).2 h)
  have hdeg : 2 ≤ g.natDegree := by
    by_contra h
    have h1 : g.natDegree = 1 := by
      have : 0 < g.natDegree := minpoly.natDegree_pos hα.isIntegral
      omega
    have h0 := congrArg (fun q => q.coeff 0) hder
    simp only [coeff_derivative, coeff_zero, zero_add, Nat.cast_zero, mul_one] at h0
    rw [← h1, hg.coeff_natDegree] at h0
    exact one_ne_zero h0
  set m := g.natDegree
  -- Choose `N` with `|c|^N max(1, |α|)^m < ε^m`.
  have hM : 0 < max 1 (v α) ^ m := pow_pos (lt_max_of_lt_left one_pos) m
  obtain ⟨N, hN⟩ := _root_.exists_pow_lt_of_lt_one (div_pos (pow_pos hε m) hM) hc1
  rw [lt_div_iff₀ hM] at hN
  -- The polynomial `g + c^N Y` is monic of degree `m` and separable.
  set gN := g + C (c ^ N) * X
  have hlt : (C (c ^ N) * X).degree < g.degree := by
    refine (degree_C_mul_X_le _).trans_lt ?_
    rw [degree_eq_natDegree hg.ne_zero]
    exact_mod_cast hdeg
  have hmon : gN.Monic := hg.add_of_left hlt
  have hnat : gN.natDegree = m := natDegree_add_eq_left_of_degree_lt hlt
  have hsepN : gN.Separable := by
    rw [separable_def, derivative_add, hder, zero_add, derivative_C_mul_X]
    refine ⟨0, C (c ^ N)⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← C_mul, inv_mul_cancel₀ (pow_ne_zero N hc0), C_1]
  have hroot : (g.map (algebraMap F K)).IsRoot α := by
    rw [IsRoot.def, eval_map_algebraMap]
    exact minpoly.aeval F α
  obtain ⟨β, hβ, hle⟩ := exists_isRoot_valuation_sub_pow_le v (hg.map (algebraMap F K))
    (hmon.map (algebraMap F K))
    (by rw [natDegree_map, natDegree_map, hnat]) (by rw [natDegree_map, hnat]; omega)
    (IsAlgClosed.splits _) hroot
  rw [natDegree_map, hnat] at hle
  refine ⟨β, ?_, ?_⟩
  · rw [IsRoot.def, eval_map_algebraMap] at hβ
    exact hsepN.of_dvd (minpoly.dvd F β hβ)
  · have hdiff : g.map (algebraMap F K) - gN.map (algebraMap F K) =
        C (-algebraMap F K (c ^ N)) * X := by
      simp only [gN, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        C_neg]
      ring
    have hgn : gaussNorm v 1 (g.map (algebraMap F K) - gN.map (algebraMap F K)) ≤
        v (algebraMap F K c) ^ N := by
      rw [hdiff]
      exact (gaussNorm_C_mul_X_le v _).trans_eq (by rw [Valuation.map_neg, map_pow, map_pow])
    refine lt_of_pow_lt_pow_left₀ m zero_le (hle.trans_lt ?_)
    exact (mul_le_mul' hgn le_rfl).trans_lt hN

end Singularity.Monomialization

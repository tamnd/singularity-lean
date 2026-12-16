/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Approximation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The closure of an algebraically closed subfield

For the proof of Statement F (issue #1434). Let `M` be a normed field and `C` a subfield of `M`
that is algebraically closed. This file shows that the topological closure of `C` in `M` is again
algebraically closed when `M` is.

## Main results

* `Singularity.NormField.mem_closure_of_eval_eq_zero`: a root in `M` of a monic polynomial whose
  coefficients lie in the closure of `C` lies in the closure of `C`.
* `Singularity.NormField.isAlgClosed_of_coe_eq_closure`: if `M` is algebraically closed, a
  subfield of `M` whose points form the closure of `C` is algebraically closed.

## Proof

Let `a` be a root of a monic `f` of degree `n`. Moving every coefficient of `f` below the top one
to a nearby point of `C` gives a monic `g` of degree `n` with all coefficients in `C`. It is the
image of a monic polynomial over `C`, so it splits and its roots lie in `C`. Continuity of roots
(`Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt`) gives a root of `g` near `a`, and
the coefficient distance is chosen so that this bound is `ε / 2`. The last result applies the first
one to the image in `M` of a monic irreducible polynomial over the subfield.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

namespace Singularity.NormField

variable {M : Type*} [NormedField M] {C : Subfield M}

/-- A root of a monic polynomial whose coefficients are limits of points of an algebraically
closed subfield `C` is itself a limit of points of `C`. -/
theorem mem_closure_of_eval_eq_zero [IsAlgClosed C] {f : M[X]} (hf : f.Monic)
    (hcoeff : ∀ i, f.coeff i ∈ closure (C : Set M)) {a : M} (ha : f.eval a = 0) :
    a ∈ closure (C : Set M) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  set n := f.natDegree with hn
  have hn0 : n ≠ 0 := fun h0 => by
    rw [eq_one_of_monic_natDegree_zero hf h0, eval_one] at ha
    exact one_ne_zero ha
  set R : ℝ := max ‖a‖ 1 with hRd
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  set η : ℝ := (ε / (2 * R)) ^ n / (n + 1) with hηd
  have hη : 0 < η := by positivity
  choose c hcC hcd using fun i => Metric.mem_closure_iff.1 (hcoeff i) η hη
  -- The correction moving each lower coefficient of `f` onto its point of `C`.
  set h : M[X] := ∑ k ∈ Finset.range n, Polynomial.C (c k - f.coeff k) * X ^ k with hhd
  have hh : ∀ k, h.coeff k = if k ∈ Finset.range n then c k - f.coeff k else 0 := fun k => by
    simp only [hhd, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq]
  have hhdeg : h.degree < f.degree := by
    rw [degree_eq_natDegree hf.ne_zero, degree_lt_iff_coeff_zero]
    intro m hm
    simp only [hh, Finset.mem_range, ite_eq_right_iff]
    omega
  set g := f + h with hg
  have hgm : g.Monic := hf.add_of_left hhdeg
  have hgn : g.natDegree = n := natDegree_add_eq_left_of_degree_lt hhdeg
  have hgf : ∀ k, ‖g.coeff k - f.coeff k‖ < η := fun k => by
    rw [hg, coeff_add, add_sub_cancel_left, hh]
    split_ifs
    · rw [norm_sub_rev, ← dist_eq_norm]
      exact hcd k
    · rwa [norm_zero]
  have hgC : ∀ k, g.coeff k ∈ C := fun k => by
    rw [hg, coeff_add, hh]
    split_ifs with hk
    · rw [add_sub_cancel]
      exact hcC k
    · rw [add_zero]
      rcases (not_lt.1 (Finset.mem_range.not.1 hk)).eq_or_lt with hk | hk
      · rw [← hk, hf.coeff_natDegree]
        exact one_mem C
      · rw [coeff_eq_zero_of_natDegree_lt hk]
        exact zero_mem C
  -- `g` comes from a monic polynomial over `C`, which splits there.
  have hlift : g ∈ lifts C.subtype := (lifts_iff_coeff_lifts g).2 fun k => ⟨⟨_, hgC k⟩, rfl⟩
  obtain ⟨Q, hQg, -, -⟩ := lifts_and_natDegree_eq_and_monic hlift hgm
  have hQs := IsAlgClosed.splits Q
  obtain ⟨b, hb, hab⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hη ha hf hgm hgn hgf
    (hQg ▸ hQs.map C.subtype)
  rw [← hQg, hQs.roots_map] at hb
  obtain ⟨τ, -, rfl⟩ := Multiset.mem_map.1 hb
  have hkey : ((n : ℝ) + 1) * η = (ε / (2 * R)) ^ n := by
    rw [hηd]
    field_simp
  refine ⟨τ, τ.2, ?_⟩
  rw [dist_eq_norm]
  calc ‖a - τ‖ < (((n : ℝ) + 1) * η) ^ (n : ℝ)⁻¹ * R := hab
    _ = ε / 2 := by
      rw [hkey, Real.pow_rpow_inv_natCast (by positivity) hn0]
      field_simp
    _ < ε := half_lt_self hε

/-- In an algebraically closed normed field, a subfield whose points form the closure of an
algebraically closed subfield `C` is algebraically closed. -/
theorem isAlgClosed_of_coe_eq_closure [IsAlgClosed M] [IsAlgClosed C] {C' : Subfield M}
    (hC' : (C' : Set M) = closure (C : Set M)) : IsAlgClosed C' := by
  refine IsAlgClosed.of_exists_root C' fun g hg hirr => ?_
  have hdeg : (g.map C'.subtype).degree ≠ 0 := by
    rw [degree_map]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hdeg
  have hcoeff : ∀ i, (g.map C'.subtype).coeff i ∈ closure (C : Set M) := fun i => by
    rw [coeff_map, ← hC']
    exact (g.coeff i).2
  have hmem : a ∈ C' := by
    rw [← SetLike.mem_coe, hC']
    exact mem_closure_of_eval_eq_zero (hg.map _) hcoeff ha.eq_zero
  have h : C'.subtype (g.eval ⟨a, hmem⟩) = 0 := by
    rw [← eval₂_at_apply, ← eval_map]
    exact ha.eq_zero
  exact ⟨⟨a, hmem⟩, Subtype.val_injective (by simpa using h)⟩

end Singularity.NormField

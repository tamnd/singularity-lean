/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Wild.InsideExchange

/-!
# The monomial coordinates as lifted monomials

An input of item W12 of Statement M in the inside case: the sets `P` and `Q` of factors and small elements that the descent datum from the exchange point (`isInsideDescentDatum_of_exchange`) needs, with every monomial coordinate of the chart a lifted monomial. Let `S` be a regular local chart of `L` and `S.coord i = w₀ + a₁ U'` with `|w₀ - S.coord i| < |n_i|`, where `w₀`, `a₁` and the coordinates `S.coord j` for `j ≠ i` lie in `l'` and `a₁ ≠ 0`. Then for every finite set `P₀` of nonzero elements of `l'` there are finite sets `P ⊇ P₀ ∪ {a₁}` of nonzero elements of `l'` and `Q` of lifted monomials over `P` of absolute value less than `1` such that every monomial coordinate `z_j` is a lifted monomial over `P` and `Q`.

## Main results

* `exists_isLiftedMonomial_coord`: the statement above.

## Proof

Take `P = {a₁} ∪ P₀ ∪ {z_j : j ≠ i}`, with `w₀` added when `i` is a monomial coordinate. A coordinate `z_j` with `j ≠ i` lies in `P`. When `i` is the monomial coordinate `z_j`, then `n_i = z_j`, so `|w₀| = |z_j|`, in particular `w₀ ≠ 0`, and `m = a₁ U' / w₀` has `|m| = |z_j - w₀| / |z_j| < 1`; take `Q = {m}`, so that `z_j = w₀ (1 + m)` and `m = U' a₁ w₀⁻¹` are lifted monomials. Otherwise `Q` is empty.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **The monomial coordinates as lifted monomials** (an input of item W12 of Statement M, the inside case). Let `S` be a regular local chart of `L` with `S.coord i = w₀ + a₁ U'` and `|w₀ - S.coord i| < |n_i|`, where `w₀`, `a₁` and the coordinates `S.coord j` for `j ≠ i` lie in `l'` and `a₁ ≠ 0`, and let `P₀` be a finite set of nonzero elements of `l'`. Then there are finite sets `P` and `Q` with `a₁ ∈ P`, `P₀ ⊆ P`, the elements of `P` nonzero in `l'`, the elements of `Q` lifted monomials over `P` of absolute value less than `1`, and every monomial coordinate `z_j` of `S` a lifted monomial over `P` and `Q`. These are the hypotheses `ha₁P`, `hP₀P`, `hP`, `hQ` and `hcoord` of `isInsideDescentDatum_of_exchange`. -/
theorem exists_isLiftedMonomial_coord {L l' : IntermediateField k (HahnSeries ℝ κ)}
    {S : Chart k κ} (hS : IsRegularLocalChart L S) {i : S.Idx} {w₀ a₁ U' : HahnSeries ℝ κ}
    (R₀ : Subalgebra k (HahnSeries ℝ κ)) (hzi : S.coord i = w₀ + a₁ * U')
    (hwz : absVal (w₀ - S.coord i) < absVal (S.normalizer i))
    (hw₀ : w₀ ∈ l') (ha₁ : a₁ ∈ l') (ha₁0 : a₁ ≠ 0)
    (hzl : ∀ j, j ≠ i → S.coord j ∈ l')
    (P₀ : Finset (HahnSeries ℝ κ)) (hP₀ : ∀ p ∈ P₀, p ∈ l' ∧ p ≠ 0) :
    ∃ P Q : Finset (HahnSeries ℝ κ), a₁ ∈ P ∧ P₀ ⊆ P ∧ (∀ p ∈ P, p ∈ l' ∧ p ≠ 0) ∧
      (∀ m ∈ Q, absVal m < 1 ∧ IsLiftedMonomial R₀ U' P ∅ m) ∧
      ∀ j, IsLiftedMonomial R₀ U' P Q (S.z j) := by
  classical
  have hunit : IsUnitIn R₀ 1 := ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩
  obtain ⟨m, hm⟩ : ∃ m : HahnSeries ℝ κ, m = a₁ * U' / w₀ := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (HahnSeries ℝ κ), P = insert a₁
      ((Finset.univ.filter fun j : Fin S.r => Sum.inl j = i).image (fun _ => w₀) ∪
        (P₀ ∪ (Finset.univ.filter fun j : Fin S.r => Sum.inl j ≠ i).image S.z)) := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : Finset (HahnSeries ℝ κ),
      Q = (Finset.univ.filter fun j : Fin S.r => Sum.inl j = i).image fun _ => m := ⟨_, rfl⟩
  have ha₁P : a₁ ∈ P := by rw [hPdef]; exact Finset.mem_insert_self _ _
  have hw₀P : ∀ j : Fin S.r, Sum.inl j = i → w₀ ∈ P := fun j hj => by
    rw [hPdef]
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)))
  have hP₀P : P₀ ⊆ P := fun p hp => by
    rw [hPdef]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_left _ hp))
  have hzP : ∀ j : Fin S.r, Sum.inl j ≠ i → S.z j ∈ P := fun j hj => by
    rw [hPdef]
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))))
  -- When `i` is the monomial coordinate `z_j`, then `|w₀| = |z_j|`, so `w₀ ≠ 0`.
  have hw : ∀ j : Fin S.r, Sum.inl j = i → absVal w₀ = absVal (S.z j) := fun j hj => by
    subst hj
    exact Valuation.map_eq_of_sub_lt _ hwz
  have hw₀0 : ∀ j : Fin S.r, Sum.inl j = i → w₀ ≠ 0 := fun j hj h => hS.z_ne_zero j
    ((Valuation.zero_iff _).1 (by rw [← hw j hj, h, map_zero]))
  have hP : ∀ p ∈ P, p ∈ l' ∧ p ≠ 0 := by
    intro p hp
    rw [hPdef] at hp
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    rcases hp with rfl | ⟨j, hj, rfl⟩ | hp | ⟨j, hj, rfl⟩
    · exact ⟨ha₁, ha₁0⟩
    · exact ⟨hw₀, hw₀0 j hj⟩
    · exact hP₀ p hp
    · exact ⟨hzl _ hj, hS.z_ne_zero j⟩
  -- When `i` is the monomial coordinate `z_j`, then `|m| < 1`.
  have hmsmall : ∀ j : Fin S.r, Sum.inl j = i → absVal m < 1 := by
    intro j hj
    have hw0 : absVal w₀ ≠ 0 := (Valuation.ne_zero_iff _).2 (hw₀0 j hj)
    have hwj := hw j hj
    subst hj
    have hwz' : absVal (w₀ - S.z j) < absVal (S.z j) := hwz
    have hd : a₁ * U' = S.z j - w₀ := by
      have h : S.coord (Sum.inl j) = S.z j := rfl
      rw [← h, hzi, add_sub_cancel_left]
    rw [hm, map_div₀, hd, div_lt_one₀ (pos_iff_ne_zero.2 hw0), Valuation.map_sub_swap, hwj]
    exact hwz'
  refine ⟨P, Q, ha₁P, hP₀P, hP, fun x hx => ?_, fun j => ?_⟩
  · -- `m = U' a₁ w₀⁻¹`, also when `a₁ = w₀`.
    rw [hQdef] at hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hji := (Finset.mem_filter.1 hj).2
    refine ⟨hmsmall j hji, 1, 1,
      fun p => (if p = a₁ then 1 else 0) - (if p = w₀ then 1 else 0), 0, hunit, ?_⟩
    have hprod : ∏ p ∈ P, p ^ ((if p = a₁ then (1 : ℤ) else 0) - (if p = w₀ then 1 else 0)) =
        a₁ / w₀ := by
      rw [Finset.prod_congr rfl fun p hp => zpow_sub₀ (hP p hp).2
          (if p = a₁ then (1 : ℤ) else 0) (if p = w₀ then 1 else 0),
        Finset.prod_div_distrib,
        Finset.prod_eq_single a₁ (fun b _ hb => by rw [ite_eq_right hb, zpow_zero])
          (fun h => absurd ha₁P h),
        Finset.prod_eq_single w₀ (fun b _ hb => by rw [ite_eq_right hb, zpow_zero])
          (fun h => absurd (hw₀P j hji) h), ite_eq_left rfl, ite_eq_left rfl, zpow_one, zpow_one]
    beta_reduce
    rw [hprod, Finset.prod_empty, mul_one, one_mul, zpow_one, hm]
    ring
  · by_cases hj : Sum.inl j = i
    · -- `z_j = w₀ (1 + m)`.
      refine ⟨1, 0, fun p => if p = w₀ then 1 else 0, fun x => if x = m then 1 else 0, hunit, ?_⟩
      have hQm : Q = {m} := by
        rw [hQdef]
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => ⟨j, hj, h.symm⟩⟩
      have hz : S.z j = S.coord i := by rw [← hj]; rfl
      beta_reduce
      rw [hQm, Finset.prod_singleton, ite_eq_left rfl, zpow_one,
        Finset.prod_eq_single w₀ (fun b _ hb => by rw [ite_eq_right hb, zpow_zero])
          (fun h => absurd (hw₀P j hj) h), ite_eq_left rfl, zpow_one, zpow_zero, mul_one, one_mul,
        hz, hzi, hm, mul_add, mul_one, mul_div_assoc', mul_comm w₀, mul_div_assoc,
        div_self (hw₀0 j hj), mul_one]
    · exact isLiftedMonomial_of_mem (hzP j hj)

end Singularity.Monomialization

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Singularity.Monomialization.Induction.GaussNorm

/-!
# Partial fractions over the residue classes of the closed unit disc

This file is PR 2 of row 3 of the plan for (O') in the proof of Statement F (issue #1434), used for the removal of the poles in the descent on levels (Handbook Section 19.3, subsection "The descent on levels"). Let `P` be an algebraically closed field with a valuation `w`, written multiplicatively as an absolute value, and let `H ≠ 0` be a polynomial over `P`.

* `Singularity.Overconvergence.exists_eq_mul_monic_of_roots`: the roots of `H` in the open disc `D(c, s⁻)` split off as a monic factor `Qc`, and the other factor `H₂` has its roots outside that disc.
* `Singularity.Overconvergence.exists_partialFraction`: for coprime `Qc` and `H₂` with `Qc` monic, every `G` is `A H₂ + E Qc` with `deg A < deg Qc`.
* `Singularity.Overconvergence.gaussNorm_mul_le_add_mul`: the orthogonality of the principal part. If the roots of `Qc` are in the open disc `D(0, r⁻)`, those of `H₂` outside the closed disc `D(0, r)`, and `deg A < deg Qc`, then `‖A‖_r ‖H₂‖_r ≤ ‖A H₂ + E Qc‖_r`.
* `Singularity.Overconvergence.gaussNorm_one_le_of_degree_lt`: a bound `‖A‖_r ≤ δ r^d` for `r ≤ 1` and `deg A < d` gives `‖A‖_1 ≤ δ`.
* `Singularity.Overconvergence.exists_classDecomposition`: all residue classes of the closed unit disc at once. The roots of `H` in the closed unit disc fall into finitely many classes `D(c_j, 1⁻)` with `|c_j - c_j'| = 1`, `H = (∏_j Qc_j) Ho` with `Ho` without roots in the closed unit disc, and every `G_m` is `∑_j A_mj ∏_(j' ≠ j) Qc_j' Ho + Go_m ∏_j Qc_j` with `deg A_mj < deg Qc_j`.

## The proof of the orthogonality

Let `M = ‖A H₂‖_r` and let `ι = ι_r(A H₂) = ι_r(A) + ι_r(H₂)`. No root of `H₂` is in the closed disc, so `ι_r(H₂) = 0` and `ι < deg Qc`. Every root of `Qc` is in the open disc, so `i_r(E Qc) ≥ i_r(Qc) = deg Qc`. If `‖E Qc‖_r ≤ M`, the coefficient of index `ι` of `E Qc` is below `M r^(-ι)`, so the coefficient of index `ι` of the sum has size `M r^(-ι)`. Otherwise the coefficient of index `i_r(E Qc)` of the sum has size `‖E Qc‖_r r^(-i_r(E Qc)) > M r^(-i_r(E Qc))`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal
open Singularity.Monomialization

namespace Singularity.Overconvergence

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- The roots of `H` in the open disc `D(c, s⁻)` split off as a monic factor. -/
theorem exists_eq_mul_monic_of_roots [IsAlgClosed P] {H : P[X]} (hH : H ≠ 0) (c : P) (s : ℝ≥0) :
    ∃ Qc H₂ : P[X], H = Qc * H₂ ∧ Qc.Monic ∧ H₂ ≠ 0 ∧ (∀ z ∈ Qc.roots, w (z - c) < s) ∧
      ∀ z ∈ H₂.roots, s ≤ w (z - c) := by
  classical
  have hl : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hH
  refine ⟨((H.roots.filter fun z => w (z - c) < s).map fun a => X - C a).prod,
    C H.leadingCoeff * ((H.roots.filter fun z => ¬ w (z - c) < s).map fun a => X - C a).prod,
    ?_, monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a,
    mul_ne_zero (C_ne_zero.2 hl) (prod_X_sub_C_ne_zero _), fun z hz => ?_, fun z hz => ?_⟩
  · calc H = C H.leadingCoeff * (H.roots.map fun a => X - C a).prod :=
          (C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree).symm
      _ = _ := by
          conv_lhs => rw [← Multiset.filter_add_not (fun z => w (z - c) < s) H.roots]
          rw [Multiset.map_add, Multiset.prod_add]
          ring
  · rw [roots_multiset_prod_X_sub_C] at hz
    exact (Multiset.mem_filter.1 hz).2
  · rw [roots_C_mul _ hl, roots_multiset_prod_X_sub_C] at hz
    exact not_lt.1 (Multiset.mem_filter.1 hz).2

/-- **Partial fractions.** For coprime `Qc` and `H₂` with `Qc` monic, every `G` is `A H₂ + E Qc`
with `deg A < deg Qc`. -/
theorem exists_partialFraction {Qc H₂ : P[X]} (hQc : Qc.Monic) (hcop : IsCoprime Qc H₂)
    (G : P[X]) : ∃ A E : P[X], G = A * H₂ + E * Qc ∧ A.degree < Qc.degree := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨(G * b) %ₘ Qc, (G * b) /ₘ Qc * H₂ + G * a, ?_, degree_modByMonic_lt _ hQc⟩
  have h := modByMonic_add_div (G * b) Qc
  linear_combination (-H₂) * h - G * hab

/-- A polynomial over an algebraically closed field without roots in the closed disc `D(0, r)`
has `ι_r = 0`. -/
theorem gaussIndex_eq_zero_of_roots [IsAlgClosed P] {r : ℝ≥0} (hr : 0 < r) {H : P[X]}
    (hH : H ≠ 0) (hHr : ∀ z ∈ H.roots, r < w z) : gaussIndex w r H = 0 := by
  classical
  have h := gaussIndex_C_mul_prod (v := w) hr (leadingCoeff_ne_zero.2 hH) H.roots
  rw [C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree] at h
  rw [h, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  exact fun z hz => not_le.2 (hHr z hz)

/-- A monic polynomial over an algebraically closed field with all its roots in the open disc
`D(0, r⁻)` has `i_r` equal to its degree. -/
theorem gaussIndexMin_eq_natDegree_of_roots [IsAlgClosed P] {r : ℝ≥0} (hr : 0 < r) {Qc : P[X]}
    (hQc : Qc.Monic) (hQr : ∀ z ∈ Qc.roots, w z < r) : gaussIndexMin w r Qc = Qc.natDegree := by
  classical
  have h := gaussIndexMin_C_mul_prod (v := w) hr (one_ne_zero (α := P)) Qc.roots
  rw [C_1, one_mul, prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQc
    IsAlgClosed.card_roots_eq_natDegree, Multiset.filter_eq_self.2 hQr,
    IsAlgClosed.card_roots_eq_natDegree] at h
  exact h

/-- The index `ι_r(A)` of a nonzero polynomial is at most its degree. -/
theorem gaussIndex_le_natDegree {r : ℝ≥0} (hr : 0 < r) {A : P[X]} (hA : A ≠ 0) :
    gaussIndex w r A ≤ A.natDegree := by
  refine le_natDegree_of_ne_zero fun h0 => ?_
  have h := (gaussIndex_spec (v := w) hr hA).1
  rw [h0, map_zero, zero_mul] at h
  exact (gaussNorm_pos (v := w) hr hA).ne h

/-- **Orthogonality of the principal part at radius `r`.** If the roots of `Qc` are in the open
disc `D(0, r⁻)`, the roots of `H₂` are outside the closed disc `D(0, r)` and `deg A < deg Qc`, then
`‖A‖_r ‖H₂‖_r ≤ ‖A H₂ + E Qc‖_r`. -/
theorem gaussNorm_mul_le_add_mul [IsAlgClosed P] {r : ℝ≥0} (hr : 0 < r) {A E Qc H₂ : P[X]}
    (hQc : Qc.Monic) (hQr : ∀ z ∈ Qc.roots, w z < r) (hH₂r : ∀ z ∈ H₂.roots, r < w z)
    (hA : A.degree < Qc.degree) :
    gaussNorm w r A * gaussNorm w r H₂ ≤ gaussNorm w r (A * H₂ + E * Qc) := by
  have h0 : gaussNorm w r (0 : P[X]) = 0 := by simp [gaussNorm]
  rcases eq_or_ne A 0 with rfl | hA0
  · rw [h0, zero_mul]
    exact zero_le
  rcases eq_or_ne H₂ 0 with rfl | hH0
  · rw [h0, mul_zero]
    exact zero_le
  rw [← gaussNorm_mul hr hA0 hH0]
  rcases eq_or_ne E 0 with rfl | hE0
  · rw [zero_mul, add_zero]
  have hAH : A * H₂ ≠ 0 := mul_ne_zero hA0 hH0
  have hiQ : gaussIndex w r (A * H₂) < Qc.natDegree := by
    rw [gaussIndex_mul hr hA0 hH0, gaussIndex_eq_zero_of_roots hr hH0 hH₂r, add_zero]
    exact (gaussIndex_le_natDegree hr hA0).trans_lt (natDegree_lt_natDegree hA0 hA)
  have hmin : Qc.natDegree ≤ gaussIndexMin w r (E * Qc) := by
    rw [gaussIndexMin_mul hr hE0 hQc.ne_zero, gaussIndexMin_eq_natDegree_of_roots hr hQc hQr]
    exact Nat.le_add_left _ _
  obtain ⟨hi1, -⟩ := gaussIndex_spec (v := w) hr hAH
  obtain ⟨hj1, hj2⟩ := gaussIndexMin_spec (v := w) (r := r) (E * Qc)
  rcases le_or_gt (gaussNorm w r (E * Qc)) (gaussNorm w r (A * H₂)) with hle | hlt
  · set i := gaussIndex w r (A * H₂)
    have hlt' : w ((E * Qc).coeff i) * r ^ i < w ((A * H₂).coeff i) * r ^ i :=
      (hj2 i (hiQ.trans_le hmin)).trans_le (hle.trans hi1.symm.le)
    have h := le_gaussNorm (v := w) (r := r) (A * H₂ + E * Qc) i
    rwa [coeff_add, w.map_add_eq_of_lt_left (lt_of_mul_lt_mul_right hlt' zero_le),
      hi1] at h
  · set j := gaussIndexMin w r (E * Qc)
    have hlt' : w ((A * H₂).coeff j) * r ^ j < w ((E * Qc).coeff j) * r ^ j :=
      (le_gaussNorm _ j).trans_lt (hlt.trans_eq hj1.symm)
    have h := le_gaussNorm (v := w) (r := r) (A * H₂ + E * Qc) j
    rw [coeff_add, w.map_add_eq_of_lt_right (lt_of_mul_lt_mul_right hlt' zero_le),
      hj1] at h
    exact hlt.le.trans h

/-- A bound `‖A‖_r ≤ δ r^d` at a radius `0 < r ≤ 1` for a polynomial of degree below `d` gives
`‖A‖_1 ≤ δ`. -/
theorem gaussNorm_one_le_of_degree_lt {A : P[X]} {d : ℕ} (hA : A.natDegree < d) {r δ : ℝ≥0}
    (hr0 : 0 < r) (hr : r ≤ 1) (h : gaussNorm w r A ≤ δ * r ^ d) : gaussNorm w 1 A ≤ δ := by
  refine gaussNorm_le fun j => ?_
  rw [one_pow, mul_one]
  by_cases hj : j ≤ A.natDegree
  · have h1 := (le_gaussNorm (v := w) (r := r) A j).trans h
    have hd : d = (d - j) + j := by omega
    rw [hd, pow_add, ← mul_assoc] at h1
    exact (le_of_mul_le_mul_right h1 (pow_pos hr0 j)).trans
      (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hr))
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero]
    exact zero_le

/-- The product over `univ.erase a` is the product of the family with `1` at `a`. -/
private theorem prod_erase_eq_prod_update {n : ℕ} (f : Fin n → P[X]) (a : Fin n) :
    ∏ x ∈ Finset.univ.erase a, f x = ∏ x, Function.update f a 1 x := by
  rw [Finset.prod_update_of_mem (Finset.mem_univ a), one_mul, Finset.sdiff_singleton_eq_erase]

/-- The class decomposition with the centres `c_j` among the roots of the `Qc_j`, by strong
induction on the degree of `H`. -/
private theorem classDecomposition_aux [IsAlgClosed P] {ι : Type*} (n : ℕ) :
    ∀ (G : ι → P[X]) (H : P[X]), H.natDegree = n → H ≠ 0 →
    ∃ (k : ℕ) (c : Fin k → P) (Qc : Fin k → P[X]) (A : ι → Fin k → P[X]) (Ho : P[X])
      (Go : ι → P[X]),
      (∀ j, w (c j) ≤ 1 ∧ (Qc j).Monic ∧ (∀ z ∈ (Qc j).roots, w (z - c j) < 1) ∧
        c j ∈ (Qc j).roots) ∧
      (∀ j j', j ≠ j' → w (c j - c j') = 1) ∧
      Ho ≠ 0 ∧ (∀ z ∈ Ho.roots, 1 < w z) ∧ H = (∏ j, Qc j) * Ho ∧
      ∀ m, (∀ j, (A m j).degree < (Qc j).degree) ∧
        G m = (∑ j, A m j * ((∏ j' ∈ Finset.univ.erase j, Qc j') * Ho)) + Go m * ∏ j, Qc j := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G H hn hH
  by_cases hroot : ∃ z ∈ H.roots, w z ≤ 1
  · obtain ⟨c, hcR, hc1⟩ := hroot
    obtain ⟨Q0, H₂, hHQ, hQ0, hH₂, hQr, hH₂r⟩ := exists_eq_mul_monic_of_roots (w := w) hH c 1
    have hQH : Q0 * H₂ ≠ 0 := mul_ne_zero hQ0.ne_zero hH₂
    have hcQ : c ∈ Q0.roots := by
      rw [hHQ, roots_mul hQH] at hcR
      rcases Multiset.mem_add.1 hcR with h | h
      · exact h
      · have h1 := hH₂r c h
        rw [sub_self, map_zero] at h1
        exact absurd h1 (not_le.2 zero_lt_one)
    have hdeg : H₂.natDegree < n := by
      have hpos : 0 < Q0.natDegree :=
        (Multiset.card_pos_iff_exists_mem.2 ⟨c, hcQ⟩).trans_le (card_roots' Q0)
      rw [← hn, hHQ, natDegree_mul hQ0.ne_zero hH₂]
      omega
    have hcop : IsCoprime Q0 H₂ := by
      rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed P P Q0 H₂]
      intro a
      by_contra hcon
      push Not at hcon
      exact absurd ((hH₂r a ((mem_roots hH₂).2 hcon.2)).trans_lt
        (hQr a ((mem_roots hQ0.ne_zero).2 hcon.1))) (lt_irrefl _)
    choose A0 E hGE hA0 using fun m => exists_partialFraction hQ0 hcop (G m)
    obtain ⟨k, c', Qc', A', Ho, Go, hcls, hdist, hHo, hHor, hH₂eq, hG'⟩ := ih _ hdeg E H₂ rfl hH₂
    have hfar : ∀ j, w (c' j - c) = 1 := fun j => by
      have hroot : c' j ∈ H₂.roots := by
        refine (mem_roots hH₂).2 ?_
        rw [IsRoot, hH₂eq, eval_mul, eval_prod,
          Finset.prod_eq_zero (f := fun x => (Qc' x).eval (c' j)) (Finset.mem_univ j)
            ((mem_roots (hcls j).2.1.ne_zero).1 (hcls j).2.2.2), zero_mul]
      refine le_antisymm ((Valuation.map_sub w _ _).trans (max_le (hcls j).1 hc1)) ?_
      exact hH₂r _ hroot
    refine ⟨k + 1, Fin.cons c c', Fin.cons Q0 Qc', fun m => Fin.cons (A0 m) (A' m), Ho, Go,
      fun j => ?_, fun j j' hjj' => ?_, hHo, hHor, ?_, fun m => ⟨fun j => ?_, ?_⟩⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        exact ⟨hc1, hQ0, hQr, hcQ⟩
      · simp only [Fin.cons_succ]
        exact hcls j
    · induction j using Fin.cases with
      | zero =>
        induction j' using Fin.cases with
        | zero => exact absurd rfl hjj'
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          rw [Valuation.map_sub_swap]
          exact hfar j'
      | succ j =>
        induction j' using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact hfar j
        | succ j' =>
          simp only [Fin.cons_succ]
          exact hdist j j' fun h => hjj' (h ▸ rfl)
    · rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hHQ, hH₂eq]
      ring
    · induction j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact hA0 m
      | succ j =>
        simp only [Fin.cons_succ]
        exact (hG' m).1 j
    · have he0 : ∏ x ∈ Finset.univ.erase (0 : Fin (k + 1)), (Fin.cons Q0 Qc' : Fin (k + 1) → P[X]) x =
          ∏ x, Qc' x := by
        rw [prod_erase_eq_prod_update, Fin.update_cons_zero, Fin.prod_univ_succ]
        simp
      have heS : ∀ j : Fin k, ∏ x ∈ Finset.univ.erase j.succ,
          (Fin.cons Q0 Qc' : Fin (k + 1) → P[X]) x = Q0 * ∏ x ∈ Finset.univ.erase j, Qc' x := by
        intro j
        rw [prod_erase_eq_prod_update, ← Fin.cons_update, Fin.prod_univ_succ,
          prod_erase_eq_prod_update]
        simp
      rw [Fin.sum_univ_succ, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, he0, heS]
      rw [hGE m, (hG' m).2, hH₂eq, add_mul, Finset.sum_mul]
      have h : ∀ j, A' m j * ((∏ x ∈ Finset.univ.erase j, Qc' x) * Ho) * Q0 =
          A' m j * ((Q0 * ∏ x ∈ Finset.univ.erase j, Qc' x) * Ho) := fun j => by ring
      simp only [h]
      ring
  · push Not at hroot
    refine ⟨0, Fin.elim0, Fin.elim0, fun _ => Fin.elim0, H, G, fun j => j.elim0,
      fun j => j.elim0, hH, hroot, by simp, fun m => ⟨fun j => j.elim0, by simp⟩⟩

/-- **All residue classes of the closed unit disc at once.** The roots of `H` in the closed unit
disc fall into finitely many classes `D(c_j, 1⁻)` with `|c_j - c_j'| = 1`, `H = (∏_j Qc_j) Ho`
where `Ho` has no root in the closed unit disc, and every `G_m` is
`∑_j A_mj ∏_(j' ≠ j) Qc_j' Ho + Go_m ∏_j Qc_j` with `deg A_mj < deg Qc_j`. -/
theorem exists_classDecomposition [IsAlgClosed P] {ι : Type*} [Fintype ι] (G : ι → P[X])
    {H : P[X]} (hH : H ≠ 0) :
    ∃ (k : ℕ) (c : Fin k → P) (Qc : Fin k → P[X]) (A : ι → Fin k → P[X]) (Ho : P[X])
      (Go : ι → P[X]),
      (∀ j, w (c j) ≤ 1 ∧ (Qc j).Monic ∧ ∀ z ∈ (Qc j).roots, w (z - c j) < 1) ∧
      (∀ j j', j ≠ j' → w (c j - c j') = 1) ∧
      Ho ≠ 0 ∧ (∀ z ∈ Ho.roots, 1 < w z) ∧ H = (∏ j, Qc j) * Ho ∧
      ∀ m, (∀ j, (A m j).degree < (Qc j).degree) ∧
        G m = (∑ j, A m j * ((∏ j' ∈ Finset.univ.erase j, Qc j') * Ho)) + Go m * ∏ j, Qc j := by
  obtain ⟨k, c, Qc, A, Ho, Go, hcls, hdist, hHo, hHor, hHeq, hG⟩ :=
    classDecomposition_aux (w := w) H.natDegree G H rfl hH
  exact ⟨k, c, Qc, A, Ho, Go, fun j => ⟨(hcls j).1, (hcls j).2.1, (hcls j).2.2.1⟩, hdist, hHo,
    hHor, hHeq, hG⟩

end Singularity.Overconvergence

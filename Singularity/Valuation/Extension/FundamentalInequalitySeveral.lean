/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Tactic.Ring
import Singularity.Valuation.Extension.ApproximationIncomparable
import Singularity.Valuation.Extension.RamificationResidueBound

/-!
# The fundamental inequality for several extensions in rank 1

This file proves Volume 3, Theorem 3.1.2 of the handbook (the fundamental inequality) for several extensions `w_1, ..., w_g` of a valuation, when the value groups of the `w_i` are archimedean. It also proves the approximation theorem in rank 1 for finitely many pairwise incomparable valuation rings of a field `K`: one element of `K` approximates given targets at all the rings at once.

Mathlib writes valuations multiplicatively. So a large additive value is a small multiplicative value, and `w(u - 1) > 0` of the handbook is `w(u - 1) < 1` here.

The approximation theorem is a sum. For each index `l`, Lemma 3.1.5 (2) gives `u_l` close to `1` at `A_l` and close to `0` at the other rings, and `x = ∑ a_l u_l` approximates `a_i` at `A_i`.

The proof of the fundamental inequality follows the handbook. Let `V_1, ..., V_g` be distinct valuation rings of `L` with the same intersection with `K`. For each `l` choose elements `x_{lj}` with values in distinct cosets of the values of `K` and elements `y_{lk}` with independent residues, and put `b_{ljk} = x_{lj} y_{lk}`. If there are `u_l` with `w_l(u_l) = 1` and `w_i(u_l b_{ljk}) < w_i(x_{ij'})` for all `i ≠ l`, then the elements `u_l b_{ljk}` are linearly independent over `K` (`ValuationSubring.linearIndependent_sigma_of_valuation`). Take a coefficient `c` with the largest value, at the index `i`. Lemma 2.1.2 for `w_i` shows that the term with index `i` has value at least `w_i(c x_{ij})`, and the hypothesis on the `u_l` shows that each other term has a smaller value. This part does not use the rank. In rank 1, Lemma 3.1.5 (2) gives such `u_l` (`ValuationSubring.exists_valuation_eq_one_forall_valuation_mul_lt`).

## Main results

* `Singularity.ValuationSubring.exists_valuation_sub_lt_of_not_le`: the approximation theorem for finitely many pairwise incomparable valuation rings with archimedean value groups. For targets `a_i ∈ K` and nonzero values `γ_i` there is `x ∈ K` with `v_i(x - a_i) < γ_i` for each `i`.
* `Singularity.ValuationSubring.linearIndependent_sigma_of_valuation`: the elements `u_l b_{ljk}` are linearly independent over `K`, for each rank.
* `Singularity.ValuationSubring.sum_card_mul_card_le_finrank_of_valuation`: so their number is at most `[L : K]`.
* `Singularity.ValuationSubring.exists_valuation_eq_one_forall_valuation_mul_lt`: the elements `u_l` exist when the value groups are archimedean.
* `Singularity.ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank`: Theorem 3.1.2 of the handbook, `∑ e_i f_i ≤ n`, for distinct extensions with archimedean value groups.

## What is not proved

The fundamental inequality for `g ≥ 2` is not proved when the value groups are not archimedean, that is, for valuations of rank at least 2. The linear independence step holds in each rank, but the elements `u_l` need the approximation with arbitrary precision, and this file proves it only in rank 1. For incomparable valuation rings with a common proper overring the approximation with arbitrary precision is false, so the proof in higher rank must use another argument.

## References

* [ZS2] O. Zariski, P. Samuel, Commutative Algebra, Volume II, Chapter VI.
* [EP05] A. J. Engler, A. Prestel, Valued Fields, Section 2.4 and Section 3.3.
-/

open Finset IsLocalRing

namespace Singularity

/-- **A common lower bound** (a step of the proof of Volume 3, Theorem 3.1.2 of the handbook). For finitely many nonzero values `θ_t` there is a nonzero value `γ ≤ 1` with `γ ≤ θ_t` for each `t`. Take the product of the values `min θ_t 1`. -/
theorem exists_ne_zero_le_one_forall_le {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {τ : Type*} [Fintype τ] (θ : τ → Γ₀) (hθ : ∀ t, θ t ≠ 0) :
    ∃ γ : Γ₀, γ ≠ 0 ∧ γ ≤ 1 ∧ ∀ t, γ ≤ θ t := by
  classical
  refine ⟨∏ t, min (θ t) 1, ?_, ?_, fun t => ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro t _
    exact (lt_min (zero_lt_iff.mpr (hθ t)) zero_lt_one).ne'
  · exact Finset.prod_le_one fun t _ => min_le_right _ _
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
    calc min (θ t) 1 * ∏ t' ∈ Finset.univ.erase t, min (θ t') 1 ≤ min (θ t) 1 * 1 :=
          mul_le_mul' le_rfl (Finset.prod_le_one fun t' _ => min_le_right _ _)
      _ = min (θ t) 1 := mul_one _
      _ ≤ θ t := min_le_left _ _

section Approximation

variable {K : Type*} [Field K]

/-- **The approximation theorem in rank 1** (Volume 3, the approximation theorem for incomparable valuation rings, which the handbook uses for Theorem 3.1.2). Let `A_i` be finitely many pairwise incomparable valuation rings of `K` with archimedean value groups. Then for targets `a_i ∈ K` and nonzero values `γ_i` there is `x ∈ K` with `v_i(x - a_i) < γ_i` for each `i`. In the additive notation of the handbook, `v_i(x - a_i) > γ_i`. Take `x = ∑ a_l u_l`, with `u_l` from Lemma 3.1.5 (2) (`ValuationSubring.exists_approx_one_of_not_le`). -/
theorem ValuationSubring.exists_valuation_sub_lt_of_not_le {ι : Type*} [Fintype ι]
    (A : ι → ValuationSubring K) (hA : ∀ i j, A i ≤ A j → i = j)
    [∀ j, MulArchimedean (A j).ValueGroup] (a : ι → K) (γ : ∀ j, (A j).ValueGroup)
    (hγ : ∀ j, γ j ≠ 0) : ∃ x : K, ∀ i, (A i).valuation (x - a i) < γ i := by
  classical
  have hm0 : ∀ i l, max ((A i).valuation (a l)) 1 ≠ 0 := fun i l =>
    (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have hδ : ∀ l i, (max ((A i).valuation (a l)) 1)⁻¹ * γ i ≠ 0 := fun l i =>
    mul_ne_zero (inv_ne_zero (hm0 i l)) (hγ i)
  have hu : ∀ l, ∃ u : K,
      (A l).valuation (u - 1) < (max ((A l).valuation (a l)) 1)⁻¹ * γ l ∧
      ∀ i, i ≠ l → (A i).valuation u < (max ((A i).valuation (a l)) 1)⁻¹ * γ i := by
    intro l
    by_cases hne : ∃ j, j ≠ l
    · exact ValuationSubring.exists_approx_one_of_not_le A hA l hne
        (fun i => (max ((A i).valuation (a l)) 1)⁻¹ * γ i) (fun i => hδ l i)
    · refine ⟨1, ?_, fun i hi => (hne ⟨i, hi⟩).elim⟩
      rw [sub_self, map_zero]
      exact zero_lt_iff.mpr (hδ l l)
  choose u hu1 hu2 using hu
  have hkey : ∀ i l (z : K), (A i).valuation z < (max ((A i).valuation (a l)) 1)⁻¹ * γ i →
      (A i).valuation (a l * z) < γ i := by
    intro i l z hz
    rw [map_mul]
    calc (A i).valuation (a l) * (A i).valuation z
        ≤ max ((A i).valuation (a l)) 1 * (A i).valuation z :=
          mul_le_mul' (le_max_left _ _) le_rfl
      _ < max ((A i).valuation (a l)) 1 * ((max ((A i).valuation (a l)) 1)⁻¹ * γ i) :=
          mul_lt_mul_of_pos_left hz (zero_lt_iff.mpr (hm0 i l))
      _ = γ i := mul_inv_cancel_left₀ (hm0 i l) _
  refine ⟨∑ l, a l * u l, fun i => ?_⟩
  have hx : ∑ l, a l * u l - a i =
      a i * (u i - 1) + ∑ l ∈ Finset.univ.erase i, a l * u l := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  rw [hx]
  refine (A i).valuation.map_add_lt (hkey i i _ (hu1 i)) ?_
  refine Valuation.map_sum_lt _ (hγ i) fun l hl => ?_
  exact hkey i l _ (hu2 l i (Finset.ne_of_mem_erase hl).symm)

end Approximation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **Comparison of values of `K`** (a step of the proof of Volume 3, Theorem 3.1.2 of the handbook). Let `V` and `W` be valuation rings of `L` with the same intersection with `K`. Let `a, b ∈ K` with `b ≠ 0` and `w_V(a) ≤ w_V(b)`. Then `w_W(a) ≤ w_W(b)`. -/
theorem ValuationSubring.valuation_algebraMap_le_of_comap_eq {V W : ValuationSubring L}
    (hc : V.comap (algebraMap K L) = W.comap (algebraMap K L)) {a b : K} (hb : b ≠ 0)
    (h : V.valuation (algebraMap K L a) ≤ V.valuation (algebraMap K L b)) :
    W.valuation (algebraMap K L a) ≤ W.valuation (algebraMap K L b) := by
  have hbv : V.valuation (algebraMap K L b) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero (algebraMap K L)).mpr hb
  have hV : V.valuation (algebraMap K L (a / b)) ≤ 1 := by
    rw [map_div₀, map_div₀, div_eq_mul_inv]
    calc V.valuation (algebraMap K L a) * (V.valuation (algebraMap K L b))⁻¹
        ≤ V.valuation (algebraMap K L b) * (V.valuation (algebraMap K L b))⁻¹ :=
          mul_le_mul' h le_rfl
      _ = 1 := mul_inv_cancel₀ hbv
  have hmem : a / b ∈ W.comap (algebraMap K L) := by
    rw [← hc, ValuationSubring.mem_comap]
    exact (V.valuation_le_one_iff _).mp hV
  have hW : W.valuation (algebraMap K L (a / b)) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (ValuationSubring.mem_comap.mp hmem)
  calc W.valuation (algebraMap K L a)
      = W.valuation (algebraMap K L (a / b)) * W.valuation (algebraMap K L b) := by
        rw [← map_mul, ← map_mul, div_mul_cancel₀ a hb]
    _ ≤ 1 * W.valuation (algebraMap K L b) := mul_le_mul' hW le_rfl
    _ = W.valuation (algebraMap K L b) := one_mul _

/-- **Linear independence for several extensions** (Volume 3, proof of Theorem 3.1.2 of the handbook, for each rank). Let `V_l` be finitely many valuation rings of `L` with the same intersection with `K`. For each `l` let `x_{lj} ∈ L^×` and `y_{lk} ∈ V_l` satisfy the hypotheses of Lemma 2.1.2 for `V_l`, in the elementary form of `Singularity.exists_valuation_sum_eq_max`. Let `u_l ∈ L` have `w_l(u_l) = 1` and `w_i(u_l x_{lj} y_{lk}) < w_i(x_{ij'})` for each `i ≠ l` and all `j, k, j'`. Then the elements `u_l x_{lj} y_{lk}` are linearly independent over `K`. -/
theorem ValuationSubring.linearIndependent_sigma_of_valuation {σ : Type*} [Fintype σ]
    (V : σ → ValuationSubring L)
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    {ι κ : σ → Type*} [∀ l, Fintype (ι l)] [∀ l, Fintype (κ l)] {x : ∀ l, ι l → L}
    {y : ∀ l, κ l → L} (hx0 : ∀ l j, x l j ≠ 0)
    (hx : ∀ l j j', j ≠ j' → ∀ a a' : K, a ≠ 0 → a' ≠ 0 →
      (V l).valuation (algebraMap K L a * x l j) ≠ (V l).valuation (algebraMap K L a' * x l j'))
    (hy0 : ∀ l k, (V l).valuation (y l k) ≤ 1)
    (hy : ∀ l, ∀ d : κ l → K, (∀ k, (V l).valuation (algebraMap K L (d k)) ≤ 1) →
      (V l).valuation (∑ k, algebraMap K L (d k) * y l k) < 1 →
      ∀ k, (V l).valuation (algebraMap K L (d k)) < 1)
    {u : σ → L} (hu1 : ∀ l, (V l).valuation (u l) = 1)
    (hu : ∀ l i, i ≠ l → ∀ (q : ι l × κ l) (j : ι i),
      (V i).valuation (u l * (x l q.1 * y l q.2)) < (V i).valuation (x i j)) :
    LinearIndependent K fun p : (Σ l, ι l × κ l) => u p.1 * (x p.1 p.2.1 * y p.1 p.2.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p0
  by_contra hp0
  obtain ⟨⟨i, q0⟩, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p => (V p0.1).valuation (algebraMap K L (g p))) ⟨p0, Finset.mem_univ _⟩
  have hc0 : g ⟨i, q0⟩ ≠ 0 := by
    intro h0
    have h := hp p0 (Finset.mem_univ _)
    rw [h0, map_zero, map_zero, le_zero_iff, Valuation.zero_iff] at h
    exact hp0 ((map_eq_zero (algebraMap K L)).mp h)
  have hle : ∀ p l, (V l).valuation (algebraMap K L (g p)) ≤
      (V l).valuation (algebraMap K L (g ⟨i, q0⟩)) := fun p l =>
    ValuationSubring.valuation_algebraMap_le_of_comap_eq (hc p0.1 l) hc0
      (hp p (Finset.mem_univ _))
  have hcpos : 0 < (V i).valuation (algebraMap K L (g ⟨i, q0⟩)) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact (map_ne_zero (algebraMap K L)).mpr hc0
  obtain ⟨S, hS⟩ : ∃ S : σ → L, ∀ l,
      S l = ∑ q : ι l × κ l, algebraMap K L (g ⟨l, q⟩) * (x l q.1 * y l q.2) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∑ l, u l * S l = 0 := by
    rw [← hg, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Algebra.smul_def]
    ring
  set R := (V i).valuation (algebraMap K L (g ⟨i, q0⟩) * x i q0.1) with hRdef
  have hR0 : R ≠ 0 := by
    rw [hRdef, map_mul]
    refine mul_ne_zero hcpos.ne' ?_
    rw [Valuation.ne_zero_iff]
    exact hx0 i q0.1
  have hRi : R ≤ (V i).valuation (u i * S i) := by
    have : Nonempty (ι i) := ⟨q0.1⟩
    have : Nonempty (κ i) := ⟨q0.2⟩
    obtain ⟨p', hp'eq, hp'max⟩ :=
      exists_valuation_sum_eq_max (V i) (hx i) (hy0 i) (hy i) (fun q => g ⟨i, q⟩)
    rw [map_mul, hu1 i, one_mul, hS, hp'eq]
    exact hp'max q0
  have hlt : ∀ l, l ≠ i → (V i).valuation (u l * S l) < R := by
    intro l hli
    have hexp : u l * S l =
        ∑ q : ι l × κ l, algebraMap K L (g ⟨l, q⟩) * (u l * (x l q.1 * y l q.2)) := by
      rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      ring
    rw [hexp]
    refine Valuation.map_sum_lt _ hR0 fun q _ => ?_
    rw [map_mul, hRdef, map_mul]
    calc (V i).valuation (algebraMap K L (g ⟨l, q⟩)) *
          (V i).valuation (u l * (x l q.1 * y l q.2))
        ≤ (V i).valuation (algebraMap K L (g ⟨i, q0⟩)) *
            (V i).valuation (u l * (x l q.1 * y l q.2)) :=
          mul_le_mul' (hle ⟨l, q⟩ i) le_rfl
      _ < (V i).valuation (algebraMap K L (g ⟨i, q0⟩)) * (V i).valuation (x i q0.1) :=
          mul_lt_mul_of_pos_left (hu l i (Ne.symm hli) q q0.1) hcpos
  have hrest : (V i).valuation (∑ l ∈ Finset.univ.erase i, u l * S l) < R :=
    Valuation.map_sum_lt _ hR0 fun l hl => hlt l (Finset.ne_of_mem_erase hl)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hsum
  have hneg : u i * S i = -∑ l ∈ Finset.univ.erase i, u l * S l :=
    eq_neg_of_add_eq_zero_left hsum
  rw [hneg, Valuation.map_neg] at hRi
  exact absurd (lt_of_le_of_lt hRi hrest) (lt_irrefl R)

/-- **The count for several extensions** (Volume 3, proof of Theorem 3.1.2 of the handbook, for each rank). With the hypotheses of `ValuationSubring.linearIndependent_sigma_of_valuation`, the sum over `l` of the number of the `x_{lj}` times the number of the `y_{lk}` is at most `[L : K]`. -/
theorem ValuationSubring.sum_card_mul_card_le_finrank_of_valuation [FiniteDimensional K L]
    {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L)
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    {ι κ : σ → Type*} [∀ l, Fintype (ι l)] [∀ l, Fintype (κ l)] {x : ∀ l, ι l → L}
    {y : ∀ l, κ l → L} (hx0 : ∀ l j, x l j ≠ 0)
    (hx : ∀ l j j', j ≠ j' → ∀ a a' : K, a ≠ 0 → a' ≠ 0 →
      (V l).valuation (algebraMap K L a * x l j) ≠ (V l).valuation (algebraMap K L a' * x l j'))
    (hy0 : ∀ l k, (V l).valuation (y l k) ≤ 1)
    (hy : ∀ l, ∀ d : κ l → K, (∀ k, (V l).valuation (algebraMap K L (d k)) ≤ 1) →
      (V l).valuation (∑ k, algebraMap K L (d k) * y l k) < 1 →
      ∀ k, (V l).valuation (algebraMap K L (d k)) < 1)
    {u : σ → L} (hu1 : ∀ l, (V l).valuation (u l) = 1)
    (hu : ∀ l i, i ≠ l → ∀ (q : ι l × κ l) (j : ι i),
      (V i).valuation (u l * (x l q.1 * y l q.2)) < (V i).valuation (x i j)) :
    ∑ l, Fintype.card (ι l) * Fintype.card (κ l) ≤ Module.finrank K L := by
  have h := (ValuationSubring.linearIndependent_sigma_of_valuation V hc hx0 hx hy0 hy hu1
    hu).fintype_card_le_finrank
  simp only [Fintype.card_sigma, Fintype.card_prod] at h
  exact h

/-- **The elements `u_l` in rank 1** (Volume 3, proof of Theorem 3.1.2 of the handbook). Let `L/K` be algebraic, and let `V_i` be finitely many distinct valuation rings of `L` with the same intersection with `K` and with archimedean value groups. Let `x_{ij} ∈ L^×` for each `i`, and let `b_t ∈ L` be finitely many elements. Then for each `l` there is `u ∈ L` with `w_l(u) = 1` and `w_i(u b_t) < w_i(x_{ij})` for each `i ≠ l` and all `t, j`. The proof uses Lemma 3.1.5 (2) (`ValuationSubring.exists_approx_one_of_comap_eq`). -/
theorem ValuationSubring.exists_valuation_eq_one_forall_valuation_mul_lt
    [Algebra.IsAlgebraic K L] {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L)
    (hV : Function.Injective V)
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    [∀ l, MulArchimedean (V l).ValueGroup] {ι : σ → Type*} [∀ l, Fintype (ι l)]
    (x : ∀ l, ι l → L) (hx0 : ∀ l j, x l j ≠ 0) {τ : Type*} [Fintype τ] (b : τ → L)
    (l : σ) :
    ∃ u : L, (V l).valuation u = 1 ∧
      ∀ i, i ≠ l → ∀ (t : τ) (j : ι i),
        (V i).valuation (u * b t) < (V i).valuation (x i j) := by
  classical
  have hM0 : ∀ i t, max ((V i).valuation (b t)) 1 ≠ 0 := fun i t =>
    (zero_lt_one.trans_le (le_max_right _ _)).ne'
  have hθ : ∀ i (p : ι i × τ),
      (V i).valuation (x i p.1) * (max ((V i).valuation (b p.2)) 1)⁻¹ ≠ 0 := fun i p => by
    refine mul_ne_zero ?_ (inv_ne_zero (hM0 i p.2))
    rw [Valuation.ne_zero_iff]
    exact hx0 i p.1
  choose γ hγ0 hγ1 hγθ using fun i => exists_ne_zero_le_one_forall_le
    (fun p : ι i × τ => (V i).valuation (x i p.1) * (max ((V i).valuation (b p.2)) 1)⁻¹)
    (hθ i)
  by_cases hne : ∃ j, j ≠ l
  · obtain ⟨u, hu1, hu2⟩ :=
      ValuationSubring.exists_approx_one_of_comap_eq V hV hc l hne γ hγ0
    refine ⟨u, ?_, fun i hi t j => ?_⟩
    · have h1 : 1 + (u - 1) = u := by ring
      rw [← h1]
      exact (V l).valuation.map_one_add_of_lt (lt_of_lt_of_le hu1 (hγ1 l))
    · have hMpos : 0 < max ((V i).valuation (b t)) 1 := zero_lt_iff.mpr (hM0 i t)
      rw [map_mul]
      calc (V i).valuation u * (V i).valuation (b t)
          ≤ (V i).valuation u * max ((V i).valuation (b t)) 1 :=
            mul_le_mul' le_rfl (le_max_left _ _)
        _ < (V i).valuation (x i j) * (max ((V i).valuation (b t)) 1)⁻¹ *
              max ((V i).valuation (b t)) 1 :=
            mul_lt_mul_of_pos_right (lt_of_lt_of_le (hu2 i hi) (hγθ i (j, t))) hMpos
        _ = (V i).valuation (x i j) := inv_mul_cancel_right₀ (hM0 i t) _
  · refine ⟨1, map_one _, fun i hi => (hne ⟨i, hi⟩).elim⟩

/-- **The fundamental inequality in rank 1** (Volume 3, Theorem 3.1.2 of the handbook, for `g ≥ 1`). Let `L/K` be finite of degree `n`, and let `V_1, ..., V_g` be distinct valuation rings of `L` with the same intersection with `K` and with archimedean value groups. For each `l`, let `H_l` be a subgroup of the units of the value group of `V_l` that contains the values of the nonzero elements of `K`, and let `F_l` be a field with a map to the residue field of `V_l` whose image contains the residues of the elements of `K ∩ V_l`. Then the sum over `l` of the index of `H_l` times the dimension of the residue field of `V_l` over `F_l` is at most `n`. For `H_l` the values of `K` and `F_l` the residue field of `K`, this is `∑ e_l f_l ≤ n`. -/
theorem ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank
    [FiniteDimensional K L] {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L)
    (hV : Function.Injective V)
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    [∀ l, MulArchimedean (V l).ValueGroup] (H : ∀ l, Subgroup (V l).ValueGroupˣ)
    (hH : ∀ l (c : K) (u : (V l).ValueGroupˣ),
      (u : (V l).ValueGroup) = (V l).valuation (algebraMap K L c) → u ∈ H l)
    {F : σ → Type*} [∀ l, Field (F l)] [∀ l, Algebra (F l) (ResidueField (V l))]
    (hF : ∀ l (c : K) (hc : algebraMap K L c ∈ V l),
      ∃ f : F l,
        algebraMap (F l) (ResidueField (V l)) f = residue (V l) ⟨algebraMap K L c, hc⟩) :
    ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l)) ≤
      Module.finrank K L := by
  classical
  have : Algebra.IsAlgebraic K L := inferInstance
  have hfin : ∀ l, Finite ((V l).ValueGroupˣ ⧸ H l) := fun l =>
    finite_quotient_valueGroup_of_finiteDimensional (V l) (H l) (hH l)
  let : ∀ l, Fintype ((V l).ValueGroupˣ ⧸ H l) := fun l => Fintype.ofFinite _
  have hfd : ∀ l, FiniteDimensional (F l) (ResidueField (V l)) := fun l =>
    finiteDimensional_residueField_of_finiteDimensional (V l) (hF l)
  choose y hyb using fun l (j : Fin (Module.finrank (F l) (ResidueField (V l)))) =>
    residue_surjective (R := V l) (Module.finBasis (F l) (ResidueField (V l)) j)
  choose x hxq using fun l (q : (V l).ValueGroupˣ ⧸ H l) =>
    (V l).valuation_surjective (q.out : (V l).ValueGroup)
  have hx0 : ∀ l q, x l q ≠ 0 := fun l q h0 => by
    have h := hxq l q
    rw [h0, map_zero] at h
    exact q.out.ne_zero h.symm
  have hinj : ∀ l, Function.Injective fun q : (V l).ValueGroupˣ ⧸ H l =>
      (QuotientGroup.mk q.out : (V l).ValueGroupˣ ⧸ H l) := fun l q q' h =>
    (QuotientGroup.out_eq' q).symm.trans (h.trans (QuotientGroup.out_eq' q'))
  have hli : ∀ l, LinearIndependent (F l) fun j => residue (V l) (y l j) := fun l => by
    simpa only [hyb] using (Module.finBasis (F l) (ResidueField (V l))).linearIndependent
  choose u hu1 hu using fun l =>
    ValuationSubring.exists_valuation_eq_one_forall_valuation_mul_lt V hV hc x hx0
      (fun q : ((V l).ValueGroupˣ ⧸ H l) × Fin (Module.finrank (F l) (ResidueField (V l))) =>
        x l q.1 * (y l q.2 : L)) l
  have hcard := ValuationSubring.sum_card_mul_card_le_finrank_of_valuation V hc
    (y := fun l (j : Fin (Module.finrank (F l) (ResidueField (V l)))) => (y l j : L))
    hx0
    (fun l => valuation_mul_ne_of_injective_mk (V l) (H l) (hH l) (γ := fun q => q.out)
      (hxq l) (hinj l))
    (fun l j => (V l).valuation_le_one (y l j))
    (fun l d hd hs j => valuation_lt_one_of_linearIndependent_residue (V l) (hF l) (hli l) d hd
      hs j)
    hu1 (fun l i hi q j => hu l i hi q j)
  calc ∑ l, Nat.card ((V l).ValueGroupˣ ⧸ H l) * Module.finrank (F l) (ResidueField (V l))
      = ∑ l, Fintype.card ((V l).ValueGroupˣ ⧸ H l) *
          Fintype.card (Fin (Module.finrank (F l) (ResidueField (V l)))) :=
        Finset.sum_congr rfl fun l _ => by rw [Fintype.card_fin, Nat.card_eq_fintype_card]
    _ ≤ Module.finrank K L := hcard

end Singularity

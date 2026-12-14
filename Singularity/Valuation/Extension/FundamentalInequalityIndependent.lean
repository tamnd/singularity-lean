/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Extension.FundamentalInequalitySeveral

/-!
# The fundamental inequality for independent extensions in each rank

This file proves Volume 3, Theorem 3.1.2 of the handbook (the fundamental inequality `∑ e_i f_i ≤ n`) for several extensions `w_1, ..., w_g` of a valuation of any rank, when the valuation rings `V_i` of the `w_i` are pairwise independent. Two valuation rings `V_i` and `V_l` of `L` are independent if the only valuation ring of `L` that contains both is `L`. In Lean this is `V_i ⊔ V_l = ⊤`. Valuation rings with archimedean value groups that are incomparable are independent (`ValuationSubring.sup_eq_top_of_mulArchimedean`), so the result contains the case of rank 1 of `Singularity.Valuation.Extension.FundamentalInequalitySeveral`.

Mathlib writes valuations multiplicatively. So a large additive value is a small multiplicative value.

The proof of the rank 1 case needs elements `u_l` with `w_l(u_l) = 1` and `w_i(u_l)` small for `i ≠ l`. In rank 1 they come from powers of an element `x` with `w_l(x) > 1` and `w_i(x) < 1`. In higher rank the powers of `x` stay in a convex subgroup, and this argument fails. Here the elements `u_l` come from independence instead.

1. Let `A ⊔ B = ⊤`. The set of `y ∈ K` with `v_B(y) ≤ v_B(s)` for some `s ∈ A` is a valuation ring that contains `A` and `B`. So it is `K`. Thus for each `a ∈ K` there is `s ∈ A` with `v_B(a) ≤ v_B(s)`: the values at `B` of the elements of `A` are not bounded.
2. Let `x` have `v_A(x) < 1` and `v_B(x) > 1` (Lemma 3.1.5 (1) in each rank). Then `z = s x` has `v_A(z) < 1` and `v_B(z) > ρ` for a given `ρ ≥ 1`.
3. An induction on the finite set of the other rings, as in `ValuationSubring.exists_valuation_lt_one_forall_one_lt`, gives one `y` with `v_l(y) < 1` and `v_i(y) > ρ_i` for each `i ≠ l`.
4. Then `u = 1 / (1 + y)` has `w_l(u) = 1` and `w_i(u) < ρ_i⁻¹` for each `i ≠ l`.

The rest of the proof is the linear independence step `ValuationSubring.linearIndependent_sigma_of_valuation`, which holds in each rank.

## Main results

* `Singularity.ValuationSubring.exists_mem_valuation_le_of_sup_eq_top`: for `A ⊔ B = ⊤` and `a ∈ K` there is `s ∈ A` with `v_B(a) ≤ v_B(s)`.
* `Singularity.ValuationSubring.exists_valuation_lt_one_forall_lt_valuation`: one element is small at `A` and larger than given bounds at finitely many rings, if this holds for each ring alone.
* `Singularity.ValuationSubring.exists_valuation_eq_one_forall_valuation_lt_of_sup_eq_top`: the elements `u_l` with `w_l(u_l) = 1` and `w_i(u_l) < γ_i` for pairwise incomparable and independent valuation rings, in each rank.
* `Singularity.ValuationSubring.sup_eq_top_of_mulArchimedean`: incomparable valuation rings with an archimedean value group are independent.
* `Singularity.ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top`: Theorem 3.1.2 of the handbook, `∑ e_i f_i ≤ n`, for pairwise independent distinct extensions, in each rank.

## What is not proved

The fundamental inequality is not proved when two of the rings `V_i` and `V_l` have a common proper overring `W ≠ L`. This can occur when the valuation of `K` has rank at least 2. In that case the elements `u_l` of the proof do not exist in general. An element with `w_l(u) = 1` is a unit of `V_l`, so it is a unit of `W`, and `w_i(u)` lies in the convex subgroup of the value group of `V_i` that belongs to `W`. The hypotheses of `ValuationSubring.linearIndependent_sigma_of_valuation` then force all the `x_{lj}` and `x_{ij}` to have the same value at `W`. If the `x_{lj}` represent all the classes of the value group of `V_l` modulo the values of `K`, this holds only if `W` is not ramified over `W ∩ K`. So for a ramified `W` no choice of the `u_l` gives the count `∑ e_i f_i`. The proof in that case needs the reduction through the coarsening `W`: the multiplicativity of `e` and `f` for the composite valuation and the inequality for the residue field of `W`. This reduction is not in Lean.

## References

* [ZS2] O. Zariski, P. Samuel, Commutative Algebra, Volume II, Chapter VI.
* [EP05] A. J. Engler, A. Prestel, Valued Fields, Section 2.3, Section 2.4 and Section 3.3.
-/

open IsLocalRing

namespace Singularity

section Approximation

variable {K : Type*} [Field K]

/-- Let `A` and `B` be valuation rings of `K`. This is the subring of the `y ∈ K` with `v_B(y) ≤ v_B(s)` for some `s ∈ A`. It contains `A` and `B`. -/
def ValuationSubring.dominatedSubring (A B : ValuationSubring K) : Subring K where
  carrier := {y | ∃ s ∈ A, B.valuation y ≤ B.valuation s}
  zero_mem' := by
    show ∃ s ∈ A, B.valuation (0 : K) ≤ B.valuation s
    exact ⟨0, A.zero_mem, le_rfl⟩
  one_mem' := by
    show ∃ s ∈ A, B.valuation (1 : K) ≤ B.valuation s
    exact ⟨1, A.one_mem, le_rfl⟩
  add_mem' := by
    intro a b ha hb
    have ha' : ∃ s ∈ A, B.valuation a ≤ B.valuation s := ha
    have hb' : ∃ s ∈ A, B.valuation b ≤ B.valuation s := hb
    show ∃ s ∈ A, B.valuation (a + b) ≤ B.valuation s
    obtain ⟨s, hs, has⟩ := ha'
    obtain ⟨t, ht, hbt⟩ := hb'
    rcases le_total (B.valuation s) (B.valuation t) with hst | hts
    · exact ⟨t, ht, B.valuation.map_add_le (has.trans hst) hbt⟩
    · exact ⟨s, hs, B.valuation.map_add_le has (hbt.trans hts)⟩
  mul_mem' := by
    intro a b ha hb
    have ha' : ∃ s ∈ A, B.valuation a ≤ B.valuation s := ha
    have hb' : ∃ s ∈ A, B.valuation b ≤ B.valuation s := hb
    show ∃ s ∈ A, B.valuation (a * b) ≤ B.valuation s
    obtain ⟨s, hs, has⟩ := ha'
    obtain ⟨t, ht, hbt⟩ := hb'
    refine ⟨s * t, A.mul_mem s t hs ht, ?_⟩
    rw [Valuation.map_mul, Valuation.map_mul]
    exact mul_le_mul' has hbt
  neg_mem' := by
    intro a ha
    have ha' : ∃ s ∈ A, B.valuation a ≤ B.valuation s := ha
    show ∃ s ∈ A, B.valuation (-a) ≤ B.valuation s
    rw [Valuation.map_neg]
    exact ha'

theorem ValuationSubring.mem_dominatedSubring {A B : ValuationSubring K} {y : K} :
    y ∈ ValuationSubring.dominatedSubring A B ↔ ∃ s ∈ A, B.valuation y ≤ B.valuation s :=
  Iff.rfl

/-- **The values of an independent ring are not bounded** (a step of the proof of Volume 3, Theorem 3.1.2 of the handbook, in each rank). Let `A ⊔ B = ⊤`, that is, the only valuation ring of `K` that contains `A` and `B` is `K`. Then for each `a ∈ K` there is `s ∈ A` with `v_B(a) ≤ v_B(s)`. The ring `ValuationSubring.dominatedSubring A B` contains `B`, so it is a valuation ring, and it contains `A`. So it is `K`. -/
theorem ValuationSubring.exists_mem_valuation_le_of_sup_eq_top {A B : ValuationSubring K}
    (h : A ⊔ B = ⊤) (a : K) : ∃ s ∈ A, B.valuation a ≤ B.valuation s := by
  have hB : B.toSubring ≤ ValuationSubring.dominatedSubring A B := by
    intro y hy
    rw [ValuationSubring.mem_dominatedSubring]
    refine ⟨1, A.one_mem, ?_⟩
    rw [Valuation.map_one]
    exact (B.valuation_le_one_iff y).mpr hy
  have hA : A ≤ B.ofLE (ValuationSubring.dominatedSubring A B) hB := fun y hy =>
    show y ∈ ValuationSubring.dominatedSubring A B from
      ValuationSubring.mem_dominatedSubring.mpr ⟨y, hy, le_rfl⟩
  have hB' : B ≤ B.ofLE (ValuationSubring.dominatedSubring A B) hB := fun y hy =>
    show y ∈ ValuationSubring.dominatedSubring A B from hB hy
  have hle : (⊤ : ValuationSubring K) ≤ B.ofLE (ValuationSubring.dominatedSubring A B) hB := by
    rw [← h]
    exact sup_le hA hB'
  exact ValuationSubring.mem_dominatedSubring.mp (hle (ValuationSubring.mem_top a))

/-- **Approximation for two independent rings** (a step of the proof of Volume 3, Theorem 3.1.2 of the handbook, in each rank). Let `A` and `B` be incomparable valuation rings of `K` with `A ⊔ B = ⊤`, and let `ρ ≥ 1` be a value of `B`. Then there is `z` with `v_A(z) < 1` and `ρ < v_B(z)`. Take `z = s x`, with `x` from Lemma 3.1.5 (1) and `s ∈ A` from `ValuationSubring.exists_mem_valuation_le_of_sup_eq_top`. -/
theorem ValuationSubring.exists_valuation_lt_one_lt_valuation_of_sup_eq_top
    {A B : ValuationSubring K} (hAB : ¬A ≤ B) (hBA : ¬B ≤ A) (h : A ⊔ B = ⊤)
    (ρ : B.ValueGroup) (hρ : 1 ≤ ρ) : ∃ z : K, A.valuation z < 1 ∧ ρ < B.valuation z := by
  obtain ⟨x, hxA, hxB⟩ := ValuationSubring.exists_valuation_lt_one_one_lt_of_not_le hAB hBA
  obtain ⟨a, ha⟩ := B.valuation_surjective ρ
  obtain ⟨s, hs, hsa⟩ := ValuationSubring.exists_mem_valuation_le_of_sup_eq_top h a
  have hsA : A.valuation s ≤ 1 := (A.valuation_le_one_iff s).mpr hs
  have hρs : ρ ≤ B.valuation s := by
    rw [← ha]
    exact hsa
  have hs0 : 0 < B.valuation s := lt_of_lt_of_le zero_lt_one (hρ.trans hρs)
  refine ⟨s * x, ?_, ?_⟩
  · rw [Valuation.map_mul]
    calc A.valuation s * A.valuation x ≤ A.valuation x := mul_le_of_le_one_left' hsA
      _ < 1 := hxA
  · rw [Valuation.map_mul]
    calc ρ ≤ B.valuation s := hρs
      _ = B.valuation s * 1 := (mul_one _).symm
      _ < B.valuation s * B.valuation x := mul_lt_mul_of_pos_left hxB hs0

/-- Let `v_A(y) < 1`, and let `ρ_i < v_{C_i}(y)` with `1 ≤ ρ_i` for each `i ∈ t`. Then there is `z` with the same properties and with `1 ≤ v_B(1 + z)`. Take `z = y` or `z = y (1 + y)`. -/
theorem ValuationSubring.exists_one_le_valuation_one_add {ι : Type*} {A B : ValuationSubring K}
    {C : ι → ValuationSubring K} {t : Finset ι} {ρ : ∀ i, (C i).ValueGroup}
    (hρ : ∀ i ∈ t, 1 ≤ ρ i) {y : K} (hA : A.valuation y < 1)
    (ht : ∀ i ∈ t, ρ i < (C i).valuation y) :
    ∃ z : K, A.valuation z < 1 ∧ (∀ i ∈ t, ρ i < (C i).valuation z) ∧
      1 ≤ B.valuation (1 + z) := by
  by_cases h : 1 ≤ B.valuation (1 + y)
  · exact ⟨y, hA, ht, h⟩
  · have hlt : B.valuation (1 + y) < 1 := not_le.mp h
    have hB : B.valuation y ≤ 1 := by
      by_contra hB
      have h1 : 1 < B.valuation y := not_le.mp hB
      rw [valuation_one_add_of_one_lt B.valuation h1] at hlt
      exact absurd (h1.trans hlt) (lt_irrefl 1)
    refine ⟨y * (1 + y), ?_, fun i hi => ?_, ?_⟩
    · rw [A.valuation.map_mul, A.valuation.map_one_add_of_lt hA, mul_one]
      exact hA
    · have h1 : 1 < (C i).valuation y := lt_of_le_of_lt (hρ i hi) (ht i hi)
      rw [(C i).valuation.map_mul, valuation_one_add_of_one_lt (C i).valuation h1]
      calc ρ i < (C i).valuation y := ht i hi
        _ ≤ (C i).valuation y * (C i).valuation y := le_mul_of_one_le_right' h1.le
    · refine (B.valuation.map_one_add_of_lt ?_).ge
      rw [B.valuation.map_mul]
      calc B.valuation y * B.valuation (1 + y) ≤ B.valuation (1 + y) :=
            mul_le_of_le_one_left' hB
        _ < 1 := hlt

/-- **Approximation with bounds at finitely many rings** (a step of the proof of Volume 3, Theorem 3.1.2 of the handbook, in each rank). Let `A` and `C_i` be valuation rings of `K`, let `s` be a finite set of indices, and let `ρ_i ≥ 1` be values of `C_i`. Assume that for each `i ∈ s` there is `z` with `v_A(z) < 1` and `ρ_i < v_{C_i}(z)`. Then there is one `x` with `v_A(x) < 1` and `ρ_i < v_{C_i}(x)` for each `i ∈ s`. The proof is the induction of `ValuationSubring.exists_valuation_lt_one_forall_one_lt`, with the bounds `ρ_i`. -/
theorem ValuationSubring.exists_valuation_lt_one_forall_lt_valuation {ι : Type*}
    (A : ValuationSubring K) (C : ι → ValuationSubring K) (ρ : ∀ i, (C i).ValueGroup)
    (s : Finset ι) (hρ : ∀ i ∈ s, 1 ≤ ρ i)
    (hs : ∀ i ∈ s, ∃ z : K, A.valuation z < 1 ∧ ρ i < (C i).valuation z) :
    ∃ x : K, A.valuation x < 1 ∧ ∀ i ∈ s, ρ i < (C i).valuation x := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hex : ∃ j ∈ s, ∃ k ∈ s, j ≠ k
    · obtain ⟨j, hj, k, hk, hjk⟩ := hex
      obtain ⟨y, hyA, hys⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
        (fun i hi => hρ i (Finset.mem_of_mem_erase hi))
        (fun i hi => hs i (Finset.mem_of_mem_erase hi))
      obtain ⟨z, hzA, hzs⟩ := ih (s.erase k) (Finset.erase_ssubset hk)
        (fun i hi => hρ i (Finset.mem_of_mem_erase hi))
        (fun i hi => hs i (Finset.mem_of_mem_erase hi))
      by_cases hyj : ρ j < (C j).valuation y
      · refine ⟨y, hyA, fun i hi => ?_⟩
        by_cases hij : i = j
        · rw [hij]
          exact hyj
        · exact hys i (Finset.mem_erase.mpr ⟨hij, hi⟩)
      by_cases hzk : ρ k < (C k).valuation z
      · refine ⟨z, hzA, fun i hi => ?_⟩
        by_cases hik : i = k
        · rw [hik]
          exact hzk
        · exact hzs i (Finset.mem_erase.mpr ⟨hik, hi⟩)
      obtain ⟨y', hy'A, hy's, hy'j⟩ := ValuationSubring.exists_one_le_valuation_one_add
        (B := C j) (fun i hi => hρ i (Finset.mem_of_mem_erase hi)) hyA hys
      obtain ⟨z', hz'A, hz's, hz'k⟩ := ValuationSubring.exists_one_le_valuation_one_add
        (B := C k) (fun i hi => hρ i (Finset.mem_of_mem_erase hi)) hzA hzs
      have hY : ∀ i ∈ s, i ≠ j → ρ i < (C i).valuation (1 + y') := by
        intro i hi hij
        have h1 : ρ i < (C i).valuation y' := hy's i (Finset.mem_erase.mpr ⟨hij, hi⟩)
        rw [valuation_one_add_of_one_lt (C i).valuation (lt_of_le_of_lt (hρ i hi) h1)]
        exact h1
      have hZ : ∀ i ∈ s, i ≠ k → ρ i < (C i).valuation (1 + z') := by
        intro i hi hik
        have h1 : ρ i < (C i).valuation z' := hz's i (Finset.mem_erase.mpr ⟨hik, hi⟩)
        rw [valuation_one_add_of_one_lt (C i).valuation (lt_of_le_of_lt (hρ i hi) h1)]
        exact h1
      refine ⟨y' + z' * (1 + y'), ?_, fun i hi => ?_⟩
      · apply A.valuation.map_add_lt hy'A
        rw [A.valuation.map_mul, A.valuation.map_one_add_of_lt hy'A, mul_one]
        exact hz'A
      · have hx : y' + z' * (1 + y') = (1 + y') * (1 + z') - 1 := by ring
        have hP : ρ i < (C i).valuation ((1 + y') * (1 + z')) := by
          rw [(C i).valuation.map_mul]
          by_cases hij : i = j
          · rw [hij]
            calc ρ j < (C j).valuation (1 + z') := hZ j hj hjk
              _ ≤ (C j).valuation (1 + y') * (C j).valuation (1 + z') :=
                le_mul_of_one_le_left' hy'j
          · have hz1 : 1 ≤ (C i).valuation (1 + z') := by
              by_cases hik : i = k
              · rw [hik]
                exact hz'k
              · exact (hρ i hi).trans (hZ i hi hik).le
            calc ρ i < (C i).valuation (1 + y') := hY i hi hij
              _ ≤ (C i).valuation (1 + y') * (C i).valuation (1 + z') :=
                le_mul_of_one_le_right' hz1
        have h1 : (C i).valuation 1 < (C i).valuation ((1 + y') * (1 + z')) := by
          rw [(C i).valuation.map_one]
          exact lt_of_le_of_lt (hρ i hi) hP
        rw [hx, (C i).valuation.map_sub_eq_of_lt_left h1]
        exact hP
    · have hall : ∀ j ∈ s, ∀ k ∈ s, j = k :=
        fun j hj k hk => Classical.byContradiction fun h => hex ⟨j, hj, k, hk, h⟩
      rcases s.eq_empty_or_nonempty with hs0 | ⟨j, hj⟩
      · refine ⟨0, ?_, fun i hi => ?_⟩
        · rw [A.valuation.map_zero]
          exact zero_lt_one
        · rw [hs0] at hi
          simp at hi
      · obtain ⟨x, hxA, hxj⟩ := hs j hj
        refine ⟨x, hxA, fun i hi => ?_⟩
        rw [hall i hi j hj]
        exact hxj

/-- **The elements `u_l` for independent rings** (Volume 3, proof of Theorem 3.1.2 of the handbook, in each rank). Let `A_i` be finitely many pairwise incomparable valuation rings of `K` such that `A_i ⊔ A_j = ⊤` for `i ≠ j`. Let `γ_i` be nonzero values with `γ_i ≤ 1`. Then for each `l` there is `u` with `v_l(u) = 1` and `v_i(u) < γ_i` for each `i ≠ l`. Take `u = 1 / (1 + y)`, with `y` from `ValuationSubring.exists_valuation_lt_one_forall_lt_valuation` for the bounds `γ_i⁻¹`. -/
theorem ValuationSubring.exists_valuation_eq_one_forall_valuation_lt_of_sup_eq_top
    {ι : Type*} [Fintype ι] (A : ι → ValuationSubring K) (hA : ∀ i j, A i ≤ A j → i = j)
    (hind : ∀ i j, i ≠ j → A i ⊔ A j = ⊤) (l : ι) (γ : ∀ i, (A i).ValueGroup)
    (hγ0 : ∀ i, γ i ≠ 0) (hγ1 : ∀ i, γ i ≤ 1) :
    ∃ u : K, (A l).valuation u = 1 ∧ ∀ i, i ≠ l → (A i).valuation u < γ i := by
  classical
  have hpos : ∀ i, 0 < γ i := fun i => zero_lt_iff.mpr (hγ0 i)
  have hρ : ∀ i, 1 ≤ (γ i)⁻¹ := fun i => (one_le_inv₀ (hpos i)).mpr (hγ1 i)
  obtain ⟨y, hyl, hys⟩ := ValuationSubring.exists_valuation_lt_one_forall_lt_valuation (A l) A
    (fun i => (γ i)⁻¹) (Finset.univ.erase l) (fun i _ => hρ i)
    (fun i hi => ValuationSubring.exists_valuation_lt_one_lt_valuation_of_sup_eq_top
      (fun h => (Finset.ne_of_mem_erase hi) (hA l i h).symm)
      (fun h => (Finset.ne_of_mem_erase hi) (hA i l h))
      (hind l i (Finset.ne_of_mem_erase hi).symm) (γ i)⁻¹ (hρ i))
  have h1 : (A l).valuation (1 + y) = 1 := (A l).valuation.map_one_add_of_lt hyl
  refine ⟨(1 + y)⁻¹, ?_, fun i hi => ?_⟩
  · rw [map_inv₀, h1, inv_one]
  · have hyi : (γ i)⁻¹ < (A i).valuation y :=
      hys i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hy1 : 1 < (A i).valuation y := lt_of_le_of_lt (hρ i) hyi
    rw [map_inv₀, valuation_one_add_of_one_lt (A i).valuation hy1]
    exact inv_lt_of_inv_lt₀ (hpos i) hyi

/-- **Rank 1 gives independence** (Volume 3, proof of Theorem 3.1.2 of the handbook). Let `A` have an archimedean value group, and let `B ⊄ A`. Then `A ⊔ B = ⊤`. Take `y ∈ B \ A`. For `a ∈ K` there is `n` with `v_A(a) ≤ v_A(y)^n`, so `a / y^n ∈ A` and `a = (a / y^n) y^n ∈ A ⊔ B`. -/
theorem ValuationSubring.sup_eq_top_of_mulArchimedean (A B : ValuationSubring K)
    [MulArchimedean A.ValueGroup] (hBA : ¬B ≤ A) : A ⊔ B = ⊤ := by
  obtain ⟨y, hyB, hyA⟩ : ∃ y ∈ B, y ∉ A := by
    by_contra h
    exact hBA fun b hb => Classical.byContradiction fun hbA => h ⟨b, hb, hbA⟩
  have hy1 : 1 < A.valuation y := not_le.mp fun h => hyA ((A.valuation_le_one_iff y).mp h)
  have hy0 : y ≠ 0 := fun h0 => hyA (h0 ▸ A.zero_mem)
  have hyS : y ∈ A ⊔ B := (le_sup_right : B ≤ A ⊔ B) hyB
  refine top_le_iff.mp fun a _ => ?_
  obtain ⟨n, hn⟩ := MulArchimedean.arch (A.valuation a) hy1
  have hpow0 : y ^ n ≠ 0 := pow_ne_zero n hy0
  have hv0 : A.valuation y ^ n ≠ 0 := pow_ne_zero n (zero_lt_one.trans hy1).ne'
  have haA : a * (y ^ n)⁻¹ ∈ A := by
    rw [← A.valuation_le_one_iff, map_mul, map_inv₀, map_pow]
    calc A.valuation a * (A.valuation y ^ n)⁻¹
        ≤ A.valuation y ^ n * (A.valuation y ^ n)⁻¹ := mul_le_mul' hn le_rfl
      _ = 1 := mul_inv_cancel₀ hv0
  have haS : a * (y ^ n)⁻¹ ∈ A ⊔ B := (le_sup_left : A ≤ A ⊔ B) haA
  have hpS : y ^ n ∈ A ⊔ B := pow_mem hyS n
  have hmem := (A ⊔ B).mul_mem _ _ haS hpS
  rwa [inv_mul_cancel_right₀ hpow0] at hmem

end Approximation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **The elements `u_l` for independent extensions** (Volume 3, proof of Theorem 3.1.2 of the handbook, in each rank). Let `L/K` be algebraic, and let `V_i` be finitely many distinct valuation rings of `L` with the same intersection with `K`, such that `V_i ⊔ V_l = ⊤` for `i ≠ l`. Let `x_{ij} ∈ L^×` for each `i`, and let `b_t ∈ L` be finitely many elements. Then for each `l` there is `u ∈ L` with `w_l(u) = 1` and `w_i(u b_t) < w_i(x_{ij})` for each `i ≠ l` and all `t, j`. -/
theorem ValuationSubring.exists_valuation_eq_one_forall_valuation_mul_lt_of_sup_eq_top
    [Algebra.IsAlgebraic K L] {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L)
    (hV : Function.Injective V)
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    (hind : ∀ i l, i ≠ l → V i ⊔ V l = ⊤) {ι : σ → Type*} [∀ l, Fintype (ι l)]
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
  obtain ⟨u, hu1, hu2⟩ :=
    ValuationSubring.exists_valuation_eq_one_forall_valuation_lt_of_sup_eq_top V
      (ValuationSubring.eq_of_le_of_forall_comap_eq V hV hc) hind l γ hγ0 hγ1
  refine ⟨u, hu1, fun i hi t j => ?_⟩
  have hMpos : 0 < max ((V i).valuation (b t)) 1 := zero_lt_iff.mpr (hM0 i t)
  rw [map_mul]
  calc (V i).valuation u * (V i).valuation (b t)
      ≤ (V i).valuation u * max ((V i).valuation (b t)) 1 :=
        mul_le_mul' le_rfl (le_max_left _ _)
    _ < (V i).valuation (x i j) * (max ((V i).valuation (b t)) 1)⁻¹ *
          max ((V i).valuation (b t)) 1 :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le (hu2 i hi) (hγθ i (j, t))) hMpos
    _ = (V i).valuation (x i j) := inv_mul_cancel_right₀ (hM0 i t) _

/-- **The fundamental inequality for independent extensions** (Volume 3, Theorem 3.1.2 of the handbook, in each rank). Let `L/K` be finite of degree `n`, and let `V_1, ..., V_g` be distinct valuation rings of `L` with the same intersection with `K`, such that the only valuation ring of `L` that contains `V_i` and `V_l` is `L` for `i ≠ l`. For each `l`, let `H_l` be a subgroup of the units of the value group of `V_l` that contains the values of the nonzero elements of `K`, and let `F_l` be a field with a map to the residue field of `V_l` whose image contains the residues of the elements of `K ∩ V_l`. Then the sum over `l` of the index of `H_l` times the dimension of the residue field of `V_l` over `F_l` is at most `n`. For `H_l` the values of `K` and `F_l` the residue field of `K`, this is `∑ e_l f_l ≤ n`. There is no hypothesis on the rank. -/
theorem ValuationSubring.sum_card_quotient_mul_finrank_residueField_le_finrank_of_sup_eq_top
    [FiniteDimensional K L] {σ : Type*} [Fintype σ] (V : σ → ValuationSubring L)
    (hV : Function.Injective V)
    (hc : ∀ i l, (V i).comap (algebraMap K L) = (V l).comap (algebraMap K L))
    (hind : ∀ i l, i ≠ l → V i ⊔ V l = ⊤) (H : ∀ l, Subgroup (V l).ValueGroupˣ)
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
    ValuationSubring.exists_valuation_eq_one_forall_valuation_mul_lt_of_sup_eq_top V hV hc hind
      x hx0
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

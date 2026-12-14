/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Singularity.Valuation.Extension.ApproximationRankOne
import Singularity.Valuation.ExtensionComparable

/-!
# Approximation for incomparable valuation rings

Let `A` be a valuation ring of a field `K`, and let `B_1, ..., B_n` be valuation rings of `K` such that `A` and each `B_j` are incomparable: `A ⊄ B_j` and `B_j ⊄ A`. This file proves that there is `x ∈ K` with `v_A(x) > 0` and `v_{B_j}(x) < 0` for each `j`, in the additive notation of the handbook. There is no hypothesis on the rank. This is the first step of the approximation theorem for incomparable valuation rings, which Volume 3 of the handbook uses for Lemma 3.1.5 and for Theorem 3.1.2 with `g ≥ 2`.

Mathlib writes valuations multiplicatively. So `v_A(x) > 0` is `A.valuation x < 1`, and `v_B(x) < 0` is `1 < B.valuation x`, that is, `x ∉ B`.

The proof is by induction on the finite set `s` of the rings `B_j`. If `s` has at most one element, take `x = 0` or `x = a / b` with `a ∈ A \ B` and `b ∈ B \ A`. Otherwise let `j ≠ k` be in `s`. By induction there is `y` for `s \ {j}` and `z` for `s \ {k}`. If `y` or `z` already works, we are done. Otherwise `v_j(y) ≥ 0` and `v_k(z) ≥ 0`. If `1 + y` is not a unit of `B_j`, we replace `y` by `y (1 + y)`. Then `1 + y` is a unit of `B_j` and the other properties of `y` hold. We do the same for `z`. Then `x = (1 + y)(1 + z) - 1` works. For `B ≠ B_j, B_k` both factors have negative value. For `B_j` the first factor is a unit and the second factor has negative value, and the same holds for `B_k` with the factors exchanged. So the product has negative value, and the subtraction of `1` does not change it. For `A`, `x = y + z (1 + y)` has positive value. This argument does not use that the value groups are archimedean, unlike the proof of the handbook in rank 1.

## Main results

* `Singularity.ValuationSubring.exists_valuation_lt_one_one_lt_of_not_le`: the case of two incomparable valuation rings.
* `Singularity.ValuationSubring.exists_valuation_lt_one_forall_one_lt`: there is `x` with `v_A(x) > 0` and `v_B(x) < 0` for each `B ∈ s`.
* `Singularity.ValuationSubring.exists_valuation_sub_one_lt_one_forall_lt_one`: there is `z = 1 / (1 + x)` with `v_A(z - 1) > 0` and `v_B(z) > 0` for each `B ∈ s`.
* `Singularity.ValuationSubring.exists_one_lt_valuation_forall_lt_one` and `Singularity.ValuationSubring.exists_valuation_sub_one_lt_one_forall_ne`: the same results for a finite family of pairwise incomparable valuation rings, in the orientation of Lemma 3.1.5 (1) of the handbook.
* `Singularity.ValuationSubring.exists_approx_one_of_not_le`: Lemma 3.1.5 (2) of the handbook for pairwise incomparable valuation rings with archimedean value groups, with `exists_approx_one_of_valuation`.
* `Singularity.ValuationSubring.exists_one_lt_valuation_forall_lt_one_of_comap_eq` and `Singularity.ValuationSubring.exists_approx_one_of_comap_eq`: Lemma 3.1.5 (1) for distinct extensions of a valuation to an algebraic extension, and Lemma 3.1.5 (2) when the value groups are archimedean. The rings are incomparable by Lemma 3.1.1 (`ValuationSubring.eq_of_le_of_comap_eq`).

## What is not proved

The file does not prove the approximation theorem with arbitrary precision for valuations of higher rank. That form needs independent valuations, that is, valuation rings with no common proper overring other than `K`. For two incomparable valuation rings with a common proper overring it is false. The fundamental inequality of Theorem 3.1.2 for `g ≥ 2` is not proved here.

## References

* [ZS2] O. Zariski, P. Samuel, Commutative Algebra, Volume II, Chapter VI.
* [EP05] A. J. Engler, A. Prestel, Valued Fields, Section 2.4 and Section 3.2.
-/

namespace Singularity

variable {K : Type*} [Field K]

/-- Let `1 < v(y)`. Then `v(1 + y) = v(y)`. -/
theorem valuation_one_add_of_one_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation K Γ₀) {y : K} (h : 1 < v y) : v (1 + y) = v y := by
  have h1 : v 1 < v y := by
    rw [v.map_one]
    exact h
  exact v.map_add_eq_of_lt_right h1

/-- **Two incomparable valuation rings** (Volume 3, Lemma 3.1.5 (1) of the handbook, the case `g = 2`). Let `A ⊄ B` and `B ⊄ A`. Then there is `x` with `v_A(x) < 1` and `1 < v_B(x)`. Take `x = a / b` with `a ∈ A \ B` and `b ∈ B \ A`. -/
theorem ValuationSubring.exists_valuation_lt_one_one_lt_of_not_le {A B : ValuationSubring K}
    (hAB : ¬A ≤ B) (hBA : ¬B ≤ A) : ∃ x : K, A.valuation x < 1 ∧ 1 < B.valuation x := by
  have ha : ∃ a ∈ A, a ∉ B := by
    by_contra h
    exact hAB fun a haA => Classical.byContradiction fun haB => h ⟨a, haA, haB⟩
  have hb : ∃ b ∈ B, b ∉ A := by
    by_contra h
    exact hBA fun b hbB => Classical.byContradiction fun hbA => h ⟨b, hbB, hbA⟩
  obtain ⟨a, haA, haB⟩ := ha
  obtain ⟨b, hbB, hbA⟩ := hb
  have hb0 : b ≠ 0 := fun h => hbA (h ▸ A.zero_mem)
  have hAa : A.valuation a ≤ 1 := (A.valuation_le_one_iff a).mpr haA
  have hAb : 1 < A.valuation b := not_le.mp fun h => hbA ((A.valuation_le_one_iff b).mp h)
  have hBa : 1 < B.valuation a := not_le.mp fun h => haB ((B.valuation_le_one_iff a).mp h)
  have hBb : B.valuation b ≤ 1 := (B.valuation_le_one_iff b).mpr hbB
  refine ⟨a * b⁻¹, ?_, ?_⟩
  · have hinv : A.valuation b⁻¹ < 1 := (A.valuation.one_lt_val_iff hb0).mp hAb
    rw [A.valuation.map_mul]
    calc A.valuation a * A.valuation b⁻¹ ≤ A.valuation b⁻¹ := mul_le_of_le_one_left' hAa
      _ < 1 := hinv
  · have hinv : 1 ≤ B.valuation b⁻¹ := by
      rw [B.valuation.one_le_val_iff (inv_ne_zero hb0), inv_inv]
      exact hBb
    rw [B.valuation.map_mul]
    calc (1 : B.ValueGroup) < B.valuation a := hBa
      _ ≤ B.valuation a * B.valuation b⁻¹ := le_mul_of_one_le_right' hinv

/-- Let `v_A(y) < 1`, let `1 < v_C(y)` for each `C ∈ t`, and let `v_B(y) ≤ 1`. Then there is `z` with the same properties for `A` and `t`, and with `v_B(1 + z) = 1`. Take `z = y` or `z = y (1 + y)`. -/
theorem ValuationSubring.exists_valuation_one_add_eq_one {A B : ValuationSubring K}
    {t : Finset (ValuationSubring K)} {y : K} (hA : A.valuation y < 1)
    (ht : ∀ C ∈ t, 1 < C.valuation y) (hB : B.valuation y ≤ 1) :
    ∃ z : K, A.valuation z < 1 ∧ (∀ C ∈ t, 1 < C.valuation z) ∧
      B.valuation (1 + z) = 1 := by
  by_cases h : B.valuation (1 + y) = 1
  · exact ⟨y, hA, ht, h⟩
  · have hlt : B.valuation (1 + y) < 1 :=
      lt_of_le_of_ne (B.valuation.map_add_le (le_of_eq B.valuation.map_one) hB) h
    refine ⟨y * (1 + y), ?_, fun C hC => ?_, ?_⟩
    · rw [A.valuation.map_mul, A.valuation.map_one_add_of_lt hA, mul_one]
      exact hA
    · rw [C.valuation.map_mul, valuation_one_add_of_one_lt C.valuation (ht C hC)]
      calc (1 : C.ValueGroup) < C.valuation y := ht C hC
        _ ≤ C.valuation y * C.valuation y := le_mul_of_one_le_right' (ht C hC).le
    · apply B.valuation.map_one_add_of_lt
      rw [B.valuation.map_mul]
      calc B.valuation y * B.valuation (1 + y) ≤ B.valuation (1 + y) :=
            mul_le_of_le_one_left' hB
        _ < 1 := hlt

/-- **Approximation for incomparable valuation rings, first step** (Volume 3, Lemma 3.1.5 (1) of the handbook, for each rank). Let `A` be a valuation ring of `K`, and let `s` be a finite set of valuation rings of `K` that are incomparable with `A`. Then there is `x` with `v_A(x) < 1` and `1 < v_B(x)` for each `B ∈ s`. In the additive notation of the handbook, `v_A(x) > 0` and `v_B(x) < 0`. -/
theorem ValuationSubring.exists_valuation_lt_one_forall_one_lt (A : ValuationSubring K)
    (s : Finset (ValuationSubring K)) (hs : ∀ B ∈ s, ¬A ≤ B ∧ ¬B ≤ A) :
    ∃ x : K, A.valuation x < 1 ∧ ∀ B ∈ s, 1 < B.valuation x := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases hex : ∃ j ∈ s, ∃ k ∈ s, j ≠ k
    · obtain ⟨j, hj, k, hk, hjk⟩ := hex
      obtain ⟨y, hyA, hys⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
        (fun B hB => hs B (Finset.mem_of_mem_erase hB))
      obtain ⟨z, hzA, hzs⟩ := ih (s.erase k) (Finset.erase_ssubset hk)
        (fun B hB => hs B (Finset.mem_of_mem_erase hB))
      by_cases hyj : 1 < j.valuation y
      · refine ⟨y, hyA, fun B hB => ?_⟩
        by_cases hBj : B = j
        · rw [hBj]
          exact hyj
        · exact hys B (Finset.mem_erase.mpr ⟨hBj, hB⟩)
      by_cases hzk : 1 < k.valuation z
      · refine ⟨z, hzA, fun B hB => ?_⟩
        by_cases hBk : B = k
        · rw [hBk]
          exact hzk
        · exact hzs B (Finset.mem_erase.mpr ⟨hBk, hB⟩)
      obtain ⟨y', hy'A, hy's, hy'j⟩ :=
        ValuationSubring.exists_valuation_one_add_eq_one hyA hys (not_lt.mp hyj)
      obtain ⟨z', hz'A, hz's, hz'k⟩ :=
        ValuationSubring.exists_valuation_one_add_eq_one hzA hzs (not_lt.mp hzk)
      have hY : ∀ C ∈ s, C ≠ j → 1 < C.valuation (1 + y') := by
        intro C hC hCj
        have h1 : 1 < C.valuation y' := hy's C (Finset.mem_erase.mpr ⟨hCj, hC⟩)
        rw [valuation_one_add_of_one_lt C.valuation h1]
        exact h1
      have hZ : ∀ C ∈ s, C ≠ k → 1 < C.valuation (1 + z') := by
        intro C hC hCk
        have h1 : 1 < C.valuation z' := hz's C (Finset.mem_erase.mpr ⟨hCk, hC⟩)
        rw [valuation_one_add_of_one_lt C.valuation h1]
        exact h1
      refine ⟨y' + z' * (1 + y'), ?_, fun B hB => ?_⟩
      · apply A.valuation.map_add_lt hy'A
        rw [A.valuation.map_mul, A.valuation.map_one_add_of_lt hy'A, mul_one]
        exact hz'A
      · have hx : y' + z' * (1 + y') = (1 + y') * (1 + z') - 1 := by ring
        have hP : 1 < B.valuation ((1 + y') * (1 + z')) := by
          rw [B.valuation.map_mul]
          by_cases hBj : B = j
          · rw [hBj, hy'j, one_mul]
            exact hZ j hj hjk
          · by_cases hBk : B = k
            · rw [hBk, hz'k, mul_one]
              exact hY k hk (Ne.symm hjk)
            · calc (1 : B.ValueGroup) < B.valuation (1 + y') := hY B hB hBj
                _ ≤ B.valuation (1 + y') * B.valuation (1 + z') :=
                  le_mul_of_one_le_right' (hZ B hB hBk).le
        have h1 : B.valuation 1 < B.valuation ((1 + y') * (1 + z')) := by
          rw [B.valuation.map_one]
          exact hP
        rw [hx, B.valuation.map_sub_eq_of_lt_left h1]
        exact hP
    · have hall : ∀ j ∈ s, ∀ k ∈ s, j = k :=
        fun j hj k hk => Classical.byContradiction fun h => hex ⟨j, hj, k, hk, h⟩
      rcases s.eq_empty_or_nonempty with hs0 | ⟨j, hj⟩
      · refine ⟨0, ?_, fun B hB => ?_⟩
        · rw [A.valuation.map_zero]
          exact zero_lt_one
        · rw [hs0] at hB
          simp at hB
      · obtain ⟨x, hxA, hxj⟩ :=
          ValuationSubring.exists_valuation_lt_one_one_lt_of_not_le (hs j hj).1 (hs j hj).2
        refine ⟨x, hxA, fun B hB => ?_⟩
        rw [hall B hB j hj]
        exact hxj

/-- **Approximation of `1` and `0`** (Volume 3, the approximation theorem for incomparable valuation rings, in its first form). Let `s` be a finite set of valuation rings of `K` that are incomparable with `A`. Then there is `z` with `v_A(z - 1) < 1` and `v_B(z) < 1` for each `B ∈ s`. In the additive notation of the handbook, `v_A(z - 1) > 0` and `v_B(z) > 0`. Take `z = 1 / (1 + x)` with `x` from `ValuationSubring.exists_valuation_lt_one_forall_one_lt`. -/
theorem ValuationSubring.exists_valuation_sub_one_lt_one_forall_lt_one (A : ValuationSubring K)
    (s : Finset (ValuationSubring K)) (hs : ∀ B ∈ s, ¬A ≤ B ∧ ¬B ≤ A) :
    ∃ z : K, A.valuation (z - 1) < 1 ∧ ∀ B ∈ s, B.valuation z < 1 := by
  obtain ⟨x, hxA, hxs⟩ := ValuationSubring.exists_valuation_lt_one_forall_one_lt A s hs
  have h1 : A.valuation (1 + x) = 1 := A.valuation.map_one_add_of_lt hxA
  have hne : 1 + x ≠ 0 := by
    intro h0
    rw [h0, A.valuation.map_zero] at h1
    exact zero_ne_one h1
  refine ⟨(1 + x)⁻¹, ?_, fun B hB => ?_⟩
  · have hz : (1 + x)⁻¹ - 1 = -(x * (1 + x)⁻¹) := by
      have hc : (1 + x) * (1 + x)⁻¹ = 1 := mul_inv_cancel₀ hne
      linear_combination hc
    rw [hz, Valuation.map_neg, A.valuation.map_mul, map_inv₀, h1, inv_one, mul_one]
    exact hxA
  · have hxB : 1 < B.valuation x := hxs B hB
    rw [map_inv₀, valuation_one_add_of_one_lt B.valuation hxB]
    exact inv_lt_one_of_one_lt₀ hxB

variable {ι : Type*} [Fintype ι]

/-- **Approximation for a family of incomparable valuation rings** (Volume 3, Lemma 3.1.5 (1) of the handbook, for each rank). Let `A_j` be finitely many pairwise incomparable valuation rings of `K`, and let `i` be an index with `j ≠ i` for some `j`. Then there is `x` with `1 < v_i(x)` and `v_j(x) < 1` for each `j ≠ i`. In the additive notation of the handbook, `v_i(x) < 0` and `v_j(x) > 0`. -/
theorem ValuationSubring.exists_one_lt_valuation_forall_lt_one (A : ι → ValuationSubring K)
    (hA : ∀ i j, A i ≤ A j → i = j) (i : ι) (hne : ∃ j, j ≠ i) :
    ∃ x : K, 1 < (A i).valuation x ∧ ∀ j, j ≠ i → (A j).valuation x < 1 := by
  classical
  have hs : ∀ B ∈ (Finset.univ.erase i).image A, ¬A i ≤ B ∧ ¬B ≤ A i := by
    intro B hB
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact ⟨fun h => hji (hA i j h).symm, fun h => hji (hA j i h)⟩
  obtain ⟨y, hyi, hys⟩ :=
    ValuationSubring.exists_valuation_lt_one_forall_one_lt (A i) _ hs
  have hyj : ∀ j, j ≠ i → 1 < (A j).valuation y := fun j hj =>
    hys (A j) (Finset.mem_image_of_mem A (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  have hy0 : y ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    intro h0
    have h := hyj j hj
    rw [h0, (A j).valuation.map_zero] at h
    exact lt_irrefl _ (zero_lt_one.trans h)
  refine ⟨y⁻¹, ((A i).valuation.val_lt_one_iff hy0).mp hyi, fun j hj => ?_⟩
  exact ((A j).valuation.one_lt_val_iff hy0).mp (hyj j hj)

/-- **Approximation of `1` and `0` for a family** (Volume 3, the approximation theorem for incomparable valuation rings, in its first form). Let `A_j` be finitely many pairwise incomparable valuation rings of `K`. Then for each `i` there is `z` with `v_i(z - 1) < 1` and `v_j(z) < 1` for each `j ≠ i`. -/
theorem ValuationSubring.exists_valuation_sub_one_lt_one_forall_ne (A : ι → ValuationSubring K)
    (hA : ∀ i j, A i ≤ A j → i = j) (i : ι) :
    ∃ z : K, (A i).valuation (z - 1) < 1 ∧ ∀ j, j ≠ i → (A j).valuation z < 1 := by
  classical
  have hs : ∀ B ∈ (Finset.univ.erase i).image A, ¬A i ≤ B ∧ ¬B ≤ A i := by
    intro B hB
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hB
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact ⟨fun h => hji (hA i j h).symm, fun h => hji (hA j i h)⟩
  obtain ⟨z, hzi, hzs⟩ :=
    ValuationSubring.exists_valuation_sub_one_lt_one_forall_lt_one (A i) _ hs
  exact ⟨z, hzi, fun j hj =>
    hzs (A j) (Finset.mem_image_of_mem A (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))⟩

/-- **Approximation in rank 1 for incomparable valuation rings** (Volume 3, Lemma 3.1.5 (2) of the handbook). Let `A_j` be finitely many pairwise incomparable valuation rings of `K` with archimedean value groups, and let `i` be an index with `j ≠ i` for some `j`. Then for nonzero values `γ_j` there is `u` with `v_i(u - 1) < γ_i` and `v_j(u) < γ_j` for each `j ≠ i`. Part (1) comes from `ValuationSubring.exists_one_lt_valuation_forall_lt_one`, and part (2) from `exists_approx_one_of_valuation`. -/
theorem ValuationSubring.exists_approx_one_of_not_le (A : ι → ValuationSubring K)
    (hA : ∀ i j, A i ≤ A j → i = j) [∀ j, MulArchimedean (A j).ValueGroup] (i : ι)
    (hne : ∃ j, j ≠ i) (γ : ∀ j, (A j).ValueGroup) (hγ : ∀ j, γ j ≠ 0) :
    ∃ u : K, (A i).valuation (u - 1) < γ i ∧ ∀ j, j ≠ i → (A j).valuation u < γ j := by
  obtain ⟨x, hxi, hxj⟩ := ValuationSubring.exists_one_lt_valuation_forall_lt_one A hA i hne
  obtain ⟨u, hu1, hu2⟩ :=
    exists_approx_one_of_valuation (fun j => (A j).valuation) i hxi hxj γ hγ
  exact ⟨u, hu1, hu2⟩

variable {L : Type*} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

omit [Fintype ι] in
/-- **Distinct extensions are incomparable** (Volume 3, Lemma 3.1.1 of the handbook, for a family). Let `L/K` be algebraic, and let `B_j` be distinct valuation rings of `L` with the same intersection with `K`. Then `B_i ⊆ B_j` gives `i = j`. -/
theorem ValuationSubring.eq_of_le_of_forall_comap_eq (B : ι → ValuationSubring L)
    (hB : Function.Injective B)
    (hc : ∀ i j, (B i).comap (algebraMap K L) = (B j).comap (algebraMap K L)) :
    ∀ i j, B i ≤ B j → i = j :=
  fun i j h => hB (ValuationSubring.eq_of_le_of_comap_eq h (hc i j))

/-- **Lemma 3.1.5 (1) for extensions** (Volume 3 of the handbook, for each rank). Let `L/K` be algebraic, and let `B_j` be finitely many distinct extensions to `L` of one valuation ring of `K`. Let `i` be an index with `j ≠ i` for some `j`. Then there is `x ∈ L` with `1 < w_i(x)` and `w_j(x) < 1` for each `j ≠ i`. -/
theorem ValuationSubring.exists_one_lt_valuation_forall_lt_one_of_comap_eq
    (B : ι → ValuationSubring L) (hB : Function.Injective B)
    (hc : ∀ i j, (B i).comap (algebraMap K L) = (B j).comap (algebraMap K L)) (i : ι)
    (hne : ∃ j, j ≠ i) :
    ∃ x : L, 1 < (B i).valuation x ∧ ∀ j, j ≠ i → (B j).valuation x < 1 :=
  ValuationSubring.exists_one_lt_valuation_forall_lt_one B
    (ValuationSubring.eq_of_le_of_forall_comap_eq B hB hc) i hne

/-- **Lemma 3.1.5 (2) for extensions** (Volume 3 of the handbook). Let `L/K` be algebraic, and let `B_j` be finitely many distinct extensions to `L` of one valuation ring of `K`, with archimedean value groups. Let `i` be an index with `j ≠ i` for some `j`. Then for nonzero values `γ_j` there is `u ∈ L` with `w_i(u - 1) < γ_i` and `w_j(u) < γ_j` for each `j ≠ i`. -/
theorem ValuationSubring.exists_approx_one_of_comap_eq (B : ι → ValuationSubring L)
    (hB : Function.Injective B)
    (hc : ∀ i j, (B i).comap (algebraMap K L) = (B j).comap (algebraMap K L))
    [∀ j, MulArchimedean (B j).ValueGroup] (i : ι) (hne : ∃ j, j ≠ i)
    (γ : ∀ j, (B j).ValueGroup) (hγ : ∀ j, γ j ≠ 0) :
    ∃ u : L, (B i).valuation (u - 1) < γ i ∧ ∀ j, j ≠ i → (B j).valuation u < γ j :=
  ValuationSubring.exists_approx_one_of_not_le B
    (ValuationSubring.eq_of_le_of_forall_comap_eq B hB hc) i hne γ hγ

end Singularity

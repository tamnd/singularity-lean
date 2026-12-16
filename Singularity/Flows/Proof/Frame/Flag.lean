/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.HullDefs
import Singularity.Flows.Proof.Level.Isometric.BaseChange

/-!
# Gram-Schmidt flags

This file is item F28-1 of the plan for the proof of Statement F (issue #1434). Let `T` be a tangent setting (`Singularity.Hull.TangentSetting`) of an embedding `η : K → P`, with the spherically complete field `K'` and its perfect subfield `P₀` onto all values. Given finitely many elements `h_0 = 1, h_1, ..., h_r` of `K`, the Gram-Schmidt process over `K'` gives a subfamily `h'_0 = 1, ..., h'_{M-1}` of them and a lower triangular matrix `A` over `K'` with nonzero diagonal in `P₀`, such that the vectors `x_a = ∑_l A_{al} η(h'_l)` (`Singularity.Hull.flagVec`) are orthonormal over `K'` and every `η(h_l)` lies in their span over `K'`.

The process takes the elements one at a time. The best approximation of `η(h_l)` in the span over `K'` of the vectors found so far exists, since `K'` is spherically complete (`Singularity.Model.exists_best_approx_of_orthonormal`), and the remainder `d` is orthogonal to the span. If `d = 0`, then `η(h_l)` is in the span and is dropped. Otherwise `d / c` for some `c ∈ P₀` with `|c| = |d|` is the next vector, and the new row of `A` has diagonal entry `c⁻¹`.

These are all the fields of an orthonormal flag frame (`Singularity.Hull.OrthonormalFlagFrame`) except `exists_series`, `exists_mul_mem` and the relations.

## Main definitions

* `Singularity.Hull.TangentSetting.IsGramSchmidtFlag T h' A`: `A` is lower triangular over `K'` with nonzero diagonal in `P₀`, and `|∑_a c_a x_a| = max_a |c_a|` for `c_a ∈ K'`.

## Main results

* `Singularity.Hull.TangentSetting.isGramSchmidtFlag_zero`: the empty flag.
* `Singularity.Hull.TangentSetting.exists_extend_flag`: one step of the Gram-Schmidt process.
* `Singularity.Hull.TangentSetting.exists_flag`: the Gram-Schmidt flag of `h_0 = 1, ..., h_r`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

noncomputable section

namespace Singularity

namespace Hull

open Model

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}

namespace TangentSetting

variable (T : TangentSetting p w η n n' j)

/-- A Gram-Schmidt flag of `T` on `h' : Fin M → K`: the matrix `A` is lower triangular over `K'` with nonzero diagonal entries in `P₀`, and the vectors `x_a = ∑_l A_{al} η(h'_l)` are orthonormal over `K'` in the form `|∑_a c_a x_a| = max_a |c_a|` for `c_a ∈ K'`. -/
def IsGramSchmidtFlag {M : ℕ} (h' : Fin M → K) (A : Matrix (Fin M) (Fin M) P) : Prop :=
  (∀ a l, A a l ∈ T.K') ∧ (∀ a, A a a ∈ T.P₀) ∧ (∀ a, A a a ≠ 0) ∧ (∀ a l, a < l → A a l = 0) ∧
    ∀ c : Fin M → T.K', w (∑ a, (c a : P) * flagVec A η h' a) = rowNorm (w.comap T.K'.subtype) c

/-- The empty family is a Gram-Schmidt flag. -/
theorem isGramSchmidtFlag_zero :
    T.IsGramSchmidtFlag (Fin.elim0 : Fin 0 → K) (0 : Matrix (Fin 0) (Fin 0) P) :=
  ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun c => by
    rw [rowNorm_eq_zero_iff.2 (Subsingleton.elim _ _)]
    simp⟩

/-- One step of the Gram-Schmidt process. A Gram-Schmidt flag on `h'` extends to a Gram-Schmidt flag on `h'` or on `h'` followed by `y`, whose span over `K'` contains the span of the old flag and `η(y)`. The members of the old family keep their indices. -/
theorem exists_extend_flag {M : ℕ} {h' : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
    (hF : T.IsGramSchmidtFlag h' A) (y : K) :
    ∃ (M' : ℕ) (h'' : Fin M' → K) (A' : Matrix (Fin M') (Fin M') P),
      T.IsGramSchmidtFlag h'' A' ∧ (∀ a', h'' a' = y ∨ ∃ a, h'' a' = h' a) ∧
      (∀ a : Fin M, ∃ a' : Fin M', (a' : ℕ) = a ∧ h'' a' = h' a) ∧
      (∀ x : P, (∃ c : Fin M → P, (∀ a, c a ∈ T.K') ∧ x = ∑ a, c a * flagVec A η h' a) →
        ∃ c : Fin M' → P, (∀ a, c a ∈ T.K') ∧ x = ∑ a, c a * flagVec A' η h'' a) ∧
      ∃ c : Fin M' → P, (∀ a, c a ∈ T.K') ∧ η y = ∑ a, c a * flagVec A' η h'' a := by
  classical
  obtain ⟨hA, hdiag, hne, hlow, hnorm⟩ := hF
  have he : ∀ a : Fin M → T.K',
      w (∑ i, T.K'.subtype (a i) * flagVec A η h' i) = rowNorm (w.comap T.K'.subtype) a := hnorm
  obtain ⟨z, hz⟩ := exists_best_approx_of_orthonormal T.K'.subtype T.isSphericallyComplete he (η y)
  have hz' : ∀ y' : Fin M → T.K', w (η y - ∑ i, (z i : P) * flagVec A η h' i) ≤
      w (η y - ∑ i, (y' i : P) * flagVec A η h' i) := hz
  set d := η y - ∑ i, (z i : P) * flagVec A η h' i with hd_def
  by_cases hd : d = 0
  · refine ⟨M, h', A, ⟨hA, hdiag, hne, hlow, hnorm⟩, fun a' => Or.inr ⟨a', rfl⟩,
      fun a => ⟨a, rfl, rfl⟩, fun x hx => hx, fun i => (z i : P), fun i => (z i).2, ?_⟩
    rw [hd_def, sub_eq_zero] at hd
    exact hd
  obtain ⟨c, hcP, hc⟩ := T.exists_valuation_eq (w d)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at hc
    exact hd hc
  have hwc : w c ≠ 0 := (Valuation.ne_zero_iff w).2 hc0
  have hcK : c ∈ T.K' := T.P₀_le hcP
  let row : Fin M → P := fun l => -(c⁻¹ * ∑ b, (z b : P) * A b l)
  let A' : Matrix (Fin (M + 1)) (Fin (M + 1)) P :=
    Fin.snoc (α := fun _ => Fin (M + 1) → P) (fun a => Fin.snoc (α := fun _ => P) (A a) 0)
      (Fin.snoc (α := fun _ => P) row c⁻¹)
  let h'' : Fin (M + 1) → K := Fin.snoc (α := fun _ => K) h' y
  have hA'cc : ∀ a l, A' (Fin.castSucc a) (Fin.castSucc l) = A a l := fun a l => by simp [A']
  have hA'cl : ∀ a, A' (Fin.castSucc a) (Fin.last M) = 0 := fun a => by simp [A']
  have hA'lc : ∀ l, A' (Fin.last M) (Fin.castSucc l) = row l := fun l => by simp [A']
  have hA'll : A' (Fin.last M) (Fin.last M) = c⁻¹ := by simp [A']
  have hh''c : ∀ a, h'' (Fin.castSucc a) = h' a := fun a => by simp [h'']
  have hh''l : h'' (Fin.last M) = y := by simp [h'']
  have hxc : ∀ a, flagVec A' η h'' (Fin.castSucc a) = flagVec A η h' a := fun a => by
    simp only [flagVec, Fin.sum_univ_castSucc, hA'cc, hA'cl, hh''c, zero_mul, add_zero]
  have hxl : flagVec A' η h'' (Fin.last M) = c⁻¹ * d := by
    have key : ∑ l, (c⁻¹ * ∑ b, (z b : P) * A b l) * η (h' l) =
        c⁻¹ * ∑ b, (z b : P) * ∑ l, A b l * η (h' l) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
    simp only [flagVec, Fin.sum_univ_castSucc, hA'lc, hA'll, hh''c, hh''l, row, neg_mul,
      Finset.sum_neg_distrib, key, hd_def]
    ring
  -- The norm of a combination of the new vectors.
  have hnorm2 : ∀ (a' : Fin M → T.K') (b : T.K'),
      w (∑ i, (a' i : P) * flagVec A η h' i + (b : P) * (c⁻¹ * d)) =
        max (rowNorm (w.comap T.K'.subtype) a') (w (b : P)) := by
    intro a' b
    have hS := hnorm a'
    rcases eq_or_ne b 0 with rfl | hb
    · rw [ZeroMemClass.coe_zero, zero_mul, add_zero, map_zero, max_eq_left zero_le]
      exact hS
    have hcK0 : (⟨c, hcK⟩ : T.K') ≠ 0 := fun h => hc0 (congrArg Subtype.val h)
    set β : T.K' := b * (⟨c, hcK⟩ : T.K')⁻¹ with hβ_def
    have hβP : (β : P) = b * c⁻¹ := by simp [hβ_def]
    have hβ0 : β ≠ 0 := mul_ne_zero hb (inv_ne_zero hcK0)
    have hβP0 : (β : P) ≠ 0 := by simpa using hβ0
    have hcoe : ∀ i, (((z - β⁻¹ • a') i : T.K') : P) = (z i : P) - (β : P)⁻¹ * a' i :=
      fun i => by simp
    have hsum : ∑ i, (((z - β⁻¹ • a') i : T.K') : P) * flagVec A η h' i =
        ∑ i, (z i : P) * flagVec A η h' i - (β : P)⁻¹ * ∑ i, (a' i : P) * flagVec A η h' i := by
      simp only [hcoe, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    have h1 : ∑ i, (a' i : P) * flagVec A η h' i + (b : P) * (c⁻¹ * d) =
        (β : P) * (η y - ∑ i, (((z - β⁻¹ • a') i : T.K') : P) * flagVec A η h' i) := by
      have hinv : (β : P) * (β : P)⁻¹ = 1 := mul_inv_cancel₀ hβP0
      rw [hsum]
      linear_combination (-(∑ i, (a' i : P) * flagVec A η h' i)) * hinv - d * hβP +
        (β : P) * hd_def
    have hV : w (b : P) ≤ w (∑ i, (a' i : P) * flagVec A η h' i + (b : P) * (c⁻¹ * d)) := by
      rw [h1, map_mul]
      calc w (b : P) = w (β : P) * w d := by
            rw [hβP, map_mul, map_inv₀, ← hc, mul_assoc, inv_mul_cancel₀ hwc, mul_one]
        _ ≤ _ := mul_le_mul' le_rfl (hz' _)
    have hlast : w ((b : P) * (c⁻¹ * d)) = w (b : P) := by
      rw [map_mul, map_mul, map_inv₀, ← hc, inv_mul_cancel₀ hwc, mul_one]
    refine le_antisymm ((w.map_add _ _).trans (max_le_max hS.le hlast.le)) (max_le ?_ hV)
    rw [← hS]
    have hX := w.map_sub (∑ i, (a' i : P) * flagVec A η h' i + (b : P) * (c⁻¹ * d))
      ((b : P) * (c⁻¹ * d))
    rw [add_sub_cancel_right] at hX
    exact hX.trans (max_le le_rfl (hlast.le.trans hV))
  have hnorm' : ∀ c' : Fin (M + 1) → T.K', w (∑ a, (c' a : P) * flagVec A' η h'' a) =
      rowNorm (w.comap T.K'.subtype) c' := by
    intro c'
    rw [Fin.sum_univ_castSucc, rowNorm_eq_max_last]
    simp only [hxc, hxl]
    exact hnorm2 _ _
  refine ⟨M + 1, h'', A', ⟨fun a l => ?_, fun a => ?_, fun a => ?_, fun a l hal => ?_, hnorm'⟩,
    fun a' => ?_, fun a => ⟨Fin.castSucc a, rfl, hh''c a⟩, ?_, ?_⟩
  · induction a using Fin.lastCases with
    | last =>
      induction l using Fin.lastCases with
      | last => rw [hA'll]; exact inv_mem hcK
      | cast l =>
        rw [hA'lc]
        exact neg_mem (mul_mem (inv_mem hcK) (sum_mem fun b _ => mul_mem (z b).2 (hA b l)))
    | cast a =>
      induction l using Fin.lastCases with
      | last => rw [hA'cl]; exact zero_mem _
      | cast l => rw [hA'cc]; exact hA a l
  · induction a using Fin.lastCases with
    | last => rw [hA'll]; exact inv_mem hcP
    | cast a => rw [hA'cc]; exact hdiag a
  · induction a using Fin.lastCases with
    | last => rw [hA'll]; exact inv_ne_zero hc0
    | cast a => rw [hA'cc]; exact hne a
  · induction a using Fin.lastCases with
    | last => exact absurd hal (not_lt.2 (Fin.le_last l))
    | cast a =>
      induction l using Fin.lastCases with
      | last => exact hA'cl a
      | cast l => rw [hA'cc]; exact hlow a l (Fin.castSucc_lt_castSucc_iff.1 hal)
  · induction a' using Fin.lastCases with
    | last => exact Or.inl hh''l
    | cast a => exact Or.inr ⟨a, hh''c a⟩
  · rintro x ⟨e, he', rfl⟩
    refine ⟨Fin.snoc (α := fun _ => P) e 0, fun a => ?_, ?_⟩
    · induction a using Fin.lastCases with
      | last => simp
      | cast a => simpa using he' a
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hxc, zero_mul, add_zero]
  · refine ⟨Fin.snoc (α := fun _ => P) (fun i => (z i : P)) c, fun a => ?_, ?_⟩
    · induction a using Fin.lastCases with
      | last => simpa using hcK
      | cast a => simp
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hxc, hxl]
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul, hd_def]
      ring

/-- **Gram-Schmidt flags** (item F28-1). For `h_0 = 1, h_1, ..., h_r` in `K` there are a subfamily `h'` of the `h_l` with `h'_0 = 1` and a lower triangular matrix `A` over `K'` with nonzero diagonal entries in `P₀`, such that the vectors `x_a = ∑_l A_{al} η(h'_l)` have absolute value `1`, are orthonormal over `K'`, and span every `η(h_l)` over `K'`. -/
theorem exists_flag {r : ℕ} (h : Fin (r + 1) → K) (h0 : h 0 = 1) :
    ∃ (M : ℕ) (h' : Fin M → K) (A : Matrix (Fin M) (Fin M) P),
      (∀ a, ∃ l, h' a = h l) ∧ (∃ a : Fin M, (a : ℕ) = 0 ∧ h' a = 1) ∧
      (∀ a l, A a l ∈ T.K') ∧ (∀ a, A a a ∈ T.P₀) ∧ (∀ a, A a a ≠ 0) ∧
      (∀ a l, a < l → A a l = 0) ∧ (∀ a, w (flagVec A η h' a) = 1) ∧
      (∀ c : Fin M → P, (∀ a, c a ∈ T.K') → ∀ a, w (c a) ≤ w (∑ b, c b * flagVec A η h' b)) ∧
      ∀ l, ∃ c : Fin M → P, (∀ a, c a ∈ T.K') ∧ η (h l) = ∑ a, c a * flagVec A η h' a := by
  classical
  -- The flag of `h_0, ..., h_m`.
  have key : ∀ m : ℕ, ∃ (M : ℕ) (h' : Fin M → K) (A : Matrix (Fin M) (Fin M) P),
      T.IsGramSchmidtFlag h' A ∧ (∀ a, ∃ l, h' a = h l) ∧
      (∃ a : Fin M, (a : ℕ) = 0 ∧ h' a = 1) ∧ ∀ l : Fin (r + 1), (l : ℕ) ≤ m →
        ∃ c : Fin M → P, (∀ a, c a ∈ T.K') ∧ η (h l) = ∑ a, c a * flagVec A η h' a := by
    intro m
    induction m with
    | zero =>
      obtain ⟨M, h', A, hF, hmem, -, -, c, hc, hy⟩ :=
        T.exists_extend_flag T.isGramSchmidtFlag_zero (h 0)
      have hM : 0 < M := by
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · simp [h0] at hy
        · exact hM
      have hmem' : ∀ a, h' a = h 0 := fun a => by
        rcases hmem a with h1 | ⟨b, -⟩
        · exact h1
        · exact b.elim0
      refine ⟨M, h', A, hF, fun a => ⟨0, hmem' a⟩, ⟨⟨0, hM⟩, rfl, (hmem' _).trans h0⟩,
        fun l hl => ?_⟩
      obtain rfl : l = 0 := Fin.ext (Nat.le_zero.1 hl)
      exact ⟨c, hc, hy⟩
    | succ m ih =>
      obtain ⟨M, h', A, hF, hmem, ⟨a0, ha0, ha0'⟩, hspan⟩ := ih
      by_cases hm : m + 1 ≤ r
      · obtain ⟨M', h'', A', hF', hmem', hpres, hsub, hy⟩ :=
          T.exists_extend_flag hF (h ⟨m + 1, by omega⟩)
        refine ⟨M', h'', A', hF', fun a' => ?_, ?_, fun l hl => ?_⟩
        · rcases hmem' a' with h1 | ⟨a, h1⟩
          · exact ⟨_, h1⟩
          · obtain ⟨l, hl⟩ := hmem a
            exact ⟨l, h1.trans hl⟩
        · obtain ⟨a', ha', h1⟩ := hpres a0
          exact ⟨a', ha'.trans ha0, h1.trans ha0'⟩
        · rcases Nat.lt_or_ge (l : ℕ) (m + 1) with hlt | hge
          · exact hsub _ (hspan l (by omega))
          · have hl' : l = ⟨m + 1, by omega⟩ := Fin.ext (by change (l : ℕ) = m + 1; omega)
            rw [hl']
            exact hy
      · refine ⟨M, h', A, hF, hmem, ⟨a0, ha0, ha0'⟩, fun l hl => hspan l ?_⟩
        have := l.isLt
        omega
  obtain ⟨M, h', A, ⟨hA, hdiag, hne, hlow, hnorm⟩, hmem, h1, hspan⟩ := key r
  refine ⟨M, h', A, hmem, h1, hA, hdiag, hne, hlow, fun a => ?_, fun c hc a => ?_,
    fun l => hspan l (Nat.lt_succ_iff.1 l.isLt)⟩
  · have h2 := hnorm (Pi.single a 1)
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ZeroMemClass.coe_zero,
      zero_mul]) (fun ha => absurd (Finset.mem_univ a) ha), Pi.single_eq_same,
      OneMemClass.coe_one, one_mul, rowNorm_single] at h2
    exact h2
  · calc w (c a) = w.comap T.K'.subtype ⟨c a, hc a⟩ := rfl
      _ ≤ rowNorm (w.comap T.K'.subtype) fun b => (⟨c b, hc b⟩ : T.K') :=
        valuation_le_rowNorm (fun b => (⟨c b, hc b⟩ : T.K')) a
      _ = w (∑ b, c b * flagVec A η h' b) := (hnorm fun b => ⟨c b, hc b⟩).symm

end TangentSetting

end Hull

end Singularity

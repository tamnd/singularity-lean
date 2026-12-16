/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.Wound
import Singularity.Flows.Proof.Large.Defs
import Singularity.Flows.Proof.Model.ChartCoordinates
import Singularity.Flows.Proof.Wound.EtaleDefs

/-!
# Limit frames

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), step ET
(the frame over an étale extension). It proves the input `Singularity.Wound.ExistsLimitFrame`: in
a spherically complete field `M`, a sequence `A n` of lower triangular matrices with a fixed
nonzero diagonal `c`, with `A n` and `A n'` at distance at most `ρ n` for `n ≤ n'`
(`Singularity.Wound.MatrixDistLe`), where `ρ` decreases to `1`, has a limit `B` with the same
diagonal.

## The proof

Write `D` for the diagonal matrix of `c⁻¹`. The matrices `L n = A n D` are lower unitriangular and
`L n (L n')⁻¹ = A n (A n')⁻¹`. We build a lower unitriangular `Y` with the entries of `L n Y` of
absolute value at most `ρ n ^ m` for every `n`, column by column and in each column row by row.
In column `l`, after the rows above `a` are chosen, the entry in row `a` must lie in the ball of
radius `ρ n ^ (a + 1)` around `y_a - (L n y)_a` for every `n`. These balls are nested, since
`L n y = L n (L n')⁻¹ (L n' y)` and the entries of `L n (L n')⁻¹ - 1` below the diagonal have
absolute value at most `ρ n`, so spherical completeness gives a common point
(`Singularity.Wound.exists_column_mulVec_le`).

The limit is `B = Y⁻¹ D⁻¹`. Then `A n B⁻¹ = L n Y`, and `B (A n)⁻¹ = (L n Y)⁻¹` has entries of
absolute value at most `ρ n ^ (m m)`, since it is the adjugate of a lower unitriangular matrix
(`Singularity.Wound.IsLowerUnitriangular.valuation_inv_apply_le_pow`). As `ρ n → 1`, both bounds
are eventually at most any `r > 1`.

## Main results

* `Singularity.Wound.valuation_det_le_pow`: a determinant with entries of absolute value at
  most `R ≥ 1` has absolute value at most `R ^ m`.
* `Singularity.Wound.IsLowerUnitriangular.valuation_inv_apply_le_pow`: the inverse of a lower
  unitriangular matrix with entries of absolute value at most `R ≥ 1`.
* `Singularity.Wound.exists_column_mulVec_le`: one column of the limit.
* `Singularity.Wound.exists_limitFrame`: the input `Singularity.Wound.ExistsLimitFrame`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped Matrix NNReal

universe u

namespace Singularity

namespace Wound

variable {M : Type*} [Field M] {w : Valuation M ℝ≥0} {m : ℕ}

section Bounds

/-- A determinant with entries of absolute value at most `R ≥ 1` has absolute value at most
`R ^ m`. -/
theorem valuation_det_le_pow (A : Matrix (Fin m) (Fin m) M) {R : ℝ≥0}
    (h : ∀ i j, w (A i j) ≤ R) : w A.det ≤ R ^ m := by
  rw [Matrix.det_apply']
  refine w.map_sum_le fun σ _ => ?_
  have hs : w ((Equiv.Perm.sign σ : ℤ) : M) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [map_mul, hs, one_mul, map_prod]
  calc ∏ i, w (A (σ i) i) ≤ ∏ _i : Fin m, R := Finset.prod_le_prod fun i _ => h _ _
    _ = R ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The inverse of a lower unitriangular matrix with entries of absolute value at most `R ≥ 1`
has entries of absolute value at most `R ^ m`, since it is the adjugate. -/
theorem IsLowerUnitriangular.valuation_inv_apply_le_pow {g : Matrix (Fin m) (Fin m) M}
    (hg : IsLowerUnitriangular g) {R : ℝ≥0} (hR : 1 ≤ R) (h : ∀ a l, w (g a l) ≤ R)
    (a l : Fin m) : w (g⁻¹ a l) ≤ R ^ m := by
  rw [Matrix.inv_def, hg.det_eq_one, Ring.inverse_one, one_smul, Matrix.adjugate_apply]
  refine valuation_det_le_pow _ fun i j => ?_
  rcases eq_or_ne i l with rfl | hi
  · rw [Matrix.updateRow_self]
    rcases eq_or_ne j a with rfl | hj
    · simpa using hR
    · simp [hj]
  · rw [Matrix.updateRow_ne hi]
    exact h i j

/-- The value at `b` of `L` applied to `y` changed at `a` to `t`. -/
theorem mulVec_update_apply (L : Matrix (Fin m) (Fin m) M) (y : Fin m → M) (a b : Fin m)
    (t : M) : (L *ᵥ Function.update y a t) b = (L *ᵥ y) b + L b a * (t - y a) := by
  have e : Function.update y a t = y + Pi.single a (t - y a) := by
    ext j
    rcases eq_or_ne j a with rfl | hj
    · simp
    · simp [hj]
  rw [e, Matrix.mulVec_add, Pi.add_apply]
  congr 1
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end Bounds

section Column

variable {L : ℕ → Matrix (Fin m) (Fin m) M} {ρ : ℕ → ℝ≥0}

/-- **One column of the limit.** Let `L n` be lower unitriangular with the entries of
`L n (L n')⁻¹` of absolute value at most `ρ n` for `n ≤ n'`, where `ρ` decreases and `ρ ≥ 1`.
In a spherically complete field there is, for each column `l` and each `k`, a vector `y` with
`y a = 0` for `a < l` and `y l = 1` such that `(L n y)_a` has absolute value at most
`ρ n ^ (a + 1)` for `a < k`. -/
theorem exists_column_mulVec_le (hw : IsSphericallyComplete w)
    (hL : ∀ n, IsLowerUnitriangular (L n)) (hρ : Antitone ρ) (hρ1 : ∀ n, 1 ≤ ρ n)
    (hG : ∀ n n', n ≤ n' → ∀ a j, w ((L n * (L n')⁻¹) a j) ≤ ρ n) (l : Fin m) (k : ℕ) :
    ∃ y : Fin m → M, (∀ a, a < l → y a = 0) ∧ y l = 1 ∧
      ∀ n (a : Fin m), (a : ℕ) < k → w ((L n *ᵥ y) a) ≤ ρ n ^ ((a : ℕ) + 1) := by
  induction k with
  | zero => exact ⟨Pi.single l 1, fun a ha => Pi.single_eq_of_ne ha.ne _, Pi.single_eq_same _ _,
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨y, hy0, hy1, hyk⟩ := ih
    by_cases hkm : k < m
    swap
    · exact ⟨y, hy0, hy1, fun n a _ => hyk n a (lt_of_lt_of_le a.2 (not_lt.1 hkm))⟩
    obtain ⟨a, rfl⟩ : ∃ a : Fin m, (a : ℕ) = k := ⟨⟨k, hkm⟩, rfl⟩
    by_cases hal : a ≤ l
    · refine ⟨y, hy0, hy1, fun n b hb => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
      · exact hyk n b hb
      rw [show b = a from Fin.ext hb]
      refine le_trans ?_ (one_le_pow₀ (hρ1 n))
      show w (∑ j, L n a j * y j) ≤ 1
      refine w.map_sum_le fun j _ => ?_
      by_cases hj : j < l
      · rw [hy0 j hj, mul_zero, map_zero]
        exact zero_le_one
      by_cases haj : a < j
      · rw [(hL n).apply_eq_zero haj, zero_mul, map_zero]
        exact zero_le_one
      have hja : j = a := le_antisymm (not_lt.1 haj) (hal.trans (not_lt.1 hj))
      have hla : a = l := le_antisymm hal (hja ▸ not_lt.1 hj)
      rw [hja, (hL n).2, one_mul, hla, hy1, map_one]
    -- the balls of the new entry are nested
    have key : ∀ n n', n ≤ n' →
        w ((L n *ᵥ y) a - (L n' *ᵥ y) a) ≤ ρ n ^ ((a : ℕ) + 1) := by
      intro n n' hn
      have hinv : (L n')⁻¹ * L n' = 1 := (hL n').inv_mul
      have e : (L n *ᵥ y) a - (L n' *ᵥ y) a =
          ((L n * (L n')⁻¹ - 1) *ᵥ (L n' *ᵥ y)) a := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hinv,
          Matrix.mul_one, Pi.sub_apply]
      rw [e]
      show w (∑ j, (L n * (L n')⁻¹ - 1) a j * (L n' *ᵥ y) j) ≤ _
      refine w.map_sum_le fun j _ => ?_
      have hu : IsLowerUnitriangular (L n * (L n')⁻¹) := (hL n).mul (hL n').inv
      rcases lt_trichotomy j a with hj | hj | hj
      · rw [Matrix.sub_apply, Matrix.one_apply_ne (ne_of_lt hj).symm, sub_zero, map_mul]
        calc w ((L n * (L n')⁻¹) a j) * w ((L n' *ᵥ y) j)
            ≤ ρ n * ρ n ^ ((j : ℕ) + 1) :=
              mul_le_mul' (hG n n' hn a j)
                ((hyk n' j hj).trans (pow_le_pow_left₀ zero_le (hρ hn) _))
          _ ≤ ρ n * ρ n ^ (a : ℕ) :=
              mul_le_mul' le_rfl (pow_le_pow_right₀ (hρ1 n) (Nat.succ_le_of_lt hj))
          _ = ρ n ^ ((a : ℕ) + 1) := (pow_succ' _ _).symm
      · rw [hj, Matrix.sub_apply, hu.2, Matrix.one_apply_eq, sub_self, zero_mul, map_zero]
        exact zero_le
      · rw [Matrix.sub_apply, hu.apply_eq_zero hj, Matrix.one_apply_ne (ne_of_lt hj), sub_zero,
          zero_mul, map_zero]
        exact zero_le
    obtain ⟨t, ht⟩ := hw.exists_forall_of_nested (fun n => y a - (L n *ᵥ y) a)
      (fun n => ρ n ^ ((a : ℕ) + 1)) fun i j hji => by
        rw [sub_sub_sub_cancel_left]
        rcases le_total i j with hij | hij
        · exact key i j hij
        · have hr : ρ i ^ ((a : ℕ) + 1) = ρ j ^ ((a : ℕ) + 1) :=
            le_antisymm (pow_le_pow_left₀ zero_le (hρ hij) _) hji
          rw [hr, Valuation.map_sub_swap]
          exact key j i hij
    have hla : l < a := not_le.1 hal
    refine ⟨Function.update y a t, fun b hb => ?_, ?_, fun n b hb => ?_⟩
    · rw [Function.update_of_ne (ne_of_lt (hb.trans hla)), hy0 b hb]
    · rw [Function.update_of_ne (ne_of_lt hla), hy1]
    rw [mulVec_update_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
    · rw [(hL n).apply_eq_zero (show b < a from hb), zero_mul, add_zero]
      exact hyk n b hb
    · rw [show b = a from Fin.ext hb, (hL n).2, one_mul,
        show (L n *ᵥ y) a + (t - y a) = t - (y a - (L n *ᵥ y) a) by ring]
      exact ht n

end Column

/-- **Limit frames** (`Singularity.Wound.ExistsLimitFrame`). In a spherically complete field, a
sequence of lower triangular matrices with a fixed nonzero diagonal, Cauchy for the normalized
distance with bounds `ρ n` decreasing to `1`, has a limit with the same diagonal. -/
theorem exists_limitFrame : ExistsLimitFrame.{u} := by
  intro K _ v m c A ρ hv hc hA hρ hρ1 hρlim hdist
  set D : Matrix (Fin m) (Fin m) K := Matrix.diagonal fun a => (c a)⁻¹ with hD
  have hDc : D * Matrix.diagonal c = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun a => inv_mul_cancel₀ (hc a))
  have hcD : Matrix.diagonal c * D = 1 := by
    rw [hD, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun a => mul_inv_cancel₀ (hc a))
  have hDinv : D⁻¹ = Matrix.diagonal c := Matrix.inv_eq_left_inv hcD
  have hcinv : (Matrix.diagonal c)⁻¹ = D := Matrix.inv_eq_left_inv hDc
  have hLu : ∀ n, IsLowerUnitriangular (A n * D) := fun n =>
    ⟨(hA n).2.1.mul (by rw [hD]; exact Matrix.blockTriangular_diagonal _), fun a => by
      rw [hD, Matrix.mul_diagonal, (hA n).1, mul_inv_cancel₀ (hc a)]⟩
  have hLL : ∀ n n', A n * D * (A n' * D)⁻¹ = A n * (A n')⁻¹ := fun n n' => by
    rw [Matrix.mul_inv_rev, hDinv, Matrix.mul_assoc, ← Matrix.mul_assoc D, hDc, Matrix.one_mul]
  have hcol := fun l => exists_column_mulVec_le (L := fun n => A n * D) hv hLu hρ hρ1
    (fun n n' hn a j => by
      show v ((A n * D * (A n' * D)⁻¹) a j) ≤ ρ n
      rw [hLL]
      exact (hdist n n' hn a j).1) l m
  choose y hy0 hy1 hyb using hcol
  set Y : Matrix (Fin m) (Fin m) K := Matrix.of fun a l => y l a with hY
  have hYu : IsLowerUnitriangular Y :=
    ⟨fun a l hal => by
      rw [hY, Matrix.of_apply]
      exact hy0 l a (OrderDual.toDual_lt_toDual.1 hal), fun a => by
      rw [hY, Matrix.of_apply]
      exact hy1 a⟩
  have hLY : ∀ n a l, v ((A n * D * Y) a l) ≤ ρ n ^ m := fun n a l => by
    exact (hyb l n a a.2).trans (pow_le_pow_right₀ (hρ1 n) a.2)
  have hLYu : ∀ n, IsLowerUnitriangular (A n * D * Y) := fun n => (hLu n).mul hYu
  have hYinv := hYu.inv
  refine ⟨Y⁻¹ * Matrix.diagonal c, ⟨fun a => ?_, hYinv.1.mul (Matrix.blockTriangular_diagonal _),
    fun _ _ => Subfield.mem_top _⟩, fun r hr => ?_⟩
  · rw [mul_apply_self_of_isLowerTriangular hYinv.1 (Matrix.blockTriangular_diagonal _),
      hYinv.2, Matrix.diagonal_apply_eq, one_mul]
  obtain ⟨s, hs1, hsr⟩ := Model.exists_one_lt_pow_le hr (m * m)
  obtain ⟨n₀, hn₀⟩ := hρlim s hs1
  refine ⟨n₀, fun n hn a l => ?_⟩
  have hbd : ρ n ^ (m * m) ≤ r :=
    (pow_le_pow_left₀ zero_le ((hρ hn).trans hn₀) _).trans hsr
  have e₁ : A n * (Y⁻¹ * Matrix.diagonal c)⁻¹ = A n * D * Y := by
    rw [Matrix.mul_inv_rev, hcinv, Matrix.nonsing_inv_nonsing_inv Y
      (by rw [hYu.det_eq_one]; exact isUnit_one), ← Matrix.mul_assoc]
  have e₂ : Y⁻¹ * Matrix.diagonal c * (A n)⁻¹ = (A n * D * Y)⁻¹ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hDinv, Matrix.mul_assoc]
  rw [e₁, e₂]
  refine ⟨((hLY n a l).trans (pow_le_pow_right₀ (hρ1 n) (Nat.le_mul_self m))).trans hbd, ?_⟩
  refine ((hLYu n).valuation_inv_apply_le_pow (one_le_pow₀ (hρ1 n)) (hLY n) a l).trans ?_
  rw [← pow_mul]
  exact hbd

end Wound

end Singularity

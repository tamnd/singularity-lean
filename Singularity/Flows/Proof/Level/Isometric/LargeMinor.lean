/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Basic.NNReal.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# A large minor of an isometric family

This file is part of item F26-7c of the plan for Statement F (issue #1434), a step towards the
orthonormality step over the base `Singularity.Model.TaylorDataOrthonormalPreserved`. Let
`u_0, ..., u_(m-1)` be functions on a set of indices `ι`, with values in a valued field `F`, such
that for every vector `c` some index `I` has `|∑_b c_b u_b(I)| ≥ κ max_b |c_b|`. Then some indices
`I_0, ..., I_(m-1)` give a minor `det(u_b(I_k))` of absolute value at least `κ^m`.

## Main results

* `Singularity.Polydisc.exists_pow_le_valuation_det`: the large minor.

## Proof

By induction on `m`. The vector `c = e_0` gives an index `I_0` with `|u_0(I_0)| ≥ κ`. If `κ = 0`
there is nothing to prove. Otherwise `u_0(I_0) ≠ 0`, and the functions
`u'_b = u_(b+1) - (u_(b+1)(I_0) / u_0(I_0)) u_0` satisfy the hypothesis with the same `κ`: a
combination `∑_b c'_b u'_b` is the combination `∑_b c_b u_b` with `c_(b+1) = c'_b` and
`c_0 = -∑_b c'_b u_(b+1)(I_0) / u_0(I_0)`, and `max_b |c_b| ≥ max_b |c'_b|`. The induction gives
indices `I_1, ..., I_(m-1)` for the `u'_b`. Subtracting multiples of the column of `u_0` from the
other columns does not change the determinant, and makes the row of `I_0` equal to
`(u_0(I_0), 0, ..., 0)`, so the determinant is `u_0(I_0)` times the minor of the `u'_b`. The
indices are chosen one at a time, so no maximum over `ι` is needed and `ι` may be infinite.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity

namespace Polydisc

/-- **A large minor** (item F26-7c). Let `u_0, ..., u_(m-1)` be functions on a set `ι` with values
in a valued field, such that for every vector `c` some index `I` has
`κ max_b |c_b| ≤ |∑_b c_b u_b(I)|`. Then some indices `I_0, ..., I_(m-1)` have
`κ^m ≤ |det(u_b(I_k))|`. -/
theorem exists_pow_le_valuation_det {F ι : Type*} [Field F] (v : Valuation F ℝ≥0) {m : ℕ}
    (u : Fin m → ι → F) {κ : ℝ≥0}
    (h : ∀ c : Fin m → F, ∃ I, κ * Finset.univ.sup (fun b => v (c b)) ≤ v (∑ b, c b * u b I)) :
    ∃ I : Fin m → ι, κ ^ m ≤ v (Matrix.of fun k b => u b (I k)).det := by
  induction m with
  | zero => exact ⟨Fin.elim0, by simp⟩
  | succ m ih =>
    obtain ⟨I₀, hI₀⟩ := h (Pi.single 0 1)
    have hsup : Finset.univ.sup (fun b => v ((Pi.single 0 1 : Fin (m + 1) → F) b)) = 1 := by
      refine le_antisymm (Finset.sup_le fun b _ => ?_) ?_
      · rcases eq_or_ne b 0 with rfl | hb
        · simp
        · simp [hb]
      · exact le_of_eq_of_le (by simp) (Finset.le_sup (f := fun b =>
          v ((Pi.single 0 1 : Fin (m + 1) → F) b)) (Finset.mem_univ 0))
    rw [hsup, mul_one] at hI₀
    have hsum0 : ∑ b, (Pi.single 0 1 : Fin (m + 1) → F) b * u b I₀ = u 0 I₀ := by
      rw [Fintype.sum_eq_single 0 fun b hb => by simp [hb]]
      simp
    rw [hsum0] at hI₀
    rcases eq_or_ne κ 0 with rfl | hκ
    · exact ⟨fun _ => I₀, by rw [zero_pow (Nat.succ_ne_zero m)]; exact zero_le⟩
    set a := u 0 I₀ with ha
    have ha0 : a ≠ 0 := fun h0 => hκ (le_antisymm (by rwa [h0, map_zero] at hI₀) zero_le)
    set u' : Fin m → ι → F := fun b I => u b.succ I - u b.succ I₀ / a * u 0 I with hu'
    have h' : ∀ c : Fin m → F, ∃ I, κ * Finset.univ.sup (fun b => v (c b)) ≤
        v (∑ b, c b * u' b I) := by
      intro c'
      set c : Fin (m + 1) → F := Fin.cons (-∑ b, c' b * (u b.succ I₀ / a)) c' with hc
      obtain ⟨I, hI⟩ := h c
      refine ⟨I, le_trans ?_ (le_of_le_of_eq hI ?_)⟩
      · refine mul_le_mul_of_nonneg_left (Finset.sup_le fun b _ => ?_) zero_le
        exact le_of_eq_of_le (by simp [hc]) (Finset.le_sup (f := fun b => v (c b))
          (Finset.mem_univ b.succ))
      · congr 1
        rw [Fin.sum_univ_succ]
        simp only [hc, Fin.cons_zero, Fin.cons_succ, hu', mul_sub, Finset.sum_sub_distrib, neg_mul,
          Finset.sum_mul, mul_assoc]
        ring
    obtain ⟨I', hI'⟩ := ih u' h'
    set I : Fin (m + 1) → ι := Fin.cons I₀ I' with hI
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
      Matrix.of fun k b => Fin.cases (u 0 (I k)) (fun b' => u' b' (I k)) b
    have hdet : (Matrix.of fun k b => u b (I k)).det = A.det := by
      rw [← Matrix.det_transpose, ← Matrix.det_transpose A]
      refine Matrix.det_eq_of_forall_row_eq_smul_add_const
        (Fin.cases 0 fun b => u b.succ I₀ / a) 0 rfl fun b k => ?_
      refine Fin.cases ?_ (fun b => ?_) b
      · simp [A]
      · simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.cases_succ, Fin.cases_zero, A, hu']
        ring
    have hA : A.det = a * (Matrix.of fun k b => u' b (I' k)).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun j _ => ?_]
      · simp only [Fin.val_zero, pow_zero, one_mul, add_zero, Fin.succAbove_zero]
        congr 2
      · have : A 0 j.succ = 0 := by
          simp only [A, Matrix.of_apply, Fin.cases_succ, hI, Fin.cons_zero, hu']
          field_simp
          ring
        rw [this, mul_zero, zero_mul]
    refine ⟨I, ?_⟩
    rw [hdet, hA, map_mul, pow_succ']
    exact mul_le_mul' hI₀ hI'

end Polydisc

end Singularity

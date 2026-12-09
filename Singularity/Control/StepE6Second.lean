/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.StepE6

/-!
# The step on `E6`: the second step

This file proves the third part of Example 9.3.9 of Volume 10 of the handbook, on the charts. The second step adds the ray `(1, 1)` and subdivides the cone `σ₂ = ⟨(3, 2), (0, 1)⟩` of `Control/StepE6.lean` into `τ₁ = ⟨(3, 2), (1, 1)⟩` and `τ₂ = ⟨(1, 1), (0, 1)⟩`. Both are regular, spanned by bases of `ℤ²`, and `(x, y) = (y)` on `τ₁` and `(x, y) = (x)` on `τ₂`, since `(1, -1) ∈ S_{τ₁}` and `(-1, 1) ∈ S_{τ₂}`.

## Main results

* `StepE6.tauOne`, `StepE6.tauTwo`, `StepE6.tauOne_le`, `StepE6.tauTwo_le`: the two cones of the second step inside `σ₂`.
* `StepE6.isRegular_tauOne`, `StepE6.isRegular_tauTwo`: both are regular.
* `StepE6.span_xy_tauOne`, `StepE6.span_xy_tauTwo`: `(x, y)` is principal on both charts.

## The second step as a blowup

On the chart `U_{σ₂}` the second step is the blowup along `(x, y)`, whose charts are `k[S_{τ₂}]` and `k[S_{τ₁}]` (`Control/StepE6SecondBlowup.lean`). The charts of `X_{s'}` glue into the toric surface of the subdivided fan (`Singularity.StepE6.exists_iso_secondFan`, in `Control/StepE6SecondGlue.lean`).
-/

open IsLocalRing
open scoped Matrix

universe u

namespace Singularity

namespace StepE6

open Toric

variable {k : Type u} [Field k]

/-! ### The second step -/

/-- The cone `τ₁ = ⟨(3, 2), (1, 1)⟩` of `step(s', (x, y))`. -/
noncomputable def tauOne : PointedCone ℝ (Fin 2 → ℝ) := cone {![3, 2], ![1, 1]}

/-- The cone `τ₂ = ⟨(1, 1), (0, 1)⟩` of `step(s', (x, y))`. -/
noncomputable def tauTwo : PointedCone ℝ (Fin 2 → ℝ) := cone {![1, 1], ![0, 1]}

/-- **Example 9.3.9 of Volume 10**: the cone `⟨(3, 2), (1, 1)⟩` has determinant `1`, so it is regular. -/
theorem isRegular_tauOne : Toric.IsRegular tauOne := by
  refine isRegular_cone_pair ?_ fun x _ => ?_
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    omega
  · have hx : x = (x 0 - x 1) • ![3, 2] + (3 * x 1 - 2 * x 0) • ![1, 1] := by
      funext i
      fin_cases i <;> simp <;> ring
    rw [hx]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- **Example 9.3.9 of Volume 10**: the cone `⟨(1, 1), (0, 1)⟩` has determinant `1`, so it is regular. -/
theorem isRegular_tauTwo : Toric.IsRegular tauTwo := by
  refine isRegular_cone_pair ?_ fun x _ => ?_
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp at h0 h1
    omega
  · have hx : x = x 0 • ![1, 1] + (x 1 - x 0) • ![0, 1] := by
      funext i
      fin_cases i <;> simp
    rw [hx]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- The ray `(1, 1)` lies in `σ₂`: it is nonnegative on `S_{σ₂}`, as `3(a + b) = (3a + 2b) + b`. -/
theorem toReal_one_one_mem : toReal ![1, 1] ∈ sigmaTwo := by
  refine toReal_mem_cone_of_forall_monoid fun m hm => ?_
  obtain ⟨h1, h2⟩ := mem_monoid_sigmaTwo.mp hm
  simp only [dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

/-- **Example 9.3.9 of Volume 10**: the second step subdivides `σ₂`; `τ₁ ⊆ σ₂`. -/
theorem tauOne_le : tauOne ≤ sigmaTwo := by
  refine cone_le_cone fun v hv => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact toReal_mem_cone (by simp)
  · exact toReal_one_one_mem

/-- **Example 9.3.9 of Volume 10**: the second step subdivides `σ₂`; `τ₂ ⊆ σ₂`. -/
theorem tauTwo_le : tauTwo ≤ sigmaTwo := by
  refine cone_le_cone fun v hv => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact toReal_one_one_mem
  · exact toReal_mem_cone (by simp)

theorem mem_monoid_tauOne {m : Fin 2 → ℤ} :
    m ∈ monoid tauOne ↔ 0 ≤ 3 * m 0 + 2 * m 1 ∧ 0 ≤ m 0 + m 1 := by
  rw [tauOne, mem_monoid_pair]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem mem_monoid_tauTwo {m : Fin 2 → ℤ} :
    m ∈ monoid tauTwo ↔ 0 ≤ m 0 + m 1 ∧ 0 ≤ m 1 := by
  rw [tauTwo, mem_monoid_pair]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

variable (k)

/-- **Example 9.3.9 of Volume 10**: `(x, y) = (y)` on the chart of `τ₁ = ⟨(3, 2), (1, 1)⟩`, since `x / y = χ^(1, -1)` has pairings `1` and `0` with the rays. -/
theorem span_xy_tauOne :
    Ideal.span {(AddMonoidAlgebra.single ⟨![1, 0], mem_monoid_tauOne.mpr (by norm_num)⟩ 1 :
        toricRing k tauOne),
      AddMonoidAlgebra.single ⟨![0, 1], mem_monoid_tauOne.mpr (by norm_num)⟩ 1} =
      Ideal.span {AddMonoidAlgebra.single ⟨![0, 1], mem_monoid_tauOne.mpr (by norm_num)⟩ 1} :=
  span_pair_eq _ _ (mem_monoid_tauOne.mpr (by norm_num))

/-- **Example 9.3.9 of Volume 10**: `(x, y) = (x)` on the chart of `τ₂ = ⟨(1, 1), (0, 1)⟩`, since `y / x = χ^(-1, 1)` has pairings `0` and `1` with the rays. -/
theorem span_xy_tauTwo :
    Ideal.span {(AddMonoidAlgebra.single ⟨![1, 0], mem_monoid_tauTwo.mpr (by norm_num)⟩ 1 :
        toricRing k tauTwo),
      AddMonoidAlgebra.single ⟨![0, 1], mem_monoid_tauTwo.mpr (by norm_num)⟩ 1} =
      Ideal.span {AddMonoidAlgebra.single ⟨![1, 0], mem_monoid_tauTwo.mpr (by norm_num)⟩ 1} := by
  rw [Set.pair_comm]
  exact span_pair_eq _ _ (mem_monoid_tauTwo.mpr (by norm_num))

end StepE6

end Singularity

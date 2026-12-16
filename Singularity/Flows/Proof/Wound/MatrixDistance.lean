/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.Canonical
import Singularity.Flows.Proof.Wound.Defs
import Singularity.Flows.Proof.Wound.EtaleDefs

/-!
# The distance of triangular matrices and the last step of the descent of a frame

This file is the first part of track T-B of item F33 of the plan for the proof of Statement F
(issue #1434), the descent of a triangular frame from an immediate extension. Let `E` be a field
with a rank one valuation `v : E → ℝ≥0`, written multiplicatively. Two invertible matrices `M₁` and
`M₂` are at distance at most `ρ` (`Singularity.Wound.MatrixDistLe v M₁ M₂ ρ`) when every entry of
`M₁ M₂⁻¹` and of `M₂ M₁⁻¹` has absolute value at most `ρ`. The descent produces, for a subfield
`K` of `E`, lower triangular matrices over `K` with a prescribed diagonal
(`Singularity.Wound.IsLowerTriangularOver K c M`) close to the matrix of a frame.

The last step of the descent turns an approximation of the matrix `M` of a frame by a matrix `N`
over `K`, corrected by a lower unitriangular matrix `h` over `K` with `M N⁻¹ h` within less than `1`
of the identity, into a matrix over `K` with the diagonal of `M` at distance at most `1` from `M`.
The witness is `h⁻¹ N`, since `M (h⁻¹ N)⁻¹ = M N⁻¹ h` and the inverse of a lower unitriangular
matrix with integral entries has integral entries.

The distance `Singularity.Wound.MatrixDistLe` and the matrices lower triangular over a subfield
with a given diagonal `Singularity.Wound.IsLowerTriangularOver` are those of the statement of the
descent, `Singularity.Wound.FrameDescendsFromImmediate` in `Proof/Wound/EtaleDefs.lean`.

## Main results

* `Singularity.Wound.MatrixDistLe.symm`, `Singularity.Wound.MatrixDistLe.mono`,
  `Singularity.Wound.matrixDistLe_self`, `Singularity.Wound.MatrixDistLe.trans`: the distance is
  symmetric, monotone in the bound, at most `1` from a matrix to itself, and submultiplicative.
* `Singularity.Wound.IsLowerUnitriangular.inv_apply_mem`: the inverse of a lower unitriangular
  matrix with entries in a subring has entries in that subring.
* `Singularity.Wound.IsLowerUnitriangular.valuation_inv_apply_le_one`: the inverse of a lower
  unitriangular matrix with integral entries has integral entries.
* `Singularity.Wound.isLowerUnitriangular_mul_inv`: the quotient of two lower triangular matrices
  with the same nonzero diagonal is lower unitriangular.
* `Singularity.Wound.exists_isLowerTriangularOver_matrixDistLe_one`: the last step of the
  descent of a frame.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

namespace Singularity
namespace Wound

variable {E : Type*} [Field E] {m : ℕ}

section Distance

variable {v : Valuation E ℝ≥0}

theorem MatrixDistLe.symm {M₁ M₂ : Matrix (Fin m) (Fin m) E} {ρ : ℝ≥0}
    (h : MatrixDistLe v M₁ M₂ ρ) : MatrixDistLe v M₂ M₁ ρ :=
  fun a l => (h a l).symm

theorem MatrixDistLe.mono {M₁ M₂ : Matrix (Fin m) (Fin m) E} {ρ ρ' : ℝ≥0}
    (h : MatrixDistLe v M₁ M₂ ρ) (hρ : ρ ≤ ρ') : MatrixDistLe v M₁ M₂ ρ' :=
  fun a l => ⟨(h a l).1.trans hρ, (h a l).2.trans hρ⟩

/-- An invertible matrix is at distance at most `1` from itself. -/
theorem matrixDistLe_self {M : Matrix (Fin m) (Fin m) E} (hM : IsUnit M.det) :
    MatrixDistLe v M M 1 := fun a l => by
  rw [Matrix.mul_nonsing_inv M hM, and_self]
  by_cases h : a = l
  · subst h
    rw [Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne h, map_zero]
    exact zero_le_one

/-- The distance is submultiplicative. -/
theorem MatrixDistLe.trans {M₁ M₂ M₃ : Matrix (Fin m) (Fin m) E} {ρ ρ' : ℝ≥0}
    (h₁ : MatrixDistLe v M₁ M₂ ρ) (h₂ : MatrixDistLe v M₂ M₃ ρ') (hM₂ : IsUnit M₂.det) :
    MatrixDistLe v M₁ M₃ (ρ * ρ') := fun a l => by
  have e₁ : M₁ * M₃⁻¹ = M₁ * M₂⁻¹ * (M₂ * M₃⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M₂⁻¹, Matrix.nonsing_inv_mul M₂ hM₂, Matrix.one_mul]
  have e₂ : M₃ * M₁⁻¹ = M₃ * M₂⁻¹ * (M₂ * M₁⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M₂⁻¹, Matrix.nonsing_inv_mul M₂ hM₂, Matrix.one_mul]
  rw [e₁, e₂, Matrix.mul_apply, Matrix.mul_apply]
  refine ⟨Valuation.map_sum_le v fun k _ => ?_, Valuation.map_sum_le v fun k _ => ?_⟩
  · rw [map_mul]
    exact mul_le_mul' (h₁ a k).1 (h₂ k l).1
  · rw [map_mul, mul_comm ρ]
    exact mul_le_mul' (h₂ a k).2 (h₁ k l).2

end Distance

section Unitriangular

/-- The inverse of a lower unitriangular matrix with entries in a subring has entries in that
subring, since it is the adjugate. -/
theorem IsLowerUnitriangular.inv_apply_mem {R : Type*} [CommRing R] {O : Subring R}
    {g : Matrix (Fin m) (Fin m) R} (hg : IsLowerUnitriangular g) (hO : ∀ a l, g a l ∈ O)
    (a l : Fin m) : g⁻¹ a l ∈ O := by
  rw [Matrix.inv_def, hg.det_eq_one, Ring.inverse_one, one_smul]
  exact adjugate_mem_of_forall_mem hO a l

/-- The inverse of a lower unitriangular matrix with integral entries has integral entries. -/
theorem IsLowerUnitriangular.valuation_inv_apply_le_one {v : Valuation E ℝ≥0}
    {g : Matrix (Fin m) (Fin m) E} (hg : IsLowerUnitriangular g) (h1 : ∀ a l, v (g a l) ≤ 1)
    (a l : Fin m) : v (g⁻¹ a l) ≤ 1 :=
  (Valuation.mem_valuationSubring_iff v _).1
    (hg.inv_apply_mem (O := v.valuationSubring.toSubring)
      (fun a l => (Valuation.mem_valuationSubring_iff v _).2 (h1 a l)) a l)

/-- The quotient `B A⁻¹` of lower triangular matrices with the same nonzero diagonal is lower
unitriangular. -/
theorem isLowerUnitriangular_mul_inv {A B : Matrix (Fin m) (Fin m) E} (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (hd : ∀ a, A a a ≠ 0) (hBA : ∀ a, B a a = A a a) :
    IsLowerUnitriangular (B * A⁻¹) := by
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isLowerTriangular A hA]
    exact IsUnit.prod_univ_iff.2 fun a => isUnit_iff_ne_zero.2 (hd a)
  have : Invertible A := A.invertibleOfIsUnitDet hdet
  have hi : A⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hA
  refine ⟨hB.mul hi, fun a => ?_⟩
  rw [mul_apply_self_of_isLowerTriangular hB hi, inv_apply_self_of_isLowerTriangular hA hd, hBA,
    mul_inv_cancel₀ (hd a)]

end Unitriangular

/-- **The last step of the descent of a frame.** Let `M` be lower triangular with nonzero diagonal,
`N` lower triangular over `K` with the diagonal of `M`, and `h` lower unitriangular over `K` with
`M N⁻¹ h` within less than `1` of the identity. Then `h⁻¹ N` is lower triangular over `K` with the
diagonal of `M`, at distance at most `1` from `M`. -/
theorem exists_isLowerTriangularOver_matrixDistLe_one {v : Valuation E ℝ≥0}
    {K : Subfield E} {M N h : Matrix (Fin m) (Fin m) E} (hM : M.IsLowerTriangular)
    (hMd : ∀ a, M a a ≠ 0) (hN : IsLowerTriangularOver K (fun a => M a a) N)
    (hh : IsLowerUnitriangular h) (hhK : ∀ a l, h a l ∈ K)
    (hclose : ∀ a l, v ((M * N⁻¹ * h - 1) a l) < 1) :
    ∃ M' : Matrix (Fin m) (Fin m) E, IsLowerTriangularOver K (fun a => M a a) M' ∧
      MatrixDistLe v M' M 1 := by
  obtain ⟨hNd, hNt, hNK⟩ := hN
  have hNd0 : ∀ a, N a a ≠ 0 := fun a => by
    rw [hNd]
    exact hMd a
  have hNdet : IsUnit N.det := by
    rw [Matrix.det_of_isLowerTriangular N hNt]
    exact IsUnit.prod_univ_iff.2 fun a => isUnit_iff_ne_zero.2 (hNd0 a)
  have hu : IsLowerUnitriangular (M * N⁻¹) :=
    isLowerUnitriangular_mul_inv hNt hM hNd0 fun a => (hNd a).symm
  have hhu : IsUnit h.det := by
    rw [hh.det_eq_one]
    exact isUnit_one
  have hBu : IsLowerUnitriangular (M * N⁻¹ * h) := hu.mul hh
  have hB1 : ∀ a l, v ((M * N⁻¹ * h) a l) ≤ 1 := fun a l => by
    have hsplit : (M * N⁻¹ * h) a l =
        (M * N⁻¹ * h - 1) a l + (1 : Matrix (Fin m) (Fin m) E) a l := by
      rw [Matrix.sub_apply, sub_add_cancel]
    rw [hsplit]
    refine (Valuation.map_add v _ _).trans (max_le (hclose a l).le ?_)
    by_cases hal : a = l
    · subst hal
      rw [Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne hal, map_zero]
      exact zero_le_one
  have hhinv := hh.inv
  refine ⟨h⁻¹ * N, ⟨fun a => ?_, hhinv.1.mul hNt, fun a l => ?_⟩, fun a l => ⟨?_, ?_⟩⟩
  · rw [mul_apply_self_of_isLowerTriangular hhinv.1 hNt, hhinv.2, one_mul, hNd]
  · rw [Matrix.mul_apply]
    exact sum_mem fun k _ => mul_mem (hh.inv_apply_mem (O := K.toSubring) hhK a k) (hNK k l)
  · have e : h⁻¹ * N * M⁻¹ = (M * N⁻¹ * h)⁻¹ := by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv N hNdet,
        Matrix.mul_assoc]
    rw [e]
    exact hBu.valuation_inv_apply_le_one hB1 a l
  · have e : M * (h⁻¹ * N)⁻¹ = M * N⁻¹ * h := by
      rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv h hhu, Matrix.mul_assoc]
    rw [e]
    exact hB1 a l

end Wound
end Singularity

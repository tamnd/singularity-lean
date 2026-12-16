/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Frame.Wound
import Singularity.Flows.Proof.Level.HullDefs

/-!
# Twisting flag vectors

This file is a step of the action core of item F41 of the plan for Statement F (issue #1434). It
holds the matrix identity shared by the twist of the flag vectors of a frame, the residue rigidity
at displaced points and the diagonal of the Gauss residue.

* Quotients of lower triangular matrices. For lower triangular matrices `A` and `B` over a
  commutative ring, with the diagonal entries of `A` units, `B A⁻¹` is lower triangular and its
  diagonal entries satisfy `(B A⁻¹)_aa A_aa = B_aa`
  (`Singularity.Hull.isLowerTriangular_mul_inv`).
* Twisting flag vectors. A ring map `φ` of `P` fixing the elements `η(g_l)` moves the flag vectors
  `x_a = ∑_l A_al η(g_l)` of an invertible matrix `A` by the matrix `φ(A) A⁻¹`:
  `φ(x_a) = ∑_b (φ(A) A⁻¹)_ab x_b` (`Singularity.Hull.map_flagVec`).

## Main results

* `Singularity.Hull.isLowerTriangular_mul_inv`: quotients of lower triangular matrices.
* `Singularity.Hull.flagVec_eq_mulVec`: flag vectors as a matrix times a vector.
* `Singularity.Hull.map_flagVec`: twisting flag vectors.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Hull

section Triangular

variable {R : Type*} [CommRing R] {M : ℕ}

/-- **Quotients of lower triangular matrices.** If `A` and `B` are lower triangular and the
diagonal entries of `A` are units, then `B A⁻¹` is lower triangular, with diagonal entries
`(B A⁻¹)_aa = B_aa / A_aa`. -/
theorem isLowerTriangular_mul_inv {A B : Matrix (Fin M) (Fin M) R} (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (hu : ∀ a, IsUnit (A a a)) :
    (B * A⁻¹).IsLowerTriangular ∧ ∀ a, (B * A⁻¹) a a * A a a = B a a := by
  have hdet : IsUnit A.det := by
    rw [Matrix.det_of_isLowerTriangular A hA]
    exact IsUnit.prod_univ_iff.2 hu
  have : Invertible A := A.invertibleOfIsUnitDet hdet
  have hi : A⁻¹.IsLowerTriangular := Matrix.blockTriangular_inv_of_blockTriangular hA
  refine ⟨hB.mul hi, fun a => ?_⟩
  have h1 := congrFun (congrFun (Matrix.nonsing_inv_mul A hdet) a) a
  rw [Wound.mul_apply_self_of_isLowerTriangular hi hA, Matrix.one_apply_eq] at h1
  rw [Wound.mul_apply_self_of_isLowerTriangular hB hi, mul_assoc, h1, mul_one]

end Triangular

section FlagVec

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {M : ℕ}

/-- The flag vectors of `A` are `A` applied to the vector of the `η(g_l)`. -/
theorem flagVec_eq_mulVec (A : Matrix (Fin M) (Fin M) P) (η : K →ₐ[k] P) (g : Fin M → K) :
    flagVec A η g = A.mulVec fun l => η (g l) :=
  rfl

/-- **Twisting flag vectors.** A ring map `φ` of `P` fixing the elements `η(g_l)` moves the flag
vectors `x_a = ∑_l A_al η(g_l)` of an invertible matrix `A` by the matrix `φ(A) A⁻¹`:
`φ(x_a) = ∑_b (φ(A) A⁻¹)_ab x_b`. -/
theorem map_flagVec (φ : P →+* P) {A : Matrix (Fin M) (Fin M) P} (hA : A.det ≠ 0)
    {η : K →ₐ[k] P} {g : Fin M → K} (hφ : ∀ l, φ (η (g l)) = η (g l)) (a : Fin M) :
    φ (flagVec A η g a) = ∑ b, (A.map φ * A⁻¹) a b * flagVec A η g b := by
  have h1 : (A.map φ * A⁻¹).mulVec (flagVec A η g) = (A.map φ).mulVec fun l => η (g l) := by
    rw [flagVec_eq_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hA), Matrix.mul_one]
  have h2 := congrFun h1 a
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at h2
  rw [h2, flagVec, map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hφ]

end FlagVec

end Hull

end Singularity

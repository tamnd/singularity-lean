/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.MatrixDistance

/-!
# Woundness is kept by a change of frame at distance at most `1`

This file is part (ii) of item ET4 of item F33 of the plan for the proof of Statement F (issue
#1434). Let `E` be a field with a rank one valuation `v : E → ℝ≥0`, written multiplicatively, and
let `M` and `M'` be lower triangular matrices with the same nonzero diagonal at distance at most `1`
(`Singularity.Wound.MatrixDistLe v M M' 1`). Then the initial reductions of `M` and of `M'` with
respect to a set `I` of polynomials are wound together.

The proof: the matrix `h = M' M⁻¹` is lower unitriangular with integral entries, and
`linearSubst M' = linearSubst M ∘ linearSubst h`. So substituting `h` carries a polynomial with
integral coefficients whose substitution by `M'` lies in the span of `I` to one whose substitution
by `M` does, and reduction commutes with the substitution. With the inverse `h' = M M'⁻¹`, also
integral, the initial reductions of `M` are the image of those of `M'` under the substitution of the
reduction of `h`, a lower unitriangular matrix over the residue field, and woundness is invariant
under such substitutions (`Singularity.Wound.isWoundOver_image_linearSubst_iff`).

## Main definitions

* `Singularity.Wound.integralMatrix h hh`: a matrix with entries of absolute value at most `1`, as
  a matrix over the valuation subring.

## Main results

* `Singularity.Wound.linearSubst_residue_mem_initialReductions`: if `h M = M'` with `h` integral,
  the substitution of the reduction of `h` carries the initial reductions of `M'` into those of `M`.
* `Singularity.Wound.initialReductions_eq_image`: the initial reductions of `M` are the image of
  those of `M'` under the substitution of the reduction of `h`.
* `Singularity.Wound.woundInvarianceNear`: the input `Singularity.Wound.WoundInvarianceNear`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity
namespace Wound

variable {E : Type*} [Field E] {m : ℕ} {v : Valuation E ℝ≥0}

section Integral

/-- A matrix whose entries have absolute value at most `1`, as a matrix over the valuation
subring. -/
def integralMatrix (h : Matrix (Fin m) (Fin m) E) (hh : ∀ a l, v (h a l) ≤ 1) :
    Matrix (Fin m) (Fin m) v.valuationSubring :=
  Matrix.of fun a l => ⟨h a l, (Valuation.mem_valuationSubring_iff v _).2 (hh a l)⟩

theorem integralMatrix_map (h : Matrix (Fin m) (Fin m) E) (hh : ∀ a l, v (h a l) ≤ 1) :
    (integralMatrix h hh).map (algebraMap v.valuationSubring E) = h :=
  Matrix.ext fun _ _ => rfl

theorem IsLowerUnitriangular.integralMatrix {h : Matrix (Fin m) (Fin m) E}
    (hu : IsLowerUnitriangular h) (hh : ∀ a l, v (h a l) ≤ 1) :
    IsLowerUnitriangular (Wound.integralMatrix h hh) :=
  ⟨fun _ _ hal => Subtype.ext (hu.1 hal), fun a => Subtype.ext (hu.2 a)⟩

/-- If `h' h = 1` for integral matrices `h` and `h'`, the same holds over the valuation subring. -/
theorem integralMatrix_mul_eq_one {h h' : Matrix (Fin m) (Fin m) E} (hh : ∀ a l, v (h a l) ≤ 1)
    (hh' : ∀ a l, v (h' a l) ≤ 1) (h1 : h' * h = 1) :
    integralMatrix h' hh' * integralMatrix h hh = 1 := by
  apply Matrix.map_injective (f := algebraMap v.valuationSubring E) Subtype.val_injective
  change (integralMatrix h' hh' * integralMatrix h hh).map (algebraMap v.valuationSubring E) =
    (1 : Matrix (Fin m) (Fin m) v.valuationSubring).map (algebraMap v.valuationSubring E)
  rw [Matrix.map_mul, integralMatrix_map, integralMatrix_map, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

end Integral

section Reductions

variable {I : Set (MvPolynomial (Fin m) E)}

/-- **Changing the frame by an integral matrix.** If `h M = M'` with `h` integral, the
substitution of the reduction of `h` carries the initial reductions of `M'` into those of `M`. -/
theorem linearSubst_residue_mem_initialReductions {M M' h : Matrix (Fin m) (Fin m) E}
    (hM : h * M = M') (hh : ∀ a l, v (h a l) ≤ 1)
    {Gb : MvPolynomial (Fin m) (LargeField.ResidueField v)} (hG : Gb ∈ initialReductions v M' I) :
    linearSubst ((integralMatrix h hh).map (IsLocalRing.residue v.valuationSubring)) Gb ∈
      initialReductions v M I := by
  obtain ⟨G, hG, rfl⟩ := hG
  refine ⟨linearSubst (integralMatrix h hh) G, ?_, ?_⟩
  · rw [map_linearSubst, integralMatrix_map, ← linearSubst_mul_apply, hM]
    exact hG
  · rw [map_linearSubst]

/-- **The initial reductions after an integral change of frame.** If `h M = M'` and `h' M' = M`
with `h` and `h'` integral and `h' h = 1`, the initial reductions of `M` are the image of those of
`M'` under the substitution of the reduction of `h`. -/
theorem initialReductions_eq_image {M M' h h' : Matrix (Fin m) (Fin m) E} (hM : h * M = M')
    (hM' : h' * M' = M) (hh : ∀ a l, v (h a l) ≤ 1) (hh' : ∀ a l, v (h' a l) ≤ 1)
    (h1 : h' * h = 1) :
    (initialReductions v M I : Set (MvPolynomial (Fin m) (LargeField.ResidueField v))) =
      linearSubst ((integralMatrix h hh).map (IsLocalRing.residue v.valuationSubring)) ''
        initialReductions v M' I := by
  refine Set.Subset.antisymm (fun Gb hGb => ⟨_, linearSubst_residue_mem_initialReductions hM' hh'
    hGb, ?_⟩) ?_
  · rw [← linearSubst_mul_apply, ← Matrix.map_mul, integralMatrix_mul_eq_one hh hh' h1,
      Matrix.map_one _ (map_zero _) (map_one _), linearSubst_one]
    rfl
  · rintro _ ⟨Gb, hGb, rfl⟩
    exact linearSubst_residue_mem_initialReductions hM hh hGb

end Reductions

section Near

/-- **ET4, part 2.** Woundness of the initial reductions is kept by a change of a lower triangular
matrix with nonzero diagonal to one with the same diagonal at distance at most `1`. -/
theorem woundInvarianceNear (p : ℕ) [Fact p.Prime] : WoundInvarianceNear.{u} p := by
  intro E _ _ v j m u c M M' I _ hc hM hM' hd _
  have hdM : ∀ a, M a a ≠ 0 := fun a => hM.1 a ▸ hc a
  have hdM' : ∀ a, M' a a ≠ 0 := fun a => hM'.1 a ▸ hc a
  have hdiag : ∀ a, M' a a = M a a := fun a => (hM'.1 a).trans (hM.1 a).symm
  have hunit : ∀ {A : Matrix (Fin m) (Fin m) E}, A.IsLowerTriangular → (∀ a, A a a ≠ 0) →
      IsUnit A.det := fun hA hA0 => by
    rw [Matrix.det_of_isLowerTriangular _ hA]
    exact IsUnit.prod_univ_iff.2 fun a => isUnit_iff_ne_zero.2 (hA0 a)
  have hu : IsLowerUnitriangular (M' * M⁻¹) :=
    isLowerUnitriangular_mul_inv hM.2.1 hM'.2.1 hdM hdiag
  have hh : ∀ a l, v ((M' * M⁻¹) a l) ≤ 1 := fun a l => (hd a l).2
  have hh' : ∀ a l, v ((M * M'⁻¹) a l) ≤ 1 := fun a l => (hd a l).1
  have hM₁ : M' * M⁻¹ * M = M' := Matrix.nonsing_inv_mul_cancel_right _ _ (hunit hM.2.1 hdM)
  have hM₂ : M * M'⁻¹ * M' = M := Matrix.nonsing_inv_mul_cancel_right _ _ (hunit hM'.2.1 hdM')
  have h1 : M * M'⁻¹ * (M' * M⁻¹) = 1 := by
    rw [← mul_assoc, hM₂, Matrix.mul_nonsing_inv _ (hunit hM.2.1 hdM)]
  rw [initialReductions_eq_image hM₁ hM₂ hh hh' h1]
  exact isWoundOver_image_linearSubst_iff ((hu.integralMatrix hh).map _)

end Near

end Wound
end Singularity

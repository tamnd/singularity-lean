/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Singularity.Scheme.ProjBaseChange
import Singularity.Scheme.ProjChart

/-!
# Properness and smoothness of a projective scheme cut out in projective space

Let `I` be a homogeneous ideal of `R[X_j : j ∈ σ]`, with `σ` finite. Then
`Proj (R[X_j] ⧸ I) → Spec R` is proper, and it is smooth as soon as every standard chart
`R[X_j : j ≠ i] ⧸ I'` of `ProjChart.lean` is smooth over `R`. The charts cover `Proj`, since the
classes of the variables generate `R[X_j] ⧸ I` over its part of degree `0`. Mathlib proves that
`Proj` is proper over `Spec` of the part of degree `0`. Section 23.3 of Volume 10 of the handbook
uses both facts for the plane cubics `W(j)`.

## Main results

* `isProper_projToSpec`: `Proj (R[X_j] ⧸ I) → Spec R` is proper.
* `smooth_projToSpec`: `Proj (R[X_j] ⧸ I) → Spec R` is smooth if every standard chart is smooth
  over `R`.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory MvPolynomial HomogeneousLocalization

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ : Type} {R : Type u} [CommRing R] (I : HomogeneousIdeal (homogeneousSubmodule σ R))

/-- The class of `X i` in `R[X_j] ⧸ I` has degree `1`. -/
private theorem mk_X_mem_one (i : σ) :
    Ideal.Quotient.mk I.toIdeal (X i) ∈ quotientGrading (homogeneousSubmodule σ R) I 1 :=
  quotientGrading.mk_mem I ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X R i))

/-- The classes of the variables generate `R[X_j] ⧸ I` over its part of degree `0`. -/
private theorem adjoin_mk_X_eq_top :
    Algebra.adjoin (quotientGrading (homogeneousSubmodule σ R) I 0)
      (Set.range fun i ↦ Ideal.Quotient.mk I.toIdeal (X i : MvPolynomial σ R)) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction a using MvPolynomial.induction_on with
  | C r =>
    exact Subalgebra.algebraMap_mem _ (⟨_, quotientGrading.mk_mem I
      ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_C σ r))⟩ :
        quotientGrading (homogeneousSubmodule σ R) I 0)
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- The part of degree `0` of `R[X_j] ⧸ I` is the image of `R`. -/
private theorem algebraMap_zero_surjective :
    Function.Surjective (algebraMap R (quotientGrading (homogeneousSubmodule σ R) I 0)) := by
  rintro ⟨_, a, ha, rfl⟩
  have h0 : a = C (a.coeff 0) := by
    by_cases ha0 : a = 0
    · simp [ha0]
    · exact totalDegree_eq_zero_iff_eq_C.mp
        (((mem_homogeneousSubmodule _ _).mp ha).totalDegree ha0)
  refine ⟨a.coeff 0, Subtype.ext ?_⟩
  change algebraMap R (MvPolynomial σ R ⧸ I.toIdeal) _ = Ideal.Quotient.mk I.toIdeal a
  rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq, ← h0]

/-- `Proj (R[X_j] ⧸ I) → Spec R` is proper. -/
theorem isProper_projToSpec [Finite σ] :
    IsProper (projToSpec (quotientGrading (homogeneousSubmodule σ R) I)) := by
  classical
  have := Fintype.ofFinite σ
  have : Algebra.FiniteType (quotientGrading (homogeneousSubmodule σ R) I 0)
      (MvPolynomial σ R ⧸ I.toIdeal) :=
    ⟨⟨Finset.univ.image fun i ↦ Ideal.Quotient.mk I.toIdeal (X i), by
      simpa using adjoin_mk_X_eq_top I⟩⟩
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (algebraMap R (quotientGrading (homogeneousSubmodule σ R) I 0)))) :=
    .spec_of_surjective _ (algebraMap_zero_surjective I)
  rw [projToSpec]
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
/-- `Proj (R[X_j] ⧸ I) → Spec R` is smooth if every standard chart `R[X_j : j ≠ i] ⧸ I'` is
smooth over `R`. -/
theorem smooth_projToSpec [DecidableEq σ]
    (h : ∀ i, Algebra.Smooth R (MvPolynomial {j // j ≠ i} R ⧸ I.toIdeal.map (projDehomogenize i))) :
    Smooth (projToSpec (quotientGrading (homogeneousSubmodule σ R) I)) := by
  rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Smooth) _
    (Proj.iSup_basicOpen_eq_top' _ (fun i ↦ Ideal.Quotient.mk I.toIdeal (X i))
      (fun i ↦ ⟨1, mk_X_mem_one I i⟩) (adjoin_mk_X_eq_top I))]
  intro i
  rw [← MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
    (Proj.basicOpenIsoSpec _ _ (mk_X_mem_one I i) one_pos).inv, ← Category.assoc,
    ← Proj.awayι, awayι_projToSpec, HasRingHomProperty.Spec_iff (P := @Smooth)]
  have key := (RingHom.smooth_algebraMap.mpr (h i)).comp
    (RingHom.Smooth.of_bijective (f := (projDehomogenizeEquiv i I).symm.toRingHom)
      (projDehomogenizeEquiv i I).symm.bijective)
  have e : (projDehomogenizeEquiv i I).symm.toRingHom.comp (algebraMap R _) =
      (fromZeroRingHom _ _).comp (algebraMap R _) :=
    RingHom.ext fun r ↦ (congrArg (projDehomogenizeEquiv i I).symm
      (projDehomogenizeEquiv_algebraMap i I r).symm).trans
      ((projDehomogenizeEquiv i I).symm_apply_apply _)
  rw [e] at key
  exact key

end Singularity

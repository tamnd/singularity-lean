/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The grading of a quotient by a homogeneous ideal

Let `𝒜` be a grading of an `R`-algebra `A` and let `I` be a homogeneous ideal of `A`. The images
of the parts `𝒜 i` in `A ⧸ I` grade `A ⧸ I`. Mathlib has the homogeneous ideals but not this
grading. Section 23.3 of Volume 10 of the handbook uses it for the projective plane cubics
`W(j)`, which are `Proj` of the quotient of `k[X, Y, Z]` by a homogeneous cubic.

## Main definitions

* `quotientGrading 𝒜 I i`: the image of `𝒜 i` in `A ⧸ I`.
* `quotientGrading.gradedAlgebra`: the parts `quotientGrading 𝒜 I i` grade `A ⧸ I`.

## Main results

* `quotientGrading.isInternal`: `A ⧸ I` is the internal direct sum of the parts
  `quotientGrading 𝒜 I i`. The sum is onto since `A` is the sum of the `𝒜 i`. It is direct
  since the components of an element of `I` lie in `I`.
* `quotientGrading.coe_decompose_mk`: the component of degree `i` of the class of `a` is the class
  of the component of degree `i` of `a`.
-/

namespace Singularity

open DirectSum

variable {ι R A : Type*} [DecidableEq ι] [AddMonoid ι] [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜] (I : HomogeneousIdeal 𝒜)

/-- The part of degree `i` of `A ⧸ I` for a homogeneous ideal `I`: the image of `𝒜 i`. -/
def quotientGrading (i : ι) : Submodule R (A ⧸ I.toIdeal) :=
  (𝒜 i).map (Ideal.Quotient.mkₐ R I.toIdeal).toLinearMap

namespace quotientGrading

variable {𝒜}

/-- The class of an element of `𝒜 i` lies in the part of degree `i` of `A ⧸ I`. -/
theorem mk_mem {a : A} {i : ι} (ha : a ∈ 𝒜 i) :
    Ideal.Quotient.mk I.toIdeal a ∈ quotientGrading 𝒜 I i :=
  ⟨a, ha, rfl⟩

variable (𝒜)

/-- The parts `quotientGrading 𝒜 I i` contain `1` in degree `0` and multiply as a grading. -/
instance gradedMonoid : SetLike.GradedMonoid (quotientGrading 𝒜 I) where
  one_mem := by simpa using mk_mem I (SetLike.GradedOne.one_mem (A := 𝒜))
  mul_mem := by
    rintro i j _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    simpa using mk_mem I (SetLike.GradedMul.mul_mem ha hb)

/-- The map `𝒜 i → quotientGrading 𝒜 I i` induced by `A → A ⧸ I`. -/
private def componentMap (i : ι) : 𝒜 i →+ quotientGrading 𝒜 I i where
  toFun a := ⟨Ideal.Quotient.mk I.toIdeal a, mk_mem I a.2⟩
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

/-- The map `⨁ 𝒜 i → ⨁ (quotientGrading 𝒜 I i)` induced by `A → A ⧸ I`. -/
private def directSumMap : (⨁ i, 𝒜 i) →+ ⨁ i, quotientGrading 𝒜 I i :=
  DirectSum.map (componentMap 𝒜 I)

private theorem coeAddMonoidHom_directSumMap (x : ⨁ i, 𝒜 i) :
    DirectSum.coeAddMonoidHom (quotientGrading 𝒜 I) (directSumMap 𝒜 I x) =
      Ideal.Quotient.mk I.toIdeal (DirectSum.coeAddMonoidHom 𝒜 x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | of i a =>
    rw [directSumMap, DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
    rfl
  | add x y hx hy => simp [hx, hy]

private theorem directSumMap_surjective : Function.Surjective (directSumMap 𝒜 I) :=
  (DirectSum.map_surjective _).2 fun _ ↦ by
    rintro ⟨_, a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

/-- `A ⧸ I` is the internal direct sum of the images of the `𝒜 i`. -/
theorem isInternal : DirectSum.IsInternal (quotientGrading 𝒜 I) := by
  refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
  · rw [← sub_eq_zero, ← map_sub] at hxy
    rw [← sub_eq_zero]
    obtain ⟨w, hw⟩ := directSumMap_surjective 𝒜 I (x - y)
    rw [← hw, coeAddMonoidHom_directSumMap, Ideal.Quotient.eq_zero_iff_mem] at hxy
    rw [← hw]
    have hi := I.isHomogeneous
    have hw' : decompose 𝒜 (DirectSum.coeAddMonoidHom 𝒜 w) = w := Decomposition.right_inv w
    ext i
    have h := hi i hxy
    rw [hw'] at h
    rw [directSumMap, DirectSum.map_apply]
    exact (Ideal.Quotient.eq_zero_iff_mem.2 h :)
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨directSumMap 𝒜 I (decompose 𝒜 a), by
      rw [coeAddMonoidHom_directSumMap]
      exact congrArg _ (Decomposition.left_inv (ℳ := 𝒜) a)⟩

/-- `A ⧸ I` is graded by the images of the `𝒜 i`. -/
noncomputable instance gradedAlgebra : GradedAlgebra (quotientGrading 𝒜 I) where
  __ := (isInternal 𝒜 I).chooseDecomposition

/-- The decomposition of the class of `a` is the image of the decomposition of `a`. -/
private theorem decompose_mk (a : A) :
    decompose (quotientGrading 𝒜 I) (Ideal.Quotient.mk I.toIdeal a) =
      directSumMap 𝒜 I (decompose 𝒜 a) := by
  apply (isInternal 𝒜 I).injective
  rw [coeAddMonoidHom_directSumMap]
  exact (Decomposition.left_inv (ℳ := quotientGrading 𝒜 I) _).trans
    (congrArg _ (Decomposition.left_inv (ℳ := 𝒜) a)).symm

/-- The component of degree `i` of the class of `a` is the class of the component of degree `i`
of `a`. -/
theorem coe_decompose_mk (a : A) (i : ι) :
    (decompose (quotientGrading 𝒜 I) (Ideal.Quotient.mk I.toIdeal a) i : A ⧸ I.toIdeal) =
      Ideal.Quotient.mk I.toIdeal (decompose 𝒜 a i) := by
  rw [decompose_mk, directSumMap, DirectSum.map_apply]
  rfl

end quotientGrading

end Singularity

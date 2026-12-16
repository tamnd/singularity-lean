/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Blowup.ReesAwayChart

/-!
# Two charts of the blowup agree on their overlap

Handbook: Volume 4, Section 1.1 (Blowups).

This file proves the algebraic form of the formula `(∗)` after Volume 4, Lemma 1.1.3 of the handbook. Let `A` be a commutative ring, let `I` be an ideal of `A` and let `f, g ∈ I`. Let `B_f = A[I/f]` and `B_g = A[I/g]` be the two charts of `Singularity.idealChart`. The element `g/f` is in `B_f`, and `f/g` is in `B_g`. The overlap `D₊(f t) ∩ D₊(g t)` of the two charts of the blowup is `Spec (B_f)_{g/f}` in the first chart and `Spec (B_g)_{f/g}` in the second chart. We prove that the two rings are isomorphic, compatibly with the maps from `A`. We do not need that `f` or `g` is a nonzerodivisor.

## Main results

* `Singularity.Algebra.idealChartDiv`: the element `g/f` of the chart `A[I/f]`, for `g ∈ I`.
* `Singularity.Algebra.reesAwayEquivIdealChart_isLocalizationElem`: the isomorphism `S_(f t) ≃ A[I/f]` of `Singularity/Surface/Blowup/ReesAwayChart.lean` sends `(g t)/(f t)` to `g/f`.
* `Singularity.Algebra.idealChartAwayMulEquiv`: the ring isomorphism `(A[I/f])_{g/f} ≃ S_(x)` for `x = (f t)(g t)`, from `HomogeneousLocalization.Away.isLocalization_mul` of Mathlib.
* `Singularity.Algebra.idealChartAwayMulEquiv_algebraMap`: it sends the image of `a ∈ A` to the image of `a`.
* `Singularity.Algebra.idealChartOverlapEquiv`: the ring isomorphism `(A[I/f])_{g/f} ≃ (A[I/g])_{f/g}`.
* `Singularity.Algebra.idealChartOverlapEquiv_algebraMap`: it is compatible with the maps from `A`, so it is an isomorphism of `A`-algebras.

## The proof

Let `S = ⊕ I^n t^n` be the Rees algebra and let `x = (f t)(g t)`. Mathlib proves that `S_(x)` is the localization of `S_(f t)` at `(g t)/(f t)`. The isomorphism `S_(f t) ≃ A[I/f]` sends `(g t)/(f t)` to `g/f`. So `(A[I/f])_{g/f}` is isomorphic to `S_(x)`. In the same way `(A[I/g])_{f/g}` is isomorphic to `S_(x)`, because `x = (g t)(f t)`. Each of these maps sends the image of `a ∈ A` to the image of `a` in `S_(x)`.

## What is not proved

We do not construct `Proj S` or the blowup as a scheme. So we do not prove that `D₊(f t) ∩ D₊(g t)` is `Spec (B_f)_{g/f}`, and we do not glue the charts. The cocycle condition for three charts, in algebraic form, is in `Singularity/Surface/Blowup/ReesAwayCocycle.lean`. The isomorphism is not given by a formula on the elements of `B_f`, other than its compatibility with `A`.

## References

* [Har77] R. Hartshorne, Algebraic Geometry, Graduate Texts in Mathematics 52, Springer, 1977, II.2.5 and II.7.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Algebra

variable {A : Type*} [CommRing A] {I : Ideal A} {f g : A}

/-- The element `g/f` of the chart `A[I/f]`, for `g ∈ I`. -/
noncomputable def idealChartDiv (hg : g ∈ I) (f : A) : idealChart I f :=
  ⟨algebraMap A (Localization.Away f) g * IsLocalization.Away.invSelf f, div_mem_idealChart hg⟩

theorem coe_idealChartDiv (hg : g ∈ I) (f : A) :
    (idealChartDiv hg f : Localization.Away f) =
      algebraMap A (Localization.Away f) g * IsLocalization.Away.invSelf f :=
  rfl

/-- The isomorphism `S_(f t) ≃ A[I/f]` sends `(g t)/(f t)` to `g/f`. -/
theorem reesAwayEquivIdealChart_isLocalizationElem (hf : f ∈ I) (hg : g ∈ I) :
    reesAwayEquivIdealChart hf (HomogeneousLocalization.Away.isLocalizationElem
      (reesDegOne_mem hf) (reesDegOne_mem hg)) = idealChartDiv hg f := by
  apply Subtype.ext
  refine (reesAwayEquivIdealChart_mk_of_eq hf 1 (reesDegOne hg ^ 1) _ g ?_).trans ?_
  · simp only [smul_eq_mul, mul_one, pow_one, coe_reesDegOne]
  · simp only [smul_eq_mul, mul_one, pow_one, coe_idealChartDiv]

/-- Let `x = (f t)(g t)`. Localizing the chart `A[I/f]` at `g/f` gives the degree 0 part `S_(x)`. The proof uses `HomogeneousLocalization.Away.isLocalization_mul` of Mathlib: `S_(x)` is the localization of `S_(f t)` at `(g t)/(f t)`. -/
noncomputable def idealChartAwayMulEquiv (hf : f ∈ I) (hg : g ∈ I) {x : reesAlgebra I}
    (hx : x = reesDegOne hf * reesDegOne hg) :
    Localization.Away (idealChartDiv hg f) ≃+* HomogeneousLocalization.Away (reesGrade I) x :=
  letI := (HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hg) hx).toAlgebra
  haveI := HomogeneousLocalization.Away.isLocalization_mul (reesDegOne_mem hf)
    (reesDegOne_mem hg) hx one_ne_zero
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (idealChartDiv hg f))
    (T := Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem
      (reesDegOne_mem hf) (reesDegOne_mem hg)))
    (Localization.Away (idealChartDiv hg f)) (HomogeneousLocalization.Away (reesGrade I) x)
    (reesAwayEquivIdealChart hf).symm (by
      rw [Submonoid.map_powers]
      congr 1
      exact (RingEquiv.symm_apply_eq _).mpr
        (reesAwayEquivIdealChart_isLocalizationElem hf hg).symm)

/-- The isomorphism `(A[I/f])_{g/f} ≃ S_(x)` sends the image of `a ∈ A` to the image of `a`. -/
theorem idealChartAwayMulEquiv_algebraMap (hf : f ∈ I) (hg : g ∈ I) {x : reesAlgebra I}
    (hx : x = reesDegOne hf * reesDegOne hg) (a : A) :
    idealChartAwayMulEquiv hf hg hx
        (algebraMap (idealChart I f) (Localization.Away (idealChartDiv hg f))
          (algebraMap A (idealChart I f) a)) =
      HomogeneousLocalization.fromZeroRingHom (reesGrade I) (Submonoid.powers x)
        ⟨algebraMap A (reesAlgebra I) a, algebraMap_mem_reesGrade_zero a⟩ := by
  let := (HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hg) hx).toAlgebra
  have := HomogeneousLocalization.Away.isLocalization_mul (reesDegOne_mem hf)
    (reesDegOne_mem hg) hx one_ne_zero
  have h : (reesAwayEquivIdealChart hf).symm (algebraMap A (idealChart I f) a) =
      HomogeneousLocalization.fromZeroRingHom (reesGrade I) (Submonoid.powers (reesDegOne hf))
        ⟨algebraMap A (reesAlgebra I) a, algebraMap_mem_reesGrade_zero a⟩ :=
    (RingEquiv.symm_apply_eq _).mpr (reesAwayEquivIdealChart_fromZeroRingHom hf a).symm
  rw [idealChartAwayMulEquiv, IsLocalization.ringEquivOfRingEquiv_eq, h,
    RingHom.algebraMap_toAlgebra, HomogeneousLocalization.awayMap_fromZeroRingHom]

/-- **Two charts agree on their overlap** (Volume 4, formula `(∗)` after Lemma 1.1.3 of the handbook, in algebraic form). Let `f, g ∈ I`. Localizing the chart `A[I/f]` at `g/f` and localizing the chart `A[I/g]` at `f/g` give isomorphic rings. Both are isomorphic to the degree 0 part `S_(x)` of the Rees algebra for `x = (f t)(g t)`. -/
noncomputable def idealChartOverlapEquiv (hf : f ∈ I) (hg : g ∈ I) :
    Localization.Away (idealChartDiv hg f) ≃+* Localization.Away (idealChartDiv hf g) :=
  (idealChartAwayMulEquiv hf hg rfl).trans
    (idealChartAwayMulEquiv hg hf (mul_comm (reesDegOne hf) (reesDegOne hg))).symm

/-- **Two charts agree on their overlap, as `A`-algebras** (Volume 4, formula `(∗)` after Lemma 1.1.3 of the handbook). The isomorphism `(A[I/f])_{g/f} ≃ (A[I/g])_{f/g}` sends the image of `a ∈ A` to the image of `a`. -/
theorem idealChartOverlapEquiv_algebraMap (hf : f ∈ I) (hg : g ∈ I) (a : A) :
    idealChartOverlapEquiv hf hg
        (algebraMap (idealChart I f) (Localization.Away (idealChartDiv hg f))
          (algebraMap A (idealChart I f) a)) =
      algebraMap (idealChart I g) (Localization.Away (idealChartDiv hf g))
        (algebraMap A (idealChart I g) a) := by
  rw [idealChartOverlapEquiv, RingEquiv.trans_apply, idealChartAwayMulEquiv_algebraMap,
    RingEquiv.symm_apply_eq, idealChartAwayMulEquiv_algebraMap]

end Singularity.Algebra

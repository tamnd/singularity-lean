/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.ReesAwayChart

/-!
# Two charts of the blowup agree on their overlap

This file proves the algebraic form of the formula `(∗)` after Volume 4, Lemma 1.1.3 of the handbook. Let `A` be a commutative ring, let `I` be an ideal of `A` and let `f, g ∈ I`. Let `B_f = A[I/f]` and `B_g = A[I/g]` be the two charts of `Singularity.idealChart`. The element `g/f` is in `B_f`, and `f/g` is in `B_g`. The overlap `D₊(f t) ∩ D₊(g t)` of the two charts of the blowup is `Spec (B_f)_{g/f}` in the first chart and `Spec (B_g)_{f/g}` in the second chart. We prove that the two rings are isomorphic, compatibly with the maps from `A`. We do not need that `f` or `g` is a nonzerodivisor.

## Main results

* `Singularity.Algebra.idealChartDiv`: the element `g/f` of the chart `A[I/f]`, for `g ∈ I`.
* `Singularity.Algebra.reesAwayEquivIdealChart_isLocalizationElem`: the isomorphism `S_(f t) ≃ A[I/f]` of `Singularity/Algebra/ReesAwayChart.lean` sends `(g t)/(f t)` to `g/f`.
* `Singularity.Algebra.idealChartAwayDivEquiv`: the ring isomorphism `(A[I/f])_{g/f} ≃ (S_(f t))_{(g t)/(f t)}`.
* `Singularity.Algebra.reesAwayLocEquiv`: the ring isomorphism `(S_(f t))_{(g t)/(f t)} ≃ S_(x)` for `x = (f t)(g t)`, from `HomogeneousLocalization.Away.isLocalization_mul` of Mathlib.
* `Singularity.Algebra.idealChartOverlapEquiv`: the ring isomorphism `(A[I/f])_{g/f} ≃ (A[I/g])_{f/g}`.
* `Singularity.Algebra.idealChartOverlapEquiv_algebraMap`: it is compatible with the maps from `A`, so it is an isomorphism of `A`-algebras.

## The proof

Let `S = ⊕ I^n t^n` be the Rees algebra and let `x = (f t)(g t)`. Mathlib proves that `S_(x)` is the localization of `S_(f t)` at `(g t)/(f t)`. The isomorphism `S_(f t) ≃ A[I/f]` sends `(g t)/(f t)` to `g/f`. So `(A[I/f])_{g/f}` is isomorphic to `S_(x)`. In the same way `(A[I/g])_{f/g}` is isomorphic to `S_(x)`, because `x = (g t)(f t)`. Each of these maps sends the image of `a ∈ A` to the image of `a` in `S_(x)`.

## What is not proved

We do not construct `Proj S` or the blowup as a scheme. So we do not prove that `D₊(f t) ∩ D₊(g t)` is `Spec (B_f)_{g/f}`, and we do not glue the charts. We do not prove the cocycle condition for three charts. The isomorphism is not given by a formula on the elements of `B_f`, other than its compatibility with `A`.

## References

* [Har77] R. Hartshorne, Algebraic Geometry, Graduate Texts in Mathematics 52, Springer, 1977, II.2.5 and II.7.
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
  · simp only [one_nsmul, smul_eq_mul, mul_one, pow_one, coe_reesDegOne]
  · simp only [one_nsmul, smul_eq_mul, mul_one, pow_one, coe_idealChartDiv]

/-- Localizing the chart `A[I/f]` at `g/f` is localizing `S_(f t)` at `(g t)/(f t)`. -/
noncomputable def idealChartAwayDivEquiv (hf : f ∈ I) (hg : g ∈ I) :
    Localization.Away (idealChartDiv hg f) ≃+*
      Localization.Away (HomogeneousLocalization.Away.isLocalizationElem
        (reesDegOne_mem hf) (reesDegOne_mem hg)) :=
  IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (idealChartDiv hg f))
    (T := Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem
      (reesDegOne_mem hf) (reesDegOne_mem hg)))
    _ _ (reesAwayEquivIdealChart hf).symm (by
      rw [Submonoid.map_powers]
      congr 1
      exact (RingEquiv.symm_apply_eq _).mpr
        (reesAwayEquivIdealChart_isLocalizationElem hf hg).symm)

/-- The isomorphism `(A[I/f])_{g/f} ≃ (S_(f t))_{(g t)/(f t)}` sends the image of `a ∈ A` to the image of `a`. -/
theorem idealChartAwayDivEquiv_algebraMap (hf : f ∈ I) (hg : g ∈ I) (a : A) :
    idealChartAwayDivEquiv hf hg (algebraMap (idealChart I f) _ (algebraMap A (idealChart I f) a)) =
      algebraMap (HomogeneousLocalization.Away (reesGrade I) (reesDegOne hf))
        (Localization.Away (HomogeneousLocalization.Away.isLocalizationElem
          (reesDegOne_mem hf) (reesDegOne_mem hg)))
        (HomogeneousLocalization.fromZeroRingHom (reesGrade I) _
          ⟨algebraMap A (reesAlgebra I) a, algebraMap_mem_reesGrade_zero a⟩) := by
  rw [idealChartAwayDivEquiv, IsLocalization.ringEquivOfRingEquiv_eq]
  congr 1
  rw [RingEquiv.symm_apply_eq, reesAwayEquivIdealChart_fromZeroRingHom]

/-- Let `x = (f t)(g t)`. The degree 0 part `S_(x)` is the localization of `S_(f t)` at `(g t)/(f t)`. This is `HomogeneousLocalization.Away.isLocalization_mul` of Mathlib. -/
noncomputable def reesAwayLocEquiv (hf : f ∈ I) (hg : g ∈ I) {x : reesAlgebra I}
    (hx : x = reesDegOne hf * reesDegOne hg) :
    Localization.Away (HomogeneousLocalization.Away.isLocalizationElem
        (reesDegOne_mem hf) (reesDegOne_mem hg)) ≃+*
      HomogeneousLocalization.Away (reesGrade I) x :=
  letI := (HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hg) hx).toAlgebra
  haveI := HomogeneousLocalization.Away.isLocalization_mul (reesDegOne_mem hf)
    (reesDegOne_mem hg) hx one_ne_zero
  (Localization.algEquiv (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem
    (reesDegOne_mem hf) (reesDegOne_mem hg))) (HomogeneousLocalization.Away (reesGrade I) x)).toRingEquiv

/-- The isomorphism `(S_(f t))_{(g t)/(f t)} ≃ S_(x)` extends the map `S_(f t) → S_(x)` of Mathlib. -/
theorem reesAwayLocEquiv_algebraMap (hf : f ∈ I) (hg : g ∈ I) {x : reesAlgebra I}
    (hx : x = reesDegOne hf * reesDegOne hg)
    (z : HomogeneousLocalization.Away (reesGrade I) (reesDegOne hf)) :
    reesAwayLocEquiv hf hg hx (algebraMap _ _ z) =
      HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hg) hx z := by
  letI := (HomogeneousLocalization.awayMap (reesGrade I) (reesDegOne_mem hg) hx).toAlgebra
  haveI := HomogeneousLocalization.Away.isLocalization_mul (reesDegOne_mem hf)
    (reesDegOne_mem hg) hx one_ne_zero
  exact (Localization.algEquiv (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem
    (reesDegOne_mem hf) (reesDegOne_mem hg))) (HomogeneousLocalization.Away (reesGrade I) x)).commutes z

/-- **Two charts agree on their overlap** (Volume 4, formula `(∗)` after Lemma 1.1.3 of the handbook, in algebraic form). Let `f, g ∈ I`. Localizing the chart `A[I/f]` at `g/f` and localizing the chart `A[I/g]` at `f/g` give isomorphic rings. Both are isomorphic to the degree 0 part `S_(x)` of the Rees algebra for `x = (f t)(g t)`. -/
noncomputable def idealChartOverlapEquiv (hf : f ∈ I) (hg : g ∈ I) :
    Localization.Away (idealChartDiv hg f) ≃+* Localization.Away (idealChartDiv hf g) :=
  ((idealChartAwayDivEquiv hf hg).trans (reesAwayLocEquiv hf hg rfl)).trans
    ((idealChartAwayDivEquiv hg hf).trans
      (reesAwayLocEquiv hg hf (mul_comm (reesDegOne hf) (reesDegOne hg)))).symm

/-- **Two charts agree on their overlap, as `A`-algebras** (Volume 4, formula `(∗)` after Lemma 1.1.3 of the handbook). The isomorphism `(A[I/f])_{g/f} ≃ (A[I/g])_{f/g}` sends the image of `a ∈ A` to the image of `a`. -/
theorem idealChartOverlapEquiv_algebraMap (hf : f ∈ I) (hg : g ∈ I) (a : A) :
    idealChartOverlapEquiv hf hg
        (algebraMap (idealChart I f) _ (algebraMap A (idealChart I f) a)) =
      algebraMap (idealChart I g) (Localization.Away (idealChartDiv hf g))
        (algebraMap A (idealChart I g) a) := by
  rw [idealChartOverlapEquiv, RingEquiv.trans_apply, RingEquiv.trans_apply,
    idealChartAwayDivEquiv_algebraMap, reesAwayLocEquiv_algebraMap,
    HomogeneousLocalization.awayMap_fromZeroRingHom, RingEquiv.symm_apply_eq,
    RingEquiv.trans_apply, idealChartAwayDivEquiv_algebraMap, reesAwayLocEquiv_algebraMap,
    HomogeneousLocalization.awayMap_fromZeroRingHom]

end Singularity.Algebra

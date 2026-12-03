/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8PrincipalGenerator

/-!
# A principal ideal at the center for a set with poles

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). The file `Singularity/Valuation/T8PrincipalGenerator.lean` proves Corollary 12.14.9 of Volume 9 of the handbook in the case `F ⊆ A`. This file proves the case of a finite set `F ⊆ K` with poles.

Let `A ⊆ V` be a chart, and let `P = m_V ∩ A` be the center of `V` on `A`. Let `F ⊆ K` be a finite set, and let `d ∈ A` be nonzero with `d F ⊆ A`. Then `F` is principal at the center of `V` on `A` (`Singularity.T8CompactnessIdeal.IsPrincipalAtCenter`) if and only if the ideal of `A_P` that `d F` generates is invertible. The proof reduces to the case `d = 1`. For `f, g ∈ F` the quotient `(d g) / (d f)` is `g / f`. So `F` is principal at the center if and only if `d F` is principal at the center. The set `d F` lies in `A`, and the case of `T8PrincipalGenerator` applies to it.

A common denominator `d` always exists when `K` is the fraction field of `A`, for example when `A` is an affine model (`exists_ne_zero_mul_mem`).

## Main results

* `isPrincipalAtCenter_image_mul_iff`: for `d ≠ 0`, the set `d F` is principal at the center if and only if `F` is.
* `isPrincipalAtCenter_iff_isInvertibleAt_mul`: Corollary 12.14.9 of Volume 9 of the handbook for a set `F` with poles. For `d ∈ A` nonzero with `d F ⊆ A`, the set `F` is principal at the center of `V` on `A` if and only if the ideal `d F A_P` is invertible.
* `exists_ne_zero_mul_mem`: if `K` is the fraction field of `A`, then each finite set `F ⊆ K` has a nonzero common denominator `d ∈ A`.

## References

* The handbook, Volume 9, Lemma 12.14.8 and Corollary 12.14.9.
-/

namespace Singularity.T8PrincipalPoles

open T8Statements T8CompactnessIdeal T8PrincipalGenerator

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Let `d ≠ 0`. The set `d F` is principal at the center of `V` on `A` if and only if `F` is. The quotients of the elements of `d F` are the quotients of the elements of `F`. -/
theorem isPrincipalAtCenter_image_mul_iff [DecidableEq K] {V : ValuationSubring K}
    {A : Subalgebra k K} {F : Finset K} {d : K} (hd : d ≠ 0) :
    IsPrincipalAtCenter V A (F.image (d * ·)) ↔ IsPrincipalAtCenter V A F := by
  constructor
  · rintro ⟨f', hf', hf0, hg⟩
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hf'
    refine ⟨f, hf, right_ne_zero_of_mul hf0, fun g hgF => ?_⟩
    have h := hg (d * g) (Finset.mem_image_of_mem _ hgF)
    rwa [mul_div_mul_left g f hd] at h
  · rintro ⟨f, hf, hf0, hg⟩
    refine ⟨d * f, Finset.mem_image_of_mem _ hf, mul_ne_zero hd hf0, fun g' hg' => ?_⟩
    obtain ⟨g, hgF, rfl⟩ := Finset.mem_image.mp hg'
    rw [mul_div_mul_left g f hd]
    exact hg g hgF

/-- **A set with poles is principal at the center if and only if its twist is invertible.** Let `A ⊆ V` be a chart, let `F ⊆ K` be a finite set, and let `d ∈ A` be nonzero with `d F ⊆ A`. Then `F` is principal at the center of `V` on `A` if and only if the ideal of the local ring `A_P` at the center that `d F` generates is invertible (`Singularity.IsInvertibleAt`). This is Corollary 12.14.9 of Volume 9 of the handbook. The case `d = 1` is `Singularity.T8PrincipalGenerator.isPrincipalAtCenter_iff_isInvertibleAt`. -/
theorem isPrincipalAtCenter_iff_isInvertibleAt_mul {V : ValuationSubring K} {A : Subalgebra k K}
    (h : ∀ a : A, (a : K) ∈ V) {F : Finset K} {d : A} (hd : (d : K) ≠ 0)
    (hdF : ∀ f ∈ F, (d : K) * f ∈ A) :
    IsPrincipalAtCenter V A F ↔
      IsInvertibleAt ((Ideal.span {a : A | ∃ f ∈ F, (a : K) = d * f}).map
        (algebraMap A (Localization.AtPrime (valuationCenter V A h)))) := by
  classical
  have hset : {a : A | ∃ f ∈ F, (a : K) = d * f} =
      {a : A | (a : K) ∈ F.image ((d : K) * ·)} := by
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_image]
    exact ⟨fun ⟨f, hf, e⟩ => ⟨f, hf, e.symm⟩, fun ⟨f, hf, e⟩ => ⟨f, hf, e.symm⟩⟩
  have hsub : ((F.image ((d : K) * ·) : Finset K) : Set K) ⊆ A := by
    intro x hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact hdF f hf
  rw [hset, ← isPrincipalAtCenter_iff_isInvertibleAt h hsub, isPrincipalAtCenter_image_mul_iff hd]

/-- If `K` is the fraction field of the chart `A`, then each finite set `F ⊆ K` has a common denominator: an element `d ∈ A` with `d ≠ 0` and `d F ⊆ A`. -/
theorem exists_ne_zero_mul_mem {A : Subalgebra k K} (hA : IsFractionRing A K) (F : Finset K) :
    ∃ d : A, (d : K) ≠ 0 ∧ ∀ f ∈ F, (d : K) * f ∈ A := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors A) F
  refine ⟨b, fun h0 => nonZeroDivisors.coe_ne_zero b (Subtype.ext h0), fun f hf => ?_⟩
  obtain ⟨a, ha⟩ := hb f hf
  have ha' : (a : K) = (b : A) * f := ha.trans (Algebra.smul_def _ _)
  rw [← ha']
  exact a.2

end Singularity.T8PrincipalPoles

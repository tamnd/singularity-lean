/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Smooth.Locus
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# The Jacobian criterion for a hypersurface

Let `f` be a polynomial in finitely many variables over a ring `R`. If the partial derivatives of
`f` generate the unit ideal of `R[X] ⧸ (f)`, then `R[X] ⧸ (f)` is smooth over `R`. On the basic
open set where `∂f/∂X_k` is invertible, the presentation `R[X, T] ⧸ (f, T ∂f/∂X_k - 1)` has the
invertible Jacobian `(∂f/∂X_k)²`, so it is standard smooth, and these sets cover the spectrum.
Mathlib has the submersive presentations and the smooth locus but not this consequence.
Section 23.3 of Volume 10 of the handbook uses it for the plane cubics `W(j)`.

## Main results

* `smooth_of_span_pderiv`: `R[X] ⧸ (f)` is smooth over `R` when the classes of the partial
  derivatives of `f` generate the unit ideal.
-/

namespace Singularity

open MvPolynomial Algebra

variable {σ R : Type*} [CommRing R] [Finite σ]

/-- The localization of `R[X] ⧸ (f)` away from the class of `∂f/∂X_k` is smooth over `R`. -/
private theorem smooth_away_pderiv (f : MvPolynomial σ R) (k : σ) :
    Smooth R (Localization.Away
      (Ideal.Quotient.mk (Ideal.span (Set.range fun _ : Unit ↦ f)) (pderiv k f))) := by
  set g := Ideal.Quotient.mk (Ideal.span (Set.range fun _ : Unit ↦ f)) (pderiv k f)
  let P := PreSubmersivePresentation.naive (v := fun _ : Unit ↦ f) (fun _ ↦ k) fun _ _ _ ↦ rfl
  let Q := PreSubmersivePresentation.localizationAway (Localization.Away g) g
  have hP : P.jacobian = g := by
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_unique]
    exact congrArg (algebraMap (MvPolynomial σ R) _)
      (PreSubmersivePresentation.jacobiMatrix_naive (v := fun _ : Unit ↦ f) _ _ _ _ () ())
  let T : SubmersivePresentation R (Localization.Away g) (Unit ⊕ σ) (Unit ⊕ Unit) :=
    { Q.comp P with
      jacobian_isUnit := by
        rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian, hP,
          PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit g).mul
          (IsLocalization.Away.algebraMap_isUnit g) }
  have := T.isStandardSmooth
  infer_instance

/-- The Jacobian criterion for a hypersurface: if the classes of the partial derivatives of `f`
generate the unit ideal of `R[X] ⧸ (f)`, then `R[X] ⧸ (f)` is smooth over `R`. -/
theorem smooth_of_span_pderiv (f : MvPolynomial σ R)
    (h : Ideal.span (Set.range fun k ↦ Ideal.Quotient.mk (Ideal.span {f}) (pderiv k f)) = ⊤) :
    Smooth R (MvPolynomial σ R ⧸ Ideal.span {f}) := by
  rw [← Set.range_const (ι := Unit)] at h ⊢
  have hfp : FinitePresentation R (MvPolynomial σ R ⧸ Ideal.span (Set.range fun _ : Unit ↦ f)) :=
    .quotient (Submodule.fg_span (Set.finite_range _))
  refine ⟨?_, hfp⟩
  rw [← smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro p
  obtain ⟨k, hk⟩ : ∃ k, Ideal.Quotient.mk _ (pderiv k f) ∉ p.asIdeal := by
    by_contra! H
    exact p.isPrime.ne_top (top_le_iff.mp (h ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr H)))
  exact basicOpen_subset_smoothLocus_iff_smooth.mpr (smooth_away_pderiv f k) hk

end Singularity

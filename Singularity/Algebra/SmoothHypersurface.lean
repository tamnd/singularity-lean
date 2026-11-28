/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Jacobian
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Smooth hypersurfaces in affine space are regular

Let `k` be a field, let `σ` be a finite set, and let `F ∈ k[X_i : i ∈ σ]`. This file proves the case of a hypersurface in affine space of map node SG0000000F: a hypersurface that is smooth at a point is regular at that point. The ring `k[X_i : i ∈ σ]` is a regular ring (`MvPolynomial.isRegularRing_of_isRegularRing`), so the Jacobian criterion for one equation (`Singularity.Algebra.regularLocus_quotient_of_derivation`) applies to each partial derivative `∂F/∂X_i`.

## Main results

* `Singularity.Algebra.regularLocus_hypersurface`: each prime of `k[X] / (F)` that does not contain the image of some `∂F/∂X_i` is in the regular locus.
* `Singularity.Algebra.regularLocus_hypersurface_eq_univ`: if `F` and the `∂F/∂X_i` generate the unit ideal, then `k[X] / (F)` is regular at each prime.
-/

namespace Singularity.Algebra

open Ideal MvPolynomial

variable {k : Type*} [Field k] {σ : Type*} [Finite σ]

/-- Let `F ∈ k[X_i : i ∈ σ]` for a field `k` and a finite set `σ`. Each prime of `k[X] / (F)` that does not contain the image of `∂F/∂X_i` for some `i` is in the regular locus of `k[X] / (F)`. -/
theorem regularLocus_hypersurface (F : MvPolynomial σ k) :
    (⋃ i, (PrimeSpectrum.basicOpen (Ideal.Quotient.mk (span {F}) (pderiv i F)) :
      Set (PrimeSpectrum (MvPolynomial σ k ⧸ span {F})))) ⊆
      regularLocus (MvPolynomial σ k ⧸ span {F}) := by
  intro P hP
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hP
  exact regularLocus_quotient_of_derivation (pderiv i) F hi

/-- Let `F ∈ k[X_i : i ∈ σ]` for a field `k` and a finite set `σ`. If `F` and the partial derivatives `∂F/∂X_i` generate the unit ideal, then each prime of `k[X] / (F)` is in the regular locus. Thus the hypersurface `F = 0` is regular. -/
theorem regularLocus_hypersurface_eq_univ (F : MvPolynomial σ k)
    (h : span (insert F (Set.range fun i => pderiv i F)) = ⊤) :
    regularLocus (MvPolynomial σ k ⧸ span {F}) = Set.univ := by
  refine Set.eq_univ_of_forall fun P => regularLocus_hypersurface F (Set.mem_iUnion.mpr ?_)
  by_contra hne
  rw [not_exists] at hne
  have hle : span (insert F (Set.range fun i => pderiv i F)) ≤
      P.asIdeal.comap (Ideal.Quotient.mk (span {F})) := by
    rw [span_le]
    rintro x (hx | ⟨i, rfl⟩)
    · rw [hx, SetLike.mem_coe, mem_comap,
        Ideal.Quotient.eq_zero_iff_mem.mpr (mem_span_singleton_self F)]
      exact P.asIdeal.zero_mem
    · have := hne i
      rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, not_not] at this
      exact this
  rw [h, top_le_iff, comap_eq_top_iff] at hle
  exact P.isPrime.ne_top hle

end Singularity.Algebra

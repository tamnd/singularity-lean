/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# Hypersurfaces through a closed set and avoiding a point

This file is a step of the proof of Proposition 6.2.11(3) of Volume 10 that does not go through
Appendix A.2.3 (a finite morphism is projective). For a point `η` of `Proj A` outside the closure of
a set `t`, some homogeneous element of `A` lies in every prime of `t` but not in `η`. For a scheme
`X` with an immersion `ι` into `Proj A`, a closed set `S` of `X` and a point `ξ ∉ S`, this gives a
hypersurface of `Proj A` that contains `ι(S)` but not `ι(ξ)`.

The proof is the usual one: the closure of `t` is the zero locus of the ideal of elements vanishing
on `t`, so some element of this ideal lies outside `η`, and since both ideals are homogeneous, one
of its homogeneous components does too.

## Main results

* `Singularity.exists_homogeneous_mem_of_notMem_closure`: the statement in `Proj A`.
* `Singularity.exists_homogeneous_mem_of_isPreimmersion`: the statement along an immersion.

## References

* [Har] R. Hartshorne, *Algebraic Geometry*, proof of Theorem II.7.17.
-/

universe u

open AlgebraicGeometry CategoryTheory

namespace Singularity

/-- If a point `η` of `Proj A` is not in the closure of a set `t`, there is a homogeneous element
`Q` of `A` which lies in every prime of `t` and not in `η`. -/
theorem exists_homogeneous_mem_of_notMem_closure {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {t : Set (ProjectiveSpectrum 𝒜)}
    {η : ProjectiveSpectrum 𝒜} (hη : η ∉ closure t) :
    ∃ (d : ℕ) (Q : A), Q ∈ 𝒜 d ∧ (∀ x ∈ t, Q ∈ x.asHomogeneousIdeal) ∧
      Q ∉ η.asHomogeneousIdeal := by
  classical
  rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure, ProjectiveSpectrum.mem_zeroLocus,
    Set.not_subset] at hη
  obtain ⟨f, hf, hfη⟩ := hη
  have hf' : f ∈ ProjectiveSpectrum.vanishingIdeal t := hf
  obtain ⟨d, hd⟩ : ∃ d, (DirectSum.decompose 𝒜 f d : A) ∉ η.asHomogeneousIdeal := by
    by_contra! h
    exact hfη (η.asHomogeneousIdeal.isHomogeneous.mem_iff.2 h)
  refine ⟨d, _, (DirectSum.decompose 𝒜 f d).2, fun x hx => ?_, hd⟩
  exact (ProjectiveSpectrum.mem_vanishingIdeal t _).1
    ((ProjectiveSpectrum.vanishingIdeal t).isHomogeneous.mem_iff.1 hf' d) x hx

/-- Let `ι : X ⟶ Proj A` be an immersion, `S` a closed set of `X` and `ξ` a point outside `S`.
There is a homogeneous element `Q` of `A` which lies in the primes `ι(x)` for `x ∈ S` and not in
`ι(ξ)`: the hypersurface `Q = 0` contains `ι(S)` and not `ι(ξ)`. -/
theorem exists_homogeneous_mem_of_isPreimmersion {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] {𝒜 : ℕ → Submodule R A} [GradedAlgebra 𝒜] {X : Scheme.{u}} (ι : X ⟶ Proj 𝒜)
    [IsPreimmersion ι] {S : Set X} (hS : IsClosed S) {ξ : X} (hξ : ξ ∉ S) :
    ∃ (d : ℕ) (Q : A), Q ∈ 𝒜 d ∧ (∀ x ∈ S, Q ∈ (ι x).asHomogeneousIdeal) ∧
      Q ∉ (ι ξ).asHomogeneousIdeal := by
  have hc : ι ξ ∉ closure (ι '' S) := by
    intro h
    apply hξ
    rw [← hS.closure_eq, ι.isEmbedding.closure_eq_preimage_closure_image]
    exact h
  obtain ⟨d, Q, hQ, hQS, hQξ⟩ :=
    exists_homogeneous_mem_of_notMem_closure (t := (ι '' S : Set (ProjectiveSpectrum 𝒜))) hc
  exact ⟨d, Q, hQ, fun x hx => hQS _ ⟨x, hx, rfl⟩, hQξ⟩

end Singularity

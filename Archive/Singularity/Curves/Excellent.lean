/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Curves.Resolution
import Singularity.Statements.Excellent

/-!
# Resolution of excellent curves

This file proves Theorem 1.1.6 of Volume 10 of the handbook (node SG0V100102) in the form of the book: let `X` be a reduced excellent Noetherian scheme of dimension at most 1. Then the normalization of `X` is finite and is a resolution of `X`. The proof rests on one cited result, that an excellent ring is a Nagata ring (`Singularity.Algebra.excellent_isNagataRing`, [Mat, Section 32], [EGA4-7, Scholie 7.8.3]). It is a hypothesis of the theorems of this file.

The book uses excellence only in Step 1 of its proof: the integral closure of `A/p` in its field of fractions is a finite module, for each affine open `Spec A` of `X` and each minimal prime `p` of `A`. Steps 2 to 4 use only that `X` is reduced, Noetherian and of dimension at most 1, and that its normalization is finite (`Singularity.Curves.isResolution_normalizationHom_of_isFinite` and `Singularity.Curves.exists_resolution_of_hasFiniteNormalization`). So this file proves the finiteness of the normalization of a scheme covered by spectra of Nagata rings, and deduces the theorem.

A scheme is excellent if it has an open cover by spectra of excellent rings (Definition 1.1.2). The hypothesis of the theorems is this cover: each point has an affine open neighbourhood `W` with `Γ(X, W)` excellent.

## Main results

* `Singularity.Algebra.IsNagataRing.of_surjective`: a quotient of a Nagata ring is a Nagata ring.
* `Singularity.Algebra.IsNagataRing.finite_integralClosure`: a Nagata domain has a finite normalization.
* `Singularity.Curves.isFinite_normalizationHom_of_isNagataRing`: the normalization of an integral scheme covered by spectra of Nagata rings is finite.
* `Singularity.Curves.hasFiniteNormalization_of_isNagataRing`: the normalization of a reduced Noetherian scheme covered by spectra of Nagata rings is finite.
* `Singularity.Curves.isResolution_normalizationHom_of_isExcellent`: Theorem 1.1.6 for an integral excellent scheme: the normalization is finite and is a resolution.
* `Singularity.Curves.exists_resolution_of_isExcellent`: Theorem 1.1.6 for a reduced excellent Noetherian scheme: the normalization is finite and `X` has a resolution.
* `Singularity.Curves.isResolution_reducedNormalizationHom_of_isExcellent`: Theorem 1.1.6 in the form of the book: the normalization `ν` of a reduced excellent Noetherian scheme of dimension at most 1, the disjoint union of the normalizations of the irreducible components, is finite, is a normalization, and is a resolution.

## References

* [EGA4-7] A. Grothendieck, *Éléments de géométrie algébrique IV, seconde partie*, Publ. Math. IHÉS 24 (1965).
* [Mat] H. Matsumura, *Commutative ring theory*, 1989.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Singularity

namespace Algebra

/-- A Japanese domain has a finite normalization: its integral closure in its field of fractions is a finite module. -/
theorem IsJapanese.finite_integralClosure {A : Type u} [CommRing A] [IsDomain A]
    (h : IsJapanese A) : Module.Finite A (integralClosure A (FractionRing A)) :=
  h (FractionRing A)

/-- A quotient of a Nagata ring is a Nagata ring. -/
theorem IsNagataRing.of_surjective {A B : Type u} [CommRing A] [CommRing B] (h : IsNagataRing A)
    (f : A →+* B) (hf : Function.Surjective f) : IsNagataRing B := by
  have := h.1
  refine ⟨isNoetherianRing_of_surjective A B f hf, fun D _ _ _ hD => ?_⟩
  let : Algebra A D := ((algebraMap B D).comp f).toAlgebra
  exact h.2 D (hD.comp hf)

/-- A Nagata domain has a finite normalization: its integral closure in its field of fractions is a finite module. -/
theorem IsNagataRing.finite_integralClosure {A : Type u} [CommRing A] [IsDomain A]
    (h : IsNagataRing A) : Module.Finite A (integralClosure A (FractionRing A)) :=
  (h.2 A fun a => ⟨a, rfl⟩).finite_integralClosure

end Algebra

namespace Curves

open Singularity.Algebra

/-- Let `X` be an integral scheme such that each point has an affine open neighbourhood whose ring of sections is a Nagata ring. Then the normalization of `X` is finite. -/
theorem isFinite_normalizationHom_of_isNagataRing {X : Scheme.{u}} [IsIntegral X]
    (h : ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ IsNagataRing Γ(X, W)) :
    IsFinite (normalizationHom X) := by
  choose W hW hxW hN using h
  refine isFinite_normalizationHom_of_iSup_eq_top X (fun x => ⟨W x, hW x⟩) ?_ fun x hx => ?_
  · exact eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hxW x⟩
  · have : Nonempty (W x) := hx
    exact (hN x).finite_integralClosure

/-- Let `X` be a reduced Noetherian scheme such that each point has an affine open neighbourhood whose ring of sections is a Nagata ring. Then the normalization of `X` is finite: the normalization of each irreducible component is finite. -/
theorem hasFiniteNormalization_of_isNagataRing {X : Scheme.{u}} [IsReduced X] [IsNoetherian X]
    (h : ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ IsNagataRing Γ(X, W)) :
    HasFiniteNormalization X := by
  intro Z hZ
  refine isFinite_normalizationHom_of_isNagataRing fun z => ?_
  obtain ⟨W, hW, hxW, hN⟩ := h (X.irreducibleComponentι Z hZ z)
  exact ⟨_, hW.preimage _, hxW, hN.of_surjective _
    ((X.irreducibleComponentι Z hZ).app_surjective W hW)⟩

/-- **Resolution of curves** (Theorem 1.1.6 of Volume 10, node SG0V100102), for an integral scheme, under the cited result that an excellent ring is a Nagata ring. Let `X` be a locally Noetherian integral scheme of dimension at most 1 such that each point has an affine open neighbourhood whose ring of sections is excellent. Then the normalization of `X` is finite, and it is a resolution: its source is regular, it is an isomorphism over the regular locus, and the preimage of the regular locus is dense. -/
theorem isResolution_normalizationHom_of_isExcellent (hN : excellent_isNagataRing.{u})
    {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (h : ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ IsExcellent Γ(X, W))
    (hX : topologicalKrullDim X ≤ 1) :
    IsFinite (normalizationHom X) ∧ IsResolution (normalizationHom X) := by
  have hν : IsFinite (normalizationHom X) := isFinite_normalizationHom_of_isNagataRing fun x => by
    obtain ⟨W, hW, hxW, he⟩ := h x
    exact ⟨W, hW, hxW, hN _ he⟩
  exact ⟨hν, isResolution_normalizationHom_of_isFinite hν hX⟩

/-- **Resolution of curves** (Theorem 1.1.6 of Volume 10, node SG0V100102), under the cited result that an excellent ring is a Nagata ring. Let `X` be a reduced Noetherian scheme of dimension at most 1 such that each point has an affine open neighbourhood whose ring of sections is excellent. Then the normalization of `X` is finite: the normalization of each irreducible component is finite. And `X` has a resolution: the disjoint union of these normalizations. The scheme `X` need not be separated. -/
theorem exists_resolution_of_isExcellent (hN : excellent_isNagataRing.{u}) {X : Scheme.{u}}
    [IsReduced X] [IsNoetherian X]
    (h : ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ IsExcellent Γ(X, W))
    (hX : topologicalKrullDim X ≤ 1) :
    HasFiniteNormalization X ∧ ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π := by
  have hν : HasFiniteNormalization X := hasFiniteNormalization_of_isNagataRing fun x => by
    obtain ⟨W, hW, hxW, he⟩ := h x
    exact ⟨W, hW, hxW, hN _ he⟩
  exact ⟨hν, exists_resolution_of_hasFiniteNormalization hν hX⟩

/-- **Resolution of curves** (Theorem 1.1.6 of Volume 10, node SG0V100102), in the form of the book, under the cited result that an excellent ring is a Nagata ring (Appendix A.1.19). Let `X` be a reduced Noetherian scheme of dimension at most 1 such that each point has an affine open neighbourhood whose ring of sections is excellent, and let `ν : X~ ⟶ X` be its normalization, the disjoint union of the normalizations of the irreducible components (`reducedNormalizationHom`). Then `ν` is finite, and it is a resolution: `X~` is regular, `ν` is proper, `ν` is an isomorphism over `Reg X`, and the preimage of `Reg X` is dense in `X~`. Moreover `ν` is a normalization in the sense of `IsNormalization`. The scheme `X` need not be separated or irreducible. -/
theorem isResolution_reducedNormalizationHom_of_isExcellent (hN : excellent_isNagataRing.{u})
    {X : Scheme.{u}} [IsReduced X] [IsNoetherian X]
    (h : ∀ x : X, ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W ∧ IsExcellent Γ(X, W))
    (hX : topologicalKrullDim X ≤ 1) :
    IsFinite (reducedNormalizationHom X) ∧ IsNormalization (reducedNormalizationHom X) ∧
      IsResolution (reducedNormalizationHom X) := by
  have hν : HasFiniteNormalization X := hasFiniteNormalization_of_isNagataRing fun x => by
    obtain ⟨W, hW, hxW, he⟩ := h x
    exact ⟨W, hW, hxW, hN _ he⟩
  have hn := isNormalization_reducedNormalizationHom hν
  exact ⟨hn.isFinite, hn, isResolution_reducedNormalizationHom_of_hasFiniteNormalization hν hX⟩

end Curves

end Singularity

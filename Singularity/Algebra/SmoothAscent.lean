/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.TensorProduct.Quotient
import Singularity.Algebra.FlatAscent
import Singularity.Algebra.SmoothRegular

/-!
# Regularity ascends along formally smooth maps

Let `A → B` be a flat local homomorphism of local rings, with `A` Noetherian, such that `B` is essentially of finite type and formally smooth over `A`. This file proves that the closed fibre `B ⧸ 𝔪_A B` is a regular local ring, and so that `B` is regular when `A` is regular ([Mat89, Theorem 23.7 (ii)]). It also gives the regular system of parameters of `B` that extends the image of one of `A`.

## Main results

* `Singularity.Algebra.isRegularLocalRing_closedFibre_of_formallySmooth`: the closed fibre of a formally smooth local homomorphism, essentially of finite type, is regular.
* `Singularity.Algebra.exists_isRegularSystemOfParameters_of_formallySmooth`: if `A` is regular, then the image of a regular system of parameters of `A` is part of a regular system of parameters of `B`.
* `Singularity.Algebra.isRegularLocalRing_of_formallySmooth_of_flat`: if `A` is regular, then `B` is regular.

## The proof

The closed fibre `B ⧸ 𝔪_A B` is `κ_A ⊗_A B` (`Algebra.TensorProduct.quotIdealMapEquivQuotTensor`), which is formally smooth and essentially of finite type over the field `κ_A`, by base change. So it is regular (`Singularity.Algebra.isRegularLocalRing_of_formallySmooth`). Then the flat ascent of `Singularity/Algebra/FlatAscent.lean` applies.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

open IsLocalRing Classical

universe u

namespace Singularity.Algebra

/-- **The closed fibre of a formally smooth map is regular.** Let `A → B` be a homomorphism of local rings such that `B` is essentially of finite type and formally smooth over `A`. If the closed fibre `B ⧸ 𝔪_A B` is a local ring, then it is a regular local ring. It is `κ_A ⊗_A B`, which is formally smooth and essentially of finite type over the field `κ_A`. -/
theorem isRegularLocalRing_closedFibre_of_formallySmooth {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [IsLocalRing A] [Algebra.EssFiniteType A B] [Algebra.FormallySmooth A B]
    [IsLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))] :
    IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) := by
  let : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (maximalIdeal A)
  have : Algebra.FormallySmooth (A ⧸ maximalIdeal A)
      (B ⧸ (maximalIdeal A).map (algebraMap A B)) := .of_equiv e.symm
  have : Algebra.EssFiniteType (A ⧸ maximalIdeal A)
      (B ⧸ (maximalIdeal A).map (algebraMap A B)) :=
    (Algebra.EssFiniteType.iff_of_algEquiv e).2 inferInstance
  exact isRegularLocalRing_of_formallySmooth (k := A ⧸ maximalIdeal A)

/-- **Formally smooth ascent of a regular system of parameters.** Let `A → B` be a flat local homomorphism of local rings with `A` regular, such that `B` is essentially of finite type and formally smooth over `A`. Let `s` be a regular system of parameters of `A`. Then the image of `s` in `B` has as many elements as `s`, and there is a finite set `t ⊆ B` disjoint from it such that the image of `s` and `t` together are a regular system of parameters of `B`. -/
theorem exists_isRegularSystemOfParameters_of_formallySmooth {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [IsRegularLocalRing A] [IsLocalRing B]
    [IsLocalHom (algebraMap A B)] [Module.Flat A B] [Algebra.EssFiniteType A B]
    [Algebra.FormallySmooth A B] {s : Finset A} (hs : IsRegularSystemOfParameters s) :
    (s.image (algebraMap A B)).card = s.card ∧ ∃ t : Finset B,
      Disjoint (s.image (algebraMap A B)) t ∧
      IsRegularSystemOfParameters (s.image (algebraMap A B) ∪ t) := by
  have := Algebra.EssFiniteType.isNoetherianRing A B
  have := isLocalRing_closedFibre (A := A) (B := B)
  have := isRegularLocalRing_closedFibre_of_formallySmooth (A := A) (B := B)
  exact exists_isRegularSystemOfParameters_of_flat hs

/-- **Formally smooth ascent of regularity.** Let `A → B` be a flat local homomorphism of local rings with `A` regular, such that `B` is essentially of finite type and formally smooth over `A`. Then `B` is regular. -/
theorem isRegularLocalRing_of_formallySmooth_of_flat {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [IsRegularLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    [Module.Flat A B] [Algebra.EssFiniteType A B] [Algebra.FormallySmooth A B] :
    IsRegularLocalRing B := by
  have := Algebra.EssFiniteType.isNoetherianRing A B
  have := isLocalRing_closedFibre (A := A) (B := B)
  have := isRegularLocalRing_closedFibre_of_formallySmooth (A := A) (B := B)
  exact isRegularLocalRing_of_flat_of_closedFibre (A := A)

end Singularity.Algebra

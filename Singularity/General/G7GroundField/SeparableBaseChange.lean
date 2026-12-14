/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FlatAscent
import Singularity.Valuation.T0HenselDescent

/-!
# Separable base change of a uniformizing model, the local step

This file gives the local step of note 32, Lemma 5.1: regularity goes up along a flat local homomorphism with a regular closed fibre. Lemma 5.1 says that a uniformizing model `A₀` over a perfect field `k₀` gives the uniformizing model `A₀ ⊗[k₀] k` over `k`. Its proof has one step that is not field theory: the map `(A₀)_{𝔮₀} → A_𝔮` of the local rings at the centres is flat and local, its closed fibre is regular, and so `A_𝔮` is regular because `(A₀)_{𝔮₀}` is regular [Mat, Theorem 23.7 (ii)].

## The library check (issue #1293)

* [Mat, Theorem 23.7 (i)], the descent: if `A → B` is a flat local homomorphism of Noetherian local rings and `B` is regular, then `A` is regular. The repo has it as `Singularity.Algebra.isRegularLocalRing_of_flat`. Mathlib does not have it.
* [Mat, Theorem 23.7 (ii)], the ascent: if `A → B` is a flat local homomorphism of Noetherian local rings, `A` is regular and the closed fibre `B ⧸ 𝔪_A B` is regular, then `B` is regular. Mathlib does not have it. The repo has it as `Singularity.Algebra.isRegularLocalRing_of_flat_of_closedFibre`, and the special case `𝔪_A B = 𝔪_B` (the closed fibre is a field) as `Singularity.T0HenselDescent.isRegularLocalRing_iff_of_flat`.

This file states the ascent as the proposition `RegularAscent` and proves it as `regularAscent_holds`. It proves the local step of Lemma 5.1 from it, and the special case of `RegularAscent` with `𝔪_A B = 𝔪_B`.

## What is not in this file

The global parts of Lemma 5.1 are not formalized: that `A₀ ⊗[k₀] k` is a domain with fraction field `F` when `k₀` is algebraically closed in `F₀`, that the map of the local rings at the centres is flat, and that the closed fibre is regular. The last fact uses that `κ(𝔮₀) ⊗[k₀] k` is a localization of a smooth `k`-algebra because `k₀` is perfect, and that the local rings of a smooth algebra over a field are regular. Mathlib does not have the last result. In this file the regularity of the closed fibre is a hypothesis of the theorems.

* Target: G7, sub-target G7.4 (spreading out).
* Handbook: not yet in the handbook.
* Status: proved. The ascent `RegularAscent` ([Mat, Theorem 23.7 (ii)]) is proved as `regularAscent_holds`.
* Source: note 32 (the ground field step), Lemma 5.1 and item 5 of the Lean list in Section 8; issue #1293; tracking issue #1238.

## Main definitions

* `RegularAscent`: the statement of [Mat, Theorem 23.7 (ii)].

## Main results

* `regularAscent_holds`: `RegularAscent` holds, from `Singularity.Algebra.isRegularLocalRing_of_flat_of_closedFibre`.
* `isRegularLocalRing_of_regularAscent`: the local step of note 32, Lemma 5.1, with no hypothesis (it uses `regularAscent_holds`).
* `isRegularLocalRing_iff_of_regularAscent`: with [Mat, Theorem 23.7 (i)], regularity of `A` and of `B` are equivalent when the closed fibre is regular.
* `regularAscent_of_map_maximalIdeal`: the case of `RegularAscent` where `𝔪_A B = 𝔪_B`, proved with no hypothesis.

## References

* [Mat] H. Matsumura, Commutative Ring Theory, Theorem 23.7.
-/

universe u

namespace Singularity.General.G7GroundField

open IsLocalRing

/-- **The ascent of regularity** ([Mat, Theorem 23.7 (ii)]). Let `A → B` be a flat local homomorphism of Noetherian local rings. If `A` is regular and the closed fibre `B ⧸ 𝔪_A B` is a regular local ring, then `B` is regular. This is a definition of a proposition, proved as `regularAscent_holds`. -/
def RegularAscent : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B] [IsLocalHom (algebraMap A B)],
    IsRegularLocalRing A → IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B)) →
      IsRegularLocalRing B

/-- **`RegularAscent` holds** ([Mat, Theorem 23.7 (ii)]), from `Singularity.Algebra.isRegularLocalRing_of_flat_of_closedFibre`. -/
theorem regularAscent_holds : RegularAscent.{u} := by
  intro A B _ _ _ _ _ _ _ _ _ hA hfib
  exact Singularity.Algebra.isRegularLocalRing_of_flat_of_closedFibre (A := A) (B := B)

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing A] [IsLocalRing B]
  [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B] [IsLocalHom (algebraMap A B)]

/-- **Separable base change, the local step** (note 32, Lemma 5.1). Let `A → B` be a flat local homomorphism of Noetherian local rings with `A` regular and a regular closed fibre `B ⧸ 𝔪_A B`. Then `B` is regular. In Lemma 5.1, `A = (A₀)_{𝔮₀}` is the local ring of the uniformizing model `A₀` over `k₀` at the centre, and `B = A_𝔮` is the local ring of `A = A₀ ⊗[k₀] k` at the centre. So `A` is a uniformizing model over `k`. This is `RegularAscent`, proved as `regularAscent_holds`. -/
theorem isRegularLocalRing_of_regularAscent (hA : IsRegularLocalRing A)
    (hfib : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) :
    IsRegularLocalRing B :=
  regularAscent_holds A B hA hfib

/-- **Regularity up and down along a regular closed fibre.** Let `A → B` be a flat local homomorphism of Noetherian local rings with a regular closed fibre `B ⧸ 𝔪_A B`. Then `A` is regular if and only if `B` is regular. The direction from `B` to `A` is [Mat, Theorem 23.7 (i)] (`Singularity.Algebra.isRegularLocalRing_of_flat`) and needs no hypothesis. The direction from `A` to `B` is `RegularAscent`, proved as `regularAscent_holds`. -/
theorem isRegularLocalRing_iff_of_regularAscent
    (hfib : IsRegularLocalRing (B ⧸ (maximalIdeal A).map (algebraMap A B))) :
    IsRegularLocalRing A ↔ IsRegularLocalRing B := by
  constructor
  · intro hA
    exact regularAscent_holds A B hA hfib
  · intro hB
    exact Singularity.Algebra.isRegularLocalRing_of_flat (A := A) (B := B)

/-- **The unramified case of the ascent.** If `A → B` is a flat local homomorphism of Noetherian local rings with `𝔪_A B = 𝔪_B` and `A` is regular, then `B` is regular. This is the case of `RegularAscent` where the closed fibre is the residue field of `B`. It is proved here with no hypothesis, from `Singularity.T0HenselDescent.isRegularLocalRing_iff_of_flat`. -/
theorem regularAscent_of_map_maximalIdeal (hA : IsRegularLocalRing A)
    (hm : (maximalIdeal A).map (algebraMap A B) = maximalIdeal B) : IsRegularLocalRing B :=
  (Singularity.T0HenselDescent.isRegularLocalRing_iff_of_flat hm).1 hA

end Singularity.General.G7GroundField

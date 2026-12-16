/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.OneBlowup
import Singularity.Frames.Descent

/-!
# The one blowup theorem for the unit ideal

This file proves Theorem 12.3.1 of Volume 10 for the unit ideal `𝒥 = 𝒪`, from Propositions 12.1.4 and 12.2.6. For `𝒥 = 𝒪` the step of Chapter 9 is not needed, and the proof is Proposition 12.1.4 followed by Proposition 12.2.6.

Proposition 12.1.4 is where global property (R) of the trivial frames enters. It gives a morphism `g : W ⟶ X̃` to the normalization of `X` with `W` regular, `g` the blowup along an ideal `J` whose support lies in that of `π` (made honest by Lemma 12.2.2), the inverse image of `π` invertible on `W` (since `g` factors through `X₁`), and an snc divisor `E` on `W` whose support is the preimage of the support of `π`. Its proof needs Proposition 12.1.2, the toric step (Theorem 12.1.3) and the composition lemma for normalized blowups, none of which is in the library, so its conclusion enters as hypotheses. Proposition 12.2.6 is `strongResolution_of_resolution_X1`, with its own hypothesis for Lemma 12.2.2.

The remaining point is the monomial clause of Theorem 12.3.1: the inverse image of the unit ideal is the unit ideal, which is the monomial with all exponents `0` in the components of any snc divisor.

## Main results

* `Singularity.OneBlowup.isMonomialIn_top`: the unit ideal is a monomial along an snc divisor.
* `Singularity.OneBlowup.pullbackIdealAt_top`: the inverse image of the unit ideal is the unit ideal.
* `Singularity.OneBlowup.strongResolution_of_hasGlobalR_top`: Theorem 12.3.1 for the unit ideal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity.OneBlowup

/-- If `D` is the ideal of an snc divisor in a local ring, the unit ideal is a monomial in its components, with all exponents `0`. -/
theorem isMonomialIn_top {R : Type*} [CommRing R] [IsLocalRing R] {D : Ideal R}
    (h : IsSncAt D) : IsMonomialIn D ⊤ := by
  obtain ⟨s, hs, t, hts, hD⟩ := h
  exact ⟨s, hs, t, hts, hD, fun _ => 0, by simp⟩

/-- The inverse image of the unit ideal sheaf is the unit ideal at every point. -/
theorem pullbackIdealAt_top {X Y : Scheme.{u}} (f : Y ⟶ X) (y : Y) :
    pullbackIdealAt f ⊤ y = ⊤ := by
  rw [pullbackIdealAt, stalkIdeal_top, Ideal.map_top]

/-- Theorem 12.3.1 for the unit ideal. Let `X` be reduced, let `ν : X̃ ⟶ X` be proper and surjective and `π` an ideal sheaf on `X̃` with support `ν⁻¹(B)`. Let `g : W ⟶ X̃` be the output of Proposition 12.1.4: `g` is proper, `W` is regular, `g` is the blowup along an ideal `J` whose support lies in the support of `π`, the inverse image of `π` on `W` is invertible, and `E` is an snc divisor on `W` whose support is the preimage of the support of `π`. Let `Q`, `𝔟` and `hQe` be as in Proposition 12.2.6 (`strongResolution_of_resolution_X1`). Then `g ≫ ν` is the blowup of `X` along an ideal sheaf `𝔞` with the support of `B`, it is proper, the preimage of the support of `B` is the support of the snc divisor `E`, and the inverse image of the unit ideal is a monomial along `E`. This is the conclusion of `OneBlowupMonomialInDim` for `𝒥 = 𝒪`. -/
theorem strongResolution_of_hasGlobalR_top {X X' W : Scheme.{u}} {ν : X' ⟶ X} {g : W ⟶ X'}
    [IsReduced X] [IsProper ν] [IsAffineHom ν] [IsProper g] (hν : Function.Surjective ν.base)
    {B : X.IdealSheafData} {π Q J 𝔟 : X'.IdealSheafData}
    (hπ : (π.support : Set X') = ν.base ⁻¹' B.support) {s : ℕ} (hs : 1 ≤ s)
    (hQ : ∀ x, stalkIdeal Q x = stalkIdeal π x ^ s)
    (h𝔟 : ∀ x, stalkIdeal 𝔟 x = stalkIdeal Q x * stalkIdeal J x)
    (hQe : Q ≤ (conductorSheaf ν).comap ν)
    (hJ : (J.support : Set X') ⊆ π.support) (hg : IsBlowup g J)
    (hgπ : IsInvertibleInverseImage g π) (hW : IsRegularScheme W) {E : W.IdealSheafData}
    (hE : (E.support : Set W) = g.base ⁻¹' π.support) (hsnc : IsSncDivisor E) :
    ∃ 𝔞 : X.IdealSheafData, (𝔞.support : Set X) = B.support ∧ IsBlowup (g ≫ ν) 𝔞 ∧
      IsRegularScheme W ∧ IsProper (g ≫ ν) ∧
        ∃ E : W.IdealSheafData, (E.support : Set W) = (g ≫ ν).base ⁻¹' B.support ∧
          IsSncDivisor E ∧ ∀ y, IsMonomialIn (stalkIdeal E y) (pullbackIdealAt (g ≫ ν) ⊤ y) := by
  obtain ⟨𝔞, h𝔞, hbl, hpre⟩ :=
    strongResolution_of_resolution_X1 hν hπ hs hQ h𝔟 hQe hJ hg hgπ
  refine ⟨𝔞, h𝔞, hbl, hW, inferInstance, E, by rw [hpre, hE], hsnc, fun y => ?_⟩
  rw [pullbackIdealAt_top]
  exact isMonomialIn_top (hsnc y)

end Singularity.OneBlowup

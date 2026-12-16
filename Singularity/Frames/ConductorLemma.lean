/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Descent
import Singularity.Statements.Control

/-!
# The conductor lemma for the normalization of a reduced scheme

This file proves Lemma 12.2.4 of Volume 10 (the conductor lemma) for the normalization `ν : X̃ ⟶ X` of a reduced scheme. Let `𝔟` be an ideal sheaf on `X̃` inside `𝔢 𝒪_X̃`, for `𝔢` the conductor ideal sheaf of `ν`, and `𝔞 = 𝔟.map ν`. Then a blowup of `X̃` along `𝔟` followed by `ν` is the blowup of `X` along `𝔞`, and the support of `𝔞` is the image of the support of `𝔟`.

The general form, for `ν` proper, affine and scheme-theoretically dominant, is `OneBlowup.isBlowup_comp_map` with `OneBlowup.support_map_of_isProper`. A normalization is finite, hence proper and affine. Its image contains a dense open set, over which it is an isomorphism, so it is dominant, and a dominant morphism onto a reduced scheme is scheme-theoretically dominant. No integrality of `X` is used. For a reduced variety the normalization exists as the disjoint union of the normalizations of the irreducible components (`exists_isNormalization_sigmaDesc`).

## Main results

* `Singularity.IsNormalization.isDominant`: a normalization is dominant.
* `Singularity.IsNormalization.isBlowup_comp_map`: Lemma 12.2.4 for the normalization of a reduced scheme.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X X' Y : Scheme.{u}}

/-- A normalization `ν : X̃ ⟶ X` is dominant: its image contains a dense open set, over which `ν` is an isomorphism. -/
theorem IsNormalization.isDominant {ν : X' ⟶ X} (hν : IsNormalization ν) : IsDominant ν := by
  obtain ⟨U, hU, -, _⟩ := hν.birational
  refine ⟨hU.mono fun x hx => ?_⟩
  obtain ⟨w, hw⟩ := (ν ∣_ U).surjective ⟨x, hx⟩
  exact ⟨w.1, by rw [← morphismRestrict_base_coe, hw]⟩

/-- Lemma 12.2.4 of Volume 10, the conductor lemma. Let `ν : X̃ ⟶ X` be the normalization of a reduced scheme, `𝔢` its conductor ideal sheaf and `𝔟` an ideal sheaf on `X̃` inside `𝔢 𝒪_X̃`. Let `𝔞 = 𝔟.map ν`. If `h : Y ⟶ X̃` is a blowup along `𝔟`, then `h ≫ ν` is a blowup of `X` along `𝔞`, so `Bl_𝔞 X ≅ Bl_𝔟 X̃` over `X`, and `V(𝔞) = ν(V(𝔟))`. The normalization is finite and, since `X` is reduced, scheme-theoretically dominant, so this is `OneBlowup.isBlowup_comp_map` with `OneBlowup.support_map_of_isProper`. -/
theorem IsNormalization.isBlowup_comp_map [IsReduced X] {ν : X' ⟶ X} (hν : IsNormalization ν)
    {𝔟 : X'.IdealSheafData} (h𝔟 : 𝔟 ≤ (OneBlowup.conductorSheaf ν).comap ν) {h : Y ⟶ X'}
    (hh : IsBlowup h 𝔟) :
    IsBlowup (h ≫ ν) (𝔟.map ν) ∧ ((𝔟.map ν).support : Set X) = ν.base '' 𝔟.support := by
  have := hν.isFinite
  have := hν.isDominant
  have := IsSchemeTheoreticallyDominant.of_isDominant ν
  exact ⟨OneBlowup.isBlowup_comp_map h𝔟 hh, OneBlowup.support_map_of_isProper ν 𝔟⟩

end Singularity

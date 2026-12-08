/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ValueTransfer
import Singularity.Frames.ConductorSupport
import Singularity.Scheme.NormalIsoCriterion
import Singularity.Scheme.NormalizedBlowupIso
import Singularity.Scheme.NormalizedBlowupProjective

/-!
# The trivial frame of a pair is an isomorphism off the boundary

Proposition 8.2.2 of Volume 10 starts from a pair `(X, B)`: a locally Noetherian scheme `X` and an ideal sheaf `B` whose support contains the singular locus. It takes the normalization `ν : X̃ ⟶ X`, the inverse image `π = B 𝒪_X̃`, and the normalized blowup `ρ : X₁ ⟶ X̃` along `π`. This file proves the isomorphism claims of the proposition and its part (3), for any such `ν` and `ρ`, without asking `X` to be integral.

1. `ν` is an isomorphism over `X ∖ B` (`OneBlowup.isIso_restrict_supportCompl_of_isNormalization`, Step 2 of the proof).
2. `ρ` is an isomorphism over `X̃ ∖ V(π)` (`IsNormalizedBlowup.isIso_restrict_supportCompl_of_isDomain`, Step 3). The blowup `b : Bl_π X̃ ⟶ X̃` is an isomorphism there, so the local rings of `Bl_π X̃` over `X̃ ∖ V(π)` are those of `X̃`, integrally closed domains, and the normalization of `Bl_π X̃` is an isomorphism over that open set.
3. `ν ∘ ρ` maps `X₁ ∖ V(π 𝒪_{X₁})` isomorphically onto `X ∖ B`, which is regular (`isIso_restrict_comp_of_isNormalizedBlowup`, Step 4).

The inverse image of `X ∖ B` under a morphism `f` is the complement of the support of `B 𝒪` (`preimage_supportCompl`), so the open set of part (3) is the complement of the support of `(B 𝒪_X̃) 𝒪_{X₁}`.

The projectivity of `ρ` in part (2) is proved under a named hypothesis (`trivialFrame_isLocallyProjective`). Projective morphisms are `Singularity.IsLocallyProjective` from `Singularity/Scheme/Projective.lean`, and the blowup is projective there. Step 3 then uses that a finite morphism followed by a projective one over an affine base is projective [EGA II, 6.1.11 and 5.5.5(ii)]. The library does not prove that step; it is the hypothesis `Singularity.FiniteCompProjOver`. Without the hypothesis, `ρ` is proper (`IsNormalizedBlowup.isProper`).

## Main results

* `Singularity.preimage_supportCompl`: the inverse image of the complement of the support of `I` is the complement of the support of `I 𝒪_Y`.
* `Singularity.IsNormalizedBlowup.isIso_restrict_supportCompl_of_isDomain`: a normalized blowup along `I` is an isomorphism off the support of `I` where the local rings are integrally closed domains.
* `Singularity.isIso_restrict_comp_of_isNormalizedBlowup`: Proposition 8.2.2(3).
* `Singularity.trivialFrame_isIso`: the isomorphism claims of Proposition 8.2.2 and part (3).
* `Singularity.trivialFrame_isLocallyProjective`: Proposition 8.2.2(2), `ρ` is projective, under the named hypothesis `FiniteCompProjOver`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X X' X₁ Y : Scheme.{u}}

/-- The inverse image under `f : Y ⟶ X` of the complement of the support of `I` is the complement of the support of `I 𝒪_Y`. -/
theorem preimage_supportCompl (f : Y ⟶ X) (I : X.IdealSheafData) :
    f ⁻¹ᵁ supportCompl I = supportCompl (I.comap f) :=
  TopologicalSpace.Opens.ext (Set.ext fun y => (not_congr (mem_support_comap f I y)).symm)

/-- Proposition 8.2.2(2), the isomorphism claim, in the form of Step 3 of the proof. Let `X` be locally Noetherian, `I` an ideal sheaf on `X` such that the local rings of `X` off the support of `I` are integrally closed domains, and `f : Y ⟶ X` a normalized blowup along `I`. Then `f` is an isomorphism off the support of `I`. The blowup `b : B ⟶ X` is an isomorphism there, so the local rings of `B` over that open set are integrally closed domains, and the normalization of `B` is an isomorphism over it (`isIso_morphismRestrict_of_isDomain`). Unlike `IsNormalizedBlowup.isIso_restrict_supportCompl`, `X` need not be integral. -/
theorem IsNormalizedBlowup.isIso_restrict_supportCompl_of_isDomain [IsLocallyNoetherian X]
    {I : X.IdealSheafData} (hD : ∀ x ∈ supportCompl I, IsDomain (X.presheaf.stalk x))
    (hX : ∀ x ∈ supportCompl I, IsIntegrallyClosed (X.presheaf.stalk x)) {f : Y ⟶ X}
    (hf : IsNormalizedBlowup f I) : IsIso (f ∣_ supportCompl I) := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hf
  set W := supportCompl I
  have hbW : IsIso (b ∣_ W) := hb.isIso_restrict_supportCompl
  have := hb.locallyNoetherian
  have := hν.isIntegralHom
  have := hν.isReduced
  have hst : ∀ v ∈ b ⁻¹ᵁ W, IsIso (b.stalkMap v) := fun v hv =>
    Reduction.isIso_stalkMap_of_isIso_restrict b W v hv
  obtain ⟨U₀, hU₀, hd, _⟩ := hν.birational
  have hνV : IsIso (ν ∣_ b ⁻¹ᵁ W) := by
    refine isIso_morphismRestrict_of_isDomain ν _ (fun v hv => ?_) (fun v hv => ?_) U₀ hU₀ hd
    · have := hst v hv
      have := hD _ hv
      let e := (asIso (b.stalkMap v)).commRingCatIsoToRingEquiv.symm
      exact e.injective.isDomain e.toRingHom
    · have := hst v hv
      have := hX _ hv
      exact IsIntegrallyClosed.of_equiv (asIso (b.stalkMap v)).commRingCatIsoToRingEquiv
  rw [morphismRestrict_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hνV hbW

/-- Proposition 8.2.2(3). Let `X` be locally Noetherian, `B` an ideal sheaf on `X` whose support contains the singular locus, `ν : X̃ ⟶ X` a normalization and `ρ : X₁ ⟶ X̃` a normalized blowup along `π = B 𝒪_X̃`. Then `ν ∘ ρ` is an isomorphism over `X ∖ B`. By Step 2, `ν` is an isomorphism over `X ∖ B`, whose inverse image is `X̃ ∖ V(π)`. By Step 3, `ρ` is an isomorphism over `X̃ ∖ V(π)`, since the local rings of `X̃` are integrally closed domains. -/
theorem isIso_restrict_comp_of_isNormalizedBlowup [IsLocallyNoetherian X] {ν : X' ⟶ X}
    (hν : IsNormalization ν) {B : X.IdealSheafData} (hB : (regularLocus X)ᶜ ⊆ B.support)
    {ρ : X₁ ⟶ X'} (hρ : IsNormalizedBlowup ρ (B.comap ν)) :
    IsIso ((ρ ≫ ν) ∣_ supportCompl B) := by
  have : IsLocallyNoetherian X' := hν.isLocallyNoetherian
  have h3 := OneBlowup.isIso_restrict_supportCompl_of_isNormalization hν hB
  have h1 := hρ.isIso_restrict_supportCompl_of_isDomain (fun x _ => hν.isDomain x)
    (fun x _ => hν.isIntegrallyClosed x)
  have h2 : IsIso (ρ ∣_ ν ⁻¹ᵁ supportCompl B) :=
    ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (morphismRestrictEq ρ (preimage_supportCompl ν B).symm)).mp h1
  rw [morphismRestrict_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h3

/-- The isomorphism claims of Proposition 8.2.2 and its part (3). Let `X` be locally Noetherian, `B` an ideal sheaf on `X` whose support contains the singular locus, `ν : X̃ ⟶ X` a normalization, `π = B 𝒪_X̃`, and `ρ : X₁ ⟶ X̃` a normalized blowup along `π`. Then:

* `ν` is an isomorphism over `X ∖ B`, and the inverse image of `X ∖ B` is `X̃ ∖ V(π)` (part (1));
* `ρ` is an isomorphism over `X̃ ∖ V(π)` (part (2));
* `ν ∘ ρ` is an isomorphism over `X ∖ B`, the inverse image of `X ∖ B` in `X₁` is `X₁ ∖ V(π 𝒪_{X₁})`, and `X ∖ B` is regular (part (3)).

The projectivity of `ρ` is `trivialFrame_isLocallyProjective`, under a named hypothesis. -/
theorem trivialFrame_isIso [IsLocallyNoetherian X] {ν : X' ⟶ X} (hν : IsNormalization ν)
    {B : X.IdealSheafData} (hB : (regularLocus X)ᶜ ⊆ B.support) {ρ : X₁ ⟶ X'}
    (hρ : IsNormalizedBlowup ρ (B.comap ν)) :
    IsIso (ν ∣_ supportCompl B) ∧ ν ⁻¹ᵁ supportCompl B = supportCompl (B.comap ν) ∧
      IsIso (ρ ∣_ supportCompl (B.comap ν)) ∧ IsIso ((ρ ≫ ν) ∣_ supportCompl B) ∧
      (ρ ≫ ν) ⁻¹ᵁ supportCompl B = supportCompl ((B.comap ν).comap ρ) ∧
      (supportCompl B : Set X) ⊆ regularLocus X := by
  have : IsLocallyNoetherian X' := hν.isLocallyNoetherian
  refine ⟨OneBlowup.isIso_restrict_supportCompl_of_isNormalization hν hB, preimage_supportCompl ν B,
    hρ.isIso_restrict_supportCompl_of_isDomain (fun x _ => hν.isDomain x)
      (fun x _ => hν.isIntegrallyClosed x),
    isIso_restrict_comp_of_isNormalizedBlowup hν hB hρ, ?_, Set.compl_subset_comm.1 hB⟩
  rw [Scheme.Hom.comp_preimage, preimage_supportCompl, preimage_supportCompl]

/-- **Proposition 8.2.2(2), `ρ` is projective, under the named hypothesis `FiniteCompProjOver`
[EGA II, 6.1.11 and 5.5.5(ii)].** Let `X` be locally Noetherian, `ν : X̃ ⟶ X` a normalization, `B`
an ideal sheaf on `X` and `ρ : X₁ ⟶ X̃` a normalized blowup along `π = B 𝒪_X̃`. The normalization
`X̃` is locally Noetherian, so `ρ` is locally projective (`IsNormalizedBlowup.isLocallyProjective`).
The hypothesis is the step of the book from "the blowup is projective and the normalization is
finite" to "the composite is projective"; the library does not prove it. -/
theorem trivialFrame_isLocallyProjective (H : FiniteCompProjOver.{u}) [IsLocallyNoetherian X]
    {ν : X' ⟶ X} (hν : IsNormalization ν) {B : X.IdealSheafData} {ρ : X₁ ⟶ X'}
    (hρ : IsNormalizedBlowup ρ (B.comap ν)) : IsLocallyProjective ρ := by
  have : IsLocallyNoetherian X' := hν.isLocallyNoetherian
  exact hρ.isLocallyProjective H

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Scheme.BlowupSequenceComposite
import Singularity.Scheme.NormalizedBlowupIntegralClosure
import Singularity.Scheme.Reduction

/-!
# A sequence of normalized blowups is one blowup

This file combines Proposition 6.2.9(3) and Corollary 6.1.8 of Volume 10, as in the proof of Corollary 6.5.4(3). Let `Y ⟶ X` be a composite of blowups whose centers have image in a subset `S` of `X`, and let `ρ : Z ⟶ Y` be the normalized blowup of `Y` along an ideal sheaf `J` whose support is nowhere dense and has image in `S`. If `Y` is an integral Noetherian scheme with universally finite normalizations locally (`LocallyUniversallyFiniteNormalization`), for example locally of finite type over a field, with integrally closed local rings, then by Proposition 6.2.9(3) the morphism `ρ` is the blowup along the integral closure of a power of `J`, which has the same support as `J`. So `Z ⟶ X` is again a composite of blowups with centers over `S` (`Singularity.IsBlowupSequenceIn.comp_isNormalizedBlowup`), and Corollary 6.1.8 makes it one blowup.

The second result gives the condition on the centers in the toric case. If `π : Y ⟶ X` is an isomorphism over an open set containing the regular locus of `X`, and `Z ⊆ Y` contains no regular point of `Y`, then `π(Z)` contains no regular point of `X` (`Singularity.image_subset_compl_regularLocus`).

## Main results

* `Singularity.IsBlowupSequenceIn.comp_isNormalizedBlowup`: one more normalized blowup.
* `Singularity.image_subset_compl_regularLocus`: the image of a set of singular points.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Let `π : Y ⟶ X` be a composite of blowups whose centers have image in `S`, and let `ρ : Z ⟶ Y` be the normalized blowup of `Y` along `J`. Assume that `Y` is an integral Noetherian scheme with universally finite normalizations locally (for example locally of finite type over a field, or quasi-excellent given Theorem 6.2.4), whose local rings are integrally closed, and that the support of `J` is nowhere dense and has image in `S`. Then `ρ ≫ π` is again a composite of blowups whose centers have image in `S`: by Proposition 6.2.9(3), `ρ` is the blowup along the integral closure of a power of `J`, whose support is the support of `J`. -/
theorem IsBlowupSequenceIn.comp_isNormalizedBlowup {X : Scheme.{u}} {S : Set X} {Y : Scheme.{u}}
    {π : Y ⟶ X} (h : IsBlowupSequenceIn S π) [IsIntegral Y] [IsNoetherian Y]
    (hN : LocallyUniversallyFiniteNormalization Y)
    (hY : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y)) {J : Y.IdealSheafData}
    (hJ : IsNowhereDense (J.support : Set Y)) (hJS : π '' (J.support : Set Y) ⊆ S)
    {Z : Scheme.{u}} {ρ : Z ⟶ Y} (hρ : IsNormalizedBlowup ρ J) :
    IsBlowupSequenceIn S (ρ ≫ π) := by
  obtain ⟨e, he, hd⟩ := hρ.exists_isBlowup_integralClosurePowSheaf hN hY hJ
  refine h.blowup (integralClosurePowSheaf J e) ?_ ρ (hd e le_rfl).1
  rwa [support_integralClosurePowSheaf J he.ne']

/-- Let `π : Y ⟶ X` be an isomorphism over an open set `U` of `X` that contains the regular locus of `X`. If `Z ⊆ Y` contains no regular point of `Y`, then `π(Z)` contains no regular point of `X`: over `U` the local rings of `Y` are those of `X`. -/
theorem image_subset_compl_regularLocus {X Y : Scheme.{u}} (π : Y ⟶ X) (U : X.Opens)
    [IsIso (π ∣_ U)] (hU : regularLocus X ⊆ U) {Z : Set Y} (hZ : Disjoint Z (regularLocus Y)) :
    π '' Z ⊆ (regularLocus X)ᶜ := by
  rintro _ ⟨y, hy, rfl⟩ hreg
  exact Set.disjoint_left.1 hZ hy
    (Reduction.mem_regularLocus_of_isIso_restrict π U y (hU hreg) hreg)

end Singularity

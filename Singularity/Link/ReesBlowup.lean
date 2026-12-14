/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricStarBlowup
import Singularity.Scheme.FiniteBirationalBlowup
import Singularity.Scheme.NormalizedBlowupIntegralClosureNormal
import Singularity.Surface.Blowup.UniversalLocal

/-!
# The blowup glued from `Proj` of Rees algebras

The blowup of a scheme `X` along an ideal sheaf `D` is glued from the affine blowups: over an open
set `Spec A` of `X` on which `D` is the ideal `I`, it is `Proj` of the Rees algebra
`⊕ I^n t^n` [Stacks, Tag 0805, Tag 0806]. `Singularity.IsBlowup` characterizes the blowup by its
universal property among locally Noetherian schemes, so it only applies when `X` is locally
Noetherian. Theorem 6.4.5(3) of Volume 10 of the handbook is stated over any domain `A`, where the
toric variety need not be Noetherian. This file gives the form of the blowup that the theorem
needs there: `f : Y ⟶ X` is the blowup of `X` along `D` if `X` is covered by open charts
`j : Spec A ⟶ X` with `D` restricted to `Spec A` equal to the ideal sheaf of an ideal `I`, over
which `f` is isomorphic to the affine blowup `Proj ⊕ I^n t^n ⟶ Spec A`
(`Singularity.Algebra.blowupSchemeToSpec`).

## Main definitions

* `Singularity.IsReesBlowupChart f D j I`: over the open chart `j : Spec A ⟶ X`, on which `D` is
  the ideal sheaf of `I`, the morphism `f` is isomorphic to the affine blowup of `Spec A` along
  `I`.
* `Singularity.IsReesBlowup f D`: every point of `X` lies in such a chart. So `f` is the blowup
  of `X` along `D`, glued from `Proj` of the Rees algebras of the restrictions of `D`.

## Main results

* `Singularity.IsReesBlowupChart.isBlowup_morphismRestrict`: on a locally Noetherian `X`, `f` is
  the blowup by the universal property over the image of the chart.
* `Singularity.IsReesBlowup.isBlowup`: on a locally Noetherian `X`, the new form gives
  `Singularity.IsBlowup`. So the two forms agree where both apply.

## References

* [Stacks] The Stacks project, Tag 0805 (the affine blowup), Tag 0806 (the blowup of a scheme).
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X Y : Scheme.{u}}

/-- Over the open chart `j : Spec A ⟶ X`, on which the ideal sheaf `D` is the ideal sheaf of the
ideal `I` of `A`, the morphism `f : Y ⟶ X` is the blowup of `Spec A` along `I`: the preimage
`f⁻¹(j(Spec A))` is isomorphic to `Proj ⊕ I^n t^n`, and through this isomorphism `f` is the
structure map `Proj ⊕ I^n t^n ⟶ Spec A` followed by `j`. -/
def IsReesBlowupChart (f : Y ⟶ X) (D : X.IdealSheafData) {A : Type u} [CommRing A]
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j] (I : Ideal A) : Prop :=
  D.comap j = Algebra.specIdealSheaf I ∧
    ∃ Φ : (f ⁻¹ᵁ j.opensRange).toScheme ≅ Algebra.blowupScheme I,
      Φ.hom ≫ Algebra.blowupSchemeToSpec I ≫ j = (f ⁻¹ᵁ j.opensRange).ι ≫ f

/-- **The blowup glued from `Proj` of Rees algebras.** The morphism `f : Y ⟶ X` is the blowup of
`X` along the ideal sheaf `D`: every point of `X` lies in an open chart `j : Spec A ⟶ X` on which
`D` is the ideal sheaf of an ideal `I` of `A` and over which `f` is the affine blowup
`Proj ⊕ I^n t^n ⟶ Spec A` (`Singularity.IsReesBlowupChart`).

This is the construction of the blowup in [Stacks, Tag 0806], and it needs no Noetherian
hypothesis. Over a locally Noetherian `X` it gives `Singularity.IsBlowup`
(`Singularity.IsReesBlowup.isBlowup`). -/
def IsReesBlowup (f : Y ⟶ X) (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (A : Type u) (_ : CommRing A) (j : Spec (CommRingCat.of A) ⟶ X)
    (_ : IsOpenImmersion j) (I : Ideal A), x ∈ j.opensRange ∧ IsReesBlowupChart f D j I

/-- On a locally Noetherian scheme `X`, a chart of the blowup in the sense of
`Singularity.IsReesBlowupChart` is a blowup by the universal property: the restriction of `f`
over the image `U` of the chart is the blowup of `U` along the restriction of `D`. -/
theorem IsReesBlowupChart.isBlowup_morphismRestrict [IsLocallyNoetherian X] {f : Y ⟶ X}
    {D : X.IdealSheafData} {A : Type u} [CommRing A] {j : Spec (CommRingCat.of A) ⟶ X}
    [IsOpenImmersion j] {I : Ideal A} (h : IsReesBlowupChart f D j I) :
    IsBlowup (f ∣_ j.opensRange) (D.comap j.opensRange.ι) := by
  obtain ⟨hD, Φ, hΦ⟩ := h
  have : IsLocallyNoetherian (Spec (CommRingCat.of A)) := isLocallyNoetherian_of_isOpenImmersion j
  have : IsNoetherianRing A := isLocallyNoetherian_Spec.1 this
  have hI : (Algebra.specIdealSheaf I).comap j.isoOpensRange.inv = D.comap j.opensRange.ι := by
    rw [← hD, ← Scheme.IdealSheafData.comap_comp, Scheme.Hom.isoOpensRange_inv_comp]
  have hf : f ∣_ j.opensRange =
      Φ.hom ≫ Algebra.blowupSchemeToSpec I ≫ j.isoOpensRange.hom := by
    rw [← cancel_mono j.opensRange.ι, morphismRestrict_ι, Category.assoc, Category.assoc,
      Scheme.Hom.isoOpensRange_hom_ι, hΦ]
  rw [hf, ← hI]
  exact ((Algebra.isBlowup_blowupSchemeToSpec I).comp_iso_hom j.isoOpensRange).iso_hom_comp Φ

/-- **The two forms of the blowup agree.** On a locally Noetherian scheme `X`, the blowup glued
from `Proj` of Rees algebras (`Singularity.IsReesBlowup`) is the blowup by the universal property
(`Singularity.IsBlowup`). -/
theorem IsReesBlowup.isBlowup [IsLocallyNoetherian X] {f : Y ⟶ X} {D : X.IdealSheafData}
    (hf : IsReesBlowup f D) : IsBlowup f D := by
  choose A _ j _ I hx hj using hf
  refine isBlowup_of_iSup_eq_top (fun x => (j x).opensRange)
    (eq_top_iff.2 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hx x⟩) fun x => ?_
  exact (hj x).isBlowup_morphismRestrict

end Singularity

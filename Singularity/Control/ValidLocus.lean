/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussLink
import Singularity.Control.LogRegular
import Singularity.Link.Models
import Singularity.Scheme.IdealComap
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.NormalizedBlowupProduct

/-!
# Valid loci are closed

This file proves Definition 9.4.1 and Proposition 9.4.2(a) of Volume 10 of the handbook. The valid locus `Val(I)` of an ideal sheaf `I` is the set of points `w` of the link `L(X, π)` with `I ▷_w 𝒪_X`, and the visible set `Vis_I(J)` is the set of points with `I ▷_w J`.

Let `X` be an integral normal locally Noetherian scheme of finite type over an F-finite field of characteristic `p`, `π` an ideal sheaf whose support is nowhere dense and `I` admissible for `π`, and let `g : X_I ⟶ X` be a normalized blowup along `I`. The log regular locus `U` of `X_I` for `π 𝒪_{X_I}` is open (Proposition 9.1.2(a), which the book cites from Kato and Nizioł; here it rests on the cited input `KatoChartNear`, Appendix A.3.2 with the openness of A.3.1(b), which the book does not prove), `Val(I)` is the set of points whose centre on `X_I` lies in `U` (Proposition 9.2.5(4)), and this set is closed because `g` is a model and the tube of an open set is closed (Proposition 7.3.8(2)).

## Main definitions

* `validLocus p π I`: Definition 9.4.1, the valid locus `Val(I) = {w ∈ L(X, π) : I ▷_w 𝒪_X}`.
* `visibleSet p π I J`: Definition 9.4.1, the visible set `Vis_I(J) = {w ∈ L(X, π) : I ▷_w J}`.

## Main results

* `visibleSet_top`, `visibleSet_subset_validLocus`: `Vis_I(𝒪_X) = Val(I)` and `Vis_I(J) ⊆ Val(I)`.
* `isLogRegular_pullbackIdealAt_of_iso`: log regularity of a normalized blowup at a point does not depend on the normalized blowup.
* `isOpen_logRegularLocus_comap`: Proposition 9.4.2(a), the log regular locus `U` of `X_I` for `π 𝒪_{X_I}` is open.
* `validLocus_eq_setOf_liesOver`: Proposition 9.4.2(a), `Val(I)` is the set of points of `L(X, π)` whose centre on `X_I` lies in `U`.
* `isClosed_validLocus`: Proposition 9.4.2(a), `Val(I)` is closed in `L(X, π)`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- Definition 9.4.1 of Volume 10 of the handbook: the valid locus `Val(I)` of `I`, the set of points `w` of the link `L(X, π)` at which `I ▷_w 𝒪_X`, that is, at which `I` is good. -/
def validLocus (p : ℕ) (π I : X.IdealSheafData) : Set (LinkPoint X π) :=
  {w | IsGoodAt p π I w.toBethPoint}

/-- Definition 9.4.1 of Volume 10 of the handbook: the visible set `Vis_I(J)` of `J` for `I`, the set of points `w` of the link `L(X, π)` at which `I ▷_w J`. -/
def visibleSet (p : ℕ) (π I J : X.IdealSheafData) : Set (LinkPoint X π) :=
  {w | ControlsAt p π I J w.toBethPoint}

/-- The visible set of the unit ideal is the valid locus, `Vis_I(𝒪_X) = Val(I)`. -/
theorem visibleSet_top (p : ℕ) (π I : X.IdealSheafData) :
    visibleSet p π I ⊤ = validLocus p π I :=
  rfl

/-- Every visible set lies in the valid locus, `Vis_I(J) ⊆ Val(I)`: an ideal that controls some ideal at a point is good there. -/
theorem visibleSet_subset_validLocus (p : ℕ) (π I J : X.IdealSheafData) :
    visibleSet p π I J ⊆ validLocus p π I :=
  fun _ hw => ControlsAt.isGoodAt hw

/-- Log regularity at a point of a normalized blowup does not depend on the normalized blowup: if `e : Y ≅ Z` is an isomorphism over `X` from `f : Y ⟶ X` to `g : Z ⟶ X` and the local ring of `Y` at `y` is log regular for `π`, so is the local ring of `Z` at `e(y)`. The isomorphism of local rings carries `π 𝒪_{Z,e(y)}` to `π 𝒪_{Y,y}`. -/
theorem isLogRegular_pullbackIdealAt_of_iso {Y Z : Scheme.{u}} (e : Y ≅ Z) {f : Y ⟶ X}
    {g : Z ⟶ X} (he : e.hom ≫ g = f) (π : X.IdealSheafData) (y : Y)
    (hy : IsLogRegular (Y.presheaf.stalk y) (pullbackIdealAt f π y)) :
    IsLogRegular (Z.presheaf.stalk (e.hom y)) (pullbackIdealAt g π (e.hom y)) := by
  obtain ⟨C⟩ := hy
  let ψ := (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv
  have hmap : (pullbackIdealAt g π (e.hom y)).map ψ = pullbackIdealAt f π y := by
    rw [← he, pullbackIdealAt_comp]
    rfl
  refine ⟨C.mapEquiv ψ.symm ?_⟩
  rw [← hmap]
  exact Ideal.map_of_equiv ψ

/-- Proposition 9.4.2(a) of Volume 10 of the handbook, the first claim: for a normalized blowup `g : X_I ⟶ X` along `I`, the log regular locus `U` of `X_I` for `π 𝒪_{X_I}` is open, for `X` locally Noetherian and of finite type over an F-finite field of characteristic `p` and `π` with nowhere dense support. The local rings of `X_I` are integrally closed domains, the support of `π 𝒪_{X_I}` is nowhere dense (Proposition 6.2.5(3)), so `π 𝒪_{X_I} ≠ 0`, and the log regular locus is open by Proposition 9.1.2(a) (`isOpen_logRegularLocus`). The book cites Proposition 9.1.2(a) from Kato and Nizioł and does not prove it; here it rests on the hypothesis `KatoChartNear`, the cited Kato chart result of Appendix A.3.2 with the openness of A.3.1(b). -/
theorem isOpen_logRegularLocus_comap {p : ℕ} [Fact p.Prime] (hK : KatoChartNear.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k))
    [LocallyOfFiniteType h] [QuasiCompact h] [IsLocallyNoetherian X] {π I : X.IdealSheafData}
    (hπ : IsNowhereDense (π.support : Set X)) {Z : Scheme.{u}} {g : Z ⟶ X}
    (hg : IsNormalizedBlowup g I) : IsOpen (logRegularLocus (π.comap g)) := by
  have := hg.isProper
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · rw [Set.eq_empty_of_isEmpty (logRegularLocus (π.comap g))]
    exact isOpen_empty
  refine isOpen_logRegularLocus hK k hk (g ≫ h) (fun z => (hg.isNormal z).1)
    (fun z => (hg.isNormal z).2) fun hbot => ?_
  have hn := hg.isNowhereDense_support_comap (J := π) hπ
  rw [hbot, Scheme.IdealSheafData.support_bot, TopologicalSpace.Closeds.coe_top, IsNowhereDense,
    closure_univ, interior_univ] at hn
  exact Set.univ_nonempty.ne_empty hn

/-- Proposition 9.4.2(a) of Volume 10 of the handbook, the second claim: for a normalized blowup `g : X_I ⟶ X` along `I`, the valid locus `Val(I)` is the set of points `w` of `L(X, π)` whose centre on `X_I` lies in the log regular locus `U` of `X_I` for `π 𝒪_{X_I}`, that is, `Val(I) = red_{X_I}⁻¹(U)`. By Proposition 9.2.5(4) (`isGoodAt_iff_isLogRegular`) `I` is good at `w` if and only if the centre of a point over `w` on some normalized blowup along `I` is log regular, and two normalized blowups are isomorphic over `X` (`IsNormalizedBlowup.exists_iso`). -/
theorem validLocus_eq_setOf_liesOver {p : ℕ} [Fact p.Prime] (hP : LogPBasisAt.{u} p)
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k))
    [LocallyOfFiniteType h] [QuasiCompact h] [IsLocallyNoetherian X] {π I : X.IdealSheafData}
    (hπ : IsNowhereDense (π.support : Set X)) (hI : IsAdmissible π I) {Z : Scheme.{u}}
    {g : Z ⟶ X} (hg : IsNormalizedBlowup g I) :
    validLocus p π I = {w | ∃ v : BethPoint Z, v.LiesOver g w.toBethPoint ∧
      v.centre ∈ logRegularLocus (π.comap g)} := by
  ext w
  change IsGoodAt p π I w.toBethPoint ↔ _
  rw [isGoodAt_iff_isLogRegular hP k hk h]
  constructor
  · rintro ⟨Y, f, hf, w', hw', hR⟩
    obtain ⟨e, he⟩ := hf.exists_iso (hπ.mono hI) hg
    refine ⟨w'.comap e.hom, ?_, ?_⟩
    · rw [hw'.eq_comap, ← he, BethPoint.comap_comp]
      exact BethPoint.liesOver_comap g _
    · change IsLogRegular _ _
      rw [stalkIdeal_comap]
      exact isLogRegular_pullbackIdealAt_of_iso e he π w'.centre hR
  · rintro ⟨v, hv, hR⟩
    refine ⟨Z, g, hg, v, hv, ?_⟩
    change IsLogRegular _ _ at hR
    rwa [stalkIdeal_comap] at hR

/-- Proposition 9.4.2(a) of Volume 10 of the handbook: the valid locus `Val(I)` is closed in `L(X, π)`, for `X` an integral normal locally Noetherian scheme of finite type over an F-finite field of characteristic `p`, `π` with nowhere dense support and `I` admissible for `π`. Take a normalized blowup `g : X_I ⟶ X` along `I` (Theorem 6.2.4). Then `Val(I) = red_{X_I}⁻¹(U)` with `U` open (`validLocus_eq_setOf_liesOver`, `isOpen_logRegularLocus_comap`), and `g` is proper and an isomorphism off `V(π)`, so the tube of `U` is closed (Proposition 7.3.8(2), `LinkPoint.isClosed_setOf_liesOver_centre_mem`). -/
theorem isClosed_validLocus {p : ℕ} [Fact p.Prime] (hK : KatoChartNear.{u} p)
    (hP : LogPBasisAt.{u} p) (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p)
    (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] [QuasiCompact h] [IsIntegral X]
    [IsLocallyNoetherian X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {π I : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X)) (hI : IsAdmissible π I) :
    IsClosed (validLocus p π I) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace h
  have : IsNoetherian X := {}
  obtain ⟨Z, g, hg⟩ := exists_isNormalizedBlowup X h I (hπ.mono hI)
  have := hg.isProper
  have := hg.isLocallyNoetherian
  have := hg.isIso_restrict_supportCompl hX
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace g
  have hsub : (π.support : Set X)ᶜ ⊆ supportCompl I := fun x hx hxI => hx (hI hxI)
  rw [validLocus_eq_setOf_liesOver hP k hk h hπ hI hg]
  exact LinkPoint.isClosed_setOf_liesOver_centre_mem g hsub
    (isOpen_logRegularLocus_comap hK k hk h hπ hg)

end Singularity

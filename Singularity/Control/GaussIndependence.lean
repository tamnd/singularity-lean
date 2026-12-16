/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.ModelLifting
import Singularity.Control.Transfer
import Singularity.Frames.LogRegularModel

/-!
# The Gauss point does not depend on the choices

This file proves the part of Proposition 9.2.2(2) of Volume 10 of the handbook that the Gauss point needs: the value `|Tc_R(J R)|_w'` at a point `w'` over `w` of a normalized blowup along `I` does not depend on the normalized blowup, the point over `w`, the log chart, the lifts of a `p`-basis or the log Taylor map.

Let `X` be an integral normal locally Noetherian scheme of finite type over an F-finite field `k` of characteristic `p`, with an ideal sheaf `π` whose support is nowhere dense, and let `I` be admissible for `π`. Two normalized blowups `f₁ : Y₁ ⟶ X` and `f₂ : Y₂ ⟶ X` along `I` are isomorphic over `X` (Proposition 6.2.5(2)). Both are isomorphisms off `V(π)`, so the points over a point `w` of `L(X, π)` correspond (Theorem 7.3.5), and the isomorphism carries the data at the point of `Y₂` to data at the point of `Y₁`. On the local ring of `Y₁` the Taylor coefficient ideal does not depend on the chart, the lifts and the log Taylor map (Lemma 9.1.6(1)), because the local ring has the lifting property for all of them (Theorem 9.1.4, `hasLogLifting_comap`).

## Main results

* `norm_taylorCoeffIdeal_eq_of_liesOver`: Proposition 9.2.2(2), `|Tc_{R₁}(J R₁)|_{w₁} = |Tc_{R₂}(J R₂)|_{w₂}` for two normalized blowups along `I` with points `w₁`, `w₂` over `w` and data at their centres.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- Proposition 9.2.2(2) of Volume 10 of the handbook: the value `|Tc_R(J R)|_w'` that defines the Gauss point does not depend on the choices. Let `X` be an integral normal locally Noetherian scheme of finite type over an F-finite field `k` of characteristic `p`, `π` an ideal sheaf whose support is nowhere dense and `I` admissible for `π`. For two normalized blowups `f₁`, `f₂` along `I`, points `w₁`, `w₂` over a point `w` of `L(X, π)`, and log charts, lifts of an absolute `p`-basis and log Taylor maps at their centres, `|Tc_{R₁}(J R₁)|_{w₁} = |Tc_{R₂}(J R₂)|_{w₂}`. The normalized blowups are isomorphic over `X` (`IsNormalizedBlowup.exists_iso`), the isomorphism maps `w₁` to `w₂` (`LinkPoint.comap_injective`), and on the local ring at the centre of `w₁` the Taylor coefficient ideals agree by Lemma 9.1.6(1) (`taylorCoeffIdeal_eq_of_isLogTaylorMap`), with the lifting property of Theorem 9.1.4 (`hasLogLifting_comap`) and Lemma 9.1.8, which is proved in characteristic `p`. -/
theorem norm_taylorCoeffIdeal_eq_of_liesOver {p : ℕ} [Fact p.Prime] [IsIntegral X]
    [IsLocallyNoetherian X] (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (k : Type u) [Field k] [CharP k p]
    (hk : IsFFiniteField k p) (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] [QuasiCompact h]
    {π I : X.IdealSheafData} (hπ : IsNowhereDense (π.support : Set X)) (hI : IsAdmissible π I)
    {w : LinkPoint X π} {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ X} {f₂ : Y₂ ⟶ X}
    (hf₁ : IsNormalizedBlowup f₁ I) (hf₂ : IsNormalizedBlowup f₂ I) {w₁ : BethPoint Y₁}
    {w₂ : BethPoint Y₂} (hw₁ : w₁.LiesOver f₁ w.toBethPoint) (hw₂ : w₂.LiesOver f₂ w.toBethPoint)
    (C₁ : LogChart (Y₁.presheaf.stalk w₁.centre) (pullbackIdealAt f₁ π w₁.centre)) {s₁ : ℕ}
    {b₁ : Fin s₁ → Y₁.presheaf.stalk w₁.centre}
    (hb₁ : ∃ _ : ExpChar (ResidueField (Y₁.presheaf.stalk w₁.centre)) p,
      IsAbsolutePBasis p (fun m => residue _ (b₁ m)))
    {τ₁ : Y₁.presheaf.stalk w₁.centre →+*
      MvPowerSeries (Fin C₁.rank ⊕ Fin C₁.dim ⊕ Fin s₁) (Y₁.presheaf.stalk w₁.centre)}
    (hτ₁ : IsLogTaylorMap C₁ b₁ τ₁)
    (C₂ : LogChart (Y₂.presheaf.stalk w₂.centre) (pullbackIdealAt f₂ π w₂.centre)) {s₂ : ℕ}
    {b₂ : Fin s₂ → Y₂.presheaf.stalk w₂.centre}
    (hb₂ : ∃ _ : ExpChar (ResidueField (Y₂.presheaf.stalk w₂.centre)) p,
      IsAbsolutePBasis p (fun m => residue _ (b₂ m)))
    {τ₂ : Y₂.presheaf.stalk w₂.centre →+*
      MvPowerSeries (Fin C₂.rank ⊕ Fin C₂.dim ⊕ Fin s₂) (Y₂.presheaf.stalk w₂.centre)}
    (hτ₂ : IsLogTaylorMap C₂ b₂ τ₂) (J : X.IdealSheafData) :
    w₁.norm (taylorCoeffIdeal τ₁ (pullbackIdealAt f₁ J w₁.centre)) =
      w₂.norm (taylorCoeffIdeal τ₂ (pullbackIdealAt f₂ J w₂.centre)) := by
  have := hf₁.isLocallyNoetherian
  have := hf₁.isProper
  have := hf₂.isProper
  have := hf₂.isIso_restrict_supportCompl hX
  obtain ⟨e, he⟩ := hf₁.exists_iso (hπ.mono hI) hf₂
  have hsub : (π.support : Set X)ᶜ ⊆ supportCompl I := fun x hx hxI => hx (hI hxI)
  -- The point `w₂` is the image of `w₁`.
  have hv : (w₁.comap e.hom).LiesOver f₂ w.toBethPoint := by
    rw [hw₁.eq_comap, ← he, BethPoint.comap_comp]
    exact BethPoint.liesOver_comap f₂ _
  have hw : w₂ = w₁.comap e.hom := by
    obtain ⟨v₁, hv₁, hc₁⟩ := LinkPoint.exists_comap_eq_of_liesOver hv
    obtain ⟨v₂, hv₂, hc₂⟩ := LinkPoint.exists_comap_eq_of_liesOver hw₂
    rw [← hv₁, ← hv₂, LinkPoint.comap_injective f₂ hsub (hc₂.trans hc₁.symm)]
  subst hw
  -- Transport the data at the centre of `w₂` to the centre of `w₁`.
  let ψ := (asIso (e.hom.stalkMap w₁.centre)).commRingCatIsoToRingEquiv
  have hmap : ∀ J : X.IdealSheafData,
      (pullbackIdealAt f₂ J (e.hom w₁.centre)).map ψ = pullbackIdealAt f₁ J w₁.centre := by
    intro J
    rw [← he, pullbackIdealAt_comp]
    rfl
  have hL₁ := hasLogLifting_comap k hk (f₁ ≫ h) (fun y => (hf₁.isNormal y).1) f₁ π w₁.centre
    C₁ b₁ hb₁
  have hL₂ := hasLogLifting_comap k hk (f₁ ≫ h) (fun y => (hf₁.isNormal y).1) f₁ π w₁.centre
    (C₂.mapEquiv ψ (hmap π)) (fun m => ψ (b₂ m)) (exists_isAbsolutePBasis_mapEquiv ψ hb₂)
  have hp : (p : Y₁.presheaf.stalk w₁.centre) = 0 := natCast_eq_zero_stalk k (f₁ ≫ h) w₁.centre
  calc w₁.norm (taylorCoeffIdeal τ₁ (pullbackIdealAt f₁ J w₁.centre))
      = w₁.norm (taylorCoeffIdeal (taylorMapEquiv ψ τ₂) (pullbackIdealAt f₁ J w₁.centre)) := by
        rw [taylorCoeffIdeal_eq_of_isLogTaylorMap hL₁ hL₂ hp hτ₁ (hτ₂.mapEquiv ψ (hmap π))]
        rfl
    _ = w₁.norm ((taylorCoeffIdeal τ₂ (pullbackIdealAt f₂ J (e.hom w₁.centre))).map ψ) := by
        rw [← hmap J]
        exact congrArg w₁.norm (taylorCoeffIdeal_mapEquiv ψ τ₂ _)
    _ = w₁.norm ((taylorCoeffIdeal τ₂ (pullbackIdealAt f₂ J (e.hom w₁.centre))).map
          (e.hom.stalkMap w₁.centre).hom) := rfl
    _ = (w₁.comap e.hom).norm (taylorCoeffIdeal τ₂ (pullbackIdealAt f₂ J (e.hom w₁.centre))) :=
        seminormIdeal_map_eq w₁.le_one (fun _ => rfl) _

end Singularity

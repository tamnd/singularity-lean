/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.IdealSheafGlue
import Singularity.Frames.CubeCriterionBRadius
import Singularity.Frames.FrameGauss
import Singularity.Frames.FramePatching
import Singularity.Frames.LogRegularModel
import Singularity.Scheme.FiniteNormalization
import Singularity.Scheme.Reduction
import Singularity.Scheme.StalkIdeal

/-!
# Points invariant under the unit Taylor ball

Let `A_S` be a cube frame of a link frame `A`, `Ξ` an ideal sheaf on `X_S` and `z` a point of the link. This file defines when `z` is invariant under the unit Taylor ball of `Ξ`, the skeleton case of Theorem 7.12 of Volume 10 of the handbook. Write `ẑ` for the rescaled point. The ideal `Ξ` is good at `z`, and for every normalized blowup `f : Y ⟶ X_S` along `Ξ`, every point `w'` of `Y^beth` over `ẑ` with local ring `R` at its centre, and every log chart, lift of an absolute `p`-basis and log Taylor map `τ` of `R`, every Taylor coefficient of every `g ∈ R` has `|coeff_d τ(g)|_w' ≤ |g|_w'`. So the Gauss point of `τ` at radius `1` is the point `w'` itself.

Lemma GB1 says that this holds exactly when `Ξ` controls every ideal sheaf at `z`.

* If `z` is invariant, the bound on coefficients gives `|Tc_R(J R)|_w' ≤ |J R|_w'` for every ideal sheaf `J`, with the data that make `Ξ` good. This direction uses nothing else.
* Conversely, let `Ξ` be stable and let every ideal sheaf be controlled at `z`. Let `η` be the Gauss point of `τ` on `R`, a multiplicative seminorm with `w' ≤ η`. Data at `w'` and the data that show control of `J` give the same value of `|Tc(J R)|`, through the Gauss point of the cube (`gaussPointOnLink`, over an F-finite field). So `|J R|_η = |J R|_w'` for every ideal sheaf `J`. For `a` in the local ring of `X_S` at `f` of the centre, an ideal sheaf whose stalk there is `(a)` gives `η(a) = w'(a)`. The local ring `R` is spread from that ring by the stalk data of the normalized blowup, and `|Ξ|_z > 0` for stable `Ξ`, so `η = w'` on all of `R` (`CriterionB.seminorm_eq_of_stalkData`).

Stability of `Ξ` is used only as a hypothesis, for admissibility and for `|Ξ|_z > 0`.

## Main definitions

* `LinkFrame.CubeFrame.IsUnitBallInvariantAt`: `z` is invariant under the unit Taylor ball of `Ξ`.

## Main results

* `Singularity.exists_stalkIdeal_eq_span_singleton`: on a Noetherian scheme every principal ideal of a stalk is the stalk of an ideal sheaf.
* `Singularity.seminormIdeal_taylorCoeffIdeal_le`: bounded Taylor coefficients give control of every ideal.
* `LinkFrame.CubeFrame.controlsAt_of_isUnitBallInvariantAt`: Lemma GB1, an invariant point is controlled for every ideal sheaf.
* `LinkFrame.CubeFrame.isUnitBallInvariantAt_of_forall_controlsAt`: Lemma GB1, the converse for stable `Ξ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory MvPowerSeries IsLocalRing

universe u

namespace Singularity

/-- On a Noetherian scheme, every principal ideal `(a)` of the stalk at `x` is the stalk at `x` of an ideal sheaf: take the ideal of a section with germ `a` on an affine neighbourhood and push it forward. -/
theorem exists_stalkIdeal_eq_span_singleton {X : Scheme.{u}} [IsNoetherian X] (x : X)
    (a : X.presheaf.stalk x) : ∃ J : X.IdealSheafData, stalkIdeal J x = Ideal.span {a} := by
  obtain ⟨V, hxV, -, t, ht⟩ :=
    exists_affineOpen_germ_eq (O := ⊤) (z := x) trivial (fun _ : Unit => a)
  refine ⟨(Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span {t ()}).map V.1.topIso.inv.hom)).map V.1.ι, ?_⟩
  rw [stalkIdeal_map_ofIdealTop V _ x hxV, Ideal.map_span, Set.image_singleton, ht]

/-- If every Taylor coefficient of every element is bounded by the element, `|Tc(J)|_v ≤ |J|_v` for every ideal `J`. -/
theorem seminormIdeal_taylorCoeffIdeal_le {R : Type*} [CommRing R] {σ : Type*}
    {v : MulRingSeminorm R} (hv : ∀ f, v f ≤ 1) {τ : R →+* MvPowerSeries σ R}
    (h : ∀ g d, v (coeff d (τ g)) ≤ v g) (J : Ideal R) :
    seminormIdeal v (taylorCoeffIdeal τ J) ≤ seminormIdeal v J := by
  rw [← gaussIdealValue_eq hv]
  exact Real.iSup_le (fun g => Real.iSup_le (fun d => (h g d).trans (le_seminormIdeal hv g.2))
    (seminormIdeal_nonneg _)) (seminormIdeal_nonneg _)

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  (C : A.CubeFrame S)

/-- The point `z` is invariant under the unit Taylor ball of `Ξ` (the skeleton case of Theorem 7.12 of Volume 10 of the handbook): `Ξ` is good at `z`, and at the centre of every point `w'` over the rescaled point `ẑ` on every normalized blowup along `Ξ`, every log Taylor map `τ` built from any log chart and any lifts of an absolute `p`-basis has `|coeff_d τ(g)|_w' ≤ |g|_w'` for every `g` in the local ring and every `d`. -/
def IsUnitBallInvariantAt (p : ℕ) (C : A.CubeFrame S) (Ξ : C.frame.X.IdealSheafData)
    (z : C.frame.Link) : Prop :=
  C.IsGoodAt p Ξ z ∧
    ∀ (Y : Scheme.{u}) (f : Y ⟶ C.frame.X), IsNormalizedBlowup f Ξ →
      ∀ w' : BethPoint Y, w'.LiesOver f (C.rescale z) →
        ∀ (Ch : LogChart (Y.presheaf.stalk w'.centre)
            (pullbackIdealAt f C.cubeBoundary w'.centre))
          (s : ℕ) (b : Fin s → Y.presheaf.stalk w'.centre),
          (∃ _ : ExpChar (ResidueField (Y.presheaf.stalk w'.centre)) p,
            IsAbsolutePBasis p (fun m => residue _ (b m))) →
          ∀ τ : Y.presheaf.stalk w'.centre →+*
              MvPowerSeries (Fin Ch.rank ⊕ Fin Ch.dim ⊕ Fin s) (Y.presheaf.stalk w'.centre),
            IsLogTaylorMap Ch b τ → ∀ g d, w'.seminorm (coeff d (τ g)) ≤ w'.seminorm g

variable {C}

/-- **Lemma GB1**, first direction: at a point invariant under the unit Taylor ball of `Ξ`, `Ξ` controls every ideal sheaf. The data that make `Ξ` good bound every Taylor coefficient, so `|Tc_R(J R)|_w' ≤ |J R|_w'`. -/
theorem controlsAt_of_isUnitBallInvariantAt {p : ℕ} {Ξ : C.frame.X.IdealSheafData}
    {z : C.frame.Link} (h : C.IsUnitBallInvariantAt p Ξ z) (J : C.frame.X.IdealSheafData) :
    C.ControlsAt p Ξ J z := by
  obtain ⟨Y, f, hf, w', hw', Ch, s, b, hb, τ, hτ, -⟩ := h.1
  exact ⟨Y, f, hf, w', hw', Ch, s, b, hb, τ, hτ,
    seminormIdeal_taylorCoeffIdeal_le w'.le_one (h.2 Y f hf w' hw' Ch s b hb τ hτ) _⟩

/-- **Lemma GB1**, second direction: over an F-finite field of characteristic `p`, if a stable ideal sheaf `Ξ` is good at a point `z` of the cube link and controls every ideal sheaf there, then `z` is invariant under the unit Taylor ball of `Ξ`. Stability is used only as a hypothesis, to make `Ξ` admissible for `π_S` and `|Ξ|_z > 0`.

For any data at a point `w'` over `ẑ`, with Gauss point `η` of `τ`, control of `J` gives `|J R|_η = |J R|_w'`, since the value of `|Tc(J R)|` does not depend on the data (the Gauss point of the cube). Ideal sheaves with principal stalks give `η = w'` on the local ring of `X_S`, and the stalk data of the normalized blowup spread this to the local ring at the centre of `w'`. -/
theorem isUnitBallInvariantAt_of_forall_controlsAt {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) {Ξ : C.frame.X.IdealSheafData} (hΞ : C.frame.IsStable Ξ)
    {z : C.frame.Link} (hz : z ∈ C.cubeLink) (hg : C.IsGoodAt p Ξ z)
    (h : ∀ J : C.frame.X.IdealSheafData, C.ControlsAt p Ξ J z) :
    C.IsUnitBallInvariantAt p Ξ z := by
  refine ⟨hg, fun Y f hf w' hw' Ch s b hb τ hτ => ?_⟩
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : IsNoetherian C.frame.X := Reduction.isNoetherian_of_isVariety C.frame.toBase
  have := hf.isLocallyNoetherian
  have hΞa := C.isAdmissible_cubeBoundary_of_isStable hΞ
  have hΞn : IsNowhereDense (Ξ.support : Set C.frame.X) :=
    (isNowhereDense_support_of_invertible C.cubeBoundary_invertible).mono hΞa
  -- Control of `J` reads as `|Tc(J R)|_w' ≤ |J R|_w'` with the given data.
  have hA : ∀ J : C.frame.X.IdealSheafData,
      w'.norm (taylorCoeffIdeal τ (pullbackIdealAt f J w'.centre)) ≤
        w'.norm (pullbackIdealAt f J w'.centre) := by
    intro J
    let G := C.gaussPointOnLink (p := p) hk
    have e₁ := G.idealNorm_eq_norm_taylorCoeffIdeal Ξ (C.rescaleLink ⟨z, hz⟩) hΞa hg J hf hw'
      Ch hb hτ
    have e₂ := (G.controlsAt_iff_of_isGoodAt Ξ (C.rescaleLink ⟨z, hz⟩) hΞa hg J).1 (h J)
    exact (e₁.symm.trans e₂).le.trans_eq (hw'.norm_pullbackIdealAt J).symm
  -- The Gauss point `η` of `τ` agrees with `w'` on the local ring of `X_S`.
  let η := taylorGaussSeminorm w'.seminorm τ w'.le_one hτ.constantCoeff_eq
  have hB : ∀ a, w'.seminorm ((f.stalkMap w'.centre).hom a) =
      η ((f.stalkMap w'.centre).hom a) := by
    intro a
    refine le_antisymm (le_taylorGaussSeminorm w'.le_one hτ.constantCoeff_eq _) ?_
    obtain ⟨J, hJ⟩ := exists_stalkIdeal_eq_span_singleton (f w'.centre) a
    have hJR : pullbackIdealAt f J w'.centre = Ideal.span {(f.stalkMap w'.centre).hom a} := by
      rw [pullbackIdealAt, hJ, Ideal.map_span, Set.image_singleton]
    have hle := hA J
    rw [hJR] at hle
    calc η _ ≤ seminormIdeal η (Ideal.span {(f.stalkMap w'.centre).hom a}) :=
          le_seminormIdeal (taylorGaussSeminorm_le_one w'.le_one hτ.constantCoeff_eq)
            (Ideal.mem_span_singleton_self _)
      _ = w'.norm (taylorCoeffIdeal τ (Ideal.span {(f.stalkMap w'.centre).hom a})) :=
          seminormIdeal_taylorGaussSeminorm w'.le_one hτ.constantCoeff_eq _
      _ ≤ w'.norm (Ideal.span {(f.stalkMap w'.centre).hom a}) := hle
      _ = _ := seminormIdeal_span_singleton w'.le_one _
  -- The stalk data of the normalized blowup spread the agreement to the local ring of `Y`.
  have hX := C.frame.isIntegrallyClosed
  have hN : LocallyUniversallyFiniteNormalization C.frame.X := .of_field C.frame.toBase
  let := (f.stalkMap w'.centre).hom.toAlgebra
  have := hX (f w'.centre)
  have := (hf.isDomain_isIntegrallyClosed w'.centre).1
  obtain ⟨n, zz, hzz, hinj, ⟨D⟩⟩ := hf.exists_stalkData hN hX hΞn w'.centre
  have hmap : pullbackIdealAt f Ξ w'.centre = Ideal.span {algebraMap _ _ (zz D.j)} := by
    rw [pullbackIdealAt, hzz]
    exact D.map_span_eq
  have hpos : 0 < w'.seminorm (algebraMap _ _ (zz D.j)) := by
    rw [← seminormIdeal_span_singleton w'.le_one, ← hmap]
    change 0 < w'.norm _
    rw [hw'.norm_pullbackIdealAt, C.idealNorm_rescale]
    exact Real.rpow_pos_of_pos (C.frame.idealNorm_pos hΞ z) _
  have heq := CriterionB.seminorm_eq_of_stalkData hinj D w'.le_one
    (taylorGaussSeminorm_le_one w'.le_one hτ.constantCoeff_eq) hB hpos
  intro g d
  exact (coeff_le_gaussValue w'.le_one g d).trans_eq (DFunLike.congr_fun heq g).symm

end LinkFrame.CubeFrame

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CentreHomChart
import Singularity.Frames.CubeProductControl
import Singularity.Frames.FrameGluingStep
import Singularity.Frames.FrameVis
import Singularity.Frames.WallClassZeroGauss

/-!
# The condition (W0) after a step along the base

This file proves the condition (W0) of the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432) for the ideals that the slice gluing step produces. Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `γ` a point of the cube link of `X_T`, and `s` a stable ideal of `X_S` good at the restriction of `γ`. Let `Ξ'` be a log refinement of a stable ideal `Ξ` such that every normalized blowup along `Ξ'` has the property `IsStepAt` of the step of `Ξ` along `q^* s`, and let `K` be stable. If `Ξ' K` is good at `γ`, `Ξ` and `q^* s` control each other at `γ` and `q^* s ▷_γ K`, then (W0) holds for `Ξ' K` at `γ`.

## The proof

The three hypotheses of `Restricts.classZeroAt_of_gaussPoint_eq` hold for `𝔞 = Ξ' K`.

* `hη`: `𝔞` and `q^* s` control each other at `γ̂`. Indeed `Ξ' ▷ q^* s` by the log refinement, so `𝔞 ▷ q^* s` since `𝔞` is good (`CubeFrame.controlsAt_mul_of_isGoodAt`). Conversely `Ξ ▷ Ξ'` (`controlsAt_of_isLogRefinement_of_isGoodAt`), so `q^* s ▷ Ξ'` and `q^* s ▷ 𝔞`. Equivalent ideals have the same Gauss point (`GaussPointOnLink.point_eq_of_isEquivalentAt`).
* `hfac`: every normalized blowup along `𝔞` factors through one along `Ξ'` (`exists_comp_eq_of_isNormalizedBlowup_mul`). There the inverse image of `q^* s` is principal at the points over `γ̂` (`exists_eq_span_boundary_of_isStepAt`), so the normalized blowup along `𝔞` lifts near those points to every normalized blowup along `q^* s` (`exists_lift_nhds_of_pullbackIdealAt_eq_span`).
* `hlog`: `𝔞` is good at `γ` and stable (`isLogRegular_of_isGoodAt_of_liesOver`).

## Main results

* `LinkFrame.CubeFrame.Restricts.classZeroAt_mul_of_isStepAt`: (W0) for `Ξ' K` at `γ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}
  {κ : C₀.frame.X.functionField →+* C.frame.X.functionField}

/-- **(W0) after a step along the base.** Let `q : X_T ⟶ X_S` restrict `C` to `C₀` with `T = S ∪ {v}`, `γ` a point of the cube link of `X_T`, and `s` a stable ideal of `X_S` good at the restriction of `γ`. Let `Ξ, Ξ', K` be stable ideals of `X_T`, with `Ξ'` a log refinement of `Ξ` such that every normalized blowup along `Ξ'` has the property `IsStepAt` of the step of `Ξ` along `q^* s` at every point of the link. If `Ξ' K` is good at `γ`, `Ξ ▷_γ q^* s`, `q^* s ▷_γ Ξ` and `q^* s ▷_γ K`, then `C.ClassZeroAt κ v (Ξ' * K) γ`. -/
theorem Restricts.classZeroAt_mul_of_isStepAt [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) (hq : C.Restricts C₀ q)
    (hκ : ∀ z : C.frame.X, κ.comp (algebraMap (C₀.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    {v : T} (hv : (v : Patching.Var) ∉ S) (hT : T = insert (v : Patching.Var) S)
    {Ξ Ξ' K : C.frame.X.IdealSheafData} (hΞ : C.frame.IsStable Ξ) (hΞ' : C.frame.IsStable Ξ')
    (hK : C.frame.IsStable K) (hl : IsLogRefinement C.cubeBoundary Ξ Ξ')
    {s : C₀.frame.X.IdealSheafData} (hs : C₀.frame.IsStable s)
    (hstep : ∀ (Y : Scheme.{u}) (f : Y ⟶ C.frame.X), IsNormalizedBlowup f Ξ' →
      ∀ w : LinkPoint C.frame.X C.cubeBoundary,
        IsStepAt p f C.cubeBoundary Ξ (s.comap q) w.toBethPoint)
    {γ : C.frame.Link} (hγ : γ ∈ C.cubeLink) (hs₀ : C₀.IsGoodAt p s (restrictLink hq γ))
    (hgood : C.IsGoodAt p (Ξ' * K) γ)
    (hΞs : C.ControlsAt p Ξ (s.comap q) γ) (hsΞ : C.ControlsAt p (s.comap q) Ξ γ)
    (hsK : C.ControlsAt p (s.comap q) K γ) :
    C.ClassZeroAt κ v (Ξ' * K) γ := by
  have : LocallyOfFiniteType C.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C.frame.X := LocallyOfFiniteType.isLocallyNoetherian C.frame.toBase
  have : IsNoetherian C.frame.X := Reduction.isNoetherian_of_isVariety C.frame.toBase
  have hX := C.frame.isIntegrallyClosed
  have hπ : IsNowhereDense (C.cubeBoundary.support : Set C.frame.X) :=
    isNowhereDense_support_of_invertible C.cubeBoundary_invertible
  let G : GaussPointOnLink p C.cubeBoundary := C.gaussPointOnLink hk
  have hs' : C.frame.IsStable (s.comap q) := hq.isStable (stalkIdeal_comap s q) hs
  have hΞK := hΞ'.mul hK
  have aΞ := C.isAdmissible_cubeBoundary_of_isStable hΞ
  have aΞ' := C.isAdmissible_cubeBoundary_of_isStable hΞ'
  have aK := C.isAdmissible_cubeBoundary_of_isStable hK
  have as := C.isAdmissible_cubeBoundary_of_isStable hs'
  have aΞK := C.isAdmissible_cubeBoundary_of_isStable hΞK
  let w := C.rescaleLink ⟨γ, hγ⟩
  -- Control among `Ξ`, `Ξ'`, `K` and `q^* s` at `γ̂`.
  have gΞ : Singularity.IsGoodAt p C.cubeBoundary Ξ w.toBethPoint := isGoodAt_of_controlsAt hΞs
  have gΞ' : Singularity.IsGoodAt p C.cubeBoundary Ξ' w.toBethPoint :=
    controlsAt_of_isLogRefinement k hk C.frame.toBase hX aΞ aΞ' hl gΞ
  have hΞΞ' : Singularity.ControlsAt p C.cubeBoundary Ξ Ξ' w.toBethPoint :=
    controlsAt_of_isLogRefinement_of_isGoodAt k hk C.frame.toBase hX hπ aΞ aΞ' hl gΞ
      (controlsAt_self_of_isGoodAt (natCast_eq_zero_stalk k C.frame.toBase) aΞ' gΞ')
  have hsΞK : Singularity.ControlsAt p C.cubeBoundary (s.comap q) (Ξ' * K) w.toBethPoint :=
    (G.controlsAt_mul_iff as aΞ' aK).2 ⟨C.controlsAt_trans hk as aΞ hsΞ hΞΞ', hsK⟩
  have hΞKs : Singularity.ControlsAt p C.cubeBoundary (Ξ' * K) (s.comap q) w.toBethPoint :=
    C.controlsAt_mul_of_isGoodAt hk aΞ' aK hgood
      (controlsAt_of_isLogRefinement k hk C.frame.toBase hX aΞ aΞ' hl hΞs)
  refine hq.classZeroAt_of_gaussPoint_eq hk hκ hv hT hs hγ hs₀ G
    ⟨aΞK, as, _, _, G.point_eq_of_isEquivalentAt (fun x => ⟨inferInstance, hX x⟩) k hk
      C.frame.toBase hπ aΞK as ⟨hΞKs, hsΞK⟩⟩ ?_
    (fun _ _ hρ _ hw' => C.isLogRegular_of_isGoodAt_of_liesOver hk hΞK hgood hρ hw')
  -- `hfac`: near the points over `γ̂`, a normalized blowup along `Ξ' K` lifts to every normalized
  -- blowup along `q^* s`, since it factors through one along `Ξ'`, where `q^* s` is principal.
  intro Z ρ hρ w' hw' Y g hg
  obtain ⟨Zs, gs, hgs⟩ := exists_isNormalizedBlowup C.frame.X C.frame.toBase Ξ (hπ.mono aΞ)
  obtain ⟨Y', f, -, hf, -, -⟩ := hl Zs gs hgs
  obtain ⟨k', rfl⟩ := exists_comp_eq_of_isNormalizedBlowup_mul (hπ.mono aΞ') (hπ.mono aΞK) hf hρ
  have := hf.isLocallyNoetherian
  have hw₁ : (w'.comap k').LiesOver f w.toBethPoint := hw'.comap_of_comp
  obtain ⟨a, ha, -⟩ := exists_eq_span_boundary_of_isStepAt as (hstep Y' f hf w) hΞs hw₁
  have := hρ.isLocallyNoetherian
  have : IsIntegral Z := hρ.isIntegral hX (hπ.mono aΞK)
  exact exists_lift_nhds_of_pullbackIdealAt_eq_span hρ.isNormal hρ.preservesGenericPoints
    (hπ.mono as) (pullbackIdealAt_comp_eq_span (f := k') (z := w'.centre) ha) hg

end LinkFrame.CubeFrame

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.StepConstruction
import Singularity.Frames.CubeCentreContinuity
import Singularity.Frames.LocalBox
import Singularity.Frames.WallClassZeroGauss
import Singularity.Frames.WallGaussProduct

/-!
# A log chart at the lift of a Gauss point

Let `q : X_T ⟶ X_S` be a map of cube frames, `f₀ : Y₀ ⟶ X_S` a normalized blowup along a stable ideal and `Y` its base change along `q`, the normalized blowup of `X_T` along the inverse image (`isNormalizedBlowup_pullback_snd`). For a point `w` of the link of `X_S`, `v ∈ T \ S` and `σ < 1`, the Gauss point of radius `σ` over `w` lifts to `Y`, and this file shows that the centre `y` of the lift lies over the centre `y₀` of the lift of `w` to `Y₀`, and that every log chart of `Y₀` at `y₀` for the boundary of `X_S` gives a log chart of `Y` at `y` for the boundary of `X_T` that contains the monomials of the first chart and the coordinate `t_v` as monomials (item 7d.3 of Statement P, Theorem 7.12, the aux variables of clause (R2)).

## The proof

The square of `Y ⟶ Y₀` over `𝔸^{T \ S} × X ⟶ X` is a pullback, so `exists_logChart_stalk_of_isPullback_equiv` gives a chart at `y` with the monoid `ℕ^V × Q₀`, with `V` the set of `u ∈ T \ S` with `t_u` in the maximal ideal at `y`. The lift of the Gauss point lies over the Gauss point, which lies over `w`, so its image in `Y₀` lies over `w` and has centre `y₀`. The value of `t_v` at the Gauss point is `σ < 1`, so `t_v` is not a unit at `y` and `v ∈ V`.

## Main results

* `LinkFrame.CubeFrame.Restricts.exists_logChart_gaussLink`: the centre of the lift of the Gauss point and the log chart at it.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {p : ℕ} {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S} {q : C.frame.X ⟶ C₀.frame.X}

/-- **A log chart at the lift of a Gauss point (item 7d.3).** Let `q : X_T ⟶ X_S` be a map of cube frames, `f₀ : Y₀ ⟶ X_S` a normalized blowup along a stable ideal, `w` a point of the link of `X_S` whose lift to `Y₀` has centre `y₀`, `v ∈ T \ S` and `0 ≤ σ < 1`. Then the lift of the Gauss point of radius `σ` over `w` to the base change `Y` of `Y₀` has a centre `y` over `y₀`, and every log chart of `Y₀` at `y₀` for the boundary of `X_S` gives a log chart of `Y` at `y` for the boundary of `X_T` whose monomials include the images of the monomials of the first chart and the germ of `t_v`. -/
theorem Restricts.exists_logChart_gaussLink [Fact p.Prime] [CharP k p] (hq : C.Restricts C₀ q)
    {v : T} (hvS : (v : Patching.Var) ∉ S) {Ξ₀ : C₀.frame.X.IdealSheafData}
    (hΞ₀ : C₀.frame.IsStable Ξ₀) {Y₀ : Scheme.{u}} {f₀ : Y₀ ⟶ C₀.frame.X}
    (hf₀ : IsNormalizedBlowup f₀ Ξ₀) (w : C₀.frame.Link) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    {y₀ : Y₀} (hy₀ : (LinkPoint.lift (C₀.frame.isModel_of_isStable hΞ₀ hf₀) w).centre = y₀)
    (Ch : LogChart (Y₀.presheaf.stalk y₀) (pullbackIdealAt f₀ C₀.cubeBoundary y₀)) :
    ∃ y : ↥(pullback f₀ q), (LinkPoint.lift (C.frame.isModel_of_isStable
        (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀) (isNormalizedBlowup_pullback_snd hq hf₀))
        (hq.gaussLink w hσ₀ hσ₁.le)).centre = y ∧ ∃ hy : pullback.fst f₀ q y = y₀,
      ∃ Ch' : LogChart ((pullback f₀ q).presheaf.stalk y)
          (pullbackIdealAt (pullback.snd f₀ q) C.cubeBoundary y),
        (∀ a, ∃ a', Ch'.mono a' = ((pullback.fst f₀ q).stalkMap y).hom
          ((Y₀.presheaf.stalkCongr (.of_eq hy.symm)).hom.hom (Ch.mono a))) ∧
        ∃ e, Ch'.mono e = (pullback f₀ q).presheaf.germ ⊤ y trivial
          ((pullback.snd f₀ q).appTop (C.coord v)) := by
  have : LocallyOfFiniteType C₀.frame.toBase := IsVariety.finiteType
  have : QuasiCompact C₀.frame.toBase := IsVariety.quasiCompact
  have : IsLocallyNoetherian C₀.frame.X := LocallyOfFiniteType.isLocallyNoetherian C₀.frame.toBase
  have := hf₀.isProper
  have := hf₀.isLocallyNoetherian
  set f' := pullback.snd f₀ q
  set g := pullback.fst f₀ q
  set gl := hq.gaussLink w hσ₀ hσ₁.le
  set hm := C.frame.isModel_of_isStable (hq.isStable (stalkIdeal_comap Ξ₀ q) hΞ₀)
    (isNormalizedBlowup_pullback_snd hq hf₀)
  set z := LinkPoint.lift hm gl
  -- The lift `z` lies over the Gauss point, and its image in `Y₀` lies over `w`.
  have hz : z.toBethPoint.LiesOver f' gl.toBethPoint := by
    have h : (LinkPoint.comap f' z).toBethPoint = gl.toBethPoint :=
      congrArg LinkPoint.toBethPoint (LinkPoint.comap_lift hm gl)
    rw [← h]
    exact BethPoint.liesOver_comap _ _
  have hx : (z.toBethPoint.comap g).LiesOver f₀ w.toBethPoint := by
    have h := hz.comp (hq.liesOver_gaussLink w hσ₀ hσ₁.le)
    rw [← pullback.condition] at h
    exact h.comap_of_comp
  have hy : g z.centre = y₀ :=
    ((LinkPoint.mem_tubeOver_iff (C₀.frame.isModel_of_isStable hΞ₀ hf₀) (y := g z.centre)).1
      ⟨_, hx, rfl⟩).symm.trans hy₀
  refine ⟨z.centre, rfl, hy, ?_⟩
  subst hy
  -- The product chart at the centre of `z`.
  have hsq : IsPullback (f' ≫ C.sdiffCoords S) g (𝔸(ULift.{u} ↥(T \ S); A.X) ↘ A.X)
      (f₀ ≫ C₀.proj) :=
    (IsPullback.of_hasPullback f₀ q).flip.paste_horiz hq.isPullback_sdiffCoords
  have hbd : pullbackIdealAt f' C.cubeBoundary z.centre =
      (pullbackIdealAt f₀ C₀.cubeBoundary (g z.centre)).map (g.stalkMap z.centre).hom *
        Ideal.span {(∏ j, (pullback f₀ q).presheaf.germ ⊤ z.centre trivial
          ((f' ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X j)))} := by
    rw [pullbackIdealAt, hq.stalkIdeal_cubeBoundary_sdiff, Ideal.map_mul, ← pullbackIdealAt_comp,
      ← pullback.condition, pullbackIdealAt_comp, Ideal.map_span, Set.image_singleton, map_prod]
    refine congrArg (fun a => _ * Ideal.span {a}) (Finset.prod_congr rfl fun j _ => ?_)
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact Scheme.Hom.germ_stalkMap_apply f' ⊤ z.centre trivial _
  let φk : k →+* Y₀.presheaf.stalk (g z.centre) := ((Scheme.ΓSpecIso (.of k)).inv ≫
    (f₀ ≫ C₀.frame.toBase).appTop ≫ Y₀.presheaf.germ ⊤ (g z.centre) trivial).hom
  have : CharP (Y₀.presheaf.stalk (g z.centre)) p := charP_of_injective_ringHom φk.injective p
  let : Algebra (ZMod p) (Y₀.presheaf.stalk (g z.centre)) := ZMod.algebra _ _
  obtain ⟨Ch', ψ, hψ⟩ := exists_logChart_stalk_of_isPullback_equiv hsq z.centre (ZMod p) Ch _
    (congrArg Ideal.radical hbd)
  -- The coordinate `t_v` is not a unit at the centre of `z`, since `|t_v|_z = σ < 1`.
  let vv : ULift.{u} ↥(T \ S) := ⟨⟨v, Finset.mem_sdiff.2 ⟨v.2, hvS⟩⟩⟩
  have hcoord : (f' ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X vv) = f'.appTop (C.coord v) := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, sdiffCoords,
      AffineSpace.homOfVector_appTop_coord]
  have hmem : (pullback f₀ q).presheaf.germ ⊤ z.centre trivial
      ((f' ≫ C.sdiffCoords S).appTop (AffineSpace.coord A.X vv)) ∈ maximalIdeal _ := by
    rw [hcoord]
    refine (mem_maximalIdeal _).2 (mem_nonunits_iff.2 ((BethPoint.seminorm_lt_one_iff
      z.toBethPoint _).1 ?_))
    calc z.toBethPoint.seminorm ((pullback f₀ q).presheaf.germ ⊤ z.centre trivial
          (f'.appTop (C.coord v))) = C.coordNorm v gl := hz.2 ⊤ trivial (C.coord v)
      _ = σ := hq.coordNorm_gaussLink w hvS hσ₀ hσ₁.le
      _ < 1 := hσ₁
  classical
  refine ⟨Ch', fun a => ⟨ψ.symm (0, a), ?_⟩, ⟨ψ.symm (Finsupp.single ⟨vv, hmem⟩ 1, 0), ?_⟩⟩
  · rw [hψ, AddEquiv.apply_symm_apply, Finset.prod_eq_one, mul_one]
    all_goals first | (intro i _; exact pow_zero _) | simp [TopCat.Presheaf.stalkCongr_hom]
  · rw [hψ, AddEquiv.apply_symm_apply]
    simp only [Ch.mono_zero, map_one, one_mul]
    rw [Fintype.prod_eq_single ⟨vv, hmem⟩ fun x hx => by rw [Finsupp.single_eq_of_ne hx, pow_zero],
      Finsupp.single_eq_same, pow_one, hcoord]

end LinkFrame.CubeFrame

end Singularity

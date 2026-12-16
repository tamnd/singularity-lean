/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeLink
import Singularity.Frames.FrameCoords
import Singularity.Scheme.BlowupProduct
import Singularity.Scheme.FiniteBirationalBlowup

/-!
# Transport along an isomorphism of cube frames

Definition 11.1.7 of Volume 10 of the handbook builds one cube frame `A_S` of a link frame `A` for each finite set `S` of variables, and the remark after it says that any two cube frames of `A` for `S` are isomorphic. This file proves that everything the patching system of a frame (Definition 11.3.1) reads off a cube frame is invariant under this isomorphism: the points of the link and the cube `L_S`, the values of ideal sheaves, the functions `ℓ_v`, the stable ideals, control on the cube (Section 11.3) and the stable chart relation `ρ` (Definition 11.1.8), the Taylor radius relation on the cube.

## The proof

Let `C₁` and `C₂` be cube frames of `A` for `S`. The map `q : X₁ ⟶ X₂` over `X` that pulls back each coordinate `t_v` of `C₂` to the coordinate `t_v` of `C₁` (`LinkFrame.CubeFrame.restrictMap`) has the inverse `X₂ ⟶ X₁` built in the same way, since both composites are maps over `X` that fix the coordinates. Points of the link restrict along `q`, and the two restrictions are inverse, so they give a homeomorphism of the cubes. The values of ideal sheaves, the stable ideals and the `t_v` are already transported by `LinkFrame.CubeFrame.Restricts`.

For control, `q` pulls back the boundary `π_S = π ∏ t_v` of `C₂` to that of `C₁`, and the numbers `c(z)` agree, so the rescaled point `ẑ` of `C₂` is the restriction of the rescaled point of `C₁`. A normalized blowup `f : Y ⟶ X₁` of `I 𝒪_{X₁}` gives the normalized blowup `f ≫ q` of `I`, since an isomorphism is the blowup of the unit ideal and the blowup of `I 𝒪` after it is the blowup of `I` (Proposition 6.1.6). The point of `Y` over `ẑ` and its local ring are the same, and the inverse images of `π_S` and `J` along `f ≫ q` are those of `π_S` and `J 𝒪` along `f`. The inverse `q⁻¹` gives the other direction.

For the stable chart relation the same normalized blowups `f ≫ q` and points over `ẑ` serve, with the same charts and Taylor maps (`Singularity.TaylorRadiusAt.comap`). A point `u` of `X₂` in the tube has the point `u'` of `X₁` below its lifts, with the same values of ideal sheaves, and `u'` is a rescaled point of the link of `C₁` when `u` is one of `C₂`, since `q` has the inverse `q'`.

## Main definitions

* `LinkFrame.CubeFrame.cubeIso C₁ C₂`: the isomorphism `X₁ ≅ X₂` of two cube frames of `A` for `S`.
* `LinkFrame.CubeFrame.cubeLinkHomeomorph C₁ C₂`: the homeomorphism of the cubes `L_S`.

## Main results

* `pullbackIdealAt_comp_eq`, `Singularity.IsNormalizedBlowup.comp_isIso`, `Singularity.ControlsAt.comap`: normalized blowups and control along an isomorphism of schemes.
* `Singularity.TaylorRadiusAt.comap`: the Taylor radius relation along an isomorphism of schemes.
* `LinkFrame.CubeFrame.Restricts.flow_inv`: the flows of two cube frames for `S` correspond on the image of `κ`.
* `LinkFrame.CubeFrame.Restricts.stalkIdeal_cubeBoundary`, `LinkFrame.CubeFrame.rescale_restrictLink`: the boundary `π_S` and the rescaled points correspond.
* `LinkFrame.CubeFrame.logCoord_restrictLink`: the functions `ℓ_v` correspond.
* `LinkFrame.CubeFrame.controlsAt_restrictLink_iff`, `LinkFrame.CubeFrame.isGoodAt_restrictLink_iff`: control on the cube is invariant under an isomorphism of cube frames.
* `LinkFrame.CubeFrame.stableChartRel_restrictLink_iff`: the stable chart relation is invariant under an isomorphism of cube frames.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

section Control

variable {X X' Y : Scheme.{u}}

/-- The inverse image of `J` along `f ≫ q` is the inverse image along `f` of an ideal sheaf `J'` with the stalks of `J 𝒪_{X'}`. -/
theorem pullbackIdealAt_comp_eq {q : X' ⟶ X} {J : X.IdealSheafData} {J' : X'.IdealSheafData}
    (hJ : ∀ z, stalkIdeal J' z = pullbackIdealAt q J z) (f : Y ⟶ X') (y : Y) :
    pullbackIdealAt (f ≫ q) J y = pullbackIdealAt f J' y := by
  rw [pullbackIdealAt_comp, ← hJ]
  rfl

/-- The inverse image of `J` along the identity is `J`. -/
theorem pullbackIdealAt_id (J : X.IdealSheafData) (z : X) :
    pullbackIdealAt (𝟙 X) J z = stalkIdeal J z := by
  rw [pullbackIdealAt, Scheme.Hom.stalkMap_id]
  erw [CommRingCat.hom_id, Ideal.map_id]
  rfl

/-- If `J'` has the stalks of `J 𝒪_{X'}` for an isomorphism `e : X' ≅ X`, then `J` has the stalks of `J' 𝒪_X` along the inverse. -/
theorem stalkIdeal_eq_pullbackIdealAt_inv (e : X' ≅ X) {J : X.IdealSheafData}
    {J' : X'.IdealSheafData} (hJ : ∀ z, stalkIdeal J' z = pullbackIdealAt e.hom J z) (z : X) :
    stalkIdeal J z = pullbackIdealAt e.inv J' z := by
  rw [← pullbackIdealAt_comp_eq hJ, e.inv_hom_id, pullbackIdealAt_id]

/-- Along an isomorphism `q : X' ⟶ X`, a normalized blowup `f` of an ideal sheaf `I'` with the stalks of `I 𝒪_{X'}` gives the normalized blowup `f ≫ q` of `I`: an isomorphism is the blowup of the unit ideal, and the blowup of `I 𝒪` after it is the blowup of `I` (Proposition 6.1.6). -/
theorem IsNormalizedBlowup.comp_isIso (q : X' ⟶ X) [IsIso q] [IsLocallyNoetherian X]
    {I : X.IdealSheafData} {I' : X'.IdealSheafData}
    (hI : ∀ z, stalkIdeal I' z = pullbackIdealAt q I z) {f : Y ⟶ X'}
    (hf : IsNormalizedBlowup f I') : IsNormalizedBlowup (f ≫ q) I := by
  obtain ⟨B, b, ν, hb, hν, rfl⟩ := hf
  have hI' : I' = I.comap q := le_antisymm
    (le_of_stalkIdeal_le fun z => by rw [stalkIdeal_comap, hI])
    (le_of_stalkIdeal_le fun z => by rw [stalkIdeal_comap, hI])
  have hq : IsBlowup q ⊤ := by
    simpa using (isBlowup_id_top (X := X)).iso_hom_comp (asIso q)
  have hTI : (⊤ : X.IdealSheafData) * I = I := le_antisymm
    (le_of_stalkIdeal_le fun z => by rw [stalkIdeal_mul, stalkIdeal_top, Ideal.top_mul])
    (le_of_stalkIdeal_le fun z => by rw [stalkIdeal_mul, stalkIdeal_top, Ideal.top_mul])
  have hbq : IsBlowup (b ≫ q) I := by
    have := hq.comp (q := b) (J := I) (by rwa [← hI'])
    rwa [hTI] at this
  exact ⟨B, b ≫ q, ν, hbq, hν, (Category.assoc _ _ _).symm⟩

/-- A point over `w` along `f` lies over the restriction of `w` along `q`, along `f ≫ q`. -/
theorem BethPoint.LiesOver.comp_comap {f : Y ⟶ X'} {w' : BethPoint Y} {w : BethPoint X'}
    (h : w'.LiesOver f w) (q : X' ⟶ X) : w'.LiesOver (f ≫ q) (w.comap q) := by
  rw [h.eq_comap, ← BethPoint.comap_comp]
  exact BethPoint.liesOver_comap _ w'

/-- Control along an isomorphism `q : X' ⟶ X`: if `I'`, `J'` and `π'` have the stalks of `I 𝒪_{X'}`, `J 𝒪_{X'}` and `π 𝒪_{X'}`, then `I' ▷_w J'` for `π'` gives `I ▷_{q(w)} J` for `π`. The normalized blowup `f` of `I'` gives the normalized blowup `f ≫ q` of `I`, with the same point over `w`. -/
theorem ControlsAt.comap (q : X' ⟶ X) [IsIso q] [IsLocallyNoetherian X] {p : ℕ}
    {π I J : X.IdealSheafData} {π' I' J' : X'.IdealSheafData}
    (hπ : ∀ z, stalkIdeal π' z = pullbackIdealAt q π z)
    (hI : ∀ z, stalkIdeal I' z = pullbackIdealAt q I z)
    (hJ : ∀ z, stalkIdeal J' z = pullbackIdealAt q J z) {w : BethPoint X'}
    (h : ControlsAt p π' I' J' w) : ControlsAt p π I J (w.comap q) := by
  obtain ⟨Y, f, hf, w', hw', hc⟩ := h
  refine ⟨Y, f ≫ q, hf.comp_isIso q hI, w', hw'.comp_comap q, ?_⟩
  rwa [pullbackIdealAt_comp_eq hπ, pullbackIdealAt_comp_eq hJ]

/-- The Taylor radius relation along an isomorphism `q : X' ⟶ X` (Definition 11.1.8): if `π'`, `Ξ'` and `W'` have the stalks of `π 𝒪_{X'}`, `Ξ 𝒪_{X'}` and `W 𝒪_{X'}`, and every point of `X'` whose restriction has `P` has `P'`, then the relation for `π'`, `Ξ'` and `W'` at `w` over the points with `P'` gives the relation for `π`, `Ξ` and `W` at `q(w)` over the points with `P`. The normalized blowups `f` give the normalized blowups `f ≫ q`, with the same points, charts and Taylor maps. A point `u` of `X` in the tube is the restriction of the point `u'` of `X'` below its lift to the blowup along `Ξ`, which is also below its lift to the blowup along `W`, and the values of ideal sheaves at `u` and `u'` agree. -/
theorem TaylorRadiusAt.comap (q : X' ⟶ X) [IsIso q] [IsLocallyNoetherian X] {p : ℕ}
    {π Ξ W : X.IdealSheafData} {π' Ξ' W' : X'.IdealSheafData}
    (hπ : ∀ z, stalkIdeal π' z = pullbackIdealAt q π z)
    (hΞ : ∀ z, stalkIdeal Ξ' z = pullbackIdealAt q Ξ z)
    (hW : ∀ z, stalkIdeal W' z = pullbackIdealAt q W z) {P : BethPoint X → Prop}
    {P' : BethPoint X' → Prop} (hP : ∀ u', P (u'.comap q) → P' u') {w : BethPoint X'}
    (h : TaylorRadiusAt p π' Ξ' W' P' w) : TaylorRadiusAt p π Ξ W P (w.comap q) := by
  have hcomap {K : X.IdealSheafData} {K' : X'.IdealSheafData}
      (hK : ∀ z, stalkIdeal K' z = pullbackIdealAt q K z) : K' = K.comap q := le_antisymm
    (le_of_stalkIdeal_le fun z => by rw [stalkIdeal_comap, hK])
    (le_of_stalkIdeal_le fun z => by rw [stalkIdeal_comap, hK])
  have hinj {u₁ u₂ : BethPoint X'} (hu : u₁.comap q = u₂.comap q) : u₁ = u₂ := by
    rw [← BethPoint.comap_id u₁, ← BethPoint.comap_id u₂, ← IsIso.hom_inv_id q,
      BethPoint.comap_comp, BethPoint.comap_comp, hu]
  obtain ⟨YΞ, YW, fΞ, fW, hfΞ, hfW, wΞ, wW, hwΞ, hwW, CΞ, s, b, hb, τ, hτ, CW, s', b', hb', hτ',
    hpr, a₁, a₂, N, hN, ht⟩ := h
  refine ⟨YΞ, YW, fΞ ≫ q, fW ≫ q, hfΞ.comp_isIso q hΞ, hfW.comp_isIso q hW, wΞ, wW,
    hwΞ.comp_comap q, hwW.comp_comap q, ?_⟩
  rw [pullbackIdealAt_comp_eq hπ, pullbackIdealAt_comp_eq hπ, pullbackIdealAt_comp_eq hΞ,
    pullbackIdealAt_comp_eq hW]
  refine ⟨CΞ, s, b, hb, τ, hτ, CW, s', b', hb', hτ', hpr, a₁, a₂, N, hN,
    fun u uΞ uW hu hΞu hWu hlΞ hcΞ hlW hcW => ?_⟩
  have hu' : u = (uΞ.comap fΞ).comap q := by rw [hlΞ.eq_comap, BethPoint.comap_comp]
  have hWΞ : uW.comap fW = uΞ.comap fΞ :=
    hinj (by rw [← BethPoint.comap_comp, ← hlW.eq_comap, hu'])
  have hlW' : uW.LiesOver fW (uΞ.comap fΞ) := hWΞ ▸ BethPoint.liesOver_comap fW uW
  subst hu'
  rw [BethPoint.idealNorm_comap, ← hcomap hΞ] at hΞu
  rw [BethPoint.idealNorm_comap, ← hcomap hW] at hWu ⊢
  exact ht _ uΞ uW (hP _ hu) hΞu hWu (BethPoint.liesOver_comap fΞ uΞ) hcΞ hlW' hcW

end Control

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}

section Restricts

variable {C₁ C₂ : A.CubeFrame S} {q : C₁.frame.X ⟶ C₂.frame.X} {q' : C₂.frame.X ⟶ C₁.frame.X}
  {κ : C₂.frame.X.functionField →+* C₁.frame.X.functionField}
  {κ' : C₁.frame.X.functionField →+* C₂.frame.X.functionField}

/-- The maps of function fields of two maps of cube frames for the same `S` in opposite directions are inverse: both composites fix `K` and the `t_v`, which generate `K_S`. -/
theorem Restricts.comp_eq_id (hq : C₁.Restricts C₂ q) (hq' : C₂.Restricts C₁ q')
    (hκ : ∀ z : C₁.frame.X, κ.comp (algebraMap (C₂.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C₁.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hκ' : ∀ z : C₂.frame.X, κ'.comp (algebraMap (C₁.frame.X.presheaf.stalk (q' z)) _) =
      (algebraMap (C₂.frame.X.presheaf.stalk z) _).comp (q'.stalkMap z).hom) :
    κ.comp κ' = RingHom.id _ := by
  refine RingHom.eq_of_eqOn_of_field_closure_eq_top C₁.closure_eq_top ?_
  rintro _ (⟨g, rfl⟩ | ⟨v, rfl⟩) <;> simp only [RingHom.comp_apply, RingHom.id_apply]
  · rw [show κ' (C₁.ι g) = C₂.ι g from DFunLike.congr_fun (hq'.comp_ι hκ') g]
    exact DFunLike.congr_fun (hq.comp_ι hκ) g
  · rw [hq'.map_coord hκ' v v.2, hq.map_coord hκ _ v.2]

/-- The flows of two cube frames for the same `S` correspond on the image of `κ`: each flow of `C₂` is, after `κ`, a flow of `C₁` with the same radius. The identity case of `LinkFrame.CubeFrame.Restricts.flow_cases` does not occur, since no variable lies outside `S`. -/
theorem Restricts.flow_inv (hq : C₁.Restricts C₂ q) (hq' : C₂.Restricts C₁ q')
    (hκ : ∀ z : C₁.frame.X, κ.comp (algebraMap (C₂.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C₁.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hκ' : ∀ z : C₂.frame.X, κ'.comp (algebraMap (C₁.frame.X.presheaf.stalk (q' z)) _) =
      (algebraMap (C₂.frame.X.presheaf.stalk z) _).comp (q'.stalkMap z).hom)
    (j : Fin C₂.frame.chainLength) :
    ∃ j', C₁.frame.radius j' = C₂.frame.radius j ∧
      ∀ x, C₁.frame.flow j' (κ x) = PowerSeries.map κ (C₂.frame.flow j x) := by
  obtain ⟨j', hr, hj'⟩ := (hq'.flow_cases hκ' j).resolve_right fun ⟨⟨v, hv⟩, _⟩ => hv v.2
  have h₁ := hq.comp_eq_id hq' hκ hκ'
  have h₂ := hq'.comp_eq_id hq hκ' hκ
  refine ⟨j', hr, fun x => ?_⟩
  have h := hj' (κ x)
  rw [show κ' (κ x) = x from DFunLike.congr_fun h₂ x] at h
  rw [h, ← RingHom.comp_apply (PowerSeries.map κ), ← PowerSeries.map_comp, h₁,
    PowerSeries.map_id]
  rfl

/-- The boundary `π_S = π ∏ t_v` of `C₁` is the pullback of the boundary `π_S` of `C₂`, for a map of cube frames for the same `S`: `q` pulls back `π` to `π` and each `t_v` to `t_v`. -/
theorem Restricts.stalkIdeal_cubeBoundary (hq : C₁.Restricts C₂ q) (z : C₁.frame.X) :
    stalkIdeal C₁.cubeBoundary z = pullbackIdealAt q C₂.cubeBoundary z := by
  obtain ⟨_, -, hc, -⟩ := id hq
  have hprod : (∏ v, C₁.coord v) = q.appTop (∏ v, C₂.coord v) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun v _ => (hc v).symm
  rw [cubeBoundary, cubeBoundary, stalkIdeal_mul, hq.stalkIdeal_boundary, pullbackIdealAt,
    pullbackIdealAt, stalkIdeal_mul, Ideal.map_mul, stalkIdeal_ofIdealTop_span_singleton,
    stalkIdeal_ofIdealTop_span_singleton, Ideal.map_span, Set.image_singleton, hprod,
    show C₁.frame.X.presheaf.germ ⊤ z trivial (q.appTop (∏ v, C₂.coord v)) =
      (q.stalkMap z).hom (C₂.frame.X.presheaf.germ ⊤ (q z) trivial (∏ v, C₂.coord v)) from
      (Scheme.Hom.germ_stalkMap_apply q ⊤ z trivial _).symm]

/-- The functions `ℓ_v` correspond under a map of cube frames for the same `S`. -/
theorem logCoord_restrictLink (hq : C₁.Restricts C₂ q) (v : S) (u : C₁.frame.Link) :
    C₂.logCoord v (restrictLink hq u) = C₁.logCoord v u := by
  rw [logCoord, logCoord, coordNorm_restrictLink hq u v v.2]

/-- The numbers `c(z)` correspond under a map of cube frames for the same `S`. -/
theorem shift_restrictLink (hq : C₁.Restricts C₂ q) (u : C₁.frame.Link) :
    C₂.shift (restrictLink hq u) = C₁.shift u := by
  simp only [shift, logCoord_restrictLink hq]

/-- The rescaled point `ẑ` of the restriction of `u` is the restriction of the rescaled point of `u`, for a map of cube frames for the same `S`. -/
theorem rescale_restrictLink (hq : C₁.Restricts C₂ q) (u : C₁.frame.Link) :
    C₂.rescale (restrictLink hq u) = (C₁.rescale u).comap q := by
  simp only [rescale, shift_restrictLink hq]
  rfl

end Restricts

section IsIso

variable {C₁ C₂ : A.CubeFrame S} {q : C₁.frame.X ⟶ C₂.frame.X} [IsIso q] {p : ℕ}
  {I J : C₂.frame.X.IdealSheafData} {I' J' : C₁.frame.X.IdealSheafData}

/-- Control on the cube is invariant under an isomorphism `q : X₁ ⟶ X₂` of cube frames for `S` (Section 11.3): for ideal sheaves `I'` and `J'` on `X₁` with the stalks of `I 𝒪_{X₁}` and `J 𝒪_{X₁}`, `I ▷_{q(u)} J` on `C₂` if and only if `I' ▷_u J'` on `C₁`. -/
theorem controlsAt_restrictLink_iff (hq : C₁.Restricts C₂ q)
    (hI : ∀ z, stalkIdeal I' z = pullbackIdealAt q I z)
    (hJ : ∀ z, stalkIdeal J' z = pullbackIdealAt q J z) (u : C₁.frame.Link) :
    C₂.ControlsAt p I J (restrictLink hq u) ↔ C₁.ControlsAt p I' J' u := by
  have hπ := hq.stalkIdeal_cubeBoundary
  unfold ControlsAt
  rw [rescale_restrictLink]
  refine ⟨fun h => ?_, ControlsAt.comap q hπ hI hJ⟩
  have h' := h.comap (inv q) (stalkIdeal_eq_pullbackIdealAt_inv (asIso q) hπ)
    (stalkIdeal_eq_pullbackIdealAt_inv (asIso q) hI)
    (stalkIdeal_eq_pullbackIdealAt_inv (asIso q) hJ)
  rwa [← BethPoint.comap_comp, IsIso.hom_inv_id, BethPoint.comap_id] at h'

/-- Goodness on the cube is invariant under an isomorphism of cube frames for `S`. -/
theorem isGoodAt_restrictLink_iff (hq : C₁.Restricts C₂ q)
    (hI : ∀ z, stalkIdeal I' z = pullbackIdealAt q I z) (u : C₁.frame.Link) :
    C₂.IsGoodAt p I (restrictLink hq u) ↔ C₁.IsGoodAt p I' u :=
  controlsAt_restrictLink_iff hq hI
    (fun z => by rw [pullbackIdealAt, stalkIdeal_top, stalkIdeal_top, Ideal.map_top]) u

/-- The stable chart relation is invariant under an isomorphism `q : X₁ ⟶ X₂` of cube frames for `S` with a map of cube frames `q'` back (Definition 11.1.8): for ideal sheaves `Ξ'` and `W'` on `X₁` with the stalks of `Ξ 𝒪_{X₁}` and `W 𝒪_{X₁}`, `ρ(Ξ, W; q(u))` on `C₂` if and only if `ρ(Ξ', W'; u)` on `C₁`. Both directions are `Singularity.TaylorRadiusAt.comap`, along `q⁻¹` and along `q`. The map `q'` is the inverse of `q`, since both composites lie over `X` and fix the coordinates, so a point of `X₁` whose restriction to `X₂` is a rescaled point of the link is one itself, and the value of `π_S` is the same at both. -/
theorem stableChartRel_restrictLink_iff {q' : C₂.frame.X ⟶ C₁.frame.X} (hq : C₁.Restricts C₂ q)
    (hq' : C₂.Restricts C₁ q') {Ξ W : C₂.frame.X.IdealSheafData}
    {Ξ' W' : C₁.frame.X.IdealSheafData} (hΞ : ∀ z, stalkIdeal Ξ' z = pullbackIdealAt q Ξ z)
    (hW : ∀ z, stalkIdeal W' z = pullbackIdealAt q W z) (u : C₁.frame.Link) :
    C₂.StableChartRel p Ξ W (restrictLink hq u) ↔ C₁.StableChartRel p Ξ' W' u := by
  have hπ := hq.stalkIdeal_cubeBoundary
  have hqq : q ≫ q' = 𝟙 _ := by
    obtain ⟨h₁, hp, hc, -⟩ := id hq
    obtain ⟨h₁', hp', hc', -⟩ := id hq'
    refine C₁.hom_ext (by rw [Category.assoc, hp', hp, Category.id_comp]) fun v => ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, hc', hc]
    simp
  have hcπ : C₁.cubeBoundary = C₂.cubeBoundary.comap q := le_antisymm
    (le_of_stalkIdeal_le fun z => by rw [stalkIdeal_comap, hπ])
    (le_of_stalkIdeal_le fun z => by rw [stalkIdeal_comap, hπ])
  unfold StableChartRel
  rw [rescale_restrictLink]
  refine ⟨fun h => ?_, TaylorRadiusAt.comap q hπ hΞ hW fun u₁ ⟨z, hz, hpos⟩ =>
    ⟨restrictLink hq' z, by
      rw [rescale_restrictLink, ← hz, ← BethPoint.comap_comp, hqq, BethPoint.comap_id],
      by rwa [BethPoint.idealNorm_comap, ← hcπ] at hpos⟩⟩
  have h' := h.comap (inv q) (stalkIdeal_eq_pullbackIdealAt_inv (asIso q) hπ)
    (stalkIdeal_eq_pullbackIdealAt_inv (asIso q) hΞ)
    (stalkIdeal_eq_pullbackIdealAt_inv (asIso q) hW)
    (P := fun u => ∃ z, u = C₁.rescale z ∧ 0 < u.idealNorm C₁.cubeBoundary)
    fun u₂ ⟨z, hz, hpos⟩ => ⟨restrictLink hq z, by
      rw [rescale_restrictLink, ← hz, ← BethPoint.comap_comp, IsIso.inv_hom_id,
        BethPoint.comap_id], by
      rwa [hcπ, ← BethPoint.idealNorm_comap, ← BethPoint.comap_comp, IsIso.inv_hom_id,
        BethPoint.comap_id] at hpos⟩
  rwa [← BethPoint.comap_comp, IsIso.hom_inv_id, BethPoint.comap_id] at h'

end IsIso

section Iso

variable (C₁ C₂ : A.CubeFrame S)

/-- The isomorphism `X₁ ≅ X₂` of two cube frames of `A` for `S`: the map over `X` that pulls back each coordinate `t_v` of `C₂` to the coordinate `t_v` of `C₁`, with the inverse built in the same way. -/
noncomputable def cubeIso : C₁.frame.X ≅ C₂.frame.X where
  hom := restrictMap C₁ C₂ subset_rfl
  inv := restrictMap C₂ C₁ subset_rfl
  hom_inv_id := by rw [restrictMap_comp, restrictMap_self]
  inv_hom_id := by rw [restrictMap_comp, restrictMap_self]

/-- The isomorphism `X₁ ≅ X₂` is a map of cube frames. -/
theorem restricts_cubeIso : C₁.Restricts C₂ (cubeIso C₁ C₂).hom :=
  restricts_restrictMap C₁ C₂ subset_rfl

/-- The restrictions of points along `X₁ ≅ X₂` and its inverse are inverse. -/
theorem restrictLink_cubeIso_symm (u : C₁.frame.Link) :
    restrictLink (restricts_cubeIso C₂ C₁) (restrictLink (restricts_cubeIso C₁ C₂) u) = u := by
  obtain ⟨w, hw⟩ := u
  change LinkPoint.mk _ _ = _
  congr 1
  change (w.comap (cubeIso C₁ C₂).hom).comap (cubeIso C₁ C₂).inv = w
  rw [← BethPoint.comap_comp, Iso.hom_inv_id, BethPoint.comap_id]

/-- The homeomorphism `L_S(C₁) ≃ L_S(C₂)` of the cubes of two cube frames of `A` for `S`. -/
noncomputable def cubeLinkHomeomorph : C₁.cubeLink ≃ₜ C₂.cubeLink where
  toFun := cubeRestrict (restricts_cubeIso C₁ C₂)
  invFun := cubeRestrict (restricts_cubeIso C₂ C₁)
  left_inv u := Subtype.ext (restrictLink_cubeIso_symm C₁ C₂ u)
  right_inv u := Subtype.ext (restrictLink_cubeIso_symm C₂ C₁ u)
  continuous_toFun := continuous_cubeRestrict _
  continuous_invFun := continuous_cubeRestrict _

end Iso

end CubeFrame

end LinkFrame

end Singularity

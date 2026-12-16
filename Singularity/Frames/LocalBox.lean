/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FramePatching
import Singularity.Frames.SelfCube

/-!
# P4 for the patching system of a frame

This file proves the P4 part of Proposition 11.4.1 of Volume 10 of the handbook: if the link frame `A` satisfies (R2) at the image in the link of a point `z` of `L_∅`, then the patching system `G(A)` of Definition 11.3.1, read as a `LinkFrame.FrameSystem`, satisfies P4 of Definition 10.1.9 at `z`.

## Main results

* `LinkFrame.CubeFrame.Restricts.eq_restrictMap`: a map of cube frames is the map `q_{ST}`.
* `LinkFrame.FrameSystem.cubeLink_liesOver`: a point of `L_S` lies over its base point in the link of `A`.
* `LinkFrame.FrameSystem.vis_base_eq`: a model of `M_S` sees `q log |J| ∘ p_{∅S}` at `z` if and only if it controls `J 𝒪_{X_S}` at `z`.
* `LinkFrame.FrameSystem.localBoxAt_of_hasPropertyRAt`: (R2) at a point gives P4 there (Proposition 11.4.1).

## The proof

A log function on `L_∅` is `f = q log |J|` for a stable ideal `J` of `A`. A point of `L_S` lies over its base point along the projection `X_S ⟶ X`, so `f ∘ p_{∅S} = q log |J 𝒪_{X_S}|` on `L_S`, and `J 𝒪_{X_S}` is stable on `A_S`. So `Vis_Ξ(f ∘ p_{∅S})` is the set where `Ξ ▷ J 𝒪_{X_S}` on the cube frame `A_S`, and the level fibre condition on `L_S` is the condition of lying over the level fibre in the link of `A`. The hypothesis of P4 asks for the interior in `L_{[i]}`, a closed subset of the link of `A_{[i]}`; points with cube coordinates in `(-1, 0)` lie in the open set `|t_v| > e^(-1)` inside it, so this interior gives the interior in the link of `A_{[i]}` that (R2) asks for. (R2) gives a cube frame `C'` for `[i] ∪ U` with a map to `A_{[i]}` and a stable ideal `W` of `C'`. The isomorphism of the cube frame `A_{[i] ∪ U}` of `G(A)` with `C'` (`LinkFrame.CubeFrame.cubeIso`) carries `W` to a model of `M_{[i] ∪ U}`, and control and the stable chart relation to those on `A_{[i] ∪ U}` (`LinkFrame.CubeFrame.controlsAt_restrictLink_iff`, `LinkFrame.CubeFrame.stableChartRel_restrictLink_iff`). The restriction `Ξ|` is carried to the pullback of `Ξ`, since a map of cube frames is the map `q_{ST}`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology

universe u

namespace Singularity

namespace BethPoint

variable {X Y Z : Scheme.{u}}

/-- If `w'` lies over `w` along `q ≫ g`, then the restriction of `w'` along `q` lies over `w` along `g`. -/
theorem LiesOver.comap_of_comp {q : Y ⟶ Z} {g : Z ⟶ X} {w' : BethPoint Y} {w : BethPoint X}
    (h : w'.LiesOver (q ≫ g) w) : (w'.comap q).LiesOver g w := by
  rw [h.eq_comap, comap_comp]
  exact liesOver_comap g _

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

namespace CubeFrame

variable {S T : Finset Patching.Var}

/-- A map of cube frames `X_T ⟶ X_S` is the map `q_{ST}`: both lie over `X` and pull back the coordinates. -/
theorem Restricts.eq_restrictMap {C' : A.CubeFrame T} {C : A.CubeFrame S}
    {q : C'.frame.X ⟶ C.frame.X} (hq : C'.Restricts C q) (h : S ⊆ T) :
    q = restrictMap C' C h := by
  obtain ⟨_, hp, hc, -⟩ := hq
  exact C.hom_ext (by rw [hp, restrictMap, lift_proj]) fun v => by
    rw [hc, restrictMap, lift_appTop_coord]

/-- The pullback `J 𝒪_{X_S}` of a stable ideal `J` of `A` is a stable ideal of `A_S`. -/
theorem isStable_comap_proj (C : A.CubeFrame S) {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    C.frame.IsStable (J.comap C.proj) :=
  (restricts_selfCube C).isStable (stalkIdeal_comap J C.proj) hJ

end CubeFrame

namespace FrameSystem

variable {p : ℕ} (G : A.FrameSystem p)

/-- The point of `L_S` at `z` lies over the point of the link of `A` at the base point of `z`, along the projection `X_S ⟶ X`. -/
theorem cubeLink_liesOver {S : Finset Patching.Var} (z : G.sys.L S) :
    (G.cubeLink S z).1.toBethPoint.LiesOver (G.cube S).proj
      (G.link (G.sys.base z)).toBethPoint := by
  have h₁ := G.cubeLink_proj (Finset.empty_subset S) z
  have h₂ : (G.cubeLink ∅ (G.sys.proj (Finset.empty_subset S) z)).1.toBethPoint.LiesOver
      (G.cube ∅).proj (G.link (G.sys.base z)).toBethPoint :=
    G.link_proj _
  obtain ⟨-, hp, -⟩ := G.restricts_cubeMap (Finset.empty_subset S)
  rw [h₂.eq_comap, h₁.eq_comap, ← BethPoint.comap_comp, hp]
  exact BethPoint.liesOver_comap _ _

/-- The value of `ℓ_v` at a point of `L_S` is the value of `log |t_v|` on the cube of `A_S`. -/
theorem logCoordOf_cubeLink {S : Finset Patching.Var} (z : G.sys.L S) {v : Patching.Var}
    (hv : v ∈ S) : (G.cube S).logCoordOf v (G.cubeLink S z).1 = G.sys.coord S v z := by
  rw [CubeFrame.logCoordOf, dite_eq_left hv, G.coord_eq hv]

/-- A point of `L_S` whose point in the cube of `A_S` lies over the level fibre of the image of `z₀` in the link has its base point in the level fibre of `z₀`. -/
theorem base_mem_levelFibre_of_liesOver {S : Finset Patching.Var} {z₀ : G.sys.L ∅}
    (z : G.sys.L S) {w : A.Link} (hw : w ∈ A.levelFibre (G.link z₀))
    (h : (G.cubeLink S z).1.toBethPoint.LiesOver (G.cube S).proj w.toBethPoint) :
    G.sys.base z ∈ G.sys.levelFibre z₀ := by
  have he := h.eq (G.cubeLink_liesOver z)
  refine fun f hf => ?_
  obtain ⟨q, J, -, hJ, rfl⟩ := (G.mem_Φ_iff f).mp hf
  have h₁ : (G.link (G.sys.base z)).idealNorm J = w.idealNorm J := by
    rw [he]
  change (q : ℝ) * Real.log _ = (q : ℝ) * Real.log _
  rw [h₁, hw J hJ]

/-- The function `q log |J| ∘ p_{∅S}` on `L_S` is `q log |J 𝒪_{X_S}|`, so a model `s` of `M_S` sees it at `z` if and only if `s ▷_z J 𝒪_{X_S}` on the cube frame `A_S`. -/
theorem vis_base_eq {S : Finset Patching.Var} (s : G.sys.M S) (q : ℚ) (hq : 0 < q)
    {J : A.X.IdealSheafData} (hJ : A.IsStable J) :
    G.sys.Vis s (fun z => (q : ℝ) * Real.log ((G.link (G.sys.base z)).idealNorm J)) =
      {z | (G.cube S).ControlsAt p (G.cubeIdeal s) (J.comap (G.cube S).proj)
        (G.cubeLink S z).1} := by
  have hJ' := (G.cube S).isStable_comap_proj hJ
  have hf : (fun z => (q : ℝ) * Real.log ((G.link (G.sys.base z)).idealNorm J)) =
      fun z => (q : ℝ) * Real.log ((G.cubeLink S z).1.idealNorm (J.comap (G.cube S).proj)) :=
    funext fun z => by rw [((G.cubeLink_liesOver z).idealNorm_comap J)]
  rw [hf, G.sys.vis_smul s q hq ((G.mem_Φ_iff_cube _).2 ⟨1, _, one_pos, hJ', by simp⟩),
    G.vis_eq_cube s _ hJ']

/-- The hypothesis of (R2) from the hypothesis of P4: if every point `y` of `L_{[i]}` over the level fibre of `z₀` with cube coordinates in `Q ⊆ (-1, 0)^i` lies in the interior of the set where `Ξ ▷ J 𝒪_{X_{[i]}}`, then so does every such point of the cube of `A_{[i]}`, with the interior taken in the link of `A_{[i]}`. Points with cube coordinates in `(-1, 0)` lie in the open set `|t_v| > e^(-1)`, which lies in the cube. -/
theorem interior_controlsAt {i : ℕ} {z₀ : G.sys.L ∅} (Ξ : G.sys.M (Patching.cubeVars i))
    {J : A.X.IdealSheafData} {Q : Set (Fin i → ℝ)} (hQ : ∀ r ∈ Q, ∀ l, -1 < r l ∧ r l < 0)
    (hvis : ∀ y : G.sys.L (Patching.cubeVars i), G.sys.base y ∈ G.sys.levelFibre z₀ →
      G.sys.cubeCoords i y ∈ Q →
      y ∈ interior {y | (G.cube (Patching.cubeVars i)).ControlsAt p (G.cubeIdeal Ξ)
        (J.comap (G.cube (Patching.cubeVars i)).proj) (G.cubeLink (Patching.cubeVars i) y).1})
    (z : (G.cube (Patching.cubeVars i)).frame.Link)
    (hz : z ∈ (G.cube (Patching.cubeVars i)).cubeLink)
    (hzw : (G.cube (Patching.cubeVars i)).IsOver (A.levelFibre (G.link z₀)) z)
    (hzQ : (G.cube (Patching.cubeVars i)).cubeCoords i z ∈ Q) :
    z ∈ interior {z' | z' ∈ (G.cube (Patching.cubeVars i)).cubeLink ∧
      (G.cube (Patching.cubeVars i)).ControlsAt p (G.cubeIdeal Ξ)
        (J.comap (G.cube (Patching.cubeVars i)).proj) z'} := by
  obtain ⟨w, hw, hzw⟩ := hzw
  obtain ⟨y, rfl⟩ : ∃ y, (G.cubeLink _ y).1 = z :=
    ⟨_, congrArg Subtype.val ((G.cubeLink _).apply_symm_apply ⟨z, hz⟩)⟩
  have hyQ : G.sys.cubeCoords i y ∈ Q := by
    convert hzQ using 1
    exact funext fun l => (G.logCoordOf_cubeLink y (Patching.cube_mem_cubeVars.2 l.2)).symm
  obtain ⟨O, hOsub, hO, hyO⟩ :=
    mem_interior.1 (hvis y (G.base_mem_levelFibre_of_liesOver y hw hzw) hyQ)
  obtain ⟨O', hO', hOO'⟩ := isOpen_induced_iff.1 (hO.preimage (G.cubeLink _).symm.continuous)
  have hlt : ∀ v : Patching.cubeVars i, Real.exp (-(v : Patching.Var).bound) <
      (G.cube (Patching.cubeVars i)).coordNorm v (G.cubeLink _ y).1 := by
    rintro ⟨⟨l⟩ | ⟨j, e⟩, hv⟩
    · have hpos := (Real.exp_pos _).trans_le (hz ⟨_, hv⟩)
      have h₁ := (hQ _ hzQ ⟨l, Patching.cube_mem_cubeVars.1 hv⟩).1
      change -1 < (G.cube (Patching.cubeVars i)).logCoordOf (Patching.Var.cube l) _ at h₁
      rw [CubeFrame.logCoordOf, dite_eq_left hv, CubeFrame.logCoord] at h₁
      rw [← Real.exp_log hpos]
      exact Real.exp_lt_exp.2 (by simpa [Patching.Var.bound] using h₁)
    · simp [Patching.cubeVars] at hv
  refine mem_interior.2 ⟨O' ∩ ⋂ v : Patching.cubeVars i,
      {z' | Real.exp (-(v : Patching.Var).bound) < (G.cube (Patching.cubeVars i)).coordNorm v z'},
      fun z' hz' => ?_,
    hO'.inter (isOpen_iInter_of_finite fun v =>
      isOpen_lt continuous_const ((G.cube _).continuous_coordNorm v)),
    ⟨?_, Set.mem_iInter.2 hlt⟩⟩
  · have hc : z' ∈ (G.cube (Patching.cubeVars i)).cubeLink := fun v =>
      le_of_lt (Set.mem_iInter.1 hz'.2 v)
    have h₃ : (⟨z', hc⟩ : (G.cube (Patching.cubeVars i)).cubeLink) ∈
        (G.cubeLink _).symm ⁻¹' O := by
      rw [← hOO']
      exact hz'.1
    have h₂ := hOsub (Set.mem_preimage.1 h₃)
    rw [Set.mem_ofPred_eq, Homeomorph.apply_symm_apply] at h₂
    exact ⟨hc, h₂⟩
  · have h₂ : G.cubeLink _ y ∈ Subtype.val ⁻¹' O' := by
      rw [hOO', Set.mem_preimage, Homeomorph.symm_apply_apply]
      exact hyO
    exact Set.mem_preimage.1 h₂

/-- Proposition 11.4.1, P4: (R2) at the image of `z₀` in the link gives P4 at `z₀`. Write the log function as `f = q log |J|`. On `L_{[i]}`, `f ∘ p_{∅[i]} = q log |J 𝒪_{X_{[i]}}|` and `Vis_Ξ` of it is the set where `Ξ ▷ J 𝒪_{X_{[i]}}`, so the hypothesis of P4 gives that of (R2) for the cube frame `A_{[i]}` (`interior_controlsAt`). (R2) gives a cube frame `C'` for `[i] ∪ U`, a map `q' : X' ⟶ X_{[i]}` of cube frames and a stable ideal `W` of `C'`. Pull `W` back along the isomorphism `φ : X_{[i] ∪ U} ⟶ X'` to a model of `M_{[i] ∪ U}`. At a point `z` of `L_{[i] ∪ U}`, the point of `C'` below it lies over the same point of the link of `A` and has the same coordinates, and control and the stable chart relation correspond along `φ`; the restriction `Ξ|` is the pullback of `Ξ` along `φ ≫ q'`, which is the map of `G(A)`. -/
theorem localBoxAt {z₀ : G.sys.L ∅} (hR : A.ChartsOverBoxesAt p (G.link z₀)) :
    G.sys.LocalBoxAt z₀ := by
  intro i Ξ f hf Q B hQc hQne hQ hvis
  obtain ⟨r, J, hr, hJ, rfl⟩ := (G.mem_Φ_iff f).mp hf
  beta_reduce at hvis ⊢
  simp only [G.vis_base_eq Ξ r hr hJ] at hvis
  obtain ⟨U, c, C', q', hU, hc, hq', Ξ', J', W, hW, hΞ', hJ', hfin⟩ :=
    hR i Q B (G.cube (Patching.cubeVars i)) (G.cubeIdeal Ξ) J
      (J.comap (G.cube (Patching.cubeVars i)).proj) hQc hQne hQ (G.isStable_cubeIdeal Ξ) hJ
      (stalkIdeal_comap J _) (G.interior_controlsAt Ξ hQ hvis)
  have hsub : Patching.cubeVars i ⊆ Patching.cubeVars i ∪ U := Finset.subset_union_left
  have hφ := CubeFrame.restricts_cubeIso (G.cube (Patching.cubeVars i ∪ U)) C'
  obtain ⟨-, hφp, -⟩ := id hφ
  obtain ⟨sW, hsW⟩ := G.exists_cubeIdeal _ (hφ.isStable (stalkIdeal_comap W _) hW)
  refine ⟨U, c, sW, hU, hc, fun z hzb hzU hzB => ?_⟩
  have hlog : ∀ v (hv : v ∈ Patching.cubeVars i ∪ U),
      C'.logCoordOf v (CubeFrame.restrictLink hφ (G.cubeLink _ z).1) = G.sys.coord _ v z :=
    fun v hv => by
      rw [CubeFrame.logCoordOf, dite_eq_left hv, CubeFrame.logCoord_restrictLink hφ]
      exact (G.coord_eq hv z).symm
  have hover :
      C'.IsOver (A.levelFibre (G.link z₀)) (CubeFrame.restrictLink hφ (G.cubeLink _ z).1) := by
    have h := G.cubeLink_liesOver z
    rw [← hφp] at h
    exact ⟨_, G.link_mem_levelFibre hzb, h.comap_of_comp⟩
  obtain ⟨hctl, hrad⟩ :=
    hfin _ (CubeFrame.restrictLink_mem_cubeLink hφ (G.cubeLink _ z).2) hover
    (fun v hv => (hlog v (Finset.mem_union_right _ hv)).trans (hzU v hv))
    (fun l hl => by
      rw [hlog _ (hsub (Patching.cube_mem_cubeVars.2 hl))]
      exact hzB l hl)
  refine ⟨?_, fun hzQ => ?_⟩
  · rw [G.vis_base_eq sW r hr hJ, Set.mem_ofPred_eq, hsW]
    exact (CubeFrame.controlsAt_restrictLink_iff hφ (stalkIdeal_comap W _)
      (fun y => by rw [stalkIdeal_comap, ← hφp, pullbackIdealAt_comp_eq hJ']) _).1 hctl
  · have hmap : G.cubeMap hsub = (CubeFrame.cubeIso (G.cube _) C').hom ≫ q' := by
      rw [(G.restricts_cubeMap hsub).eq_restrictMap hsub, hq'.eq_restrictMap hsub,
        hφ.eq_restrictMap subset_rfl, CubeFrame.restrictMap_comp]
    rw [G.radius_iff, hsW]
    refine (CubeFrame.stableChartRel_restrictLink_iff hφ
      (CubeFrame.restricts_cubeIso C' (G.cube _))
      (fun y => by rw [G.stalkIdeal_cubeIdeal_res, hmap, pullbackIdealAt_comp_eq hΞ'])
      (stalkIdeal_comap W _) _).1 (hrad ?_)
    have : C'.cubeCoords i (CubeFrame.restrictLink hφ (G.cubeLink _ z).1) =
        G.sys.cubeCoords i z :=
      funext fun l => hlog _ (hsub (Patching.cube_mem_cubeVars.2 l.2))
    rwa [this]

/-- Proposition 11.4.1, P4: property (R) at the image of `z` in the link gives P4 at `z`. Only (R2) is used. -/
theorem localBoxAt_of_hasPropertyRAt {z : G.sys.L ∅} (h : A.HasPropertyRAt p (G.link z)) :
    G.sys.LocalBoxAt z :=
  G.localBoxAt h.chartsOverBoxes

end FrameSystem

end LinkFrame

end Singularity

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

Definition 11.1.7 of Volume 10 of the handbook builds one cube frame `A_S` of a link frame `A` for each finite set `S` of variables, and the remark after it says that any two cube frames of `A` for `S` are isomorphic. This file proves that everything the patching system of a frame (Definition 11.3.1) reads off a cube frame is invariant under this isomorphism: the points of the link and the cube `L_S`, the values of ideal sheaves, the functions `ℓ_v`, the stable ideals, control on the cube (Section 11.3) and the stable chart relation `ρ` (Definition 11.1.8).

## The proof

Let `C₁` and `C₂` be cube frames of `A` for `S`. The map `q : X₁ ⟶ X₂` over `X` that pulls back each coordinate `t_v` of `C₂` to the coordinate `t_v` of `C₁` (`LinkFrame.CubeFrame.restrictMap`) has the inverse `X₂ ⟶ X₁` built in the same way, since both composites are maps over `X` that fix the coordinates. Points of the link restrict along `q`, and the two restrictions are inverse, so they give a homeomorphism of the cubes. The values of ideal sheaves, the stable ideals and the `t_v` are already transported by `LinkFrame.CubeFrame.Restricts`.

For control, `q` pulls back the boundary `π_S = π ∏ t_v` of `C₂` to that of `C₁`, and the numbers `c(z)` agree, so the rescaled point `ẑ` of `C₂` is the restriction of the rescaled point of `C₁`. A normalized blowup `f : Y ⟶ X₁` of `I 𝒪_{X₁}` gives the normalized blowup `f ≫ q` of `I`, since an isomorphism is the blowup of the unit ideal and the blowup of `I 𝒪` after it is the blowup of `I` (Proposition 6.1.6). The point of `Y` over `ẑ` and its local ring are the same, and the inverse images of `π_S` and `J` along `f ≫ q` are those of `π_S` and `J 𝒪` along `f`. The inverse `q⁻¹` gives the other direction.

For the stable chart relation, the isomorphism of local rings `e` at the centres along `q` preserves the seminorms, and the isomorphism `κ : K₂ → K₁` of function fields extends it. Each flow of `C₁` restricts to a flow of `C₂` with the same radius on the image of `κ`, since both are the flows of `A` extended to `K(t)` and the translations of the `t_v`. So `κ` maps the coefficients of a composite of flows of `C₂` to those of the matching composite of flows of `C₁`, and the partial sums of the substitutions `ε_l ↦ b_l` to those for `ε_l ↦ e(b_l)`. Applying `e` to the ideals of the relation gives the relation for `C₁`. This reindexing of the chain is proved once, for any isomorphism of local rings with these properties (`LinkFrame.CubeFrame.StableChartRel.transfer`).

## Main definitions

* `LinkFrame.CubeFrame.cubeIso C₁ C₂`: the isomorphism `X₁ ≅ X₂` of two cube frames of `A` for `S`.
* `LinkFrame.CubeFrame.cubeLinkHomeomorph C₁ C₂`: the homeomorphism of the cubes `L_S`.

## Main results

* `flowCoeff_map`, `flowSubst_map`, `isSubstApprox_map_iff`: a map of fields compatible with the flows maps composites and substitutions to composites and substitutions.
* `pullbackIdealAt_comp_eq`, `Singularity.ControlsAt.comap`: control along an isomorphism of schemes.
* `LinkFrame.CubeFrame.Restricts.flow_inv`: the flows of two cube frames for `S` correspond on the image of `κ`.
* `LinkFrame.CubeFrame.Restricts.stalkIdeal_cubeBoundary`, `LinkFrame.CubeFrame.rescale_restrictLink`: the boundary `π_S` and the rescaled points correspond.
* `LinkFrame.CubeFrame.logCoord_restrictLink`: the functions `ℓ_v` correspond.
* `LinkFrame.CubeFrame.controlsAt_restrictLink_iff`, `LinkFrame.CubeFrame.isGoodAt_restrictLink_iff`: control on the cube is invariant under an isomorphism of cube frames.
* `LinkFrame.CubeFrame.StableChartRel.transfer`: the stable chart relation is invariant under reindexing the chain along an isomorphism of local rings.
* `LinkFrame.CubeFrame.stableChartRel_restrictLink_iff`: the stable chart relation is invariant under an isomorphism of cube frames.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Singularity

section Substitution

variable {K₁ K₂ : Type*} [Field K₁] [Field K₂] (κ : K₂ →+* K₁) {q : ℕ}
  {θ₁ : Fin q → (K₁ →+* PowerSeries K₁)} {θ₂ : Fin q → (K₂ →+* PowerSeries K₂)}

/-- A map `κ` of fields with `θ₁ ∘ κ = κ ∘ θ₂` for each flow maps the coefficients of the composite of the `θ₂` to those of the composite of the `θ₁`. -/
theorem flowCoeff_map (h : ∀ l x, θ₁ l (κ x) = PowerSeries.map κ (θ₂ l x)) (e : Fin q → ℕ)
    (g : K₂) : flowCoeff θ₁ e (κ g) = κ (flowCoeff θ₂ e g) := by
  suffices ∀ (L : List (Fin q)) (F₁ : K₁ → K₁) (F₂ : K₂ → K₂), (∀ x, F₁ (κ x) = κ (F₂ x)) →
      ∀ x, L.foldl (fun F l => fun g => PowerSeries.coeff (e l) (θ₁ l (F g))) F₁ (κ x) =
        κ (L.foldl (fun F l => fun g => PowerSeries.coeff (e l) (θ₂ l (F g))) F₂ x) from
    this _ id id (fun _ => rfl) g
  intro L
  induction L with
  | nil => exact fun _ _ hF => hF
  | cons l L ih =>
    exact fun F₁ F₂ hF => ih (fun g => PowerSeries.coeff (e l) (θ₁ l (F₁ g)))
      (fun g => PowerSeries.coeff (e l) (θ₂ l (F₂ g))) fun x => by
        simp only [hF, h, PowerSeries.coeff_map]

/-- A map `κ` of fields compatible with the flows maps the partial sums of the substitution `ε_l ↦ b_l` to those of the substitution `ε_l ↦ κ(b_l)`. -/
theorem flowSubst_map (h : ∀ l x, θ₁ l (κ x) = PowerSeries.map κ (θ₂ l x)) (b : Fin q → K₂)
    (M : ℕ) (g : K₂) : flowSubst θ₁ (κ ∘ b) M (κ g) = κ (flowSubst θ₂ b M g) := by
  simp only [flowSubst, map_sum, map_mul, map_prod, map_pow, flowCoeff_map κ h, Function.comp_apply]

/-- An isomorphism `e : R₂ ≃ R₁` of local rings, extended by a map `κ` of fields compatible with the flows, preserves the approximations of the substitutions. -/
theorem isSubstApprox_map_iff {R₁ R₂ : Type*} [CommRing R₁] [IsLocalRing R₁] [CommRing R₂]
    [IsLocalRing R₂] {φ₁ : R₁ →+* K₁} {φ₂ : R₂ →+* K₂} (e : R₂ ≃+* R₁)
    (hκ : ∀ r, κ (φ₂ r) = φ₁ (e r)) (h : ∀ l x, θ₁ l (κ x) = PowerSeries.map κ (θ₂ l x))
    (b : Fin q → R₂) (g r : R₂) (N : ℕ) :
    IsSubstApprox φ₁ θ₁ (fun l => e (b l)) (e g) (e r) N ↔ IsSubstApprox φ₂ θ₂ b g r N := by
  have hm : (maximalIdeal R₂ ^ N).map e = maximalIdeal R₁ ^ N := by
    rw [Ideal.map_pow, IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)]
  have hs (M : ℕ) : flowSubst θ₁ (φ₁ ∘ fun l => e (b l)) M (φ₁ (e g)) =
      κ (flowSubst θ₂ (φ₂ ∘ b) M (φ₂ g)) := by
    rw [← flowSubst_map κ h, ← hκ]
    congr 1
    exact funext fun l => (hκ (b l)).symm
  refine exists_congr fun M₀ => forall_congr' fun M => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨r', hr', hrm⟩
    refine ⟨e.symm r', κ.injective ?_, ?_⟩
    · rw [hκ, e.apply_symm_apply, hr', hs]
    · rwa [← hm, show r' - e r = e (e.symm r' - r) by rw [map_sub, e.apply_symm_apply],
        Ideal.apply_mem_of_equiv_iff] at hrm
  · rintro ⟨r', hr', hrm⟩
    refine ⟨e r', ?_, ?_⟩
    · rw [hs, ← hκ, hr']
    · rw [← map_sub, ← hm]
      exact Ideal.mem_map_of_mem e hrm

end Substitution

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

/-- Control along an isomorphism `q : X' ⟶ X`: if `I'`, `J'` and `π'` have the stalks of `I 𝒪_{X'}`, `J 𝒪_{X'}` and `π 𝒪_{X'}`, then `I' ▷_w J'` for `π'` gives `I ▷_{q(w)} J` for `π`. The normalized blowup `f` of `I'` gives the normalized blowup `f ≫ q` of `I`, with the same point over `w`. -/
theorem ControlsAt.comap (q : X' ⟶ X) [IsIso q] [IsLocallyNoetherian X] {p : ℕ}
    {π I J : X.IdealSheafData} {π' I' J' : X'.IdealSheafData}
    (hπ : ∀ z, stalkIdeal π' z = pullbackIdealAt q π z)
    (hI : ∀ z, stalkIdeal I' z = pullbackIdealAt q I z)
    (hJ : ∀ z, stalkIdeal J' z = pullbackIdealAt q J z) {w : BethPoint X'}
    (h : ControlsAt p π' I' J' w) : ControlsAt p π I J (w.comap q) := by
  obtain ⟨Y, f, ⟨B, b, ν, hb, hν, rfl⟩, w', hw', hc⟩ := h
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
  refine ⟨Y, (ν ≫ b) ≫ q, ⟨B, b ≫ q, ν, hbq, hν, (Category.assoc _ _ _).symm⟩, w', ?_, ?_⟩
  · rw [hw'.eq_comap, ← BethPoint.comap_comp]
    exact BethPoint.liesOver_comap _ w'
  · rwa [pullbackIdealAt_comp_eq hπ, pullbackIdealAt_comp_eq hJ]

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

/-- The stable chart relation is invariant under reindexing the chain along an isomorphism of local rings (Definition 11.1.8). Let `e` map the local ring of `C₂` at the centre of `z₂` isomorphically to the local ring of `C₁` at the centre of `z₁`, preserving the seminorms, and let `κ : K₂ → K₁` extend `e`. If each flow of `C₂` is, after `κ`, a flow of `C₁` with the same radius, `e` maps the stalks of `Ξ₂` and `W₂` to those of `Ξ₁` and `W₁`, and `Ξ₂` good at `z₂` gives `Ξ₁` good at `z₁`, then `ρ(Ξ₂, W₂; z₂)` gives `ρ(Ξ₁, W₁; z₁)`: the flows are reindexed, the elements `b_l` are mapped by `e`, and the ideals are mapped by `e`. -/
theorem StableChartRel.transfer {p : ℕ} {C₁ : A.CubeFrame S} {C₂ : A.CubeFrame T}
    {Ξ₁ W₁ : C₁.frame.X.IdealSheafData} {Ξ₂ W₂ : C₂.frame.X.IdealSheafData}
    {z₁ : C₁.frame.Link} {z₂ : C₂.frame.Link}
    (e : C₂.frame.X.presheaf.stalk z₂.centre ≃+* C₁.frame.X.presheaf.stalk z₁.centre)
    (he : ∀ r, z₁.seminorm (e r) = z₂.seminorm r)
    (κ : C₂.frame.X.functionField →+* C₁.frame.X.functionField)
    (hκ : ∀ r, κ (algebraMap _ _ r) = algebraMap _ _ (e r))
    (hflow : ∀ j, ∃ j', C₁.frame.radius j' = C₂.frame.radius j ∧
      ∀ x, C₁.frame.flow j' (κ x) = PowerSeries.map κ (C₂.frame.flow j x))
    (hΞ : ∀ r, e r ∈ stalkIdeal Ξ₁ z₁.centre ↔ r ∈ stalkIdeal Ξ₂ z₂.centre)
    (hW : ∀ r, e r ∈ stalkIdeal W₁ z₁.centre ↔ r ∈ stalkIdeal W₂ z₂.centre)
    (hgood : C₂.IsGoodAt p Ξ₂ z₂ → C₁.IsGoodAt p Ξ₁ z₁) :
    C₂.StableChartRel p Ξ₂ W₂ z₂ → C₁.StableChartRel p Ξ₁ W₁ z₁ := by
  rintro ⟨hg, n, i, b, hbm, hbr, hrange, hideal⟩
  choose τ hτr hτ using hflow
  have hθ : ∀ l x, C₁.frame.flow (τ (i l)) (κ x) = PowerSeries.map κ (C₂.frame.flow (i l) x) :=
    fun l => hτ (i l)
  refine ⟨hgood hg, n, fun l => τ (i l), fun l => e (b l), fun l => (mem_maximalIdeal _).2
    fun hu => (mem_maximalIdeal _).1 (hbm l) ((isUnit_map_iff e _).1 hu),
    fun l => by rw [he, hτr]; exact hbr l, fun g m => ?_, fun N => ?_⟩
  · obtain ⟨r, hr⟩ := hrange (e.symm g) m
    refine ⟨e r, ?_⟩
    rw [← hκ, hr, ← flowCoeff_map κ (θ₁ := fun l => C₁.frame.flow (τ (i l))) hθ, hκ,
      e.apply_symm_apply]
  · have hW' : (stalkIdeal W₂ z₂.centre).map e = stalkIdeal W₁ z₁.centre := Ideal.ext fun r => by
      rw [← e.apply_symm_apply r, Ideal.apply_mem_of_equiv_iff, hW]
    have hmax : (maximalIdeal _).map e = maximalIdeal _ :=
      IsLocalRing.eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e (p := maximalIdeal _))
    have h := congrArg (Ideal.map e) (hideal N)
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_pow, hmax, hW', Ideal.map_span] at h
    rw [h]
    congr 2
    ext r
    constructor
    · rintro ⟨r, ⟨g, hg, hgr⟩, rfl⟩
      exact ⟨e g, (hΞ g).2 hg, (isSubstApprox_map_iff κ e hκ hθ b g r N).2 hgr⟩
    · rintro ⟨g, hg, hgr⟩
      refine ⟨e.symm r, ⟨e.symm g, (hΞ _).1 (by rwa [e.apply_symm_apply]),
        (isSubstApprox_map_iff κ e hκ hθ b _ _ N).1 ?_⟩, e.apply_symm_apply r⟩
      rwa [e.apply_symm_apply, e.apply_symm_apply]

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

/-- The stable chart relation is invariant under an isomorphism `q : X₁ ⟶ X₂` of cube frames for `S` with a map of cube frames `q'` back (Definition 11.1.8): for ideal sheaves `Ξ'` and `W'` on `X₁` with the stalks of `Ξ 𝒪_{X₁}` and `W 𝒪_{X₁}`, `ρ(Ξ, W; q(u))` on `C₂` if and only if `ρ(Ξ', W'; u)` on `C₁`. Both directions are `LinkFrame.CubeFrame.StableChartRel.transfer`, with the isomorphism of local rings along `q` or its inverse. -/
theorem stableChartRel_restrictLink_iff {q' : C₂.frame.X ⟶ C₁.frame.X} (hq : C₁.Restricts C₂ q)
    (hq' : C₂.Restricts C₁ q') {Ξ W : C₂.frame.X.IdealSheafData}
    {Ξ' W' : C₁.frame.X.IdealSheafData} (hΞ : ∀ z, stalkIdeal Ξ' z = pullbackIdealAt q Ξ z)
    (hW : ∀ z, stalkIdeal W' z = pullbackIdealAt q W z) (u : C₁.frame.Link) :
    C₂.StableChartRel p Ξ W (restrictLink hq u) ↔ C₁.StableChartRel p Ξ' W' u := by
  obtain ⟨-, -, -, κ, hκ⟩ := id hq
  obtain ⟨-, -, -, κ', hκ'⟩ := id hq'
  have h₁ := hq.comp_eq_id hq' hκ hκ'
  let e := (asIso (q.stalkMap u.centre)).commRingCatIsoToRingEquiv
  have he (r : C₂.frame.X.presheaf.stalk (q u.centre)) : e r = (q.stalkMap u.centre).hom r := rfl
  have hbij : Function.Bijective (q.stalkMap u.centre).hom := e.bijective
  have hmem {K : C₂.frame.X.IdealSheafData} {K' : C₁.frame.X.IdealSheafData}
      (hK : ∀ z, stalkIdeal K' z = pullbackIdealAt q K z)
      (r : C₂.frame.X.presheaf.stalk (q u.centre)) :
      e r ∈ stalkIdeal K' u.centre ↔ r ∈ stalkIdeal K (q u.centre) := by
    rw [he, hK, pullbackIdealAt, ← Ideal.mem_comap, Ideal.comap_map_of_bijective _ hbij]
  have hκe (r : C₂.frame.X.presheaf.stalk (q u.centre)) :
      κ (algebraMap _ C₂.frame.X.functionField r) = algebraMap _ C₁.frame.X.functionField (e r) :=
    DFunLike.congr_fun (hκ u.centre) r
  have hκe' (r : C₁.frame.X.presheaf.stalk u.centre) :
      κ' (algebraMap _ C₁.frame.X.functionField r) =
        algebraMap _ C₂.frame.X.functionField (e.symm r) := κ.injective (by
    rw [hκe, e.apply_symm_apply, ← RingHom.comp_apply, h₁, RingHom.id_apply])
  have hgood := isGoodAt_restrictLink_iff (p := p) hq hΞ u
  constructor
  · exact StableChartRel.transfer e (fun r => rfl) κ hκe (hq.flow_inv hq' hκ hκ') (hmem hΞ)
      (hmem hW) hgood.1
  · refine StableChartRel.transfer e.symm (fun r => congrArg u.seminorm (e.apply_symm_apply r)) κ'
      hκe' (hq'.flow_inv hq hκ' hκ) (fun r => ?_) (fun r => ?_) hgood.2
    · have h := (hmem hΞ (e.symm r)).symm
      rwa [e.apply_symm_apply] at h
    · have h := (hmem hW (e.symm r)).symm
      rwa [e.apply_symm_apply] at h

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

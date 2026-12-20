/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitnessMap

/-!
# Witness maps defined on a subring of the function field

This file is part of item PC.8 of the route for Statement P on issue #1432. A witness map (`Singularity.LinkFrame.WitnessMap`) carries a map `ι` of function fields. Some maps of frames only give a map on a subring `S` of the function field `K` of `A` that contains the germs at `z`: a ring map `S → K'` with a kernel does not extend to `K`. This file sets up witness maps with `ι` defined on such a subring and shows that the iterated chain coefficients along the chain read at `z` (`Singularity.LinkFrame.chainAt`) move along them when `S` is closed under the flows of the chain whose domain contains `z`.

## Main results

* `Singularity.LinkFrame.SubWitnessMap`: a witness map from `A` at `z` to `A'` at `z'` with `ι` defined on a subring `S` of the function field of `A`.
* `Singularity.LinkFrame.WitnessMap.toSub`: every witness map is one, with `S` the whole function field.
* `Singularity.LinkFrame.SubWitnessMap.chainAt_mem`: the chain of `A` read at `z` keeps `S`.
* `Singularity.LinkFrame.SubWitnessMap.iterCoeff_map`: the iterated chain coefficients of `ι(g)` along the chain of `A'` read at `z'` are those of `g` along the chain of `A` read at `z`, renamed along `eC`, and vanish at exponents off the image of `eC`.

The expansions along such maps are in `Singularity.Frames.CodimWitnessMapSubExpansion`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

section Restrict

variable {K : Type*} [CommRing K] (S : Subring K)

/-- The power series over `S` with the coefficients of `F`, when they all lie in `S`. -/
def toSubringSeries {σ : Type*} (F : MvPowerSeries σ K) (h : ∀ d, MvPowerSeries.coeff d F ∈ S) :
    MvPowerSeries σ S :=
  fun d => ⟨MvPowerSeries.coeff d F, h d⟩

/-- The coefficients of `toSubringSeries` are those of `F`. -/
theorem coeff_toSubringSeries {σ : Type*} (F : MvPowerSeries σ K)
    (h : ∀ d, MvPowerSeries.coeff d F ∈ S) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (toSubringSeries S F h) = ⟨MvPowerSeries.coeff d F, h d⟩ :=
  rfl

/-- Power series over `S` are determined by their images over `K`. -/
theorem powerSeries_map_subtype_injective : Function.Injective (PowerSeries.map S.subtype) :=
  fun F G h => PowerSeries.ext fun m => Subtype.ext <| by
    have hm := congrArg (PowerSeries.coeff m) h
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hm
    exact hm

/-- A ring map `θ : K → K⟦X⟧` with `θ(S) ⊆ S⟦X⟧`, as a ring map `S → S⟦X⟧`. -/
noncomputable def restrictSeries (θ : K →+* PowerSeries K)
    (h : ∀ (g : S) m, PowerSeries.coeff m (θ g) ∈ S) : S →+* PowerSeries S :=
  have hmap : ∀ g : S, PowerSeries.map S.subtype
      (PowerSeries.mk fun m => (⟨PowerSeries.coeff m (θ g), h g m⟩ : S)) = θ g :=
    fun g => PowerSeries.ext fun m => by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
      rfl
  { toFun := fun g => PowerSeries.mk fun m => ⟨PowerSeries.coeff m (θ g), h g m⟩
    map_one' := powerSeries_map_subtype_injective S <| by
      rw [hmap, map_one]
      exact map_one θ
    map_mul' := fun x y => powerSeries_map_subtype_injective S <| by
      rw [hmap, map_mul, hmap, hmap, MulMemClass.coe_mul]
      exact map_mul θ _ _
    map_zero' := powerSeries_map_subtype_injective S <| by
      rw [hmap, map_zero]
      exact map_zero θ
    map_add' := fun x y => powerSeries_map_subtype_injective S <| by
      rw [hmap, map_add, hmap, hmap, AddMemClass.coe_add]
      exact map_add θ _ _ }

/-- The coefficients of `restrictSeries θ g` are those of `θ g`. -/
theorem coeff_restrictSeries (θ : K →+* PowerSeries K)
    (h : ∀ (g : S) m, PowerSeries.coeff m (θ g) ∈ S) (g : S) (m : ℕ) :
    PowerSeries.coeff m (restrictSeries S θ h g) = ⟨PowerSeries.coeff m (θ g), h g m⟩ :=
  PowerSeries.coeff_mk m fun m => (⟨PowerSeries.coeff m (θ g), h g m⟩ : S)

/-- Mapping `restrictSeries θ g` back to `K⟦X⟧` gives `θ g`. -/
theorem map_subtype_restrictSeries (θ : K →+* PowerSeries K)
    (h : ∀ (g : S) m, PowerSeries.coeff m (θ g) ∈ S) (g : S) :
    PowerSeries.map S.subtype (restrictSeries S θ h g) = θ g :=
  PowerSeries.ext fun m => by
    rw [PowerSeries.coeff_map, coeff_restrictSeries]
    rfl

end Restrict

variable {k : Type u} [Field k]

/-- A witness map from the frame `A` at `z` to the frame `A'` at `z'` with the map `ι` defined on a subring `S` of the function field of `A` that contains the germs at `z`: a local map `φ` of stalks, a map `ι : S → K'` extending it, the torus of `A` as coordinates of the torus of `A'` (`eT`), the chain of `A` as a subchain of the chain of `A'` in the same order (`eC`), the flows of the chain of `A` whose domain contains `z` and the torus expansion of `A` keeping `S`, the flows of `A'` along `eC` extending those of `A` and the other flows of `A'` whose domain contains `z'` fixing `ι(S)`, the flow `θ_i` of `A` read at `z` exactly when its image is read at `z'`, the torus expansion of `ι(g)` the torus expansion of `g` renamed along `eT`, the same radii, and the boundary of `A'` at `z'` generated by the boundary of `A` at `z`. -/
structure SubWitnessMap (A A' : LinkFrame.{u} k) (z : A.X) (z' : A'.X) where
  /-- The map of stalks. -/
  φ : A.X.presheaf.stalk z →+* A'.X.presheaf.stalk z'
  isLocalHom : IsLocalHom φ
  /-- The subring of the function field of `A` on which `ι` is defined. -/
  S : Subring A.X.functionField
  germ_mem : ∀ g, algebraMap (A.X.presheaf.stalk z) A.X.functionField g ∈ S
  /-- The map from `S` to the function field of `A'`. -/
  ι : S →+* A'.X.functionField
  ι_algebraMap : ∀ g, ι ⟨_, germ_mem g⟩ = algebraMap _ A'.X.functionField (φ g)
  /-- The torus coordinates of `A` among those of `A'`. -/
  eT : Fin A.rank ↪ Fin A'.rank
  /-- The chain of `A` as a subchain of the chain of `A'`. -/
  eC : Fin A.chainLength ↪o Fin A'.chainLength
  flow_mem : ∀ i, InDom A.flowDomain i z → ∀ (g : S) m, PowerSeries.coeff m (A.flow i g) ∈ S
  flow_map : ∀ i (hi : InDom A.flowDomain i z) (g : S) m,
    PowerSeries.coeff m (A'.flow (eC i) (ι g)) = ι ⟨_, flow_mem i hi g m⟩
  flow_fix : ∀ j, j ∉ Set.range eC → InDom A'.flowDomain j z' → ∀ g : S,
    A'.flow j (ι g) = PowerSeries.C (ι g)
  /-- The flow `θ_i` of `A` is read at `z` exactly when its image is read at `z'`, as for `Singularity.LinkFrame.WitnessMap.dom_map`. -/
  dom_map : ∀ i, InDom A'.flowDomain (eC i) z' ↔ InDom A.flowDomain i z
  torus_mem : ∀ τ, A.IsTorusExpansion τ → ∀ (g : S) β, MvPowerSeries.coeff β (τ g) ∈ S
  torus_map : ∀ τ τ' (hτ : A.IsTorusExpansion τ), A'.IsTorusExpansion τ' → ∀ g : S,
    τ' (ι g) = MvPowerSeries.rename eT (MvPowerSeries.map ι (toSubringSeries S (τ g) (torus_mem τ hτ g)))
  radius_eq : ∀ i, A'.radius (eC i) = A.radius i
  boundary_map : stalkIdeal A'.boundary z' = (stalkIdeal A.boundary z).map φ

attribute [instance] SubWitnessMap.isLocalHom

/-- A witness map is a witness map on the subring `⊤`. -/
noncomputable def WitnessMap.toSub {A A' : LinkFrame.{u} k} {z : A.X} {z' : A'.X}
    (M : A.WitnessMap A' z z') : A.SubWitnessMap A' z z' where
  φ := M.φ
  isLocalHom := inferInstance
  S := ⊤
  germ_mem _ := Subring.mem_top _
  ι := M.ι.comp (Subring.topEquiv : (⊤ : Subring A.X.functionField) ≃+* _).toRingHom
  ι_algebraMap g := M.ι_algebraMap g
  eT := M.eT
  eC := M.eC
  flow_mem _ _ _ _ := Subring.mem_top _
  flow_map i _ g m := by
    show PowerSeries.coeff m (A'.flow (M.eC i) (M.ι g)) = M.ι (PowerSeries.coeff m (A.flow i g))
    rw [M.flow_map, PowerSeries.coeff_map]
  flow_fix j hj _ g := M.flow_fix j hj g
  dom_map := M.dom_map
  torus_mem _ _ _ _ := Subring.mem_top _
  torus_map τ τ' hτ hτ' g := by
    show τ' (M.ι g) = _
    rw [M.torus_map hτ hτ']
    congr 1
  radius_eq := M.radius_eq
  boundary_map := M.boundary_map

namespace SubWitnessMap

variable {A A' : LinkFrame.{u} k} {z : A.X} {z' : A'.X} (M : A.SubWitnessMap A' z z')

/-- **The chain of `A` read at `z` keeps `S`**: a flow whose domain contains `z` keeps `S`, and the constant embedding does. -/
theorem chainAt_mem (i : Fin A.chainLength) (g : M.S) (m : ℕ) :
    PowerSeries.coeff m (A.chainAt z i g) ∈ M.S := by
  by_cases h : InDom A.flowDomain i z
  · rw [chainAt_apply_of_inDom h]
    exact M.flow_mem i h g m
  · rw [chainAt_apply_of_not_inDom h, PowerSeries.coeff_C]
    split_ifs
    exacts [g.2, M.S.zero_mem]

/-- The flow `θ_i` of the chain of `A` read at `z`, on the subring `S`. -/
noncomputable def flowS (i : Fin A.chainLength) : M.S →+* PowerSeries M.S :=
  restrictSeries M.S (A.chainAt z i) (M.chainAt_mem i)

/-- The iterated chain coefficients of an element of `S` along the flows on `S` are those along the chain of `A` read at `z`. -/
theorem coe_iterCoeff_flowS (α : Fin A.chainLength → ℕ) (g : M.S) :
    ((iterCoeff M.flowS α g : M.S) : A.X.functionField) = iterCoeff (A.chainAt z) α g := by
  have h := iterCoeff_map_of_strictMono M.S.subtype M.flowS (A.chainAt z) id strictMono_id
    (fun i g => (map_subtype_restrictSeries M.S (A.chainAt z i) (M.chainAt_mem i) g).symm)
    (fun j hj => absurd ⟨j, rfl⟩ hj) α g
  change _ = iterCoeff (A.chainAt z) α (M.S.subtype g)
  rw [h, ite_eq_left fun j hj => absurd ⟨j, rfl⟩ hj]
  rfl

/-- The level of a flow of `A` is the level of its image in the chain of `A'`. -/
theorem level_eq (i : Fin A.chainLength) : A'.level (M.eC i) = A.level i := by
  unfold LinkFrame.level
  rw [M.radius_eq]

/-- **The iterated chain coefficients** of `ι(g)` along the chain of `A'` read at `z'`: those of `g` along `eC`, and `0` at exponents that do not vanish off the image of `eC`. -/
theorem iterCoeff_map (α' : Fin A'.chainLength → ℕ) (g : M.S) :
    iterCoeff (A'.chainAt z') α' (M.ι g) =
      if ∀ j, j ∉ Set.range M.eC → α' j = 0 then M.ι (iterCoeff M.flowS (α' ∘ M.eC) g) else 0 :=
  iterCoeff_map_of_strictMono M.ι M.flowS (A'.chainAt z') M.eC M.eC.strictMono
    (fun i g => PowerSeries.ext fun m => by
      rw [PowerSeries.coeff_map, flowS, coeff_restrictSeries]
      by_cases h : InDom A.flowDomain i z
      · have hc : (⟨PowerSeries.coeff m (A.chainAt z i g), M.chainAt_mem i g m⟩ : M.S) =
            ⟨PowerSeries.coeff m (A.flow i g), M.flow_mem i h g m⟩ :=
          Subtype.ext <| congrArg (PowerSeries.coeff m)
            (DFunLike.congr_fun (chainAt_apply_of_inDom h) (g : A.X.functionField))
        rw [chainAt_apply_of_inDom ((M.dom_map i).2 h), M.flow_map i h, hc]
      · have hc : (⟨PowerSeries.coeff m (A.chainAt z i g), M.chainAt_mem i g m⟩ : M.S) =
            if m = 0 then g else 0 :=
          Subtype.ext <| by
            show PowerSeries.coeff m (A.chainAt z i g) = _
            rw [chainAt_apply_of_not_inDom h, PowerSeries.coeff_C]
            split_ifs <;> rfl
        rw [chainAt_apply_of_not_inDom (mt (M.dom_map i).1 h), PowerSeries.coeff_C, hc]
        split_ifs <;> simp)
    (fun j hj g => by
      by_cases h : InDom A'.flowDomain j z'
      · rw [chainAt_apply_of_inDom h, M.flow_fix j hj h]
      · rw [chainAt_apply_of_not_inDom h]) α' g

end SubWitnessMap

/-- A check of the definitions: along the witness map of the identity on the subring `⊤`, the chain, the germs and the function field are unchanged. -/
example (A : LinkFrame.{u} k) (z : A.X) (i : Fin A.chainLength) (g : A.X.presheaf.stalk z) :
    (WitnessMap.refl A z).toSub.eC i = i ∧ (WitnessMap.refl A z).toSub.φ g = g ∧
      (WitnessMap.refl A z).toSub.ι ⟨algebraMap _ _ g, Subring.mem_top _⟩ = algebraMap _ _ g :=
  ⟨rfl, rfl, rfl⟩

end LinkFrame

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.ProperModelScheme
import Singularity.Valuation.T8ModelSchemeMaps

/-!
# The Zariski-Riemann space as a limit of the schemes of proper models

Proposition 4.2.5 of Volume 10 of the handbook, for the schemes of the proper models. `Singularity/Monomialization/Valuation/ModelLimit.lean` proves the proposition for the models of Zariski and Samuel, with the points of a model given by their local rings in `K`: the map `c = (c_𝒜)_𝒜` is a homeomorphism from `ZR(K/k)` onto the inverse limit of the spaces of points (`Singularity.Monomialization.centerHomeomorph`). `Singularity/Valuation/ProperModelScheme.lean` glues the charts of a proper model `𝒜` into a scheme, an integral variety proper over `k` with function field `K`, whose underlying space is homeomorphic to the space of points of the model (`ProperModel.modelPointHomeomorph`).

This file gives the morphisms of schemes of the directed system and the proposition for the underlying spaces of the schemes. For `𝒜 ≤ ℬ`, the model `ℬ` dominates `𝒜` in the sense of `Singularity.ModelDominates`: a chart of `𝒜` lies in the local ring of each chart of `ℬ` at the centre of each valuation. The Lean work on Target T8 glues the local maps of the charts into a morphism of the schemes over `Spec k` that is the identity on `K` at the stalks (`Singularity.T8ModelSchemeMaps.modelMap`). This morphism `ProperModel.map` sends the centre of `V` on `ℬ` to the centre of `V` on `𝒜`, since its maps of stalks are local. So it is the transition map of the points of the models, and `c` is a homeomorphism from `ZR(K/k)` onto the inverse limit of the underlying spaces of the schemes.

## Main results

* `ProperModel.modelDominates_of_le`: for `𝒜 ≤ ℬ`, the model `ℬ` dominates `𝒜`.
* `ProperModel.map`, `ProperModel.map_toSpec`: the morphism of schemes over `Spec k` for `𝒜 ≤ ℬ`.
* `ProperModel.map_center`, `ProperModel.toModelPoint_map`, `ProperModel.map_map`: the morphism sends the centre of `V` to the centre of `V`, it is the transition map of the points of the models, and the morphisms are compatible on points.
* `schemeLimit`, `schemeLimitHomeomorph`: the inverse limit of the underlying spaces of the schemes, homeomorphic to the inverse limit `modelLimit` of the spaces of points.
* `schemeCenterHomeomorph`: **Proposition 4.2.5**, `ZR(K/k)` is homeomorphic to the inverse limit of the underlying spaces of the schemes of the proper models, by `V ↦ (center V)_𝒜`.

## The choices

The file is outside the main line, as `Singularity/Valuation/ProperModelScheme.lean` is: the Target T8 files that it uses import modules of the archive.

## References

* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 10, Proposition 4.2.5, and Volume 9, Proposition 12.14.5.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.Monomialization

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

namespace ProperModel

variable {𝒜 ℬ 𝒞 : ProperModel k K}

/-- **For `𝒜 ≤ ℬ`, the model `ℬ` dominates `𝒜`.** If a chart `B` of `ℬ` lies in `V`, a chart `A` of `𝒜` in `V` lies in the local ring of the centre of `V` on `𝒜`, so in the local ring of the centre of `V` on `ℬ`, which is the local ring of `B` at the centre of `V`. -/
theorem modelDominates_of_le (h : 𝒜 ≤ ℬ) :
    ModelDominates (ℬ.charts : Set (Subalgebra k K)) (𝒜.charts : Set (Subalgebra k K)) := by
  intro B hB V hBV
  let W : ZariskiRiemann k K := ⟨V, algebraMap_mem_of_forall_mem hBV⟩
  have hBW : B ≤ pointSubalgebra W := fun b hb => hBV ⟨b, hb⟩
  obtain ⟨A, hA, hAW⟩ := 𝒜.isProperModel.complete W
  refine ⟨A, hA, fun a ha => ?_⟩
  have h' := h W (subset_centerOn hA hAW ha)
  rwa [ℬ.isProperModel.centerOn_eq hB hBW] at h'

/-- **The morphism of schemes for `𝒜 ≤ ℬ`.** It is glued from the maps of the charts `Spec B ⟶ Spec A` on the open sets of the primes `P` of `B` with `A ⊆ B_P`. -/
noncomputable abbrev map (h : 𝒜 ≤ ℬ) : ℬ.scheme ⟶ 𝒜.scheme :=
  T8ModelSchemeMaps.modelMap _ _ (modelDominates_of_le h)

/-- The morphism of schemes for `𝒜 ≤ ℬ` is a morphism over `Spec k`. -/
@[reassoc]
theorem map_toSpec (h : 𝒜 ≤ ℬ) : map h ≫ 𝒜.toSpec = ℬ.toSpec :=
  T8ModelSchemeMaps.modelMap_modelToSpec _ _ _

/-- **The morphism of schemes sends the centre of `V` on `ℬ` to the centre of `V` on `𝒜`.** The morphism is the identity on `K` at the stalks, and its maps of stalks are local, so `V` dominates the stalk at the image of the centre. -/
theorem map_center (h : 𝒜 ≤ ℬ) (V : ZariskiRiemann k K) : map h (ℬ.center V) = 𝒜.center V := by
  obtain ⟨A, hA, -⟩ := 𝒜.isProperModel.complete V
  obtain ⟨B, hB, -⟩ := ℬ.isProperModel.complete V
  refine (𝒜.dominates_iff_eq_center hA V _).1 ?_
  have hd := (ℬ.dominates_iff_eq_center hB V (ℬ.center V)).2 rfl
  have hK := T8ModelSchemeMaps.isKMap_modelMap ℬ.isProperModel.isModel 𝒜.isProperModel.isModel
    (modelDominates_of_le h) (ℬ.center V)
  rw [T8ModelSchemeCenter.stalkValue_modelFunctionFieldEquiv] at hd ⊢
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · rw [← hK y]
    exact hd.1 _
  · rw [← hK y]
    exact hd.2 _ fun hu => hy (isUnit_of_map_unit _ _ hu)

/-- **The morphism of schemes is the transition map of the points of the models.** -/
theorem toModelPoint_map (h : 𝒜 ≤ ℬ) (x : ℬ.scheme) :
    𝒜.toModelPoint (map h x) = transition h (ℬ.toModelPoint x) := by
  obtain ⟨V, rfl⟩ := ℬ.exists_center_eq x
  rw [map_center, toModelPoint_center, toModelPoint_center, transition_centerPoint]

/-- The morphisms of schemes are compatible on points: `ℬ → 𝒜` after `𝒞 → ℬ` is `𝒞 → 𝒜`. -/
theorem map_map (h : 𝒜 ≤ ℬ) (h' : ℬ ≤ 𝒞) (x : 𝒞.scheme) :
    map h (map h' x) = map (h.trans h') x := by
  obtain ⟨V, rfl⟩ := 𝒞.exists_center_eq x
  rw [map_center, map_center, map_center]

end ProperModel

/-! ### The inverse limit of the schemes -/

variable (k K) in
/-- The inverse limit of the underlying spaces of the schemes of the proper models of `K/k`, as a subspace of the product: the families `x` with `x 𝒜` the image of `x ℬ` under the morphism `ℬ → 𝒜` whenever `𝒜 ≤ ℬ`. -/
def schemeLimit : Set (∀ 𝒜 : ProperModel k K, 𝒜.scheme) :=
  {x | ∀ ⦃𝒜 ℬ : ProperModel k K⦄ (h : 𝒜 ≤ ℬ), ProperModel.map h (x ℬ) = x 𝒜}

/-- A family of points of the schemes lies in the inverse limit if and only if the family of the points of the models lies in the inverse limit of the models. -/
theorem mem_schemeLimit_iff {x : ∀ 𝒜 : ProperModel k K, 𝒜.scheme} :
    x ∈ schemeLimit k K ↔ (fun 𝒜 => 𝒜.toModelPoint (x 𝒜)) ∈ modelLimit k K := by
  refine ⟨fun hx 𝒜 ℬ h => ?_, fun hx 𝒜 ℬ h => ?_⟩
  · rw [← ProperModel.toModelPoint_map, hx h]
  · refine 𝒜.toModelPoint_bijective.1 ?_
    rw [ProperModel.toModelPoint_map]
    exact hx h

/-- The inverse limit of the schemes is homeomorphic to the inverse limit of the points of the models, by `ProperModel.modelPointHomeomorph` on each model. -/
noncomputable def schemeLimitHomeomorph : schemeLimit k K ≃ₜ modelLimit k K :=
  (Homeomorph.piCongrRight fun 𝒜 : ProperModel k K => 𝒜.modelPointHomeomorph).subtype
    fun _ => mem_schemeLimit_iff

/-- **Proposition 4.2.5, for the schemes of the proper models.** For a function field `K/k`, the map `V ↦ (center V)_𝒜` is a homeomorphism from `ZR(K/k)` onto the inverse limit of the underlying spaces of the schemes of the proper models of `K/k`. -/
noncomputable def schemeCenterHomeomorph (hK : IsFunctionField k K) :
    ZariskiRiemann k K ≃ₜ schemeLimit k K :=
  (centerHomeomorph hK).trans schemeLimitHomeomorph.symm

/-- The homeomorphism `schemeCenterHomeomorph` sends `V` to the family of its centres on the schemes. -/
@[simp]
theorem coe_schemeCenterHomeomorph_apply (hK : IsFunctionField k K) (V : ZariskiRiemann k K) :
    (schemeCenterHomeomorph hK V : ∀ 𝒜 : ProperModel k K, 𝒜.scheme) = fun 𝒜 => 𝒜.center V := by
  have h := congrArg Subtype.val (schemeLimitHomeomorph.apply_symm_apply (centerHomeomorph hK V))
  funext 𝒜
  refine 𝒜.toModelPoint_bijective.1 ?_
  rw [ProperModel.toModelPoint_center]
  exact congrFun h 𝒜

end Singularity.Monomialization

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

The book writes `Y ≥ X` when there is a `k`-morphism `Y ⟶ X` that induces the identity of `K`. Each such morphism of the schemes sends the centre of `V` to the centre of `V`, by the same argument, and its maps of stalks are the identity in `K`, so the local ring of the centre on `𝒜` lies in the local ring of the centre on `ℬ`: this is `𝒜 ≤ ℬ`. Two such morphisms agree on points and on the stalk at the generic point, which is dense, and the scheme of `𝒜` is separated, so the morphism is `ProperModel.map`.

## Main results

* `ProperModel.modelDominates_of_le`: for `𝒜 ≤ ℬ`, the model `ℬ` dominates `𝒜`.
* `ProperModel.map`, `ProperModel.map_toSpec`: the morphism of schemes over `Spec k` for `𝒜 ≤ ℬ`.
* `ProperModel.map_center`, `ProperModel.toModelPoint_map`, `ProperModel.map_map`: the morphism sends the centre of `V` to the centre of `V`, it is the transition map of the points of the models, and the morphisms are compatible on points.
* `ProperModel.IsKMorphism`, `ProperModel.IsKMorphism.apply_center`, `ProperModel.IsKMorphism.le`, `ProperModel.IsKMorphism.eq_map`, `ProperModel.le_iff_exists_isKMorphism`: a morphism of the schemes that is the identity on `K` sends centres to centres and gives `𝒜 ≤ ℬ`, and over `Spec k` it is `ProperModel.map`. So `𝒜 ≤ ℬ` is the relation of the book: there is a `k`-morphism of the schemes that is the identity on `K`, and it is unique.
* `ProperModel.map_comp`: the morphisms of the schemes compose.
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

/-- A morphism `f : ℬ.scheme ⟶ 𝒜.scheme` is the identity on `K`: its maps of stalks commute with the values in `K` of the stalks. -/
abbrev IsKMorphism (f : ℬ.scheme ⟶ 𝒜.scheme) : Prop :=
  T8ModelSchemeData.IsKMap (T8ModelSchemeMaps.modelValues ℬ.isProperModel.isModel)
    (T8ModelSchemeMaps.modelValues 𝒜.isProperModel.isModel) f

/-- The morphism of schemes for `𝒜 ≤ ℬ` is the identity on `K`. -/
theorem isKMorphism_map (h : 𝒜 ≤ ℬ) : IsKMorphism (map h) :=
  T8ModelSchemeMaps.isKMap_modelMap ℬ.isProperModel.isModel 𝒜.isProperModel.isModel
    (modelDominates_of_le h)

/-- **A morphism of the schemes that is the identity on `K` sends the centre of `V` on `ℬ` to the centre of `V` on `𝒜`.** Its maps of stalks are local, so `V` dominates the stalk at the image of the centre. -/
theorem IsKMorphism.apply_center {f : ℬ.scheme ⟶ 𝒜.scheme} (hf : IsKMorphism f)
    (V : ZariskiRiemann k K) : f (ℬ.center V) = 𝒜.center V := by
  obtain ⟨A, hA, -⟩ := 𝒜.isProperModel.complete V
  obtain ⟨B, hB, -⟩ := ℬ.isProperModel.complete V
  refine (𝒜.dominates_iff_eq_center hA V _).1 ?_
  have hd := (ℬ.dominates_iff_eq_center hB V (ℬ.center V)).2 rfl
  rw [T8ModelSchemeCenter.stalkValue_modelFunctionFieldEquiv] at hd ⊢
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · rw [← hf _ y]
    exact hd.1 _
  · rw [← hf _ y]
    exact hd.2 _ fun hu => hy (isUnit_of_map_unit _ _ hu)

/-- **The morphism of schemes sends the centre of `V` on `ℬ` to the centre of `V` on `𝒜`.** -/
theorem map_center (h : 𝒜 ≤ ℬ) (V : ZariskiRiemann k K) : map h (ℬ.center V) = 𝒜.center V :=
  (isKMorphism_map h).apply_center V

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

/-- **A morphism of the schemes that is the identity on `K` comes from the relation `𝒜 ≤ ℬ`.** The local ring of the centre of `V` on a scheme is the image of the stalk in `K`. The morphism sends the centre on `ℬ` to the centre on `𝒜`, and its map of stalks is the identity in `K`, so the local ring of the centre on `𝒜` lies in the local ring of the centre on `ℬ`. -/
theorem IsKMorphism.le {f : ℬ.scheme ⟶ 𝒜.scheme} (hf : IsKMorphism f) : 𝒜 ≤ ℬ := by
  refine properModel_le_iff.2 fun V => ?_
  rw [← localRing_center, ← localRing_center, ← hf.apply_center V, localRing, localRing,
    ← T8ModelSchemeCenter.range_modelValues, ← T8ModelSchemeCenter.range_modelValues]
  rintro _ ⟨s, rfl⟩
  exact ⟨f.stalkMap _ s, hf _ s⟩

/-- **A morphism over `Spec k` that is the identity on `K` is the morphism of the relation `𝒜 ≤ ℬ`.** The two morphisms send each centre to the same point, and each point is a centre, so they agree on points. Their maps of stalks agree in `K`, and the values in `K` are injective, so they agree on the spectrum of the stalk at the generic point. This spectrum is dense in the reduced scheme of `ℬ`, and the scheme of `𝒜` is separated over `k`, so the two morphisms are equal. -/
theorem IsKMorphism.eq_map {f : ℬ.scheme ⟶ 𝒜.scheme} (hfk : f ≫ 𝒜.toSpec = ℬ.toSpec)
    (hf : IsKMorphism f) : f = map hf.le := by
  have hg := isKMorphism_map hf.le
  set g := map hf.le
  set η := genericPoint ℬ.scheme
  have hη : f η = g η := by
    obtain ⟨V, hV⟩ := ℬ.exists_center_eq η
    rw [← hV, hf.apply_center, hg.apply_center]
  have : IsDominant (ℬ.scheme.fromSpecStalk η) :=
    ⟨(dense_iff_closure_eq.2 (genericPoint_spec ℬ.scheme)).mono
      (Set.singleton_subset_iff.2 (by rw [Scheme.range_fromSpecStalk]; exact specializes_rfl))⟩
  refine ext_of_isDominant_of_isSeparated 𝒜.toSpec (hfk.trans (map_toSpec _).symm)
    (ℬ.scheme.fromSpecStalk η) ?_
  have hs : f.stalkMap η = (𝒜.scheme.presheaf.stalkCongr (.of_eq hη)).hom ≫ g.stalkMap η := by
    refine CommRingCat.hom_ext (RingHom.ext fun s => ?_)
    apply T8ModelSchemeMaps.modelValues_injective ℬ.isProperModel.isModel η
    rw [hf η s, CommRingCat.comp_apply, hg η,
      T8ModelSchemeCenter.values_stalkCongr _ hη]
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkMap_fromSpecStalk, hs,
    Spec.map_comp, Category.assoc]
  exact congrArg _ (Scheme.SpecMap_stalkSpecializes_fromSpecStalk (Inseparable.of_eq hη).ge)

/-- **The relation `𝒜 ≤ ℬ` is the relation of the book.** `𝒜 ≤ ℬ` if and only if there is a morphism `ℬ.scheme ⟶ 𝒜.scheme` over `Spec k` that is the identity on `K`. Such a morphism is `ProperModel.map` by `ProperModel.IsKMorphism.eq_map`, so it is unique. -/
theorem le_iff_exists_isKMorphism :
    𝒜 ≤ ℬ ↔ ∃ f : ℬ.scheme ⟶ 𝒜.scheme, f ≫ 𝒜.toSpec = ℬ.toSpec ∧ IsKMorphism f :=
  ⟨fun h => ⟨map h, map_toSpec h, isKMorphism_map h⟩, fun ⟨_, _, hf⟩ => hf.le⟩

/-- **The morphisms of schemes are compatible:** the morphism `𝒞 ⟶ ℬ` followed by `ℬ ⟶ 𝒜` is the morphism `𝒞 ⟶ 𝒜`. -/
theorem map_comp (h : 𝒜 ≤ ℬ) (h' : ℬ ≤ 𝒞) : map h' ≫ map h = map (h.trans h') :=
  IsKMorphism.eq_map (by rw [Category.assoc, map_toSpec, map_toSpec])
    (T8ModelSchemeData.isKMap_comp (isKMorphism_map h') (isKMorphism_map h))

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

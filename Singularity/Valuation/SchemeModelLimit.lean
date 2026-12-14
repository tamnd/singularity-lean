/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.ProperModelLimit
import Singularity.Valuation.ProperModelOfScheme

/-!
# The Zariski-Riemann space as a limit over all proper models

Proposition 4.2.5 of Volume 10 of the handbook, in the form of the book: the limit is over all proper models of `K/k` as schemes. A proper model is an integral scheme `X`, proper over `k`, with an isomorphism `e` of its function field with `K` over `k` (`SchemeModel`). The book writes `Y ≥ X` when there is a `k`-morphism `Y ⟶ X` that induces the identity of `K`, here a morphism over `Spec k` that is the identity in `K` on all stalks (`SchemeModel.IsKHom`). The inverse limit is the set of families `(x_X)_X` of points with `g (x_Y) = x_X` for every such morphism `g` (`SchemeModel.limit`).

`Singularity/Valuation/ProperModelLimit.lean` proves the proposition for the schemes of the models of Zariski and Samuel (`schemeCenterHomeomorph`), and `Singularity/Valuation/ProperModelOfScheme.lean` shows that each proper model `X` is isomorphic over `k` to such a scheme, by an isomorphism that is the identity on `K` (`exists_iso_properModel`). This file carries the comparison through.

* The centre of `V` on `X` is the only point whose local ring `V` dominates (`SchemeModel.center`). It exists and is unique since it is so on the scheme of a model of Zariski and Samuel, and the isomorphism, being the identity in `K` on stalks, preserves domination.
* A morphism `g` that is the identity in `K` on stalks sends the centre of `V` to the centre of `V`, as its maps of stalks are local (`SchemeModel.IsKHom.apply_center`). So `c(V) = (center_X V)_X` lies in the inverse limit.
* The scheme of a model `𝒜` of Zariski and Samuel is a proper model (`ProperModel.toSchemeModel`), and the morphisms `ProperModel.map` are among the transition morphisms. A family in the inverse limit over all proper models restricts to a family in the inverse limit over the schemes of the models of Zariski and Samuel, which is `c(V)` for one `V`. Its value at any `X` is then the image of the centre of `V` under the isomorphism, the centre of `V` on `X`.

So `c` is a homeomorphism from `ZR(K/k)` onto the inverse limit over all proper models (`schemeModelCenterHomeomorph`).

## Main results

* `SchemeModel`, `SchemeModel.IsKHom`, `SchemeModel.limit`: the proper models of `K/k`, the transition morphisms, and the inverse limit of the underlying spaces.
* `SchemeModel.existsUnique_dominates`, `SchemeModel.center`: a valuation of `K/k` has exactly one centre on a proper model.
* `SchemeModel.IsKHom.apply_center`: the transition morphisms send centres to centres.
* `ProperModel.isCompatible_toSpec`, `ProperModel.toSchemeModel`, `ProperModel.isKHom_map`: the scheme of a model of Zariski and Samuel is a proper model, and its morphisms are transition morphisms.
* `SchemeModel.exists_isKHom_toSchemeModel`: every proper model receives an isomorphism from the scheme of a model of Zariski and Samuel that is a transition morphism.
* `schemeModelCenterHomeomorph`: **Proposition 4.2.5**, `ZR(K/k)` is homeomorphic to the inverse limit of the underlying spaces of all proper models of `K/k`, by `V ↦ (center_X V)_X`.

## The universes

The schemes `X` lie in the universe of `k` and `K`. The schemes of the models of Zariski and Samuel are glued from the spectra of subalgebras of `K`, so they lie in the universe of `K`, and the Target T8 files, on which `exists_iso_properModel` rests, take the scheme, `k` and `K` in one universe. A proper model in a larger universe would have to be compared through universe lifts of the schemes and of the fields, which these files do not provide, so the restriction to one universe stays.

## References

* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 10, Proposition 4.2.5, and Volume 9, Proposition 12.14.5.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.Monomialization

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- **A proper model of `K/k`**: an integral scheme `X`, proper over `k`, with an isomorphism of its function field with `K` over `k`. -/
structure SchemeModel where
  /-- The scheme. -/
  X : Scheme.{u}
  [isIntegral : IsIntegral X]
  /-- The structure morphism. -/
  toSpec : X ⟶ Spec (CommRingCat.of k)
  [isProper : IsProper toSpec]
  /-- The isomorphism of the function field with `K`. -/
  e : X.functionField ≃+* K
  he : ∀ c : k, e (schemeFieldMap toSpec c) = algebraMap k K c

attribute [instance] SchemeModel.isIntegral SchemeModel.isProper

namespace SchemeModel

variable {k K}

/-- The value in `K` of an element of a stalk of a proper model: its image in the function field, then in `K`. -/
noncomputable abbrev values (M : SchemeModel k K) (x : M.X) : M.X.presheaf.stalk x →+* K :=
  T8TraceIdeal.stalkValue M.e x

/-- **The transition morphisms.** A morphism `g` from the scheme of `N` to the scheme of `M` is a morphism of the system, `N ≥ M` in the book, if it is a morphism over `Spec k` that induces the identity of `K`: its maps of stalks are the identity in `K`. -/
def IsKHom (M N : SchemeModel k K) (g : N.X ⟶ M.X) : Prop :=
  g ≫ M.toSpec = N.toSpec ∧ T8ModelSchemeData.IsKMap N.values M.values g

variable (k K) in
/-- **The inverse limit of the underlying spaces of all proper models of `K/k`**: the families `x` with `g (x N) = x M` for every transition morphism `g` from `N` to `M`. -/
def limit : Set (∀ M : SchemeModel k K, M.X) :=
  {x | ∀ ⦃M N : SchemeModel k K⦄ (g : N.X ⟶ M.X), IsKHom M N g → g (x N) = x M}

/-- Domination by `V` does not change under an isomorphism of the source ring. -/
theorem dominates_comp_ringEquiv_iff {R S : Type*} [CommRing R] [CommRing S]
    {V : ValuationSubring K} (φ : S →+* K) (σ : R ≃+* S) :
    T8BridgeProper.Dominates V (φ.comp σ.toRingHom) ↔ T8BridgeProper.Dominates V φ := by
  refine ⟨fun ⟨h₁, h₂⟩ => ⟨fun y => ?_, fun y hy => ?_⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun y => h₁ _, fun y hy => h₂ _ fun hu => hy ?_⟩⟩
  · simpa using h₁ (σ.symm y)
  · have := h₂ (σ.symm y) fun hu => hy (by simpa using hu.map σ.toRingHom)
    simpa using this
  · simpa using hu.map σ.symm.toRingHom

/-- A morphism that is the identity in `K` on stalks preserves domination: if `V` dominates the local ring of `y`, it dominates the local ring of `g y`, since the map of stalks is local. -/
theorem dominates_apply_of_isKMap {X Y : Scheme.{u}} {eX : ∀ x : X, X.presheaf.stalk x →+* K}
    {eY : ∀ y : Y, Y.presheaf.stalk y →+* K} {g : X ⟶ Y} (hg : T8ModelSchemeData.IsKMap eX eY g)
    {V : ValuationSubring K} {x : X} (hx : T8BridgeProper.Dominates V (eX x)) :
    T8BridgeProper.Dominates V (eY (g x)) := by
  refine ⟨fun y => ?_, fun y hy => ?_⟩
  · rw [← hg x y]
    exact hx.1 _
  · rw [← hg x y]
    exact hx.2 _ fun hu => hy (isUnit_of_map_unit _ _ hu)

/-- An isomorphism that is the identity in `K` on stalks reflects domination. -/
theorem dominates_of_dominates_apply_of_isKMap {X Y : Scheme.{u}}
    {eX : ∀ x : X, X.presheaf.stalk x →+* K} {eY : ∀ y : Y, Y.presheaf.stalk y →+* K}
    {g : X ⟶ Y} [IsIso g] (hg : T8ModelSchemeData.IsKMap eX eY g) {V : ValuationSubring K}
    {x : X} (hx : T8BridgeProper.Dominates V (eY (g x))) : T8BridgeProper.Dominates V (eX x) := by
  have : (eY (g x)) = (eX x).comp (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv.toRingHom :=
    RingHom.ext fun y => (hg x y).symm
  rw [this, dominates_comp_ringEquiv_iff] at hx
  exact hx

end SchemeModel

/-! ### The scheme of a model of Zariski and Samuel -/

namespace ProperModel

variable {k K}

/-- A chart of a proper model of Zariski and Samuel. -/
theorem exists_mem_charts (𝒜 : ProperModel k K) : ∃ A, A ∈ 𝒜.charts := by
  obtain ⟨A, hA, -⟩ := 𝒜.isProperModel.complete (ZariskiRiemann.top k K)
  exact ⟨A, hA⟩

open T8ModelSchemeSeparated T8ModelSchemeMaps T8ModelSchemeCenter T8ModelSchemeData in
/-- **The structure map of the scheme of a model of Zariski and Samuel is compatible with `k`**, for the isomorphism of the function field with `K` through any chart. -/
theorem isCompatible_toSpec (𝒜 : ProperModel k K) {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    T8SchemeCharts.IsCompatible 𝒜.toSpec (𝒜.functionFieldEquiv hA) := by
  intro c
  have hM := 𝒜.isProperModel.isModel
  let A' : 𝒜.charts := ⟨A, hA⟩
  have hgerm : ∀ (x : 𝒜.scheme) (s : Γ(𝒜.scheme, ⊤)),
      𝒜.functionFieldEquiv hA (𝒜.scheme.presheaf.germ ⊤ (genericPoint 𝒜.scheme) trivial s) =
        T8TraceIdeal.stalkValue (𝒜.functionFieldEquiv hA) x (𝒜.scheme.presheaf.germ ⊤ x trivial s) :=
    fun x s => (RingHom.congr_fun
      (T8TraceIdeal.stalkValue_germ (𝒜.functionFieldEquiv hA) ⊤ (x := x) trivial) s).symm
  rw [hgerm (modelChartι hM A' (zeroPrime A)), stalkValue_eq_modelValues hM A',
    ← isKMap_modelChartι hM A']
  refine (congrArg (specValues _ _)
    (Scheme.Hom.germ_stalkMap_apply (modelChartι hM A') ⊤ _ trivial _)).trans ?_
  refine (specValues_germ A _ _).trans ?_
  have h₃ : (modelChartι hM A').appTop (𝒜.toSpec.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c)) =
      (T8ModelScheme.structureMorphism A).appTop ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c) := by
    rw [← modelChartι_modelToSpec hM A', Scheme.Hom.comp_appTop]
    rfl
  refine (congrArg (fun z => (((Scheme.ΓSpecIso (CommRingCat.of A)).hom z : A) : K)) h₃).trans ?_
  have h₄ := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv c))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap k A)))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h₄
  rw [T8ModelScheme.structureMorphism, h₄]
  simp

/-- **The scheme of a model of Zariski and Samuel is a proper model of `K/k`.** The isomorphism of its function field with `K` comes from any chart. -/
noncomputable def toSchemeModel (𝒜 : ProperModel k K) : SchemeModel k K where
  X := 𝒜.scheme
  toSpec := 𝒜.toSpec
  e := 𝒜.functionFieldEquiv 𝒜.exists_mem_charts.choose_spec
  he := 𝒜.isCompatible_toSpec _

/-- The values in `K` of the stalks of the scheme of a model of Zariski and Samuel, as a proper model, are those of the gluing of Target T8. -/
theorem toSchemeModel_values (𝒜 : ProperModel k K) :
    𝒜.toSchemeModel.values = T8ModelSchemeMaps.modelValues 𝒜.isProperModel.isModel :=
  T8ModelSchemeCenter.stalkValue_modelFunctionFieldEquiv _ _

/-- For `𝒜 ≤ ℬ`, the morphism of the schemes is a transition morphism of the proper models. -/
theorem isKHom_map {𝒜 ℬ : ProperModel k K} (h : 𝒜 ≤ ℬ) :
    SchemeModel.IsKHom 𝒜.toSchemeModel ℬ.toSchemeModel (map h) := by
  refine ⟨map_toSpec h, ?_⟩
  rw [toSchemeModel_values, toSchemeModel_values]
  exact isKMorphism_map h

/-- `V` dominates the local ring of a point of the scheme of `𝒜` exactly at the centre of `V`. -/
theorem toSchemeModel_dominates_iff (𝒜 : ProperModel k K) (V : ZariskiRiemann k K)
    (x : 𝒜.toSchemeModel.X) :
    T8BridgeProper.Dominates V.toValuationSubring (𝒜.toSchemeModel.values x) ↔ x = 𝒜.center V :=
  𝒜.dominates_iff_eq_center 𝒜.exists_mem_charts.choose_spec V x

end ProperModel

namespace SchemeModel

variable {k K}

/-- **Every proper model receives a transition isomorphism from the scheme of a model of Zariski and Samuel.** This is `exists_iso_properModel`. -/
theorem exists_isKHom_toSchemeModel (M : SchemeModel k K) :
    ∃ (𝒜 : ProperModel k K) (φ : 𝒜.toSchemeModel.X ⟶ M.X), IsIso φ ∧
      IsKHom M 𝒜.toSchemeModel φ := by
  obtain ⟨𝒜, φ, hφ, -, h⟩ := exists_iso_properModel M.toSpec M.e M.he
  obtain ⟨A, hA⟩ := 𝒜.exists_mem_charts
  refine ⟨𝒜, φ.hom, ⟨φ.inv, φ.hom_inv_id, φ.inv_hom_id⟩, hφ, ?_⟩
  have h' := (h A hA).2
  change T8ModelSchemeData.IsKMap (T8TraceIdeal.stalkValue (𝒜.functionFieldEquiv _)) _ _
  rwa [𝒜.functionFieldEquiv_eq _ hA]

/-- **A valuation of `K/k` has exactly one centre on a proper model**: one point whose local ring it dominates. -/
theorem existsUnique_dominates (M : SchemeModel k K) (V : ZariskiRiemann k K) :
    ∃! x : M.X, T8BridgeProper.Dominates V.toValuationSubring (M.values x) := by
  obtain ⟨𝒜, φ, _, -, hφ⟩ := M.exists_isKHom_toSchemeModel
  refine ⟨φ (𝒜.center V), dominates_apply_of_isKMap hφ
    ((𝒜.toSchemeModel_dominates_iff V _).2 rfl), fun x hx => ?_⟩
  have hx' : φ (inv φ x) = x := by
    rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
    rfl
  rw [← hx'] at hx ⊢
  rw [(𝒜.toSchemeModel_dominates_iff V _).1 (dominates_of_dominates_apply_of_isKMap hφ hx)]

/-- **The centre of `V` on a proper model**: the point whose local ring `V` dominates. -/
noncomputable def center (M : SchemeModel k K) (V : ZariskiRiemann k K) : M.X :=
  (M.existsUnique_dominates V).exists.choose

/-- `V` dominates the local ring of its centre. -/
theorem dominates_center (M : SchemeModel k K) (V : ZariskiRiemann k K) :
    T8BridgeProper.Dominates V.toValuationSubring (M.values (M.center V)) :=
  (M.existsUnique_dominates V).exists.choose_spec

/-- A point whose local ring `V` dominates is the centre of `V`. -/
theorem eq_center (M : SchemeModel k K) {V : ZariskiRiemann k K} {x : M.X}
    (hx : T8BridgeProper.Dominates V.toValuationSubring (M.values x)) : x = M.center V :=
  (M.existsUnique_dominates V).unique hx (M.dominates_center V)

/-- **The transition morphisms send centres to centres.** -/
theorem IsKHom.apply_center {M N : SchemeModel k K} {g : N.X ⟶ M.X} (hg : IsKHom M N g)
    (V : ZariskiRiemann k K) : g (N.center V) = M.center V :=
  M.eq_center (dominates_apply_of_isKMap hg.2 (N.dominates_center V))

/-- On the scheme of a model of Zariski and Samuel, the centre is the centre of `ProperModel.center`. -/
theorem _root_.Singularity.Monomialization.ProperModel.toSchemeModel_center (𝒜 : ProperModel k K)
    (V : ZariskiRiemann k K) : 𝒜.toSchemeModel.center V = 𝒜.center V :=
  (𝒜.toSchemeModel_dominates_iff V _).1 (𝒜.toSchemeModel.dominates_center V)

/-- The family of the centres of `V` lies in the inverse limit. -/
theorem center_mem_limit (V : ZariskiRiemann k K) : (fun M : SchemeModel k K => M.center V) ∈ limit k K :=
  fun _ _ _ hg => hg.apply_center V

/-- The map `V ↦ center_X V` is continuous on `ZR(K/k)`, for a function field `K/k`: it is the map `V ↦ 𝒜.center V`, followed by the isomorphism. -/
theorem continuous_center (hK : IsFunctionField k K) (M : SchemeModel k K) :
    Continuous fun V : ZariskiRiemann k K => M.center V := by
  obtain ⟨𝒜, φ, -, hφ⟩ := M.exists_isKHom_toSchemeModel
  have hc : Continuous fun V : ZariskiRiemann k K => 𝒜.center V := by
    refine ((continuous_apply 𝒜).comp
      (continuous_subtype_val.comp (schemeCenterHomeomorph hK).continuous)).congr fun V => ?_
    simp only [Function.comp_apply, coe_schemeCenterHomeomorph_apply]
  refine (φ.continuous.comp hc).congr fun V => ?_
  change φ (𝒜.center V) = M.center V
  rw [← 𝒜.toSchemeModel_center, hφ.apply_center]

end SchemeModel

/-- The family of the points on the schemes of the models of Zariski and Samuel of a family in the inverse limit over all proper models lies in the inverse limit over the schemes of the models of Zariski and Samuel. -/
theorem restrict_mem_schemeLimit {x : ∀ M : SchemeModel k K, M.X} (hx : x ∈ SchemeModel.limit k K) :
    (fun 𝒜 : ProperModel k K => (x 𝒜.toSchemeModel : 𝒜.scheme)) ∈ schemeLimit k K :=
  fun _ _ h => hx _ (ProperModel.isKHom_map h)

variable {k K} in
/-- **Proposition 4.2.5.** For a function field `K/k`, the map `c : V ↦ (center_X V)_X` is a homeomorphism from `ZR(K/k)` onto the inverse limit of the underlying spaces of all proper models `X` of `K/k`, with the `k`-morphisms that induce the identity of `K` as transition maps. -/
noncomputable def schemeModelCenterHomeomorph (hK : IsFunctionField k K) :
    ZariskiRiemann k K ≃ₜ SchemeModel.limit k K where
  toFun V := ⟨fun M => M.center V, SchemeModel.center_mem_limit V⟩
  invFun x := (schemeCenterHomeomorph hK).symm ⟨_, restrict_mem_schemeLimit k K x.2⟩
  left_inv V := by
    refine (schemeCenterHomeomorph hK).symm_apply_eq.2 (Subtype.ext (funext fun 𝒜 => ?_))
    rw [coe_schemeCenterHomeomorph_apply]
    exact 𝒜.toSchemeModel_center V
  right_inv x := by
    set V := (schemeCenterHomeomorph hK).symm ⟨_, restrict_mem_schemeLimit k K x.2⟩
    have hV : ∀ 𝒜 : ProperModel k K, 𝒜.center V = x.1 𝒜.toSchemeModel := fun 𝒜 => by
      have h := congrArg (fun y : schemeLimit k K => y.1 𝒜)
        ((schemeCenterHomeomorph hK).apply_symm_apply ⟨_, restrict_mem_schemeLimit k K x.2⟩)
      simpa only [coe_schemeCenterHomeomorph_apply] using h
    refine Subtype.ext (funext fun M => ?_)
    obtain ⟨𝒜, φ, -, hφ⟩ := M.exists_isKHom_toSchemeModel
    change M.center V = x.1 M
    rw [← hφ.apply_center, 𝒜.toSchemeModel_center, hV, x.2 φ hφ]
  continuous_toFun := (continuous_pi fun M => SchemeModel.continuous_center hK M).subtype_mk _
  continuous_invFun := (schemeCenterHomeomorph hK).symm.continuous.comp
    ((continuous_pi fun 𝒜 => (continuous_apply 𝒜.toSchemeModel).comp continuous_subtype_val).subtype_mk _)

/-- The homeomorphism `schemeModelCenterHomeomorph` sends `V` to the family of its centres. -/
@[simp]
theorem coe_schemeModelCenterHomeomorph_apply (hK : IsFunctionField k K) (V : ZariskiRiemann k K) :
    (schemeModelCenterHomeomorph hK V : ∀ M : SchemeModel k K, M.X) = fun M => M.center V :=
  rfl

end Singularity.Monomialization

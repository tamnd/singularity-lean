/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.ProperModelScheme
import Singularity.Monomialization.Valuation.SchemeModel
import Singularity.Valuation.T8SchemeCharts

/-!
# A proper scheme over `k` is the scheme of a proper model

Let `X` be an integral scheme, proper over `k`, whose function field is identified with `K` over `k`. The file `Singularity/Monomialization/Valuation/SchemeModel.lean` shows that the images in `K` of the rings of sections of finitely many affine open sets that cover `X` are the charts of a proper model `𝒜` of Zariski and Samuel (`Singularity.Monomialization.exists_properModel_of_isProper`). This file shows that `X` is isomorphic over `k` to the scheme of this model (`Singularity.Monomialization.ProperModel.scheme`). This is the converse of `Singularity/Valuation/ProperModelScheme.lean`: every proper scheme model of `K/k` arises from a proper model of Zariski and Samuel.

The map from the scheme of `𝒜` to `X` is glued from the maps `Spec A ⟶ Spec Γ(X, U) ⟶ X`, where the chart `A` is the image of `Γ(X, U)` in `K`. These maps and the local rings of their points come from `Singularity/Valuation/T8SchemeCharts.lean`, the Target T8 work that turns a variety into a Zariski model. Two of these maps agree on the overlap `Spec (A ⊔ B)` of two charts, since both restrict to the map `Spec K ⟶ X` of the generic point, `X` is separated and `Spec (A ⊔ B)` is reduced. The local ring of a point of the scheme of `𝒜` is the image in `K` of the stalk of `X` at its image, so the map is injective, and on each chart it is an open immersion. It is proper, since the scheme of `𝒜` is proper over `k` and `X` is separated over `k`, so its image is open and closed in the irreducible space `X`, and the map is surjective.

## Main results

* `fractionSpec`, `ext_of_fractionSpec`: the map `Spec K ⟶ Spec C` of a subalgebra `C` of `K` is dominant, so two maps from `Spec C` to a separated scheme that agree on `Spec K` are equal.
* `isCompatible_of_schemeFieldMap`, `sectionChart_eq_chart`: the conditions and the charts of `Singularity/Monomialization/Valuation/SchemeModel.lean` are those of `Singularity/Valuation/T8SchemeCharts.lean`.
* `chartMap`, `fractionSpec_chartMap`, `chartMap_comp`, `stalkSubalgebra_chartMap`: for a subalgebra `A` of `K` that is the chart of a nonempty affine open set `U`, the open immersion `Spec A ⟶ X`. It restricts to the map of the generic point on `Spec K`, it lies over `k`, and the local ring in `K` of the image of a prime `P` of `A` is `A_P`.
* `ProperModel.schemeHom`, `ProperModel.chartι_schemeHom`, `ProperModel.schemeHom_comp`: if every chart of a proper model `𝒜` is the chart of a nonempty affine open set of `X`, the map of the scheme of `𝒜` to `X` over `k` glued from these open immersions.
* `ProperModel.localRing_eq_stalkSubalgebra`, `ProperModel.schemeHom_injective`, `ProperModel.schemeHom_surjective`, `ProperModel.isIso_schemeHom`, `ProperModel.schemeIso`: the local ring of a point of the scheme of `𝒜` is the local ring of its image in `X`, and the map is an isomorphism.
* `exists_iso_properModel`: **a proper integral scheme over `k` with function field `K` is isomorphic over `k` to the scheme of a proper model of Zariski and Samuel**, and the isomorphism preserves the local rings in `K` and is the identity on `K`.
* `genericMap_eq_of_eq`, `isKMap_of_genericMap_comp`: a map of integral schemes whose composite with the map `Spec K ⟶ W` of the generic point is the map `Spec K ⟶ X` of the generic point is the identity on `K`, in the form `T8ModelSchemeData.IsKMap` of the Target T8 files.
* `ProperModel.fractionSpec_chartι`, `ProperModel.genericMap_schemeHom`, `ProperModel.isKMap_schemeHom`: the map of the scheme of `𝒜` to `X` is the identity on `K`.

## The choices

The Target T8 files take the universe of `k` and `K` to be the universe of the scheme, so this file takes `X`, `k` and `K` in one universe `u`. The map of the scheme of `𝒜` to `X` uses, for each chart `A` of `𝒜`, an affine open set `U` with chart `A`, chosen by `Classical.choose`. Two choices give the same map, by `ext_of_fractionSpec`, but we do not state this.

The Target T8 files import modules of the archive, so this file is not part of the main line, and the files of `Singularity/Monomialization` cannot import it.

## The identity on `K`

Proposition 4.2.5 compares models by `k`-morphisms that induce the identity of `K`. The isomorphism is the identity on `K`: its composite with the map `Spec K ⟶ Scheme 𝒜` of the generic point, through the identification of the function field of the scheme of `𝒜` with `K`, is the map `Spec K ⟶ X` of the generic point through `e` (`ProperModel.genericMap_schemeHom`). Equivalently, it maps the generic point to the generic point, and the map of function fields commutes with the identifications with `K` (`ProperModel.isKMap_schemeHom`).

## References

* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 10, Proposition 4.2.5, and Volume 9, Proposition 12.14.5.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Singularity.Monomialization

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The generic point of a chart -/

section FractionSpec

variable (C : Subalgebra k K)

/-- The map `Spec K ⟶ Spec C` of the inclusion of a subalgebra `C` in `K`. When `K` is the fraction field of `C`, it is the generic point of `Spec C`. -/
noncomputable def fractionSpec : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of C) :=
  Spec.map (CommRingCat.ofHom (algebraMap C K))

/-- The map `Spec K ⟶ Spec C` is dominant: the inclusion of `C` in `K` is injective. -/
instance isDominant_fractionSpec : IsDominant (fractionSpec C) := by
  have h : RingHom.ker (algebraMap C K) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective
  constructor
  change DenseRange (PrimeSpectrum.comap (algebraMap C K))
  refine (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 ?_
  rw [h]
  exact bot_le

/-- **Two maps that agree on the generic point.** Two maps from `Spec C` to a separated scheme that agree on `Spec K` are equal, since `Spec C` is reduced and `Spec K ⟶ Spec C` is dominant. -/
theorem ext_of_fractionSpec {Y : Scheme.{u}} [Y.IsSeparated] {g₁ g₂ : Spec (CommRingCat.of C) ⟶ Y}
    (h : fractionSpec C ≫ g₁ = fractionSpec C ≫ g₂) : g₁ = g₂ :=
  ext_of_isDominant_of_isSeparated (terminal.from Y) (terminal.hom_ext _ _) _ h

/-- For `A ⊆ C`, the map `Spec K ⟶ Spec C ⟶ Spec A` is the map `Spec K ⟶ Spec A`. -/
@[reassoc]
theorem fractionSpec_incl {A : Subalgebra k K} (h : A ≤ C) :
    fractionSpec C ≫ Spec.map (T8ModelSchemeGlue.incl h) = fractionSpec A := by
  rw [fractionSpec, fractionSpec, T8ModelSchemeGlue.incl, ← Spec.map_comp]
  rfl

end FractionSpec

/-! ### The charts of a scheme -/

section Chart

open T8SchemeCharts

variable {X : Scheme.{u}} [IsIntegral X]

omit [IsIntegral X] in
/-- A scheme that is separated over `k` is separated. -/
theorem isSeparated_scheme_of_isSeparated (f : X ⟶ Spec (CommRingCat.of k)) [IsSeparated f] :
    X.IsSeparated :=
  ⟨by rw [← terminal.comp_from f]; infer_instance⟩

/-- The condition on `e` of `Singularity/Monomialization/Valuation/SchemeModel.lean` is the condition `IsCompatible f e` of Target T8. -/
theorem isCompatible_of_schemeFieldMap {f : X ⟶ Spec (CommRingCat.of k)} {e : X.functionField ≃+* K}
    (he : ∀ c : k, e (schemeFieldMap f c) = algebraMap k K c) : IsCompatible f e :=
  he

/-- The chart of an open set in `Singularity/Monomialization/Valuation/SchemeModel.lean` is the chart of Target T8. -/
theorem sectionChart_eq_chart (f : X ⟶ Spec (CommRingCat.of k)) (e : X.functionField ≃+* K)
    (he : ∀ c : k, e (schemeFieldMap f c) = algebraMap k K c) {U : X.Opens}
    (hη : genericPoint X ∈ U) [Nonempty U] : sectionChart f e he U hη = chart k e U := by
  refine SetLike.coe_injective ?_
  rw [coe_chart (isCompatible_of_schemeFieldMap he) U]
  ext z
  exact mem_sectionChart f e he

variable {f : X ⟶ Spec (CommRingCat.of k)} {e : X.functionField ≃+* K} (hk : IsCompatible f e)

/-- **The open immersion of a chart.** If a subalgebra `A` of `K` is the chart of a nonempty affine open set `U`, the open immersion `Spec A ⟶ X` of the chart. -/
noncomputable def chartMap {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] {A : Subalgebra k K}
    (hA : chart k e U = A) : Spec (CommRingCat.of A) ⟶ X :=
  Spec.map (Subalgebra.equivOfEq _ _ hA).toRingEquiv.toCommRingCatIso.hom ≫ chartι hk hU

instance isOpenImmersion_chartMap {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    {A : Subalgebra k K} (hA : chart k e U = A) : IsOpenImmersion (chartMap hk hU hA) := by
  unfold chartMap
  infer_instance

/-- **The generic point of a chart.** On `Spec K`, the map `Spec A ⟶ X` of a chart is the map of the generic point. -/
theorem fractionSpec_chartMap {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    {A : Subalgebra k K} (hA : chart k e U = A) :
    fractionSpec A ≫ chartMap hk hU hA = genericMap e := by
  rw [chartMap, fractionSpec, ← Category.assoc, ← Spec.map_comp, ← spec_val_chartι hk hU]
  have h : (Subalgebra.equivOfEq _ _ hA).toRingEquiv.toCommRingCatIso.hom ≫
      CommRingCat.ofHom (algebraMap A K) = CommRingCat.ofHom (chart k e U).val.toRingHom := by
    ext
    rfl
  rw [h]

/-- **A chart lies over `k`.** The map `Spec A ⟶ X ⟶ Spec k` of a chart is the map `Spec A ⟶ Spec k`. -/
theorem chartMap_comp {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    {A : Subalgebra k K} (hA : chart k e U = A) :
    chartMap hk hU hA ≫ f = T8ModelScheme.structureMorphism A := by
  refine ext_of_fractionSpec A ?_
  rw [reassoc_of% fractionSpec_chartMap, genericMap_comp hk, T8ModelScheme.structureMorphism,
    fractionSpec, ← Spec.map_comp]
  have h : CommRingCat.ofHom (algebraMap k A) ≫ CommRingCat.ofHom (algebraMap A K) =
      CommRingCat.ofHom (algebraMap k K) := by
    ext
    rfl
  rw [h]

/-- **The stalks on a chart.** The local ring in `K` of the image of a prime `P` of the chart `A` is the localization `A_P`. -/
theorem stalkSubalgebra_chartMap {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U]
    {A : Subalgebra k K} (hA : chart k e U = A) (P : Spec (CommRingCat.of A)) :
    stalkSubalgebra k e (chartMap hk hU hA P) =
      T8ModelGlue.localSubalgebra A (T8ModelSchemeGlue.prime P) := by
  subst hA
  rw [chartMap, Scheme.Hom.comp_apply]
  exact (stalkSubalgebra_chartι hk hU _).trans
    (congrArg _ (PrimeSpectrum.ext (Ideal.ext fun _ => Iff.rfl)))

end Chart

/-! ### Maps that are the identity on `K` -/

section KMap

open T8SchemeCharts T8TraceIdeal

/-- The map `Spec K ⟶ W` of the generic point goes through the stalk at any point `x` equal to the generic point, with the values in `K` of this stalk. -/
theorem genericMap_eq_of_eq {W : Scheme.{u}} [IsIntegral W] (eW : W.functionField ≃+* K) {x : W}
    (h : genericPoint W = x) :
    genericMap eW = Spec.map (CommRingCat.ofHom (stalkValue eW x)) ≫ W.fromSpecStalk x := by
  subst h
  rw [genericMap]
  congr 2
  ext z
  exact (T8BridgeScheme.stalkValue_genericPoint eW z).symm

/-- **A map that is the identity on `K` at the generic point is a `K`-map.** Let `σ : W ⟶ X` be a map of integral schemes, with isomorphisms `eW` and `e` of their function fields with `K`. If `σ` takes the map `Spec K ⟶ W` of the generic point of `W` to the map `Spec K ⟶ X` of the generic point of `X`, then `σ` is the identity in `K` on all stalks. -/
theorem isKMap_of_genericMap_comp {W X : Scheme.{u}} [IsIntegral W] [IsIntegral X]
    (eW : W.functionField ≃+* K) (e : X.functionField ≃+* K) (σ : W ⟶ X)
    (h : genericMap eW ≫ σ = genericMap e) :
    T8ModelSchemeData.IsKMap (stalkValue eW) (stalkValue e) σ := by
  have hW : IsLocalHom (σ.stalkMap (genericPoint W) ≫ CommRingCat.ofHom eW.toRingHom).hom := by
    refine ⟨fun a ha => ?_⟩
    have h₀ : IsUnit ((σ.stalkMap (genericPoint W)).hom a) :=
      (MulEquiv.isUnit_map eW.toMulEquiv).1 ha
    exact IsLocalHom.map_nonunit (f := (σ.stalkMap (genericPoint W)).hom) a h₀
  have hX : IsLocalHom (CommRingCat.ofHom e.toRingHom).hom :=
    ⟨fun a ha => (MulEquiv.isUnit_map e.toMulEquiv).1 ha⟩
  have h₁ : genericMap eW ≫ σ = (SpecToEquivOfLocalRing X (CommRingCat.of K)).symm
      ⟨σ (genericPoint W), σ.stalkMap (genericPoint W) ≫ CommRingCat.ofHom eW.toRingHom, hW⟩ := by
    rw [SpecToEquivOfLocalRing_symm_apply, genericMap, Category.assoc,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk σ, ← Category.assoc, ← Spec.map_comp]
    rfl
  have h₂ : genericMap e = (SpecToEquivOfLocalRing X (CommRingCat.of K)).symm
      ⟨genericPoint X, CommRingCat.ofHom e.toRingHom, hX⟩ := by
    rw [SpecToEquivOfLocalRing_symm_apply, genericMap]
    rfl
  obtain ⟨hx, hf⟩ := SpecToEquivOfLocalRing_eq_iff.1
    ((SpecToEquivOfLocalRing X (CommRingCat.of K)).symm.injective (h₁.symm.trans (h.trans h₂)))
  have hx' : σ (genericPoint W) = genericPoint X := hx
  refine T8BridgeScheme.isKMap_of_genericPoint eW e σ fun y => ?_
  have hy := congrArg (fun φ => φ.hom y) hf
  dsimp only at hy
  rw [T8BridgeScheme.stalkValue_genericPoint, ← T8ModelSchemeCenter.values_stalkCongr (stalkValue e) hx' y,
    T8BridgeScheme.stalkValue_genericPoint]
  exact hy

/-- **The generic point of the scheme of a proper model.** The map `Spec K ⟶ Spec A ⟶ 𝒜.scheme` of a chart `A` is the map of the generic point of the scheme of `𝒜`, through the isomorphism `𝒜.functionFieldEquiv hA` of its function field with `K`. -/
theorem ProperModel.fractionSpec_chartι (𝒜 : ProperModel k K) {A : Subalgebra k K}
    (hA : A ∈ 𝒜.charts) : fractionSpec A ≫ 𝒜.chartι hA = genericMap (𝒜.functionFieldEquiv hA) := by
  have hgen : genericPoint 𝒜.scheme = 𝒜.chartι hA (T8ModelSchemeSeparated.zeroPrime A) :=
    T8ModelSchemeSeparated.genericPoint_modelScheme _ ⟨A, hA⟩
  have h₁ : stalkValue (𝒜.functionFieldEquiv hA) (𝒜.chartι hA (T8ModelSchemeSeparated.zeroPrime A)) =
      (T8ModelSchemeData.specValues A (T8ModelSchemeSeparated.zeroPrime A)).comp
        ((𝒜.chartι hA).stalkMap (T8ModelSchemeSeparated.zeroPrime A)).hom :=
    RingHom.ext fun y =>
      (RingHom.congr_fun (T8ModelSchemeCenter.stalkValue_eq_modelValues _ _ _) y).trans
        (T8ModelSchemeMaps.isKMap_modelChartι _ ⟨A, hA⟩ _ y).symm
  rw [genericMap_eq_of_eq _ hgen, h₁, CommRingCat.ofHom_comp, CommRingCat.ofHom_hom, Spec.map_comp,
    Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc]
  congr 1
  rw [Spec.fromSpecStalk_eq, ← Spec.map_comp, fractionSpec]
  congr 1
  ext a
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  rw [T8ModelSchemeData.specValues_germ]
  simp

end KMap

/-! ### The isomorphism with the scheme of a proper model -/

namespace ProperModel

open T8SchemeCharts

variable {X : Scheme.{u}} [IsIntegral X] {f : X ⟶ Spec (CommRingCat.of k)}
  {e : X.functionField ≃+* K} (hk : IsCompatible f e) (𝒜 : ProperModel k K)
  (h𝒜 : ∀ A ∈ 𝒜.charts, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U), chart k e U = A)

/-- The open immersion `Spec A ⟶ X` of a chart `A` of `𝒜`, through a nonempty affine open set of `X` whose chart is `A`. -/
noncomputable def modelChartMap {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    Spec (CommRingCat.of A) ⟶ X :=
  have := (h𝒜 A hA).choose_spec.choose_spec.choose
  chartMap hk (h𝒜 A hA).choose_spec.choose (h𝒜 A hA).choose_spec.choose_spec.choose_spec

instance isOpenImmersion_modelChartMap {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    IsOpenImmersion (modelChartMap hk 𝒜 h𝒜 hA) := by
  unfold modelChartMap
  infer_instance

theorem fractionSpec_modelChartMap {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    fractionSpec A ≫ modelChartMap hk 𝒜 h𝒜 hA = genericMap e := by
  unfold modelChartMap
  have := (h𝒜 A hA).choose_spec.choose_spec.choose
  exact fractionSpec_chartMap hk _ _

theorem modelChartMap_comp {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    modelChartMap hk 𝒜 h𝒜 hA ≫ f = T8ModelScheme.structureMorphism A := by
  unfold modelChartMap
  have := (h𝒜 A hA).choose_spec.choose_spec.choose
  exact chartMap_comp hk _ _

theorem stalkSubalgebra_modelChartMap {A : Subalgebra k K} (hA : A ∈ 𝒜.charts)
    (P : Spec (CommRingCat.of A)) :
    stalkSubalgebra k e (modelChartMap hk 𝒜 h𝒜 hA P) =
      T8ModelGlue.localSubalgebra A (T8ModelSchemeGlue.prime P) := by
  unfold modelChartMap
  have := (h𝒜 A hA).choose_spec.choose_spec.choose
  exact stalkSubalgebra_chartMap hk _ _ P

/-- The maps of two charts agree on their overlap `Spec (A ⊔ B)`. Both restrict to the map of the generic point on `Spec K`. -/
theorem modelChartMap_pullback_condition [IsSeparated f]
    (A B : (𝒜.charts : Set (Subalgebra k K))) :
    pullback.fst (T8ModelSchemeData.modelChartι 𝒜.isProperModel.isModel A)
        (T8ModelSchemeData.modelChartι 𝒜.isProperModel.isModel B) ≫
        modelChartMap hk 𝒜 h𝒜 A.2 =
      pullback.snd (T8ModelSchemeData.modelChartι 𝒜.isProperModel.isModel A)
        (T8ModelSchemeData.modelChartι 𝒜.isProperModel.isModel B) ≫
        modelChartMap hk 𝒜 h𝒜 B.2 := by
  have := isSeparated_scheme_of_isSeparated f
  rw [← cancel_epi
      (T8ModelSchemeSeparated.modelChartPullbackIso 𝒜.isProperModel.isModel A B).hom,
    T8ModelSchemeSeparated.modelChartPullbackIso_hom_fst_assoc,
    T8ModelSchemeSeparated.modelChartPullbackIso_hom_snd_assoc]
  refine ext_of_fractionSpec _ ?_
  rw [fractionSpec_incl_assoc, fractionSpec_incl_assoc, fractionSpec_modelChartMap,
    fractionSpec_modelChartMap]

/-- **The map of the scheme of a proper model to `X`.** If every chart of `𝒜` is the chart of a nonempty affine open set of `X`, the map glued from the open immersions of the charts. -/
noncomputable def schemeHom [IsSeparated f] : 𝒜.scheme ⟶ X :=
  (T8ModelSchemeData.modelOpenCover 𝒜.isProperModel.isModel).glueMorphisms
    (fun A : (𝒜.charts : Set (Subalgebra k K)) => modelChartMap hk 𝒜 h𝒜 A.2)
    (modelChartMap_pullback_condition hk 𝒜 h𝒜)

/-- On the chart `Spec A`, the map of the scheme of `𝒜` to `X` is the open immersion of the chart. -/
@[reassoc]
theorem chartι_schemeHom [IsSeparated f] {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    𝒜.chartι hA ≫ 𝒜.schemeHom hk h𝒜 = modelChartMap hk 𝒜 h𝒜 hA :=
  (T8ModelSchemeData.modelOpenCover 𝒜.isProperModel.isModel).ι_glueMorphisms _ _
    (⟨A, hA⟩ : (𝒜.charts : Set (Subalgebra k K)))

/-- **The map lies over `k`.** -/
theorem schemeHom_comp [IsSeparated f] : 𝒜.schemeHom hk h𝒜 ≫ f = 𝒜.toSpec := by
  refine (T8ModelSchemeData.modelOpenCover 𝒜.isProperModel.isModel).hom_ext _ _ ?_
  rintro ⟨A, hA⟩
  change 𝒜.chartι hA ≫ 𝒜.schemeHom hk h𝒜 ≫ f = 𝒜.chartι hA ≫ 𝒜.toSpec
  rw [chartι_schemeHom_assoc, modelChartMap_comp, chartι_toSpec]

/-- **The local rings.** The local ring in `K` of a point of the scheme of `𝒜` is the local ring in `K` of its image in `X`. -/
theorem localRing_eq_stalkSubalgebra [IsSeparated f] (x : 𝒜.scheme) :
    𝒜.localRing x = stalkSubalgebra k e (𝒜.schemeHom hk h𝒜 x) := by
  obtain ⟨A, hA, P, rfl⟩ := 𝒜.exists_chartι_eq x
  rw [𝒜.localRing_chartι hA P, ← Scheme.Hom.comp_apply, chartι_schemeHom,
    stalkSubalgebra_modelChartMap]

/-- The map of the scheme of `𝒜` to `X` is injective: a point of the scheme of `𝒜` is determined by its local ring. -/
theorem schemeHom_injective [IsSeparated f] : Function.Injective (𝒜.schemeHom hk h𝒜) :=
  fun x y h => 𝒜.localRing_injective (by
    rw [localRing_eq_stalkSubalgebra hk 𝒜 h𝒜, localRing_eq_stalkSubalgebra hk 𝒜 h𝒜, h])

/-- The map of the scheme of `𝒜` to `X` is an open immersion: it is injective, and an open immersion on each chart. -/
instance isOpenImmersion_schemeHom [IsSeparated f] : IsOpenImmersion (𝒜.schemeHom hk h𝒜) := by
  refine T8ModelSchemeMaps.isOpenImmersion_of_injective_of_local _
    (schemeHom_injective hk 𝒜 h𝒜) fun x => ?_
  obtain ⟨A, hA, P, rfl⟩ := 𝒜.exists_chartι_eq x
  refine ⟨_, 𝒜.chartι hA, inferInstance, P, rfl, ?_⟩
  rw [chartι_schemeHom]
  infer_instance

/-- The map of the scheme of `𝒜` to `X` is proper, since the scheme of `𝒜` is proper over `k` and `X` is separated over `k`. -/
instance isProper_schemeHom [IsSeparated f] : IsProper (𝒜.schemeHom hk h𝒜) := by
  have : IsProper (𝒜.schemeHom hk h𝒜 ≫ f) := by
    rw [schemeHom_comp]
    infer_instance
  exact IsProper.of_comp _ f

/-- The map of the scheme of `𝒜` to `X` is surjective: its image is open and closed, and not empty, in the irreducible space `X`. -/
theorem schemeHom_surjective [IsSeparated f] : Function.Surjective (𝒜.schemeHom hk h𝒜) := by
  have hc : IsClosed (Set.range (𝒜.schemeHom hk h𝒜)) :=
    (Scheme.Hom.isClosedMap _).isClosed_range
  have ho : IsOpen (Set.range (𝒜.schemeHom hk h𝒜)) :=
    (Scheme.Hom.isOpenEmbedding _).isOpen_range
  exact Set.range_eq_univ.1
    ((isClopen_iff.1 ⟨hc, ho⟩).resolve_left (Set.range_nonempty _).ne_empty)

/-- **The map of the scheme of `𝒜` to `X` is an isomorphism.** -/
instance isIso_schemeHom [IsSeparated f] : IsIso (𝒜.schemeHom hk h𝒜) :=
  (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨inferInstance, ⟨schemeHom_surjective hk 𝒜 h𝒜⟩⟩

/-- **The isomorphism of the scheme of `𝒜` with `X`.** -/
noncomputable def schemeIso [IsSeparated f] : 𝒜.scheme ≅ X :=
  asIso (𝒜.schemeHom hk h𝒜)

/-- The isomorphism of the scheme of `𝒜` with `X` lies over `k`. -/
theorem schemeIso_hom_comp [IsSeparated f] : (𝒜.schemeIso hk h𝒜).hom ≫ f = 𝒜.toSpec :=
  schemeHom_comp hk 𝒜 h𝒜

/-- **The map is the identity on `K`.** It takes the map `Spec K ⟶ 𝒜.scheme` of the generic point, through the isomorphism `𝒜.functionFieldEquiv hA` of the function field of the scheme of `𝒜` with `K`, to the map `Spec K ⟶ X` of the generic point, through `e`. -/
theorem genericMap_schemeHom [IsSeparated f] {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    genericMap (𝒜.functionFieldEquiv hA) ≫ 𝒜.schemeHom hk h𝒜 = genericMap e := by
  rw [← 𝒜.fractionSpec_chartι hA, Category.assoc, chartι_schemeHom, fractionSpec_modelChartMap]

/-- **The map is a `K`-map.** It is the identity in `K` on all stalks, for the values through `𝒜.functionFieldEquiv hA` and through `e`. -/
theorem isKMap_schemeHom [IsSeparated f] {A : Subalgebra k K} (hA : A ∈ 𝒜.charts) :
    T8ModelSchemeData.IsKMap (T8TraceIdeal.stalkValue (𝒜.functionFieldEquiv hA))
      (T8TraceIdeal.stalkValue e) (𝒜.schemeHom hk h𝒜) :=
  isKMap_of_genericMap_comp _ _ _ (genericMap_schemeHom hk 𝒜 h𝒜 hA)

end ProperModel

/-! ### Every proper scheme comes from a proper model -/

section Exists

variable {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of k))
  (e : X.functionField ≃+* K) (he : ∀ c : k, e (schemeFieldMap f c) = algebraMap k K c)

include he in
/-- **A proper scheme over `k` is the scheme of a proper model.** Let `X` be an integral scheme, proper over `k`, with function field identified with `K` over `k`. Then there are a proper model `𝒜` of Zariski and Samuel and an isomorphism of its scheme with `X` over `k`, and the local ring in `K` of each point of the scheme of `𝒜` is the local ring in `K` of its image. -/
theorem exists_iso_properModel [IsProper f] :
    ∃ (𝒜 : ProperModel k K) (φ : 𝒜.scheme ≅ X), φ.hom ≫ f = 𝒜.toSpec ∧
      (∀ x : 𝒜.scheme, 𝒜.localRing x = T8SchemeCharts.stalkSubalgebra k e (φ.hom x)) ∧
      ∀ (A : Subalgebra k K) (hA : A ∈ 𝒜.charts),
        T8SchemeCharts.genericMap (𝒜.functionFieldEquiv hA) ≫ φ.hom = T8SchemeCharts.genericMap e ∧
        T8ModelSchemeData.IsKMap (T8TraceIdeal.stalkValue (𝒜.functionFieldEquiv hA))
          (T8TraceIdeal.stalkValue e) φ.hom := by
  obtain ⟨𝒜, t, -, h𝒜⟩ := exists_properModel_of_isProper f e he
  have hk := isCompatible_of_schemeFieldMap he
  have h𝒜' : ∀ A ∈ 𝒜.charts, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U),
      T8SchemeCharts.chart k e U = A := fun A hA => by
    rw [h𝒜, mem_schemeCharts] at hA
    obtain ⟨U, -, hU⟩ := hA
    have : Nonempty (U.1 : X.Opens) := ⟨⟨_, U.2⟩⟩
    exact ⟨U.1, U.1.2, this, (sectionChart_eq_chart f e he U.2).symm.trans hU⟩
  exact ⟨𝒜, 𝒜.schemeIso hk h𝒜', 𝒜.schemeIso_hom_comp hk h𝒜',
    𝒜.localRing_eq_stalkSubalgebra hk h𝒜', fun A hA =>
      ⟨𝒜.genericMap_schemeHom hk h𝒜' hA, 𝒜.isKMap_schemeHom hk h𝒜' hA⟩⟩

end Exists

end Singularity.Monomialization

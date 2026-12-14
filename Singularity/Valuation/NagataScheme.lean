/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.ProperModelOfScheme
import Singularity.Valuation.T8ModelSchemeProper
import Singularity.Valuation.T8NagataMain

/-!
# Nagata's compactification theorem for an integral scheme

Appendix A.2.7 of the book is Nagata's compactification theorem [Con07, Theorem 4.1]: a separated scheme of finite type over a field `k` is an open subscheme of a scheme proper over `k`. This file proves it for an integral scheme `X`, from the theorem of Nagata for the models of Zariski, after Vojta (`T8Nagata.nagataCompactification`).

Let `X` be an integral scheme, separated, quasi-compact and locally of finite type over `k`, with function field identified with `K` over `k`. The charts in `K` of a finite affine cover `S` of `X` form a model `M` of Zariski (`T8SchemeCharts.exists_isModel_schemeModel`). The first part shows that `X` is isomorphic over `k` to the scheme of `M`. This is the separated form of `Singularity/Valuation/ProperModelOfScheme.lean`, and the proof is the same. The map from the scheme of `M` to `X` is glued from the open immersions `Spec A ⟶ X` of the charts. They agree on the overlaps, since they agree on `Spec K` and `X` is separated. The map preserves the local rings in `K`, so it is injective, and on each chart it is an open immersion. It is surjective, since each point of `X` lies in a member `U` of `S`, which is the image of the chart of `U`. Properness is not needed.

The second part takes `K` to be the function field of `X`. The theorem of Nagata for models gives a complete model `X'` that contains `M`. Each local ring of `M` is then a local ring of `X'`, so the map of the scheme of `M` to the scheme of `X'` is an open immersion (`T8ModelSchemeMaps.isOpenImmersion_modelMap`), and the scheme of `X'` is proper over `k` (`T8ModelSchemeProper.isProper_modelToSpec`).

## Main results

* `NagataScheme.chartMap`, `NagataScheme.schemeHom`, `NagataScheme.schemeHom_comp`: for a model `M` whose charts are charts of nonempty affine open sets of `X`, the map of the scheme of `M` to `X` over `k`, glued from the open immersions of the charts.
* `NagataScheme.modelLocalRing_eq_stalkSubalgebra`, `NagataScheme.isOpenImmersion_schemeHom`, `NagataScheme.schemeHom_surjective`, `NagataScheme.schemeIso`: the map preserves the local rings in `K`, and it is an isomorphism if the affine open sets of the charts in `M` cover `X`.
* `NagataScheme.exists_iso_schemeModel`: **an integral separated scheme of finite type over `k` is isomorphic over `k` to the scheme of the model of the charts of a finite affine cover**.
* `NagataScheme.exists_compactification_of_isIntegral`: **Nagata's compactification theorem for an integral scheme**: an integral scheme, separated, quasi-compact and locally of finite type over `k`, is an open subscheme of a scheme proper over `k`.

## The choices

The Target T8 files take the universe of `k` and `K` to be the universe of the scheme, so this file takes `X`, `k` and `K` in one universe `u`, as `Singularity.NagataCompactification` does. The map of the scheme of `M` to `X` uses, for each chart `A` of `M`, an affine open set `U` with chart `A`, chosen by `Classical.choose`. In the second part, `k` acts on the function field of `X` through the structure morphism (`schemeFieldMap`), so that the identity of the function field is compatible with `k`.

## References

* [Con07] B. Conrad, *Deligne's notes on Nagata compactifications*, J. Ramanujan Math. Soc. 22 (2007) 205-257, Theorem 4.1.
* P. Vojta, *Nagata's embedding theorem*, arXiv 0706.1907, Theorem 4.1.
* The handbook, Volume 10, Appendix A.2.7, and Volume 9, Proposition 12.2.15.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Singularity.NagataScheme

open Monomialization T8Statements T8SchemeCharts

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The scheme of a model of charts -/

section ModelIso

variable {X : Scheme.{u}} [IsIntegral X] {f : X ⟶ Spec (CommRingCat.of k)}
  {e : X.functionField ≃+* K} (hk : IsCompatible f e) {M : Set (Subalgebra k K)}
  (hM : IsModel k M)
  (hMX : ∀ A ∈ M, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U), chart k e U = A)

/-- The map `Spec K ⟶ Spec A ⟶ X` of the chart of a nonempty affine open set is the map of the generic point. -/
theorem fractionSpec_chartι {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    fractionSpec (chart k e U) ≫ chartι hk hU = genericMap e :=
  spec_val_chartι hk hU

/-- The open immersion `Spec A ⟶ X` of a chart `A` of `M`, through a nonempty affine open set of `X` whose chart is `A`. -/
noncomputable def chartMap (A : M) : Spec (CommRingCat.of (A : Subalgebra k K)) ⟶ X :=
  have := (hMX A A.2).choose_spec.choose_spec.choose
  Monomialization.chartMap hk (hMX A A.2).choose_spec.choose
    (hMX A A.2).choose_spec.choose_spec.choose_spec

instance isOpenImmersion_chartMap (A : M) : IsOpenImmersion (chartMap hk hMX A) := by
  unfold chartMap
  infer_instance

theorem fractionSpec_chartMap (A : M) :
    fractionSpec (A : Subalgebra k K) ≫ chartMap hk hMX A = genericMap e := by
  unfold chartMap
  have := (hMX A A.2).choose_spec.choose_spec.choose
  exact Monomialization.fractionSpec_chartMap hk _ _

theorem chartMap_comp (A : M) :
    chartMap hk hMX A ≫ f = T8ModelScheme.structureMorphism (A : Subalgebra k K) := by
  unfold chartMap
  have := (hMX A A.2).choose_spec.choose_spec.choose
  exact Monomialization.chartMap_comp hk _ _

theorem stalkSubalgebra_chartMap (A : M) (P : Spec (CommRingCat.of (A : Subalgebra k K))) :
    stalkSubalgebra k e (chartMap hk hMX A P) =
      T8ModelGlue.localSubalgebra (A : Subalgebra k K) (T8ModelSchemeGlue.prime P) := by
  unfold chartMap
  have := (hMX A A.2).choose_spec.choose_spec.choose
  exact Monomialization.stalkSubalgebra_chartMap hk _ _ P

/-- The maps of two charts agree on their overlap `Spec (A ⊔ B)`. Both restrict to the map of the generic point on `Spec K`. -/
theorem chartMap_pullback_condition [IsSeparated f] (A B : M) :
    pullback.fst (T8ModelSchemeData.modelChartι hM A) (T8ModelSchemeData.modelChartι hM B) ≫
        chartMap hk hMX A =
      pullback.snd (T8ModelSchemeData.modelChartι hM A) (T8ModelSchemeData.modelChartι hM B) ≫
        chartMap hk hMX B := by
  have := isSeparated_scheme_of_isSeparated f
  rw [← cancel_epi (T8ModelSchemeSeparated.modelChartPullbackIso hM A B).hom,
    T8ModelSchemeSeparated.modelChartPullbackIso_hom_fst_assoc,
    T8ModelSchemeSeparated.modelChartPullbackIso_hom_snd_assoc]
  refine ext_of_fractionSpec _ ?_
  rw [fractionSpec_incl_assoc, fractionSpec_incl_assoc, fractionSpec_chartMap,
    fractionSpec_chartMap]

/-- **The map of the scheme of a model to `X`.** If every chart of `M` is the chart of a nonempty affine open set of `X`, the map glued from the open immersions of the charts. -/
noncomputable def schemeHom [IsSeparated f] : T8ModelSchemeData.modelScheme hM ⟶ X :=
  (T8ModelSchemeData.modelOpenCover hM).glueMorphisms (fun A : M => chartMap hk hMX A)
    (chartMap_pullback_condition hk hM hMX)

/-- On the chart `Spec A`, the map of the scheme of `M` to `X` is the open immersion of the chart. -/
@[reassoc]
theorem modelChartι_schemeHom [IsSeparated f] (A : M) :
    T8ModelSchemeData.modelChartι hM A ≫ schemeHom hk hM hMX = chartMap hk hMX A :=
  (T8ModelSchemeData.modelOpenCover hM).ι_glueMorphisms _ _ A

/-- **The map lies over `k`.** -/
theorem schemeHom_comp [IsSeparated f] :
    schemeHom hk hM hMX ≫ f = T8ModelSchemeSeparated.modelToSpec hM := by
  refine (T8ModelSchemeData.modelOpenCover hM).hom_ext _ _ fun A : M => ?_
  change T8ModelSchemeData.modelChartι hM A ≫ schemeHom hk hM hMX ≫ f =
    T8ModelSchemeData.modelChartι hM A ≫ T8ModelSchemeSeparated.modelToSpec hM
  rw [modelChartι_schemeHom_assoc, chartMap_comp, T8ModelSchemeSeparated.modelChartι_modelToSpec]

/-- **The local rings.** The local ring in `K` of a point of the scheme of `M` is the local ring in `K` of its image in `X`. -/
theorem modelLocalRing_eq_stalkSubalgebra [IsSeparated f] (x : T8ModelSchemeData.modelScheme hM) :
    T8ModelSchemeData.modelLocalRing hM x = stalkSubalgebra k e (schemeHom hk hM hMX x) := by
  obtain ⟨A, P, rfl⟩ := T8ModelSchemeData.exists_chartι_eq (fun A : M => (A : Subalgebra k K))
    (T8ModelSchemeData.fg_of_isModel hM) x
  change T8ModelSchemeData.modelLocalRing hM (T8ModelSchemeData.modelChartι hM A P) =
    stalkSubalgebra k e (schemeHom hk hM hMX (T8ModelSchemeData.modelChartι hM A P))
  rw [T8ModelSchemeData.modelLocalRing_modelChartι, ← Scheme.Hom.comp_apply,
    modelChartι_schemeHom, stalkSubalgebra_chartMap]

/-- The map of the scheme of `M` to `X` is injective: a point of the scheme of `M` is determined by its local ring. -/
theorem schemeHom_injective [IsSeparated f] : Function.Injective (schemeHom hk hM hMX) :=
  fun x y h => T8ModelSchemeData.modelLocalRing_injective hM (by
    rw [modelLocalRing_eq_stalkSubalgebra hk hM hMX, modelLocalRing_eq_stalkSubalgebra hk hM hMX,
      h])

/-- The map of the scheme of `M` to `X` is an open immersion: it is injective, and an open immersion on each chart. -/
instance isOpenImmersion_schemeHom [IsSeparated f] : IsOpenImmersion (schemeHom hk hM hMX) := by
  refine T8ModelSchemeMaps.isOpenImmersion_of_injective_of_local _
    (schemeHom_injective hk hM hMX) fun x => ?_
  obtain ⟨A, P, rfl⟩ := T8ModelSchemeData.exists_chartι_eq (fun A : M => (A : Subalgebra k K))
    (T8ModelSchemeData.fg_of_isModel hM) x
  refine ⟨_, T8ModelSchemeData.modelChartι hM A, inferInstance, P, rfl, ?_⟩
  rw [modelChartι_schemeHom]
  infer_instance

/-- **The map is surjective** if each point of `X` lies in a nonempty affine open set whose chart is in `M`. The image of the chart of such a set `U` is `U`. -/
theorem schemeHom_surjective [IsSeparated f]
    (hcov : ∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U),
      chart k e U ∈ M ∧ x ∈ U) :
    Function.Surjective (schemeHom hk hM hMX) := by
  intro x
  obtain ⟨U, hU, _, hUM, hxU⟩ := hcov x
  have hx : x ∈ Set.range (chartι hk hU) := by
    rw [range_chartι]
    exact hxU
  obtain ⟨P, rfl⟩ := hx
  have := isSeparated_scheme_of_isSeparated f
  have h : T8ModelSchemeData.modelChartι hM ⟨_, hUM⟩ ≫ schemeHom hk hM hMX =
      chartι hk hU := by
    refine ext_of_fractionSpec _ ?_
    rw [modelChartι_schemeHom, fractionSpec_chartMap, fractionSpec_chartι]
  exact ⟨T8ModelSchemeData.modelChartι hM ⟨_, hUM⟩ P, by rw [← Scheme.Hom.comp_apply, h]⟩

/-- **The map is an isomorphism** if each point of `X` lies in a nonempty affine open set whose chart is in `M`. -/
theorem isIso_schemeHom [IsSeparated f]
    (hcov : ∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U),
      chart k e U ∈ M ∧ x ∈ U) :
    IsIso (schemeHom hk hM hMX) :=
  (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨inferInstance, ⟨schemeHom_surjective hk hM hMX hcov⟩⟩

/-- **The isomorphism of the scheme of `M` with `X`.** -/
noncomputable def schemeIso [IsSeparated f]
    (hcov : ∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U),
      chart k e U ∈ M ∧ x ∈ U) :
    T8ModelSchemeData.modelScheme hM ≅ X :=
  have := isIso_schemeHom hk hM hMX hcov
  asIso (schemeHom hk hM hMX)

/-- The isomorphism of the scheme of `M` with `X` lies over `k`. -/
theorem schemeIso_hom_comp [IsSeparated f]
    (hcov : ∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U),
      chart k e U ∈ M ∧ x ∈ U) :
    (schemeIso hk hM hMX hcov).hom ≫ f = T8ModelSchemeSeparated.modelToSpec hM :=
  schemeHom_comp hk hM hMX

end ModelIso

/-! ### The model of a finite affine cover -/

section Cover

variable {X : Scheme.{u}} [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of k))
  {e : X.functionField ≃+* K}

/-- **An integral separated scheme of finite type is the scheme of a model.** Let `X` be an integral scheme, separated, quasi-compact and locally of finite type over `k`, with function field identified with `K` over `k`. The charts of a finite affine cover `S` of `X` form a model `M`, and `X` is isomorphic over `k` to the scheme of `M`, by an isomorphism that preserves the local rings in `K`. -/
theorem exists_iso_schemeModel [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
    (hk : IsCompatible f e) :
    ∃ (S : Set X.Opens) (hM : IsModel k (schemeModel k e S))
      (φ : T8ModelSchemeData.modelScheme hM ≅ X),
      IsFiniteAffineCover X S ∧ φ.hom ≫ f = T8ModelSchemeSeparated.modelToSpec hM ∧
        ∀ x, T8ModelSchemeData.modelLocalRing hM x = stalkSubalgebra k e (φ.hom x) := by
  obtain ⟨S, hS, hM⟩ := exists_isModel_schemeModel hk
  have hMX : ∀ A ∈ schemeModel k e S,
      ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U), chart k e U = A := by
    rintro _ ⟨U, hUS, hU, rfl⟩
    exact ⟨U, hS.2.1 U hUS, hU, rfl⟩
  have hcov : ∀ x : X, ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U),
      chart k e U ∈ schemeModel k e S ∧ x ∈ U := by
    intro x
    obtain ⟨U, hUS, hxU⟩ := hS.2.2 x
    have hU : Nonempty U := ⟨⟨x, hxU⟩⟩
    exact ⟨U, hS.2.1 U hUS, hU, ⟨U, hUS, hU, rfl⟩, hxU⟩
  exact ⟨S, hM, schemeIso hk hM hMX hcov, hS, schemeIso_hom_comp hk hM hMX hcov,
    modelLocalRing_eq_stalkSubalgebra hk hM hMX⟩

end Cover

/-! ### Nagata's theorem for an integral scheme -/

/-- **Nagata's compactification theorem for an integral scheme**, Appendix A.2.7 of the book for an integral `X`. An integral scheme `X`, separated, quasi-compact and locally of finite type over `k`, is an open subscheme of a scheme proper over `k`.

Take `K` to be the function field of `X`. Then `X` is the scheme of the model `M` of the charts of a finite affine cover (`exists_iso_schemeModel`). The theorem of Nagata for models gives a complete model `X'` that contains `M`, so each local ring of `M` is a local ring of `X'`. The map of the scheme of `M` to the scheme of `X'` is an open immersion over `k`, and the scheme of `X'` is proper over `k`. -/
theorem exists_compactification_of_isIntegral (X : Scheme.{u}) [IsIntegral X]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f] :
    ∃ (Y : Scheme.{u}) (ι : X ⟶ Y) (g : Y ⟶ Spec (CommRingCat.of k)),
      IsOpenImmersion ι ∧ IsProper g ∧ ι ≫ g = f := by
  let : Algebra k X.functionField := (schemeFieldMap f).toAlgebra
  have hk : IsCompatible f (RingEquiv.refl X.functionField) :=
    isCompatible_of_schemeFieldMap fun _ => rfl
  obtain ⟨S, hM, φ, -, hφ, -⟩ := exists_iso_schemeModel f hk
  obtain ⟨X', hMX', hX', hc⟩ := T8Nagata.nagataCompactification k X.functionField _ hM
  have hloc : T8Reductions.HasLocalRingsIn (schemeModel k (RingEquiv.refl X.functionField) S) X' :=
    fun D hD _ hV => ⟨D, hMX' hD, hV, rfl⟩
  have := T8ModelSchemeMaps.isOpenImmersion_modelMap hM hX' hloc
  refine ⟨T8ModelSchemeData.modelScheme hX', φ.inv ≫ T8ModelSchemeMaps.modelMap hM hX'
    (T8ModelSchemeMaps.modelDominates_of_hasLocalRingsIn hloc),
    T8ModelSchemeSeparated.modelToSpec hX', inferInstance,
    T8ModelSchemeProper.isProper_modelToSpec hX' ⟨hX', hc⟩, ?_⟩
  rw [Category.assoc, T8ModelSchemeMaps.modelMap_modelToSpec, ← hφ, Iso.inv_hom_id_assoc]

end Singularity.NagataScheme

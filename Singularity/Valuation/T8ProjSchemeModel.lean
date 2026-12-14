/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8ProjGraded
import Singularity.Valuation.T8ProjNormalChart
import Singularity.Valuation.T8ModelSchemeMaps
import Singularity.Statements.PrincipalizationQP

/-!
# The scheme of a projective closure is an open subscheme of `Proj`

Target T8, milestone S16, issue #686, step B5 of the plan for the projective bridge, part 3. Let `T` be a finite subset of `K` such that the projective closure `projModel k T` of `Spec k[T]` is a model. This file makes an open immersion over `k` from the scheme of `projModel k T` to the scheme `Proj k[T t]` of Mathlib (`T8ProjGraded.projGrade`). Then it shows that the scheme of a model `U` with its local rings in a projective normal model is quasi-projective over `k` (`Singularity.IsQuasiProjectiveOver`).

## Main results

* `chartToProj C`: the open immersion of a chart `Spec C` of `projModel k T` in `Proj k[T t]`. For `C = k[x/s : x ∈ T]`, it is the isomorphism `Spec C ≅ Spec S_(s t)` followed by the open immersion `Proj.awayι` of Mathlib.
* `modelToProj hY`: the map from the scheme of `Y = projModel k T` to `Proj k[T t]`, glued from the maps `chartToProj C`.
* `isOpenImmersion_modelToProj`: this map is an open immersion.
* `modelToProj_projStructureMap`: this map is a map over `Spec k`.
* `isQuasiProjectiveOver_modelScheme`: if `U` is a model with its local rings in a projective normal model `X`, then the scheme of `U` is quasi-projective over `k`.

## The proof

On the chart `Spec C`, the map is `Spec C ≅ Spec S_(s t) ⟶ Proj S`, with `S = k[T t]`. Two charts `C` and `D` meet in `Spec (C ⊔ D)` (`T8ModelSchemeSeparated.modelChartPullbackIso`), and `C ⊔ D` is the degree 0 part `S_(s t s' t)` (`T8ProjGraded.awayJoinEquiv`). So the two maps agree on the intersection, because the maps `S_(s t) → S_(s t s' t)` are the maps of Mathlib (`Proj.SpecMap_awayMap_awayι`). The glued map is one to one: if two points of the charts `C` and `D` have the same image, then this image is in `D₊(s t) ∩ D₊(s' t) = D₊(s t s' t)` (`Proj.pullbackAwayιIso`), so the two points come from one point of `Spec (C ⊔ D)`. A map that is one to one and an open immersion on each chart is an open immersion (`T8ModelSchemeMaps.isOpenImmersion_of_injective_of_local`).

The plan states that "a projective normal `X` is `projModel` of some `T''`". The sets are not equal: `projModel k T''` has more charts than `X`. The file `T8ProjNormalChart` proves the form that this file needs: `X` and `projModel k T''` have the same local rings. So the scheme of a model `U` with its local rings in `X` is an open subscheme of the scheme of `projModel k T''` (`T8ModelSchemeMaps.isOpenImmersion_modelMap`), and thus of `Proj k[T'' t]`.

## References

* The handbook, Volume 9, Definition 12.6.1 and Theorem 12.7.13, Step 5.
* [Har77] R. Hartshorne, *Algebraic geometry*, Proposition II.2.5 (the open sets `D₊(f)` of `Proj S`) and Section II.7 (quasi-projective schemes).
-/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization

namespace Singularity.T8ProjSchemeModel

open T8Statements T8Reductions T8Completion T8Compactness T8RemovalModel T8ProjNormalChart
  T8ProjGraded T8ModelScheme T8ModelSchemeGlue T8ModelSchemeData T8ModelSchemeSeparated
  T8ModelSchemeMaps

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The charts -/

section Chart

variable {T : Finset K}

/-- Each chart `C` of `projModel k T` is `k[x/s : x ∈ T]` for a nonzero `s ∈ T`. -/
theorem exists_chartElem (C : projModel k T) :
    ∃ s ∈ T, s ≠ 0 ∧ projectiveChart k T s = (C : Subalgebra k K) := by
  obtain ⟨s, hs, hs0, h⟩ :=
    (show ∃ s ∈ T, s ≠ 0 ∧ (C : Subalgebra k K) = projectiveChart k T s from C.2)
  exact ⟨s, hs, hs0, h.symm⟩

/-- A nonzero element `s ∈ T` with `C = k[x/s : x ∈ T]`. -/
noncomputable def chartElem (C : projModel k T) : K :=
  (exists_chartElem C).choose

theorem chartElem_mem (C : projModel k T) : chartElem C ∈ T :=
  (exists_chartElem C).choose_spec.1

theorem chartElem_ne_zero (C : projModel k T) : chartElem C ≠ 0 :=
  (exists_chartElem C).choose_spec.2.1

theorem projectiveChart_chartElem (C : projModel k T) :
    projectiveChart k T (chartElem C) = (C : Subalgebra k K) :=
  (exists_chartElem C).choose_spec.2.2

/-- The element `s t` of degree 1 of `k[T t]` for the chart `C = k[x/s : x ∈ T]`. -/
noncomputable abbrev chartDeg (C : projModel k T) : projRing k T :=
  degOne (chartElem_mem C)

/-- The isomorphism `S_(s t) ≃ C` for the chart `C = k[x/s : x ∈ T]`. -/
noncomputable def chartIso (C : projModel k T) :
    CommRingCat.of (Away (projGrade k T) (chartDeg C)) ≅ CommRingCat.of (C : Subalgebra k K) :=
  (awayChartEquiv (chartElem_mem C) (chartElem_ne_zero C)
    (projectiveChart_chartElem C)).toCommRingCatIso

/-- **The chart `Spec C` in `Proj k[T t]`.** For the chart `C = k[x/s : x ∈ T]` of `projModel k T`, this is the isomorphism `Spec C ≅ Spec S_(s t)`, followed by the open immersion `Spec S_(s t) ⟶ Proj S` of Mathlib, with `S = k[T t]`. -/
noncomputable def chartToProj (C : projModel k T) :
    Spec (CommRingCat.of (C : Subalgebra k K)) ⟶ Proj (projGrade k T) :=
  Spec.map (chartIso C).hom ≫
    Proj.awayι (projGrade k T) (chartDeg C) (degOne_mem (chartElem_mem C)) Nat.one_pos

instance (C : projModel k T) : IsOpenImmersion (chartToProj C) := by
  rw [chartToProj]
  infer_instance

/-- **The chart `Spec C` is over `Spec k`.** -/
theorem chartToProj_projStructureMap (C : projModel k T) :
    chartToProj C ≫ projStructureMap k (projGrade k T) =
      structureMorphism (C : Subalgebra k K) := by
  rw [chartToProj, projStructureMap, Category.assoc, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, structureMorphism]
  congr 1
  refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
  exact awayChartEquiv_fromZeroRingHom (k := k) (chartElem_mem C) (chartElem_ne_zero C)
    (projectiveChart_chartElem C) r

end Chart

/-! ### Two charts -/

section Join

variable {T : Finset K} (C D : projModel k T)

/-- The chart `C` is in the join `C ⊔ D`. -/
theorem le_sup_left_chart (C D : projModel k T) :
    (C : Subalgebra k K) ≤ (C : Subalgebra k K) ⊔ (D : Subalgebra k K) :=
  le_sup_left

/-- The chart `D` is in the join `C ⊔ D`. -/
theorem le_sup_right_chart (C D : projModel k T) :
    (D : Subalgebra k K) ≤ (C : Subalgebra k K) ⊔ (D : Subalgebra k K) :=
  le_sup_right

/-- The join of the charts for `s` and `s'` is `C ⊔ D`. -/
theorem projectiveChart_sup_chartElem (C D : projModel k T) :
    projectiveChart k T (chartElem C) ⊔ projectiveChart k T (chartElem D) =
      (C : Subalgebra k K) ⊔ (D : Subalgebra k K) := by
  rw [projectiveChart_chartElem, projectiveChart_chartElem]

/-- The isomorphism `S_(s t s' t) ≃ C ⊔ D` for the charts `C = k[x/s : x ∈ T]` and `D = k[x/s' : x ∈ T]`. -/
noncomputable def joinIso (C D : projModel k T) :
    CommRingCat.of (Away (projGrade k T) (chartDeg C * chartDeg D)) ≅
      CommRingCat.of ↥((C : Subalgebra k K) ⊔ (D : Subalgebra k K)) :=
  (awayJoinEquiv (chartElem_mem C) (chartElem_ne_zero C) (chartElem_mem D) (chartElem_ne_zero D)
    (projectiveChart_sup_chartElem C D)).toCommRingCatIso

/-- The inclusion `C ⊆ C ⊔ D` is the map `S_(s t) → S_(s t s' t)` of Mathlib. -/
theorem chartIso_incl_left :
    (chartIso C).hom ≫ incl (le_sup_left_chart C D) =
      CommRingCat.ofHom (awayMap (projGrade k T) (degOne_mem (chartElem_mem D)) rfl) ≫
        (joinIso C D).hom :=
  CommRingCat.hom_ext (RingHom.ext fun z =>
    (awayJoinEquiv_awayMap_left (chartElem_mem C) (chartElem_ne_zero C) (chartElem_mem D)
      (chartElem_ne_zero D) (projectiveChart_chartElem C) (projectiveChart_sup_chartElem C D)
      (le_sup_left_chart C D) z).symm)

/-- The inclusion `D ⊆ C ⊔ D` is the map `S_(s' t) → S_(s t s' t)` of Mathlib. -/
theorem chartIso_incl_right :
    (chartIso D).hom ≫ incl (le_sup_right_chart C D) =
      CommRingCat.ofHom
          (awayMap (projGrade k T) (degOne_mem (chartElem_mem C)) (mul_comm _ _)) ≫
        (joinIso C D).hom :=
  CommRingCat.hom_ext (RingHom.ext fun z =>
    (awayJoinEquiv_awayMap_right (chartElem_mem C) (chartElem_ne_zero C) (chartElem_mem D)
      (chartElem_ne_zero D) (projectiveChart_chartElem D) (projectiveChart_sup_chartElem C D)
      (le_sup_right_chart C D) z).symm)

/-- On `Spec (C ⊔ D)`, the chart `Spec C` in `Proj k[T t]` is the open immersion of `D₊(s t s' t)`. -/
theorem specMap_incl_left_chartToProj :
    Spec.map (incl (le_sup_left_chart C D)) ≫ chartToProj C =
      Spec.map (joinIso C D).hom ≫ Proj.awayι (projGrade k T) (chartDeg C * chartDeg D)
        (degOne_mul_mem (chartElem_mem C) (chartElem_mem D)) (Nat.succ_pos 1) := by
  rw [chartToProj, ← Spec.map_comp_assoc, chartIso_incl_left, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι]

/-- On `Spec (C ⊔ D)`, the chart `Spec D` in `Proj k[T t]` is the open immersion of `D₊(s t s' t)`. -/
theorem specMap_incl_right_chartToProj :
    Spec.map (incl (le_sup_right_chart C D)) ≫ chartToProj D =
      Spec.map (joinIso C D).hom ≫ Proj.awayι (projGrade k T) (chartDeg C * chartDeg D)
        (degOne_mul_mem (chartElem_mem C) (chartElem_mem D)) (Nat.succ_pos 1) := by
  rw [chartToProj, ← Spec.map_comp_assoc, chartIso_incl_right, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι]

/-- The point of `Spec (C ⊔ D)` over a point of `D₊(s t) ∩ D₊(s' t)` maps to the point of `Spec C`. -/
theorem joinIso_inv_incl_left :
    (Proj.pullbackAwayιIso (projGrade k T) (degOne_mem (chartElem_mem C)) Nat.one_pos
        (degOne_mem (chartElem_mem D)) Nat.one_pos rfl).hom ≫ Spec.map (joinIso C D).inv ≫
        Spec.map (incl (le_sup_left_chart C D)) ≫
          Spec.map (chartIso C).hom =
      pullback.fst _ _ := by
  rw [← Spec.map_comp, ← Spec.map_comp, chartIso_incl_left, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_left]

/-- The point of `Spec (C ⊔ D)` over a point of `D₊(s t) ∩ D₊(s' t)` maps to the point of `Spec D`. -/
theorem joinIso_inv_incl_right :
    (Proj.pullbackAwayιIso (projGrade k T) (degOne_mem (chartElem_mem C)) Nat.one_pos
        (degOne_mem (chartElem_mem D)) Nat.one_pos rfl).hom ≫ Spec.map (joinIso C D).inv ≫
        Spec.map (incl (le_sup_right_chart C D)) ≫
          Spec.map (chartIso D).hom =
      pullback.snd _ _ := by
  rw [← Spec.map_comp, ← Spec.map_comp, chartIso_incl_right, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Proj.pullbackAwayιIso_hom_SpecMap_awayMap_right]

end Join

/-! ### The map to `Proj` -/

section Glue

variable {T : Finset K} (hY : IsModel k (projModel k T))

/-- The charts in `Proj k[T t]` agree on the intersections of the charts. -/
theorem chartToProj_condition (C D : projModel k T) :
    pullback.fst (modelChartι hY C) (modelChartι hY D) ≫ chartToProj C =
      pullback.snd (modelChartι hY C) (modelChartι hY D) ≫ chartToProj D := by
  rw [← cancel_epi (modelChartPullbackIso hY C D).hom, modelChartPullbackIso_hom_fst_assoc,
    modelChartPullbackIso_hom_snd_assoc, specMap_incl_left_chartToProj,
    specMap_incl_right_chartToProj]

/-- **The scheme of `projModel k T` in `Proj k[T t]`.** It is glued from the maps `chartToProj C` on the charts `Spec C`. -/
noncomputable def modelToProj : modelScheme hY ⟶ Proj (projGrade k T) :=
  (modelOpenCover hY).glueMorphisms (fun C : projModel k T => chartToProj C)
    (chartToProj_condition hY)

/-- On the chart `Spec C`, the map to `Proj k[T t]` is `chartToProj C`. -/
@[reassoc]
theorem modelChartι_modelToProj (C : projModel k T) :
    modelChartι hY C ≫ modelToProj hY = chartToProj C :=
  Scheme.Cover.ι_glueMorphisms (modelOpenCover hY) (fun C : projModel k T => chartToProj C)
    (chartToProj_condition hY) C

/-- **The map to `Proj k[T t]` is a map over `Spec k`.** -/
theorem modelToProj_projStructureMap :
    modelToProj hY ≫ projStructureMap k (projGrade k T) = modelToSpec hY := by
  refine (modelOpenCover hY).hom_ext _ _ fun C => ?_
  exact (modelChartι_modelToProj_assoc hY C _).trans
    ((chartToProj_projStructureMap C).trans (modelChartι_modelToSpec hY C).symm)

/-- On `Spec (C ⊔ D)`, the charts `Spec C` and `Spec D` of the scheme of a model agree. -/
theorem specMap_incl_modelChartι (C D : projModel k T) :
    Spec.map (incl (le_sup_left_chart C D)) ≫ modelChartι hY C =
      Spec.map (incl (le_sup_right_chart C D)) ≫ modelChartι hY D := by
  rw [← modelChartPullbackIso_hom_fst_assoc hY C D,
    ← modelChartPullbackIso_hom_snd_assoc hY C D, pullback.condition]

/-- **The map to `Proj k[T t]` is one to one.** -/
theorem modelToProj_injective : Function.Injective (modelToProj hY) := by
  intro x x' hxx
  obtain ⟨C, p, rfl⟩ :=
    exists_chartι_eq (fun A : projModel k T => (A : Subalgebra k K)) (fg_of_isModel hY) x
  obtain ⟨D, q, rfl⟩ :=
    exists_chartι_eq (fun A : projModel k T => (A : Subalgebra k K)) (fg_of_isModel hY) x'
  change modelChartι hY C p = modelChartι hY D q
  have h : chartToProj C p = chartToProj D q := by
    rw [← modelChartι_modelToProj hY C, ← modelChartι_modelToProj hY D, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
    exact hxx
  rw [chartToProj, chartToProj, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at h
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback _ _ h
  let r := Spec.map (joinIso C D).inv
    ((Proj.pullbackAwayιIso (projGrade k T) (degOne_mem (chartElem_mem C)) Nat.one_pos
      (degOne_mem (chartElem_mem D)) Nat.one_pos rfl).hom z)
  have h₁ : Spec.map (incl (le_sup_left_chart C D)) r = p := by
    apply (Spec.map (chartIso C).hom).isOpenEmbedding.injective
    have e := congr($(joinIso_inv_incl_left C D) z)
    simp only [Scheme.Hom.comp_apply] at e
    exact e.trans hz₁
  have h₂ : Spec.map (incl (le_sup_right_chart C D)) r = q := by
    apply (Spec.map (chartIso D).hom).isOpenEmbedding.injective
    have e := congr($(joinIso_inv_incl_right C D) z)
    simp only [Scheme.Hom.comp_apply] at e
    exact e.trans hz₂
  rw [← h₁, ← h₂, ← Scheme.Hom.comp_apply, specMap_incl_modelChartι hY C D,
    Scheme.Hom.comp_apply]

/-- **The scheme of `projModel k T` is an open subscheme of `Proj k[T t]`.** The map `modelToProj` is an open immersion. -/
theorem isOpenImmersion_modelToProj : IsOpenImmersion (modelToProj hY) := by
  refine isOpenImmersion_of_injective_of_local _ (modelToProj_injective hY) fun x => ?_
  obtain ⟨C, p, rfl⟩ :=
    exists_chartι_eq (fun A : projModel k T => (A : Subalgebra k K)) (fg_of_isModel hY) x
  refine ⟨_, modelChartι hY C, inferInstance, p, rfl, ?_⟩
  rw [modelChartι_modelToProj]
  infer_instance

end Glue

/-! ### Quasi-projective models -/

section QuasiProjective

/-- **The scheme of `projModel k T` is quasi-projective over `k`.** -/
theorem isQuasiProjectiveOver_projModel {T : Finset K} (hY : IsModel k (projModel k T)) :
    IsQuasiProjectiveOver k (modelScheme hY) (modelToSpec hY) := by
  have := isOpenImmersion_modelToProj hY
  exact ⟨projRing k T, inferInstance, inferInstance, projGrade k T, inferInstance,
    modelToProj hY, inferInstance, inferInstance, modelToProj_projStructureMap hY⟩

/-- **Step B5 of the projective bridge: the input side is quasi-projective.** Let `X` be a complete normal model that is projective normal for a finite set `T`, and let `U` be a model with its local rings in `X`. Then the scheme of `U` is quasi-projective over `k`. The immersion is the open immersion of the scheme of `U` in the scheme of a projective closure `projModel k T''` (`T8ProjNormalChart.exists_projModel_of_hasLocalRingsIn`), followed by the open immersion of this scheme in `Proj k[T'' t]`. -/
theorem isQuasiProjectiveOver_modelScheme {X U : Set (Subalgebra k K)} {T : Finset K}
    (hX : IsCompleteNormalModel k X) (hXT : IsProjectiveNormal k X T) (hU : IsModel k U)
    (hUX : HasLocalRingsIn U X) :
    IsQuasiProjectiveOver k (modelScheme hU) (modelToSpec hU) := by
  obtain ⟨T'', -, hY, hUY⟩ := exists_projModel_of_hasLocalRingsIn hX hXT hUX
  have := isOpenImmersion_modelMap hU hY hUY
  have := isOpenImmersion_modelToProj hY
  refine ⟨projRing k T'', inferInstance, inferInstance, projGrade k T'', inferInstance,
    modelMap hU hY (modelDominates_of_hasLocalRingsIn hUY) ≫ modelToProj hY, inferInstance,
    inferInstance, ?_⟩
  rw [Category.assoc, modelToProj_projStructureMap, modelMap_modelToSpec]

end QuasiProjective

end Singularity.T8ProjSchemeModel

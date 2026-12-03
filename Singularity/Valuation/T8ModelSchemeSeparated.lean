/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.FunctionField
import Singularity.Valuation.T8ModelSchemeData

/-!
# The scheme of a model is a variety

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). The file `Singularity/Valuation/T8ModelSchemeData.lean` glues the charts `Spec A` of a model `M` into one scheme, the scheme of the model. This file shows that this scheme is a variety over `k`: it is reduced, and it is separated and of finite type over `k`. It also shows that the scheme is integral, with function field `K`.

The map to `Spec k` is glued from the maps `Spec A ⟶ Spec k`. On each chart it is locally of finite type, since `A` is finitely generated over `k`. A model has finitely many charts, so the scheme is quasi-compact. Each chart is a domain, so the scheme is reduced.

Separatedness is the main point. Let `A` and `B` be charts of a model. The separatedness condition of `Singularity.T8Statements.IsModel` says that each local ring of `A ⊔ B` is a local ring of `A` and of `B` (`joinOpens_eq_top`). So the intersection of `Spec A` and `Spec B` in the scheme is `Spec (A ⊔ B)` (`joinPullbackIso`). The diagonal map on this intersection is the map `Spec (A ⊔ B) ⟶ Spec (A ⊗[k] B)` of the ring map `A ⊗[k] B → A ⊔ B`, `a ⊗ b ↦ a b`. This ring map is onto, so the map is a closed immersion. The target `Spec k` is affine, so it is enough to check the diagonal on pairs of charts.

The zero prime of a chart `A` has local ring `K`, since `K` is the fraction field of `A`. So the zero primes of all the charts are one point of the scheme. Its closure contains each chart, so it is the generic point, and the scheme is irreducible.

## Main definitions

* `joinMap A B`: the map `A ⊗[k] B → A ⊔ B`, `a ⊗ b ↦ a b`.
* `toSpec A hA`: the map of the glued scheme to `Spec k`, glued from the maps `Spec (A i) ⟶ Spec k`.
* `joinPullbackIso A hA i j h`: the intersection of two charts is `Spec (A i ⊔ A j)`.
* `modelToSpec hM`: the map of the scheme of a model to `Spec k`.
* `modelChartPullbackIso hM A B`: the intersection of two charts of a model is `Spec (A ⊔ B)`.
* `zeroPrime A`: the zero prime of a chart, as a point of `Spec A`.
* `modelFunctionFieldEquiv hM A`: the function field of the scheme of a model is `K`.

## Main results

* `joinOpens_eq_top`, `range_under_eq_overlap`: for two charts `A` and `B` of a model, each local ring of `A ⊔ B` is a local ring of `A` and of `B`, and the overlap of `A` with `B` is the image of `Spec (A ⊔ B)`.
* `joinMap_surjective`: the map `A ⊗[k] B → A ⊔ B` is onto.
* `locallyOfFiniteType_toSpec`, `quasiCompact_toSpec`, `isReduced_gluedScheme`: the glued scheme is reduced, and its map to `Spec k` is locally of finite type, and quasi-compact if there are finitely many charts.
* `isClosedImmersion_mapDesc`, `isSeparated_toSpec`: if each intersection of two charts is the spectrum of the join, then the glued scheme is separated over `k`.
* `isAffine_pullback_modelChartι`: the intersection of two charts of a model is affine.
* `isVariety_modelScheme`: the scheme of a model is a variety over `k`.
* `isIntegral_gluedScheme`, `isIntegral_modelScheme`, `genericPoint_modelScheme`: the scheme of a model is integral, and its generic point is the zero prime of any chart.

## The choices

The map to `Spec k` is built with `AlgebraicGeometry.Scheme.Cover.glueMorphisms` of Mathlib. Separatedness is checked with `AlgebraicGeometry.AffineTargetMorphismProperty.diagonal_of_openCover_source`, on the open cover by the charts. The product `Spec A ×_k Spec B` is compared with `Spec (A ⊗[k] B)` by `AlgebraicGeometry.pullbackSpecIso`. The general results on the glued scheme take the condition on the joins as a hypothesis. For a model this condition is `joinOpens_eq_top`, so the results on the scheme of a model need no hypothesis beyond `IsModel`. The isomorphism with `K` of the function field is built from the stalk at the zero prime of one chart, so it depends on the chart.

## What is not proved

This file does not show that the isomorphism of the function field with `K` is the same for all the charts. It does not prove that the scheme of a model is proper, or that the scheme of a complete model is complete.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977, Chapter II, Section 4.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 9, Section 2.9.

-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

open scoped TensorProduct

universe u

namespace Singularity.T8ModelSchemeSeparated

open T8Statements T8Join T8Models T8ModelGlue T8ModelSchemeGlue T8ModelSchemeData T8ModelScheme

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### The join of two charts of a model -/

section Join

variable {M : Set (Subalgebra k K)} {A B C : Subalgebra k K}

/-- Let `A` and `B` be charts of a model, and let `A, B ⊆ C ⊆ A ⊔ B`. Each prime `R` of `C` is in the overlap of `C` with `A`. Take a valuation `V` with center `R` on `C`. The model is separated, so `B` is in the local ring of `A` at the center of `V`. So `C` is in this local ring, and the local rings of `A` and `C` at the center of `V` are the same. -/
theorem mem_overlap_of_isModel (hM : IsModel k M) (hAM : A ∈ M) (hBM : B ∈ M) (hAC : A ≤ C)
    (hBC : B ≤ C) (hC : C ≤ A ⊔ B) (R : PrimeSpectrum C) : R ∈ overlap C A := by
  obtain ⟨V, hCV, hR⟩ := exists_valuationCenter_eq C R
  have hAV : ∀ a : A, (a : K) ∈ V := fun a => hCV ⟨a, hAC a.2⟩
  have hBV : ∀ b : B, (b : K) ∈ V := fun b => hCV ⟨b, hBC b.2⟩
  refine (mem_overlap_iff_exists_valuation C A).mpr ⟨V, hCV, hAV, hR, ?_⟩
  have hBA : B ≤ centerLocalSubalgebra V A := fun b hb => hM.2.2.2 B hBM A hAM V hBV hAV hb
  have hCA : C ≤ centerLocalSubalgebra V A :=
    hC.trans (sup_le (le_centerLocalSubalgebra V A) hBA)
  refine (centerLocalRing_subset_of_subset ?_).antisymm (centerLocalRing_subset_of_subset ?_)
  · exact fun c hc => hCA hc
  · exact fun a ha => le_centerLocalSubalgebra V C (hAC ha)

/-- **Each local ring of the join is a local ring of both charts.** For two charts `A` and `B` of a model, each prime `R` of `A ⊔ B` is in the overlap of `A ⊔ B` with `A` and in the overlap of `A ⊔ B` with `B`. -/
theorem joinOpens_eq_top (hM : IsModel k M) (hAM : A ∈ M) (hBM : B ∈ M) (hA : A.FG)
    (hB : B.FG) : joinOpens hA hB = ⊤ :=
  top_unique fun R _ =>
    ⟨mem_overlap_of_isModel hM hAM hBM le_sup_left le_sup_right le_rfl R,
      mem_overlap_of_isModel hM hBM hAM le_sup_right le_sup_left (sup_comm A B).le R⟩

/-- **The overlap of two charts of a model is the image of the spectrum of the join.** For two charts `A` and `B` of a model, a prime `P` of `A` is in the overlap of `A` with `B` if and only if `P = R ∩ A` for a prime `R` of `A ⊔ B`. -/
theorem range_under_eq_overlap (hM : IsModel k M) (hAM : A ∈ M) (hBM : B ∈ M) :
    Set.range (under (le_sup_left : A ≤ A ⊔ B)) = overlap A B := by
  have h : overlap (A ⊔ B) A ∩ overlap (A ⊔ B) B = Set.univ :=
    Set.eq_univ_of_forall fun R =>
      ⟨mem_overlap_of_isModel hM hAM hBM le_sup_left le_sup_right le_rfl R,
        mem_overlap_of_isModel hM hBM hAM le_sup_right le_sup_left (sup_comm A B).le R⟩
  rw [← Set.image_univ, ← h]
  exact image_under_overlap_inter le_sup_left le_rfl

/-- The map `A ⊗[k] B → A ⊔ B`, `a ⊗ b ↦ a b`. -/
noncomputable abbrev joinMap (A B : Subalgebra k K) : A ⊗[k] B →ₐ[k] ↥(A ⊔ B) :=
  Algebra.TensorProduct.productMap (Subalgebra.inclusion le_sup_left)
    (Subalgebra.inclusion le_sup_right)

/-- The map `joinMap A B` is the product map `A ⊗[k] B → K` in `K`. -/
theorem coe_joinMap (A B : Subalgebra k K) (t : A ⊗[k] B) :
    (joinMap A B t : K) = Algebra.TensorProduct.productMap A.val B.val t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, Subalgebra.coe_add, hx, hy]

/-- **The map `A ⊗[k] B → A ⊔ B` is surjective.** The join is generated by `A` and `B`. -/
theorem joinMap_surjective (A B : Subalgebra k K) : Function.Surjective (joinMap A B) := by
  intro x
  have hx : (x : K) ∈ (Algebra.TensorProduct.productMap A.val B.val).range := by
    rw [Algebra.TensorProduct.productMap_range, Subalgebra.range_val, Subalgebra.range_val]
    exact x.2
  obtain ⟨t, ht⟩ := hx
  exact ⟨t, Subtype.ext ((coe_joinMap A B t).trans ht)⟩

end Join

/-! ### The structure morphism of a glued scheme -/

section Structure

variable {J : Type u} (A : J → Subalgebra k K) (hA : ∀ i, (A i).FG)

/-- For `A ⊆ C`, the map `Spec C → Spec A` is compatible with the maps to `Spec k`. -/
theorem spec_incl_structureMorphism {A C : Subalgebra k K} (h : A ≤ C) :
    Spec.map (incl h) ≫ structureMorphism A = structureMorphism C := by
  rw [structureMorphism, structureMorphism, ← Spec.map_comp]
  rfl

/-- The maps of the overlaps of `A` with `B` to `Spec k`, through `Spec A` and through `Spec B`, are the same. Both are the map of `Spec (A ⊔ B)` to `Spec k`. -/
theorem overlapOpens_ι_structureMorphism {A B : Subalgebra k K} (hA : A.FG) (hB : B.FG) :
    (overlapOpens hA hB).ι ≫ structureMorphism A =
      (overlapIso hA hB).hom ≫ (overlapOpens hB hA).ι ≫ structureMorphism B := by
  rw [← cancel_epi (joinIsoLeft hA hB).hom, joinIsoLeft_hom_ι_assoc,
    ← Category.assoc (overlapIso hA hB).hom, overlapIso_hom_ι]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, spec_incl_structureMorphism]

/-- The pullback of two charts is the overlap, with its two maps `fst` and `snd`. -/
theorem isPullback_overlap (i j : J) :
    IsPullback (overlapOpens (hA i) (hA j)).ι
      ((overlapIso (hA i) (hA j)).hom ≫ (overlapOpens (hA j) (hA i)).ι)
      ((openCover A hA).f i) ((openCover A hA).f j) :=
  IsPullback.of_isLimit ((glueData A hA).vPullbackConeIsLimit i j)

/-- The maps of the charts to `Spec k` agree on the overlaps. -/
theorem structureMorphism_pullback_condition (i j : J) :
    pullback.fst ((openCover A hA).f i) ((openCover A hA).f j) ≫ structureMorphism (A i) =
      pullback.snd ((openCover A hA).f i) ((openCover A hA).f j) ≫ structureMorphism (A j) := by
  have h := isPullback_overlap A hA i j
  refine (cancel_epi h.isoPullback.hom).mp ?_
  calc h.isoPullback.hom ≫ pullback.fst ((openCover A hA).f i) ((openCover A hA).f j) ≫
        structureMorphism (A i)
      _ = (overlapOpens (hA i) (hA j)).ι ≫ structureMorphism (A i) :=
        h.isoPullback_hom_fst_assoc _
      _ = ((overlapIso (hA i) (hA j)).hom ≫ (overlapOpens (hA j) (hA i)).ι) ≫
          structureMorphism (A j) := by
        rw [Category.assoc]
        exact overlapOpens_ι_structureMorphism (hA i) (hA j)
      _ = h.isoPullback.hom ≫ pullback.snd ((openCover A hA).f i) ((openCover A hA).f j) ≫
          structureMorphism (A j) := (h.isoPullback_hom_snd_assoc _).symm

/-- **The structure morphism of the glued scheme.** The map to `Spec k` glued from the maps `Spec (A i) ⟶ Spec k`. -/
noncomputable def toSpec : gluedScheme A hA ⟶ Spec (CommRingCat.of k) :=
  (openCover A hA).glueMorphisms (fun i => structureMorphism (A i))
    (structureMorphism_pullback_condition A hA)

/-- On the chart `Spec (A i)`, the structure morphism is the map `Spec (A i) ⟶ Spec k`. -/
@[reassoc (attr := simp)]
theorem openCover_f_toSpec (i : J) :
    (openCover A hA).f i ≫ toSpec A hA = structureMorphism (A i) :=
  (openCover A hA).ι_glueMorphisms _ _ i

set_option backward.isDefEq.respectTransparency false in
/-- The structure morphism of the glued scheme is locally of finite type. -/
theorem locallyOfFiniteType_toSpec : LocallyOfFiniteType (toSpec A hA) := by
  refine IsZariskiLocalAtSource.of_openCover (openCover A hA) fun i => ?_
  exact (congrArg (fun g => LocallyOfFiniteType g) (openCover_f_toSpec A hA i)).mpr
    (locallyOfFiniteType_structureMorphism (hA i))

/-- If there are finitely many charts, then the structure morphism of the glued scheme is quasi-compact. -/
theorem quasiCompact_toSpec [Finite J] : QuasiCompact (toSpec A hA) := by
  have : Finite (openCover A hA).I₀ := ‹Finite J›
  have : ∀ i, CompactSpace ((openCover A hA).X i) := fun i =>
    (inferInstance : CompactSpace (Spec (CommRingCat.of (A i))))
  have : CompactSpace (gluedScheme A hA) := (openCover A hA).compactSpace
  exact (quasiCompact_iff_compactSpace _).mpr inferInstance

/-- The glued scheme is reduced: each chart is a domain. -/
theorem isReduced_gluedScheme : IsReduced (gluedScheme A hA) := by
  have : ∀ i, IsReduced ((openCover A hA).X i) := fun i =>
    (inferInstance : IsReduced (Spec (CommRingCat.of (A i))))
  exact IsReduced.of_openCover (𝒰 := openCover A hA)

end Structure

/-! ### The intersection of two charts -/

section Intersection

variable {J : Type u} (A : J → Subalgebra k K) (hA : ∀ i, (A i).FG)

/-- If the open set `joinOpens` is all of `Spec (A ⊔ B)`, then its open immersion is an isomorphism. -/
theorem isIso_joinOpens_ι {A B : Subalgebra k K} {hA : A.FG} {hB : B.FG}
    (h : joinOpens hA hB = ⊤) : IsIso (joinOpens hA hB).ι :=
  isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by rw [Scheme.Opens.opensRange_ι, h])

/-- **The intersection of two charts is the spectrum of the join.** If each local ring of `A i ⊔ A j` is a local ring of `A i` and of `A j`, then the pullback of the charts `Spec (A i)` and `Spec (A j)` in the glued scheme is `Spec (A i ⊔ A j)`. -/
noncomputable def joinPullbackIso (i j : J) (h : joinOpens (hA i) (hA j) = ⊤) :
    Spec (CommRingCat.of ↥(A i ⊔ A j)) ≅ pullback ((openCover A hA).f i) ((openCover A hA).f j) :=
  haveI := isIso_joinOpens_ι h
  (asIso (joinOpens (hA i) (hA j)).ι).symm ≪≫ joinIsoLeft (hA i) (hA j) ≪≫
    (isPullback_overlap A hA i j).isoPullback

/-- The first map of the intersection to a chart is the map `Spec (A i ⊔ A j) ⟶ Spec (A i)`. -/
@[reassoc (attr := simp)]
theorem joinPullbackIso_hom_fst (i j : J) (h : joinOpens (hA i) (hA j) = ⊤) :
    (joinPullbackIso A hA i j h).hom ≫ pullback.fst _ _ = Spec.map (incl le_sup_left) := by
  have := isIso_joinOpens_ι h
  have h₁ : (isPullback_overlap A hA i j).isoPullback.hom ≫
      pullback.fst ((openCover A hA).f i) ((openCover A hA).f j) =
      (overlapOpens (hA i) (hA j)).ι := IsPullback.isoPullback_hom_fst _
  change inv (joinOpens (hA i) (hA j)).ι ≫ (joinIsoLeft (hA i) (hA j)).hom ≫
    (isPullback_overlap A hA i j).isoPullback.hom ≫
      pullback.fst ((openCover A hA).f i) ((openCover A hA).f j) = _
  rw [h₁]
  exact (IsIso.inv_comp_eq _).mpr (joinIsoLeft_hom_ι _ _)

/-- The second map of the intersection to a chart is the map `Spec (A i ⊔ A j) ⟶ Spec (A j)`. -/
@[reassoc (attr := simp)]
theorem joinPullbackIso_hom_snd (i j : J) (h : joinOpens (hA i) (hA j) = ⊤) :
    (joinPullbackIso A hA i j h).hom ≫ pullback.snd _ _ = Spec.map (incl le_sup_right) := by
  have := isIso_joinOpens_ι h
  have h₂ : (isPullback_overlap A hA i j).isoPullback.hom ≫
      pullback.snd ((openCover A hA).f i) ((openCover A hA).f j) =
      (overlapIso (hA i) (hA j)).hom ≫ (overlapOpens (hA j) (hA i)).ι :=
    IsPullback.isoPullback_hom_snd _
  change inv (joinOpens (hA i) (hA j)).ι ≫ (joinIsoLeft (hA i) (hA j)).hom ≫
    (isPullback_overlap A hA i j).isoPullback.hom ≫
      pullback.snd ((openCover A hA).f i) ((openCover A hA).f j) = _
  rw [h₂, overlapIso_hom_ι]
  exact (IsIso.inv_comp_eq _).mpr (Iso.hom_inv_id_assoc _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **The diagonal on two charts is a closed immersion.** If the intersection of the charts `Spec (A i)` and `Spec (A j)` is `Spec (A i ⊔ A j)`, then the map of the intersection to `Spec (A i) ×_k Spec (A j) = Spec (A i ⊗[k] A j)` is a closed immersion. It is the map of the surjection `A i ⊗[k] A j → A i ⊔ A j`. -/
theorem isClosedImmersion_mapDesc (i j : J) (h : joinOpens (hA i) (hA j) = ⊤) :
    IsClosedImmersion (pullback.mapDesc ((openCover A hA).f i) ((openCover A hA).f j)
      (toSpec A hA)) := by
  have key : (joinPullbackIso A hA i j h).hom ≫
      pullback.mapDesc ((openCover A hA).f i) ((openCover A hA).f j) (toSpec A hA) =
      Spec.map (CommRingCat.ofHom (joinMap (A i) (A j)).toRingHom) ≫
        (pullbackSpecIso k (A i) (A j)).inv ≫
        (pullback.congrHom (openCover_f_toSpec A hA i).symm
          (openCover_f_toSpec A hA j).symm).hom := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, pullback.congrHom_hom,
        joinPullbackIso_hom_fst]
      erw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
      congr 1
      ext a
      simp [incl]
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, pullback.congrHom_hom,
        joinPullbackIso_hom_snd]
      erw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
      congr 1
      ext b
      simp [incl]
  have : IsClosedImmersion (Spec.map (CommRingCat.ofHom (joinMap (A i) (A j)).toRingHom)) :=
    IsClosedImmersion.spec_of_surjective _ (joinMap_surjective (A i) (A j))
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion
    (joinPullbackIso A hA i j h).hom, key]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- **The glued scheme is separated.** If for each two charts `A i` and `A j`, each local ring of `A i ⊔ A j` is a local ring of `A i` and of `A j`, then the structure morphism of the glued scheme is separated. -/
theorem isSeparated_toSpec (h : ∀ i j, joinOpens (hA i) (hA j) = ⊤) :
    IsSeparated (toSpec A hA) := by
  refine ⟨(HasAffineProperty.diagonal_iff (P := @IsClosedImmersion) (f := toSpec A hA)).mp ?_⟩
  have := HasAffineProperty.isLocal_affineProperty @IsClosedImmersion
  have : ∀ i, IsAffine ((openCover A hA).X i) := fun i =>
    (inferInstance : IsAffine (Spec (CommRingCat.of (A i))))
  refine AffineTargetMorphismProperty.diagonal_of_openCover_source _ (openCover A hA)
    fun i j => ?_
  exact (HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion)).mp
    (isClosedImmersion_mapDesc A hA i j (h i j))

end Intersection

/-! ### The scheme of a model -/

section Model

variable {M : Set (Subalgebra k K)} (hM : IsModel k M)

/-- **The structure morphism of the scheme of a model.** It is glued from the maps `Spec A ⟶ Spec k`, for `A` in `M`. -/
noncomputable def modelToSpec : modelScheme hM ⟶ Spec (CommRingCat.of k) :=
  toSpec _ (fg_of_isModel hM)

/-- On the chart `Spec A`, the structure morphism of the scheme of a model is the map `Spec A ⟶ Spec k`. -/
@[reassoc (attr := simp)]
theorem modelChartι_modelToSpec (A : M) :
    modelChartι hM A ≫ modelToSpec hM = structureMorphism (A : Subalgebra k K) :=
  openCover_f_toSpec _ (fg_of_isModel hM) A

/-- **The intersection of two charts of a model is affine.** For charts `A` and `B` of a model, the pullback of `Spec A` and `Spec B` in the scheme of the model is `Spec (A ⊔ B)`. -/
noncomputable def modelChartPullbackIso (A B : M) :
    Spec (CommRingCat.of ↥((A : Subalgebra k K) ⊔ B)) ≅
      pullback (modelChartι hM A) (modelChartι hM B) :=
  joinPullbackIso _ (fg_of_isModel hM) A B (joinOpens_eq_top hM A.2 B.2 _ _)

/-- The first map of the intersection of two charts of a model is `Spec (A ⊔ B) ⟶ Spec A`. -/
@[reassoc (attr := simp)]
theorem modelChartPullbackIso_hom_fst (A B : M) :
    (modelChartPullbackIso hM A B).hom ≫ pullback.fst _ _ = Spec.map (incl le_sup_left) :=
  joinPullbackIso_hom_fst _ _ A B _

/-- The second map of the intersection of two charts of a model is `Spec (A ⊔ B) ⟶ Spec B`. -/
@[reassoc (attr := simp)]
theorem modelChartPullbackIso_hom_snd (A B : M) :
    (modelChartPullbackIso hM A B).hom ≫ pullback.snd _ _ = Spec.map (incl le_sup_right) :=
  joinPullbackIso_hom_snd _ _ A B _

/-- **The intersection of two charts of a model is affine.** -/
theorem isAffine_pullback_modelChartι (A B : M) :
    IsAffine (pullback (modelChartι hM A) (modelChartι hM B)) :=
  .of_isIso (modelChartPullbackIso hM A B).inv

/-- The structure morphism of the scheme of a model is locally of finite type. -/
theorem locallyOfFiniteType_modelToSpec : LocallyOfFiniteType (modelToSpec hM) :=
  locallyOfFiniteType_toSpec _ (fg_of_isModel hM)

/-- The structure morphism of the scheme of a model is quasi-compact, since a model has finitely many charts. -/
theorem quasiCompact_modelToSpec : QuasiCompact (modelToSpec hM) :=
  have : Finite M := hM.2.1.to_subtype
  quasiCompact_toSpec _ (fg_of_isModel hM)

/-- **The scheme of a model is separated over `k`.** -/
theorem isSeparated_modelToSpec : IsSeparated (modelToSpec hM) :=
  isSeparated_toSpec _ (fg_of_isModel hM) fun A B => joinOpens_eq_top hM A.2 B.2 _ _

/-- The scheme of a model is reduced. -/
theorem isReduced_modelScheme : IsReduced (modelScheme hM) :=
  isReduced_gluedScheme _ (fg_of_isModel hM)

/-- **The scheme of a model is a variety over `k`.** It is reduced, separated, and of finite type over `k`. -/
theorem isVariety_modelScheme : IsVariety (modelScheme hM) (modelToSpec hM) where
  reduced := isReduced_modelScheme hM
  finiteType := locallyOfFiniteType_modelToSpec hM
  quasiCompact := quasiCompact_modelToSpec hM
  separated := isSeparated_modelToSpec hM

end Model

/-! ### The scheme of a model is integral -/

section Integral

/-- The zero prime of a chart `B`, as a point of `Spec B`. -/
def zeroPrime (B : Subalgebra k K) : Spec (CommRingCat.of B) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B)

/-- If `K` is the fraction field of `B`, then the local ring of `B` at the zero prime is `K`. -/
theorem localSubalgebra_zeroPrime (B : Subalgebra k K) (hB : IsFractionRing B K) :
    localSubalgebra B (prime (zeroPrime B)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective B z
  refine ⟨a, s, fun h => nonZeroDivisors.ne_zero hs (Ideal.mem_bot.mp h), rfl⟩

variable {J : Type u} (A : J → Subalgebra k K) (hA : ∀ i, (A i).FG)

/-- All charts have the same generic point in the glued scheme. -/
theorem chartι_zeroPrime_eq (hK : ∀ i, IsFractionRing (A i) K) (i j : J) :
    chartι A hA i (zeroPrime (A i)) = chartι A hA j (zeroPrime (A j)) :=
  (chartι_eq_iff A hA _ _).mpr
    ((localSubalgebra_zeroPrime (A i) (hK i)).trans (localSubalgebra_zeroPrime (A j) (hK j)).symm)

/-- **The generic point of a chart is dense in the glued scheme.** -/
theorem closure_chartι_zeroPrime (hK : ∀ i, IsFractionRing (A i) K) (i : J) :
    closure {chartι A hA i (zeroPrime (A i))} = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨j, y, rfl⟩ := exists_chartι_eq A hA x
  rw [chartι_zeroPrime_eq A hA hK i j]
  have hy : y ∈ closure {zeroPrime (A j)} :=
    (PrimeSpectrum.le_iff_mem_closure (zeroPrime (A j)) y).mp
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp bot_le)
  have := image_closure_subset_closure_image (chartι A hA j).continuous (Set.mem_image_of_mem _ hy)
  rwa [Set.image_singleton] at this

/-- If there is a chart, then the glued scheme is irreducible. -/
theorem irreducibleSpace_gluedScheme [Nonempty J] (hK : ∀ i, IsFractionRing (A i) K) :
    IrreducibleSpace (gluedScheme A hA) := by
  obtain ⟨i⟩ := ‹Nonempty J›
  rw [irreducibleSpace_def, Set.top_eq_univ, ← closure_chartι_zeroPrime A hA hK i]
  exact isIrreducible_singleton.closure

/-- **The glued scheme is integral.** If there is a chart, and `K` is the fraction field of each chart, then the glued scheme is integral. -/
theorem isIntegral_gluedScheme [Nonempty J] (hK : ∀ i, IsFractionRing (A i) K) :
    IsIntegral (gluedScheme A hA) := by
  have := irreducibleSpace_gluedScheme A hA hK
  have := isReduced_gluedScheme A hA
  exact isIntegral_of_irreducibleSpace_of_isReduced _

variable {M : Set (Subalgebra k K)} (hM : IsModel k M)

/-- **The scheme of a model is integral.** -/
instance isIntegral_modelScheme : IsIntegral (modelScheme hM) :=
  have : Nonempty M := hM.1.to_subtype
  isIntegral_gluedScheme _ (fg_of_isModel hM) fun A => (hM.2.2.1 A A.2).2

/-- The generic point of the scheme of a model is the zero prime of any chart. -/
theorem genericPoint_modelScheme (A : M) :
    genericPoint (modelScheme hM) = modelChartι hM A (zeroPrime (A : Subalgebra k K)) :=
  (genericPoint_spec (modelScheme hM)).eq
    (closure_chartι_zeroPrime _ (fg_of_isModel hM) (fun A => (hM.2.2.1 A A.2).2) A)

/-- **The function field of the scheme of a model is `K`.** The isomorphism goes through the stalk at the zero prime of a chart `A`. -/
noncomputable def modelFunctionFieldEquiv (A : M) : (modelScheme hM).functionField ≃+* K :=
  ((modelScheme hM).presheaf.stalkCongr
      (.of_eq (genericPoint_modelScheme hM A))).commRingCatIsoToRingEquiv.trans <|
    (stalkChartEquiv _ (fg_of_isModel hM) A _).trans <|
      (stalkEquiv (A : Subalgebra k K) _).trans <|
        (Subalgebra.equivOfEq _ _
          (localSubalgebra_zeroPrime (A : Subalgebra k K) (hM.2.2.1 A A.2).2)).toRingEquiv.trans
          Subalgebra.topEquiv.toRingEquiv

end Integral

end Singularity.T8ModelSchemeSeparated

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8ModelSchemeSeparated

/-!
# Maps between the schemes of two models

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). It is parts 3 and 4 of the dictionary between the models of Zariski and schemes, Proposition 12.14.5 of the handbook. The file `Singularity/Valuation/T8ModelSchemeData.lean` glues the charts `Spec A` of a model `M` into one scheme, the scheme of the model. This file builds the map of schemes that a domination of models gives, and shows that it is an open immersion when the local rings of the first model are local rings of the second.

All the rings are subrings of the one field `K`. The scheme of a model has values in `K` on its stalks (`modelValues`): the stalk at a point is the local ring of the point, a subring of `K`. A map of schemes is a `K`-map if it keeps these values. The open immersions of the charts are `K`-maps (`isKMap_modelChartι`).

Let `W` dominate `M`. Let `B` be a chart of `W` and `A` a chart of `M`. On the open set of the primes `P` of `B` with `A ⊆ B_P`, the map to `Spec A` is the map of the inclusion `A ⊆ B ⊔ A`, on the overlap of `B` with `B ⊔ A` (`domMap`). The domination says that these open sets cover `Spec B`. Two of these maps agree on the overlaps. On a point with local ring `B_P`, the charts `A` and `A'` are both in `B_P`, so the two maps go through `Spec (A ⊔ A')`. Maps into a chart that keep the values are equal (`T8ModelSchemeData.ext_of_isKMap`), and the intersection of the charts `Spec A` and `Spec A'` is `Spec (A ⊔ A')`. So the maps glue to a map of the schemes (`modelMap`).

If each local ring of `W` is a local ring of `M`, then each prime `Q` of a chart `D` of `W` is in the overlap of `D` with a chart `C` of `M`. On this overlap the map is the gluing isomorphism of `D` and `C`, an open immersion. The map keeps the local rings, so it is one to one on points. So it is an open immersion.

## Main definitions

* `gluedValues A hA`, `modelValues hM`: the values in `K` on the stalks of a glued scheme and of the scheme of a model.
* `domOpens hB hA`: the open subset of `Spec B` of the primes `P` with `A ⊆ B_P`.
* `domMap hB hA`: the map from this open subset to `Spec A`.
* `domCover hW hM h`: the open cover of the scheme of `W` by these open subsets, for a domination `h`.
* `modelMap hW hM h`: the map from the scheme of `W` to the scheme of `M`.

## Main results

* `isKMap_chartι`, `gluedValues_injective`: the charts of a glued scheme are `K`-maps, and the values are injective.
* `domMap_comp_eq`: two local maps agree on their overlap.
* `isKMap_modelMap`: the map of the schemes is a `K`-map.
* `modelMap_modelToSpec`: the map of the schemes is a map over `Spec k`.
* `modelMap_overlap`: on the overlap of a chart `D` of `W` with a chart `C` of `M`, the map is the gluing isomorphism of `D` and `C`.
* `modelLocalRing_modelMap`: if each local ring of `W` is a local ring of `M`, then the map keeps the local rings.
* `isOpenImmersion_modelMap`: if each local ring of `W` is a local ring of `M`, then the map is an open immersion.

## The choices

The domination is `Singularity.ModelDominates`, in the form with valuations. The open cover of the scheme of `W` is indexed by the pairs of a chart of `W` and a chart of `M`. The map is built with `AlgebraicGeometry.Scheme.Cover.glueMorphisms` of Mathlib. The values in `K` on a glued scheme are defined with a chosen chart at each point, and they do not depend on the chart.

## What is not proved

This file does not prove that a `K`-map between the schemes of two models is unique, or that a `K`-map comes from a domination. It does not prove that the map of the schemes is proper.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977, Chapter II, Section 2, Exercise 2.12.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 9, Proposition 12.14.5.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing Topology

universe u

namespace Singularity.T8ModelSchemeMaps

open T8Statements T8Join T8ModelScheme T8ModelGlue T8ModelSchemeGlue T8ModelSchemeData
  T8ModelSchemeSeparated T8Reductions

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Maps that keep the values in `K` -/

section KMap

variable {X Y : Scheme.{u}}

/-- The stalk maps of two equal maps are the same, up to the identification of the stalks at the image points. -/
theorem stalkMap_apply_of_eq {f g : X ⟶ Y} (hfg : f = g) (x : X) (h : g x = f x)
    (s : Y.presheaf.stalk (g x)) :
    f.stalkMap x ((Y.presheaf.stalkCongr (.of_eq h)).hom s) = g.stalkMap x s := by
  subst hfg
  simp [TopCat.Presheaf.stalkCongr, TopCat.Presheaf.stalkSpecializes_refl]

/-- Let `a ≫ ja = b ≫ jb`, with `a` and `b` two `K`-maps from `P`. Then the values of a stalk element at the two images of a point of `P` agree. -/
theorem values_eq_of_comp_eq {P U U' : Scheme.{u}} {eP : ∀ p : P, P.presheaf.stalk p →+* K}
    {eU : ∀ x : U, U.presheaf.stalk x →+* K} {eU' : ∀ x : U', U'.presheaf.stalk x →+* K}
    {a : P ⟶ U} {b : P ⟶ U'} {ja : U ⟶ X} {jb : U' ⟶ X} (ha : IsKMap eP eU a)
    (hb : IsKMap eP eU' b) (hab : a ≫ ja = b ≫ jb) (p : P) (h : jb (b p) = ja (a p))
    (s : X.presheaf.stalk (jb (b p))) :
    eU (a p) (ja.stalkMap (a p) ((X.presheaf.stalkCongr (.of_eq h)).hom s)) =
      eU' (b p) (jb.stalkMap (b p) s) := by
  rw [← ha p, ← hb p]
  refine (congrArg (eP p) (ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp a ja p)
    ((X.presheaf.stalkCongr (.of_eq h)).hom s))).symm.trans ?_
  refine Eq.trans ?_ (congrArg (eP p) (ConcreteCategory.congr_hom
    (Scheme.Hom.stalkMap_comp b jb p) s))
  exact congrArg (eP p) (stalkMap_apply_of_eq hab p h s)

/-- If an open immersion `j` is a `K`-map, then the values that `j` carries back are the values of its source. -/
theorem pullValues_eq_of_isKMap (j : X ⟶ Y) [IsOpenImmersion j]
    {eX : ∀ x : X, X.presheaf.stalk x →+* K} {eY : ∀ y : Y, Y.presheaf.stalk y →+* K}
    (h : IsKMap eX eY j) : pullValues j eY = eX := by
  funext x
  ext s
  simp only [pullValues, RingHom.comp_apply]
  rw [← h x]
  simp

/-- **A map is a `K`-map if it is one on an open cover.** -/
theorem isKMap_of_cover (𝒰 : X.OpenCover) {eX : ∀ x : X, X.presheaf.stalk x →+* K}
    {eY : ∀ y : Y, Y.presheaf.stalk y →+* K}
    (eU : ∀ i, ∀ x : 𝒰.X i, (𝒰.X i).presheaf.stalk x →+* K)
    (hj : ∀ i, IsKMap (eU i) eX (𝒰.f i)) {f : X ⟶ Y} (hf : ∀ i, IsKMap (eU i) eY (𝒰.f i ≫ f)) :
    IsKMap eX eY f := by
  intro x s
  obtain ⟨i, p, rfl⟩ := 𝒰.exists_eq x
  refine (hj i p _).symm.trans ?_
  refine (congrArg (eU i p)
    (ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp (𝒰.f i) f p) s).symm).trans ?_
  exact hf i p s

/-- For `A ⊆ C`, the map `Spec C ⟶ Spec A` is a `K`-map. -/
theorem isKMap_specMap_incl {A C : Subalgebra k K} (h : A ≤ C) :
    IsKMap (specValues C) (specValues A) (Spec.map (incl h)) :=
  fun R x => stalkEquiv_stalkMap h R x

end KMap

/-! ### The values in `K` on a glued scheme -/

section Glued

variable {J : Type u} (A : J → Subalgebra k K) (hA : ∀ i, (A i).FG)

/-- A chart that contains a point of the glued scheme. -/
noncomputable def chartIdx (x : gluedScheme A hA) : J :=
  (exists_chartι_eq A hA x).choose

/-- A point of the chosen chart over a point of the glued scheme. -/
noncomputable def chartPt (x : gluedScheme A hA) : Spec (CommRingCat.of (A (chartIdx A hA x))) :=
  (exists_chartι_eq A hA x).choose_spec.choose

theorem chartι_chartPt (x : gluedScheme A hA) :
    chartι A hA (chartIdx A hA x) (chartPt A hA x) = x :=
  (exists_chartι_eq A hA x).choose_spec.choose_spec

/-- **The values in `K` on the stalks of the glued scheme.** The value of an element of the stalk at `x` is its value in the stalk of a chart over `x`. -/
noncomputable def gluedValues (x : gluedScheme A hA) : (gluedScheme A hA).presheaf.stalk x →+* K :=
  (specValues (A (chartIdx A hA x)) (chartPt A hA x)).comp
    (((chartι A hA (chartIdx A hA x)).stalkMap (chartPt A hA x)).hom.comp
      ((gluedScheme A hA).presheaf.stalkCongr (.of_eq (chartι_chartPt A hA x).symm)).hom.hom)

/-- The values of the two charts over a point of the overlap of two charts agree. -/
theorem specValues_chartι_eq_of_overlap {i j : J} (p : (overlapOpens (hA i) (hA j)).toScheme)
    (y : Spec (CommRingCat.of (A i))) (z : Spec (CommRingCat.of (A j)))
    (hp : (overlapOpens (hA i) (hA j)).ι p = y)
    (hq : (overlapOpens (hA j) (hA i)).ι ((overlapIso (hA i) (hA j)).hom p) = z)
    (h : chartι A hA j z = chartι A hA i y)
    (s : (gluedScheme A hA).presheaf.stalk (chartι A hA j z)) :
    specValues (A i) y ((chartι A hA i).stalkMap y
      (((gluedScheme A hA).presheaf.stalkCongr (.of_eq h)).hom s)) =
      specValues (A j) z ((chartι A hA j).stalkMap z s) := by
  subst hp hq
  exact values_eq_of_comp_eq (isKMap_overlapOpens_ι (hA i) (hA j))
    (isKMap_overlapIso_hom_ι (hA i) (hA j))
    (by rw [Category.assoc]; exact ((glueData A hA).glue_condition i j).symm) p h s

/-- The values of the two charts over one point of the glued scheme agree. -/
theorem specValues_chartι_eq {i j : J} (y : Spec (CommRingCat.of (A i)))
    (z : Spec (CommRingCat.of (A j))) (h : chartι A hA j z = chartι A hA i y)
    (s : (gluedScheme A hA).presheaf.stalk (chartι A hA j z)) :
    specValues (A i) y ((chartι A hA i).stalkMap y
      (((gluedScheme A hA).presheaf.stalkCongr (.of_eq h)).hom s)) =
      specValues (A j) z ((chartι A hA j).stalkMap z s) := by
  obtain ⟨p, hp, hq⟩ := ((glueData A hA).ι_eq_iff i j y z).mp h.symm
  exact specValues_chartι_eq_of_overlap A hA p y z hp hq h s

/-- **The charts of the glued scheme are `K`-maps.** -/
theorem isKMap_chartι (j : J) : IsKMap (specValues (A j)) (gluedValues A hA) (chartι A hA j) :=
  fun z s => (specValues_chartι_eq A hA (chartPt A hA _) z (chartι_chartPt A hA _).symm s).symm

/-- The values on the stalks of the glued scheme are injective. -/
theorem gluedValues_injective (x : gluedScheme A hA) : Function.Injective (gluedValues A hA x) := by
  obtain ⟨i, y, rfl⟩ := exists_chartι_eq A hA x
  intro s t hst
  rw [← isKMap_chartι A hA i y s, ← isKMap_chartι A hA i y t] at hst
  exact ((ConcreteCategory.isIso_iff_bijective ((chartι A hA i).stalkMap y)).mp
    inferInstance).1 (specValues_injective _ _ hst)

end Glued

/-! ### The values in `K` on the scheme of a model -/

section ModelValues

variable {M : Set (Subalgebra k K)} (hM : IsModel k M)

/-- The values in `K` on the stalks of the scheme of a model. -/
noncomputable def modelValues (x : modelScheme hM) : (modelScheme hM).presheaf.stalk x →+* K :=
  gluedValues (fun A : M => (A : Subalgebra k K)) (fg_of_isModel hM) x

/-- **The charts of the scheme of a model are `K`-maps.** -/
theorem isKMap_modelChartι (A : M) :
    IsKMap (specValues (A : Subalgebra k K)) (modelValues hM) (modelChartι hM A) :=
  isKMap_chartι _ (fg_of_isModel hM) A

/-- The values on the stalks of the scheme of a model are injective. -/
theorem modelValues_injective (x : modelScheme hM) : Function.Injective (modelValues hM x) :=
  gluedValues_injective _ (fg_of_isModel hM) x

/-- Let `O` be an open subset of a chart `Spec B`. If `u ≫ O.ι ≫ modelChartι hM B` is a `K`-map, then `u` is a `K`-map. -/
theorem isKMap_of_comp_modelChartι {Y : Scheme.{u}} {e : ∀ y : Y, Y.presheaf.stalk y →+* K}
    (B : M) {O : (Spec (CommRingCat.of (B : Subalgebra k K))).Opens} {u : Y ⟶ O.toScheme}
    (hu : IsKMap e (modelValues hM) (u ≫ O.ι ≫ modelChartι hM B)) :
    IsKMap e (pullValues O.ι (specValues (B : Subalgebra k K))) u := by
  rw [← Category.assoc] at hu
  have h₁ := isKMap_of_comp (modelChartι hM B) hu
  rw [pullValues_eq_of_isKMap _ (isKMap_modelChartι hM B)] at h₁
  exact isKMap_of_comp _ h₁

end ModelValues

/-! ### The local map to a chart -/

section Local

/-- For a prime `P` of `B`, the prime is in the overlap of `B` with `B ⊔ A` if and only if `A ⊆ B_P`. -/
theorem mem_overlap_sup_iff {B A : Subalgebra k K} {P : PrimeSpectrum B} :
    P ∈ overlap B (B ⊔ A) ↔ A ≤ localSubalgebra B P := by
  refine ⟨fun hP => le_sup_right.trans (le_localSubalgebra_of_mem_overlap hP), fun hA => ?_⟩
  have hC : B ⊔ A ≤ localSubalgebra B P := sup_le (le_localSubalgebra B P) hA
  exact (mem_overlap_iff B (B ⊔ A)).mpr ⟨hC, le_sup_left.trans (le_localSubalgebra _ _)⟩

variable {B A : Subalgebra k K} (hB : B.FG) (hA : A.FG)

/-- The open subset of `Spec B` of the primes `P` with `A ⊆ B_P`. It is the overlap of `B` with `B ⊔ A`. -/
abbrev domOpens : (Spec (CommRingCat.of B)).Opens :=
  overlapOpens hB (hB.sup hA)

/-- **The local map to a chart.** On the primes `P` of `B` with `A ⊆ B_P`, the map to `Spec A`. It goes through the overlap of `B ⊔ A` with `B` and the inclusion `A ⊆ B ⊔ A`. -/
noncomputable def domMap : (domOpens hB hA).toScheme ⟶ Spec (CommRingCat.of A) :=
  ((overlapIso hB (hB.sup hA)).hom ≫ (overlapOpens (hB.sup hA) hB).ι) ≫
    Spec.map (incl (le_sup_right : A ≤ B ⊔ A))

/-- The local map to a chart is a `K`-map. -/
theorem isKMap_domMap :
    IsKMap (overlapValues hB (hB.sup hA)) (specValues A) (domMap hB hA) :=
  isKMap_comp (isKMap_overlapIso_hom_ι _ _) (isKMap_specMap_incl _)

/-- The local map to a chart is a map over `Spec k`. -/
theorem domMap_structureMorphism :
    domMap hB hA ≫ structureMorphism A = (domOpens hB hA).ι ≫ structureMorphism B := by
  rw [domMap, Category.assoc, Category.assoc, spec_incl_structureMorphism]
  exact (overlapOpens_ι_structureMorphism hB (hB.sup hA)).symm

end Local

/-! ### The map of the schemes of two models -/

section Map

variable {W M : Set (Subalgebra k K)} (hW : IsModel k W) (hM : IsModel k M)

/-- If `W` dominates `M`, then each local ring of a chart of `W` contains a chart of `M`. -/
theorem exists_le_localSubalgebra (h : ModelDominates W M) {B : Subalgebra k K} (hB : B ∈ W)
    (P : PrimeSpectrum B) : ∃ A ∈ M, A ≤ localSubalgebra B P := by
  obtain ⟨V, hBV, hc⟩ := exists_valuationCenter_eq B P
  obtain ⟨A, hA, hAB⟩ := h B hB V hBV
  refine ⟨A, hA, fun a ha => ?_⟩
  rw [localSubalgebra_eq_centerLocalSubalgebra hBV hc]
  exact hAB ha

/-- **Two local maps agree on their overlap.** Let `u` and `u'` be maps from `Y` to the open sets of two local maps, for charts `B` and `B'` of `W` and charts `A` and `A'` of `M`. If they agree in the scheme of `W`, and keep injective values, then they agree after the local maps in the scheme of `M`. Both go through `Spec (A ⊔ A')`. -/
theorem domMap_comp_eq {Y : Scheme.{u}} {e : ∀ y : Y, Y.presheaf.stalk y →+* K}
    (he : ∀ y, Function.Injective (e y)) (B B' : W) (A A' : M)
    (u : Y ⟶ (domOpens (fg_of_isModel hW B) (fg_of_isModel hM A)).toScheme)
    (u' : Y ⟶ (domOpens (fg_of_isModel hW B') (fg_of_isModel hM A')).toScheme)
    (hu : IsKMap e (overlapValues (fg_of_isModel hW B)
      ((fg_of_isModel hW B).sup (fg_of_isModel hM A))) u)
    (hu' : IsKMap e (overlapValues (fg_of_isModel hW B')
      ((fg_of_isModel hW B').sup (fg_of_isModel hM A'))) u')
    (huu : u ≫ (domOpens _ _).ι ≫ modelChartι hW B = u' ≫ (domOpens _ _).ι ≫ modelChartι hW B') :
    u ≫ domMap _ _ ≫ modelChartι hM A = u' ≫ domMap _ _ ≫ modelChartι hM A' := by
  have hB := fg_of_isModel hW B
  have hB' := fg_of_isModel hW B'
  have hA := fg_of_isModel hM A
  have hA' := fg_of_isModel hM A'
  have hpt : ∀ y, (A : Subalgebra k K) ⊔ A' ≤
      localSubalgebra (B : Subalgebra k K) (prime ((domOpens hB hA).ι (u y))) := by
    intro y
    have h₁ : (A : Subalgebra k K) ≤
        localSubalgebra (B : Subalgebra k K) (prime ((domOpens hB hA).ι (u y))) :=
      mem_overlap_sup_iff.mp (show prime ((domOpens hB hA).ι (u y)) ∈
        overlap (B : Subalgebra k K) ((B : Subalgebra k K) ⊔ A) from (u y).2)
    have h₂ : (A' : Subalgebra k K) ≤
        localSubalgebra (B' : Subalgebra k K) (prime ((domOpens hB' hA').ι (u' y))) :=
      mem_overlap_sup_iff.mp (show prime ((domOpens hB' hA').ι (u' y)) ∈
        overlap (B' : Subalgebra k K) ((B' : Subalgebra k K) ⊔ A') from (u' y).2)
    have hyy : chartι (fun A : W => (A : Subalgebra k K)) (fg_of_isModel hW) B
        ((domOpens hB hA).ι (u y)) =
        chartι (fun A : W => (A : Subalgebra k K)) (fg_of_isModel hW) B'
        ((domOpens hB' hA').ι (u' y)) :=
      congrArg (fun g : Y ⟶ modelScheme hW => g y) huu
    have h₃ := (chartι_eq_iff _ (fg_of_isModel hW) _ _).mp hyy
    refine sup_le h₁ ?_
    rw [h₃]
    exact h₂
  have hrange : Set.range ⇑(u ≫ (domOpens hB hA).ι) ⊆ Set.range ⇑(domOpens hB (hA.sup hA')).ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact show prime ((domOpens hB hA).ι (u y)) ∈
      overlap (B : Subalgebra k K) ((B : Subalgebra k K) ⊔ ((A : Subalgebra k K) ⊔ A')) from
      mem_overlap_sup_iff.mpr (hpt y)
  set v := IsOpenImmersion.lift (domOpens hB (hA.sup hA')).ι (u ≫ (domOpens hB hA).ι) hrange
  have hv : v ≫ (domOpens hB (hA.sup hA')).ι = u ≫ (domOpens hB hA).ι :=
    IsOpenImmersion.lift_fac _ _ _
  have hvK : IsKMap e (overlapValues hB (hB.sup (hA.sup hA'))) v := by
    refine isKMap_of_comp (domOpens hB (hA.sup hA')).ι ?_
    rw [hv]
    exact isKMap_comp hu (isKMap_overlapOpens_ι hB (hB.sup hA))
  have hk := isKMap_comp hvK (isKMap_domMap hB (hA.sup hA'))
  have e₁ : (v ≫ domMap hB (hA.sup hA')) ≫
      Spec.map (incl (le_sup_left : (A : Subalgebra k K) ≤ (A : Subalgebra k K) ⊔ (A' : Subalgebra k K))) = u ≫ domMap hB hA :=
    ext_of_isKMap he (isKMap_comp hk (isKMap_specMap_incl _))
      (isKMap_comp hu (isKMap_domMap hB hA))
  have e₂ : (v ≫ domMap hB (hA.sup hA')) ≫
      Spec.map (incl (le_sup_right : (A' : Subalgebra k K) ≤ (A : Subalgebra k K) ⊔ (A' : Subalgebra k K))) = u' ≫ domMap hB' hA' :=
    ext_of_isKMap he (isKMap_comp hk (isKMap_specMap_incl _))
      (isKMap_comp hu' (isKMap_domMap hB' hA'))
  have e₃ : Spec.map (incl (le_sup_left : (A : Subalgebra k K) ≤ (A : Subalgebra k K) ⊔ (A' : Subalgebra k K))) ≫ modelChartι hM A =
      Spec.map (incl (le_sup_right : (A' : Subalgebra k K) ≤ (A : Subalgebra k K) ⊔ (A' : Subalgebra k K))) ≫ modelChartι hM A' := by
    rw [← modelChartPullbackIso_hom_fst hM A A', ← modelChartPullbackIso_hom_snd hM A A',
      Category.assoc, Category.assoc, pullback.condition]
  calc u ≫ domMap _ _ ≫ modelChartι hM A = (u ≫ domMap hB hA) ≫ modelChartι hM A :=
        (Category.assoc _ _ _).symm
    _ = (v ≫ domMap hB (hA.sup hA')) ≫ Spec.map (incl le_sup_left) ≫ modelChartι hM A := by
        rw [← e₁]
        simp only [Category.assoc]
    _ = (v ≫ domMap hB (hA.sup hA')) ≫ Spec.map (incl le_sup_right) ≫ modelChartι hM A' := by
        rw [e₃]
    _ = (u' ≫ domMap hB' hA') ≫ modelChartι hM A' := by
        rw [← e₂]
        simp only [Category.assoc]
    _ = u' ≫ domMap _ _ ≫ modelChartι hM A' := Category.assoc _ _ _

/-- **The open cover of the scheme of `W` by the open sets of the local maps.** It is indexed by the pairs of a chart `B` of `W` and a chart `A` of `M`. The piece of `(B, A)` is the open set of the primes `P` of `B` with `A ⊆ B_P`. -/
noncomputable def domCover (h : ModelDominates W M) : (modelScheme hW).OpenCover where
  I₀ := W × M
  X p := (domOpens (fg_of_isModel hW p.1) (fg_of_isModel hM p.2)).toScheme
  f p := (domOpens (fg_of_isModel hW p.1) (fg_of_isModel hM p.2)).ι ≫ modelChartι hW p.1
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun _ => inferInstance⟩
    obtain ⟨B, P, rfl⟩ := exists_chartι_eq (fun A : W => (A : Subalgebra k K)) (fg_of_isModel hW) x
    obtain ⟨A, hA, hP⟩ := exists_le_localSubalgebra h B.2 (prime P)
    have hmem : P ∈ domOpens (fg_of_isModel hW B) (fg_of_isModel hM ⟨A, hA⟩) :=
      show prime P ∈ overlap (B : Subalgebra k K) ((B : Subalgebra k K) ⊔ A) from
        mem_overlap_sup_iff.mpr hP
    exact ⟨(B, ⟨A, hA⟩),
      (⟨P, hmem⟩ : ↥(domOpens (fg_of_isModel hW B) (fg_of_isModel hM ⟨A, hA⟩))), rfl⟩

instance (h : ModelDominates W M) (p : W × M) : IsOpenImmersion ((domCover hW hM h).f p) :=
  show IsOpenImmersion ((domOpens (fg_of_isModel hW p.1) (fg_of_isModel hM p.2)).ι ≫
    modelChartι hW p.1) from inferInstance

/-- The local map of a piece of the cover, into the scheme of `M`. -/
noncomputable def modelDomMap (B : W) (A : M) :
    (domOpens (fg_of_isModel hW B) (fg_of_isModel hM A)).toScheme ⟶ modelScheme hM :=
  domMap (fg_of_isModel hW B) (fg_of_isModel hM A) ≫ modelChartι hM A

/-- The local maps agree on the pieces of the cover. -/
theorem domCover_condition (h : ModelDominates W M) (p q : W × M) :
    pullback.fst ((domCover hW hM h).f p) ((domCover hW hM h).f q) ≫ modelDomMap hW hM p.1 p.2 =
      pullback.snd ((domCover hW hM h).f p) ((domCover hW hM h).f q) ≫
        modelDomMap hW hM q.1 q.2 := by
  have hc := pullback.condition (f := (domCover hW hM h).f p) (g := (domCover hW hM h).f q)
  set e := pullValues (pullback.fst ((domCover hW hM h).f p) ((domCover hW hM h).f q) ≫
    (domCover hW hM h).f p) (modelValues hW)
  have he : ∀ y, Function.Injective (e y) := pullValues_injective _ (modelValues_injective hW)
  have k₁ : IsKMap e (modelValues hW)
      (pullback.fst ((domCover hW hM h).f p) ((domCover hW hM h).f q) ≫
        (domOpens (fg_of_isModel hW p.1) (fg_of_isModel hM p.2)).ι ≫ modelChartι hW p.1) :=
    isKMap_pullValues _ _
  have k₂ : IsKMap e (modelValues hW)
      (pullback.snd ((domCover hW hM h).f p) ((domCover hW hM h).f q) ≫
        (domOpens (fg_of_isModel hW q.1) (fg_of_isModel hM q.2)).ι ≫ modelChartι hW q.1) := by
    have hc' : pullback.snd ((domCover hW hM h).f p) ((domCover hW hM h).f q) ≫
        (domOpens (fg_of_isModel hW q.1) (fg_of_isModel hM q.2)).ι ≫ modelChartι hW q.1 =
        pullback.fst ((domCover hW hM h).f p) ((domCover hW hM h).f q) ≫
        (domOpens (fg_of_isModel hW p.1) (fg_of_isModel hM p.2)).ι ≫ modelChartι hW p.1 :=
      hc.symm
    rw [hc']
    exact k₁
  exact domMap_comp_eq hW hM he p.1 q.1 p.2 q.2 (pullback.fst _ _) (pullback.snd _ _)
    (isKMap_of_comp_modelChartι hW p.1 k₁) (isKMap_of_comp_modelChartι hW q.1 k₂) hc

/-- **The map of the schemes of two models.** If `W` dominates `M`, then the local maps glue to a map from the scheme of `W` to the scheme of `M`. -/
noncomputable def modelMap (h : ModelDominates W M) : modelScheme hW ⟶ modelScheme hM :=
  (domCover hW hM h).glueMorphisms (fun p : W × M => modelDomMap hW hM p.1 p.2)
    (domCover_condition hW hM h)

/-- On a piece of the cover, the map of the schemes is the local map. -/
@[reassoc]
theorem domCover_f_modelMap (h : ModelDominates W M) (p : W × M) :
    (domCover hW hM h).f p ≫ modelMap hW hM h = modelDomMap hW hM p.1 p.2 :=
  Scheme.Cover.ι_glueMorphisms (domCover hW hM h) (fun p : W × M => modelDomMap hW hM p.1 p.2)
    (domCover_condition hW hM h) p

/-- On the open set of the primes `P` of a chart `B` of `W` with `A ⊆ B_P`, the map of the schemes is the local map to `Spec A`. -/
theorem domOpens_ι_modelMap (h : ModelDominates W M) (B : W) (A : M) :
    (domOpens (fg_of_isModel hW B) (fg_of_isModel hM A)).ι ≫ modelChartι hW B ≫ modelMap hW hM h =
      domMap (fg_of_isModel hW B) (fg_of_isModel hM A) ≫ modelChartι hM A := by
  rw [← Category.assoc]
  exact domCover_f_modelMap hW hM h (B, A)

/-- **The map of the schemes is a `K`-map.** -/
theorem isKMap_modelMap (h : ModelDominates W M) :
    IsKMap (modelValues hW) (modelValues hM) (modelMap hW hM h) := by
  refine isKMap_of_cover (domCover hW hM h)
    (fun p : W × M => overlapValues (fg_of_isModel hW p.1)
      ((fg_of_isModel hW p.1).sup (fg_of_isModel hM p.2)))
    (fun p : W × M => isKMap_comp (isKMap_overlapOpens_ι _ _) (isKMap_modelChartι hW p.1))
    fun p : W × M => ?_
  rw [domCover_f_modelMap]
  exact isKMap_comp (isKMap_domMap _ _) (isKMap_modelChartι hM p.2)

/-- **The map of the schemes is a map over `Spec k`.** -/
theorem modelMap_modelToSpec (h : ModelDominates W M) :
    modelMap hW hM h ≫ modelToSpec hM = modelToSpec hW := by
  refine (domCover hW hM h).hom_ext _ _ fun p : W × M => ?_
  rw [domCover_f_modelMap_assoc]
  change (domMap _ _ ≫ modelChartι hM p.2) ≫ modelToSpec hM =
    ((domOpens _ _).ι ≫ modelChartι hW p.1) ≫ modelToSpec hW
  rw [Category.assoc, modelChartι_modelToSpec, Category.assoc, modelChartι_modelToSpec,
    domMap_structureMorphism]

/-- **On an overlap of two charts, the map of the schemes is the gluing isomorphism.** Let `D` be a chart of `W` and `C` a chart of `M`. On the overlap of `D` with `C`, the map of the schemes is the isomorphism of this overlap with the overlap of `C` with `D`, followed by the chart `Spec C`. -/
theorem modelMap_overlap (h : ModelDominates W M) (D : W) (C : M) :
    (overlapOpens (fg_of_isModel hW D) (fg_of_isModel hM C)).ι ≫ modelChartι hW D ≫
        modelMap hW hM h =
      (overlapIso (fg_of_isModel hW D) (fg_of_isModel hM C)).hom ≫
        (overlapOpens (fg_of_isModel hM C) (fg_of_isModel hW D)).ι ≫ modelChartι hM C := by
  have hle : overlapOpens (fg_of_isModel hW D) (fg_of_isModel hM C) ≤
      domOpens (fg_of_isModel hW D) (fg_of_isModel hM C) := fun P hP =>
    show prime P ∈ overlap (D : Subalgebra k K) ((D : Subalgebra k K) ⊔ C) from
      mem_overlap_sup_iff.mpr (le_localSubalgebra_of_mem_overlap
        (show prime P ∈ overlap (D : Subalgebra k K) (C : Subalgebra k K) from hP))
  have e₁ : (overlapOpens (fg_of_isModel hW D) (fg_of_isModel hM C)).ι =
      (Spec _).homOfLE hle ≫ (domOpens (fg_of_isModel hW D) (fg_of_isModel hM C)).ι :=
    (Scheme.homOfLE_ι _ _).symm
  have k₁ : IsKMap (overlapValues (fg_of_isModel hW D) (fg_of_isModel hM C))
      (overlapValues (fg_of_isModel hW D) ((fg_of_isModel hW D).sup (fg_of_isModel hM C)))
      ((Spec _).homOfLE hle) := by
    refine isKMap_of_comp (domOpens (fg_of_isModel hW D) (fg_of_isModel hM C)).ι ?_
    rw [Scheme.homOfLE_ι]
    exact isKMap_overlapOpens_ι _ _
  have e₂ : (Spec _).homOfLE hle ≫ domMap (fg_of_isModel hW D) (fg_of_isModel hM C) =
      (overlapIso (fg_of_isModel hW D) (fg_of_isModel hM C)).hom ≫
        (overlapOpens (fg_of_isModel hM C) (fg_of_isModel hW D)).ι :=
    ext_of_isKMap (overlapValues_injective _ _) (isKMap_comp k₁ (isKMap_domMap _ _))
      (isKMap_overlapIso_hom_ι _ _)
  rw [e₁, Category.assoc, domOpens_ι_modelMap, ← Category.assoc, e₂, Category.assoc]

end Map

/-! ### Open immersions -/

section Immersion

variable {U M : Set (Subalgebra k K)} (hU : IsModel k U) (hM : IsModel k M)

/-- If each local ring of `U` is a local ring of `M`, then `U` dominates `M`. -/
theorem modelDominates_of_hasLocalRingsIn (h : HasLocalRingsIn U M) : ModelDominates U M := by
  intro D hD V hDV
  obtain ⟨C, hC, -, heq⟩ := h D hD V hDV
  refine ⟨C, hC, fun c hc => ?_⟩
  rw [heq]
  exact le_centerLocalSubalgebra V C hc

/-- If each local ring of `U` is a local ring of `M`, then each prime of a chart `D` of `U` is in the overlap of `D` with a chart of `M`. -/
theorem exists_mem_overlap (h : HasLocalRingsIn U M) {D : Subalgebra k K} (hD : D ∈ U)
    (Q : PrimeSpectrum D) : ∃ C ∈ M, Q ∈ overlap D C := by
  obtain ⟨V, hDV, hc⟩ := exists_valuationCenter_eq D Q
  obtain ⟨C, hC, hCV, heq⟩ := h D hD V hDV
  exact ⟨C, hC, (mem_overlap_iff_exists_valuation D C).mpr ⟨V, hDV, hCV, hc, heq⟩⟩

variable (h : HasLocalRingsIn U M)

/-- **The map keeps the local rings.** If each local ring of `U` is a local ring of `M`, then the local ring in `K` of the image of a point of the scheme of `U` is the local ring of the point. -/
theorem modelLocalRing_modelMap (x : modelScheme hU) :
    modelLocalRing hM (modelMap hU hM (modelDominates_of_hasLocalRingsIn h) x) =
      modelLocalRing hU x := by
  obtain ⟨D, Q, rfl⟩ := exists_chartι_eq (fun A : U => (A : Subalgebra k K)) (fg_of_isModel hU) x
  obtain ⟨C, hC, hQ⟩ := exists_mem_overlap h D.2 (prime Q)
  set pt : (overlapOpens (fg_of_isModel hU D) (fg_of_isModel hM ⟨C, hC⟩)).toScheme :=
    (⟨Q, hQ⟩ : ↥(overlapOpens (fg_of_isModel hU D) (fg_of_isModel hM ⟨C, hC⟩)))
  have e : modelMap hU hM (modelDominates_of_hasLocalRingsIn h) (modelChartι hU D Q) =
      modelChartι hM ⟨C, hC⟩ ((overlapOpens (fg_of_isModel hM ⟨C, hC⟩) (fg_of_isModel hU D)).ι
        ((overlapIso (fg_of_isModel hU D) (fg_of_isModel hM ⟨C, hC⟩)).hom pt)) :=
    congrArg (fun g => g pt)
      (modelMap_overlap hU hM (modelDominates_of_hasLocalRingsIn h) D ⟨C, hC⟩)
  change modelLocalRing hM (modelMap hU hM _ (modelChartι hU D Q)) =
    modelLocalRing hU (modelChartι hU D Q)
  rw [e, modelLocalRing_modelChartι, modelLocalRing_modelChartι]
  exact localSubalgebra_overlapIso _ _ _

/-- Each point of the scheme of `U` has an open neighborhood on which the map of the schemes is an open immersion. -/
theorem exists_isOpenImmersion_comp (x : modelScheme hU) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ modelScheme hU) (_ : IsOpenImmersion j) (y : Y),
      j y = x ∧ IsOpenImmersion (j ≫ modelMap hU hM (modelDominates_of_hasLocalRingsIn h)) := by
  obtain ⟨D, Q, rfl⟩ := exists_chartι_eq (fun A : U => (A : Subalgebra k K)) (fg_of_isModel hU) x
  obtain ⟨C, hC, hQ⟩ := exists_mem_overlap h D.2 (prime Q)
  set pt : (overlapOpens (fg_of_isModel hU D) (fg_of_isModel hM ⟨C, hC⟩)).toScheme :=
    (⟨Q, hQ⟩ : ↥(overlapOpens (fg_of_isModel hU D) (fg_of_isModel hM ⟨C, hC⟩)))
  refine ⟨_, (overlapOpens (fg_of_isModel hU D) (fg_of_isModel hM ⟨C, hC⟩)).ι ≫
    modelChartι hU D, inferInstance, pt, rfl, ?_⟩
  rw [Category.assoc, modelMap_overlap]
  infer_instance

/-- **A map that is one to one and locally an open immersion is an open immersion.** Let each point of `X` have an open immersion `j` to `X` through the point such that `j ≫ g` is an open immersion. If `g` is one to one, then `g` is an open immersion. -/
theorem isOpenImmersion_of_injective_of_local {X Y : Scheme.{u}} (g : X ⟶ Y)
    (hinj : Function.Injective g)
    (hloc : ∀ x : X, ∃ (Z : Scheme.{u}) (j : Z ⟶ X) (_ : IsOpenImmersion j) (z : Z),
      j z = x ∧ IsOpenImmersion (j ≫ g)) :
    IsOpenImmersion g := by
  have hiso : ∀ x, IsIso (g.stalkMap x) := by
    intro x
    obtain ⟨Z, j, _, z, rfl, _⟩ := hloc x
    have : IsIso (g.stalkMap (j z) ≫ j.stalkMap z) := by
      have h₀ : IsIso ((j ≫ g).stalkMap z) := inferInstance
      rw [Scheme.Hom.stalkMap_comp] at h₀
      exact h₀
    exact IsIso.of_isIso_comp_right _ (j.stalkMap z)
  have hopen : IsOpenMap g := by
    rw [isOpenMap_iff_nhds_le]
    intro x
    obtain ⟨Z, j, _, z, rfl, _⟩ := hloc x
    calc 𝓝 (g (j z)) = 𝓝 ((j ≫ g) z) := rfl
      _ ≤ Filter.map (j ≫ g) (𝓝 z) := (j ≫ g).isOpenEmbedding.isOpenMap.nhds_le z
      _ = Filter.map g (Filter.map j (𝓝 z)) := by rw [Filter.map_map]; rfl
      _ ≤ Filter.map g (𝓝 (j z)) := Filter.map_mono (j.continuous.tendsto z)
  exact IsOpenImmersion.of_isIso_stalkMap g
    (.of_continuous_injective_isOpenMap g.continuous hinj hopen)

/-- **The map of the schemes is an open immersion.** If each local ring of `U` is a local ring of `M`, then the map from the scheme of `U` to the scheme of `M` is an open immersion. -/
theorem isOpenImmersion_modelMap :
    IsOpenImmersion (modelMap hU hM (modelDominates_of_hasLocalRingsIn h)) := by
  refine isOpenImmersion_of_injective_of_local _ (fun x x' hxx => ?_)
    (exists_isOpenImmersion_comp hU hM h)
  apply modelLocalRing_injective hU
  rw [← modelLocalRing_modelMap hU hM h x, ← modelLocalRing_modelMap hU hM h x']
  exact congrArg (modelLocalRing hM) hxx

end Immersion

end Singularity.T8ModelSchemeMaps

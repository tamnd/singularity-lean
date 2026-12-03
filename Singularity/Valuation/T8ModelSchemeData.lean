/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8ModelSchemeGlue

/-!
# The glued scheme of a model

This file is a part of the Lean work on Target T8. It proves one step of box S5b of milestone S16 (#686). The file `Singularity/Valuation/T8ModelSchemeGlue.lean` builds, for two charts `A` and `B`, the isomorphism `overlapIso` of the overlap of `A` with `B` in `Spec A` and the overlap of `B` with `A` in `Spec B`. This file shows that these isomorphisms satisfy the cocycle condition. So the charts of a model glue to one scheme, the scheme of the model.

All the rings are subrings of the one field `K`, and all the maps are "the identity in `K`". The file makes this precise. A family of values in `K` on a scheme `X` is a ring map from each stalk of `X` to `K`. The stalk of `Spec A` at `P` has the value map `A_P ⊆ K`, and an open immersion carries values back. A map of schemes is a `K`-map if it keeps the values on the stalks. The key fact is `ext_of_isKMap`: if the values on `X` are injective, then two `K`-maps from `X` to `Spec A` are equal. The proof compares the maps on global sections: a global section of `X` is determined by its germs, and each germ is determined by its value in `K`. The maps `overlapIso` are `K`-maps, so both sides of the cocycle condition are `K`-maps into a chart, and they are equal.

## Main definitions

* `IsKMap eX eY f`: the map `f` keeps the values in `K` on the stalks.
* `glueData A hA`: the gluing data of a family of finitely generated charts `A i`.
* `gluedScheme A hA`: the glued scheme, with the open immersions `chartι A hA i` of the charts.
* `localRing A hA x`: the local ring in `K` of a point `x` of the glued scheme.
* `modelGlueData hM` and `modelScheme hM`: the gluing data and the scheme of a model `M`.

## Main results

* `ext_of_isKMap`: two `K`-maps into a chart from a scheme with injective values are equal.
* `isKMap_overlapIso_hom`: the isomorphism of two overlaps is a `K`-map.
* `overlapIso_hom_hom`, `overlapIso_inv`, `overlapIso_symm`: the isomorphism of `B` with `A` is the inverse of the isomorphism of `A` with `B`.
* `cocycle`: the cocycle condition on the triple overlaps.
* `chartι_eq_iff`: two points of the charts are the same point of the glued scheme if and only if they have the same local ring in `K`.
* `localRing_injective`, `range_localRing`: the points of the glued scheme are the local rings of the charts, each once.
* `isRegularScheme_gluedScheme_iff`, `isRegularScheme_modelScheme_iff`: the scheme of a model is regular if and only if the model is regular.

## The choices

The charts are indexed by a type `J` in the universe of `K`, as `Scheme.GlueData` asks. The index set need not be finite. The charts of a model `M` are indexed by the subtype of `M`. The gluing does not use the separatedness condition of `Singularity.T8Statements.IsModel`. It only uses that the charts are finitely generated, so that the overlaps are open.

## What is not proved

This file does not prove that the scheme of a model is separated, or of finite type over `k`. Separatedness uses the separatedness condition of `IsModel`. It is the next step.

## References

* [Har] R. Hartshorne, *Algebraic geometry*, Graduate Texts in Mathematics 52, 1977, Chapter II, Section 2, Exercise 2.12.
* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 9, Section 2.9.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Singularity.T8ModelSchemeData

open T8Statements T8ModelGlue T8ModelSchemeGlue

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-! ### Maps of schemes that are the identity in `K` -/

section KMap

variable {X Y Z : Scheme.{u}}

/-- The values in `K` of the stalks of `Spec A`: the stalk at `P` is the local ring `A_P` in `K`. -/
noncomputable def specValues (A : Subalgebra k K) (P : Spec (CommRingCat.of A)) :
    (Spec (CommRingCat.of A)).presheaf.stalk P →+* K :=
  (localSubalgebra A (prime P)).val.toRingHom.comp (stalkEquiv A P).toRingHom

/-- The value of an element of the stalk of `Spec A` is its image in `A_P ⊆ K`. -/
theorem specValues_apply (A : Subalgebra k K) (P : Spec (CommRingCat.of A))
    (y : (Spec (CommRingCat.of A)).presheaf.stalk P) :
    specValues A P y = (stalkEquiv A P y : K) :=
  rfl

/-- The values on the stalks of `Spec A` are injective. -/
theorem specValues_injective (A : Subalgebra k K) (P : Spec (CommRingCat.of A)) :
    Function.Injective (specValues A P) :=
  Subtype.val_injective.comp (stalkEquiv A P).injective

/-- The germ of a global section `s` of `Spec A` has the value `s` in `K` at each point. -/
theorem specValues_germ (A : Subalgebra k K) (P : Spec (CommRingCat.of A))
    (s : Γ(Spec (CommRingCat.of A), ⊤)) :
    specValues A P ((Spec (CommRingCat.of A)).presheaf.germ ⊤ P trivial s) =
      (((Scheme.ΓSpecIso (CommRingCat.of A)).hom s : A) : K) := by
  rw [specValues_apply, stalkEquiv_apply]
  have h := congrArg (fun f => f.hom s)
    (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A) (x := prime P))
  simp only at h
  erw [h, AlgEquiv.commutes]
  rfl

/-- The map `f` is the identity in `K` on the stalks, for the values `eX` and `eY`. -/
def IsKMap (eX : ∀ x : X, X.presheaf.stalk x →+* K) (eY : ∀ y : Y, Y.presheaf.stalk y →+* K)
    (f : X ⟶ Y) : Prop :=
  ∀ (x : X) (y : Y.presheaf.stalk (f x)), eX x (f.stalkMap x y) = eY (f x) y

/-- The composite of two `K`-maps is a `K`-map. -/
theorem isKMap_comp {eX : ∀ x : X, X.presheaf.stalk x →+* K}
    {eY : ∀ y : Y, Y.presheaf.stalk y →+* K} {eZ : ∀ z : Z, Z.presheaf.stalk z →+* K}
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsKMap eX eY f) (hg : IsKMap eY eZ g) :
    IsKMap eX eZ (f ≫ g) := by
  intro x z
  refine (congrArg (eX x) (ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp f g x) z)).trans ?_
  exact (hf x _).trans (hg (f x) z)

/-- The values in `K` on `X` given by an open immersion `j : X ⟶ Y` and values on `Y`. -/
noncomputable def pullValues (j : X ⟶ Y) [IsOpenImmersion j]
    (eY : ∀ y : Y, Y.presheaf.stalk y →+* K) (x : X) : X.presheaf.stalk x →+* K :=
  (eY (j x)).comp (inv (j.stalkMap x)).hom

/-- An open immersion is a `K`-map for the values that it carries back. -/
theorem isKMap_pullValues (j : X ⟶ Y) [IsOpenImmersion j]
    (eY : ∀ y : Y, Y.presheaf.stalk y →+* K) : IsKMap (pullValues j eY) eY j := by
  intro x y
  simp [pullValues]

/-- Injective values carry back to injective values. -/
theorem pullValues_injective (j : X ⟶ Y) [IsOpenImmersion j]
    {eY : ∀ y : Y, Y.presheaf.stalk y →+* K} (he : ∀ y, Function.Injective (eY y)) (x : X) :
    Function.Injective (pullValues j eY x) :=
  (he (j x)).comp ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).1

/-- If `f ≫ j` is a `K`-map and `j` is an open immersion, then `f` is a `K`-map for the values that `j` carries back. -/
theorem isKMap_of_comp {eX : ∀ x : X, X.presheaf.stalk x →+* K}
    {eZ : ∀ z : Z, Z.presheaf.stalk z →+* K} {f : X ⟶ Y} (j : Y ⟶ Z) [IsOpenImmersion j]
    (h : IsKMap eX eZ (f ≫ j)) : IsKMap eX (pullValues j eZ) f := by
  intro x y
  obtain ⟨z, rfl⟩ : ∃ z, j.stalkMap (f x) z = y := ⟨inv (j.stalkMap (f x)) y, by simp⟩
  have hz := (congrArg (eX x)
    (ConcreteCategory.congr_hom (Scheme.Hom.stalkMap_comp f j x) z)).symm.trans (h x z)
  exact hz.trans (isKMap_pullValues j eZ (f x) z).symm

/-- **Maps into a chart that are the identity in `K` are equal.** Let `X` have injective values in `K` on its stalks. Two maps `X ⟶ Spec A` that are the identity in `K` on the stalks are equal. -/
theorem ext_of_isKMap {e : ∀ x : X, X.presheaf.stalk x →+* K}
    (he : ∀ x, Function.Injective (e x)) {A : Subalgebra k K}
    {f g : X ⟶ Spec (CommRingCat.of A)} (hf : IsKMap e (specValues A) f)
    (hg : IsKMap e (specValues A) g) : f = g := by
  refine ext_of_isAffine (CommRingCat.hom_ext (RingHom.ext fun s => ?_))
  refine TopCat.Presheaf.section_ext X.sheaf ⊤ _ _ fun x hx => he x ?_
  have h₁ := (congrArg (e x) (Scheme.Hom.germ_stalkMap_apply f ⊤ x trivial s)).symm.trans
    ((hf x _).trans (specValues_germ A (f x) s))
  have h₂ := (congrArg (e x) (Scheme.Hom.germ_stalkMap_apply g ⊤ x trivial s)).symm.trans
    ((hg x _).trans (specValues_germ A (g x) s))
  exact h₁.trans h₂.symm

end KMap

/-! ### The isomorphism of two overlaps is the identity in `K` -/

section Overlap

variable {A B : Subalgebra k K} (hA : A.FG) (hB : B.FG)

/-- The values in `K` of the stalks of the overlap of `A` with `B`, from its open immersion in `Spec A`. -/
noncomputable def overlapValues : ∀ P : (overlapOpens hA hB).toScheme,
    (overlapOpens hA hB).toScheme.presheaf.stalk P →+* K :=
  pullValues (overlapOpens hA hB).ι (specValues A)

/-- The values on the overlap are injective. -/
theorem overlapValues_injective (P : (overlapOpens hA hB).toScheme) :
    Function.Injective (overlapValues hA hB P) :=
  pullValues_injective _ (specValues_injective A) P

/-- The open immersion of the overlap in `Spec A` is a `K`-map. -/
theorem isKMap_overlapOpens_ι :
    IsKMap (overlapValues hA hB) (specValues A) (overlapOpens hA hB).ι :=
  isKMap_pullValues _ _

/-- The local ring of `B` at the image of `P` under `overlapIso hA hB` is `A_P`. -/
theorem localSubalgebra_overlapIso (P : (overlapOpens hA hB).toScheme) :
    localSubalgebra B (prime ((overlapOpens hB hA).ι ((overlapIso hA hB).hom P))) =
      localSubalgebra A (prime ((overlapOpens hA hB).ι P)) := by
  rw [overlapIso_hom_apply, localSubalgebra_overlapMap]
  rfl

/-- The isomorphism `overlapIso hA hB`, followed by the open immersion in `Spec B`, is the identity in `K` on the stalks. -/
theorem isKMap_overlapIso_hom_ι :
    IsKMap (overlapValues hA hB) (specValues B)
      ((overlapIso hA hB).hom ≫ (overlapOpens hB hA).ι) := by
  intro P x
  have hloc : localSubalgebra B (prime (((overlapIso hA hB).hom ≫ (overlapOpens hB hA).ι) P)) =
      localSubalgebra A (prime ((overlapOpens hA hB).ι P)) :=
    localSubalgebra_overlapIso hA hB P
  have hv : (stalkEquiv B _ x : K) ∈ localSubalgebra A (prime ((overlapOpens hA hB).ι P)) :=
    hloc ▸ (stalkEquiv B _ x).2
  set y := (stalkEquiv A _).symm ⟨_, hv⟩
  have hxy : (stalkEquiv B _ x : K) = stalkEquiv A _ y := by
    simp only [y, RingEquiv.apply_symm_apply]
  rw [overlapIso_stalkMap_eq hA hB P x y hxy]
  exact (isKMap_overlapOpens_ι hA hB P y).trans hxy.symm

/-- The isomorphism `overlapIso hA hB` is the identity in `K` on the stalks. -/
theorem isKMap_overlapIso_hom :
    IsKMap (overlapValues hA hB) (overlapValues hB hA) (overlapIso hA hB).hom :=
  isKMap_of_comp _ (isKMap_overlapIso_hom_ι hA hB)

/-- **The isomorphism of `B` with `A` inverts the isomorphism of `A` with `B`.** Both sides are `K`-maps into `Spec A`, so they are equal by `ext_of_isKMap`. -/
theorem overlapIso_hom_hom :
    (overlapIso hA hB).hom ≫ (overlapIso hB hA).hom = 𝟙 _ := by
  rw [← cancel_mono (overlapOpens hA hB).ι, Category.id_comp]
  exact ext_of_isKMap (overlapValues_injective hA hB)
    (isKMap_comp (isKMap_comp (isKMap_overlapIso_hom hA hB) (isKMap_overlapIso_hom hB hA))
      (isKMap_overlapOpens_ι hA hB))
    (isKMap_overlapOpens_ι hA hB)

/-- The inverse of `overlapIso hA hB` is `overlapIso hB hA`. -/
theorem overlapIso_inv : (overlapIso hA hB).inv = (overlapIso hB hA).hom :=
  Iso.inv_ext (overlapIso_hom_hom hA hB)

/-- **The isomorphism of the overlaps is symmetric.** The isomorphism `overlapIso hB hA` is the inverse of `overlapIso hA hB`. -/
theorem overlapIso_symm : (overlapIso hA hB).symm = overlapIso hB hA :=
  Iso.ext (overlapIso_inv hA hB)

end Overlap

/-! ### The gluing data of a family of charts -/

section Glue

variable {J : Type u} (A : J → Subalgebra k K) (hA : ∀ i, (A i).FG)

/-- The overlap of `A i` with `A j`, as an open subscheme of `Spec (A i)`. -/
noncomputable abbrev V (i j : J) : Scheme.{u} :=
  (overlapOpens (hA i) (hA j)).toScheme

/-- The open immersion of the overlap of `A i` with `A j` in `Spec (A i)`. -/
noncomputable abbrev f (i j : J) : V A hA i j ⟶ Spec (CommRingCat.of (A i)) :=
  (overlapOpens (hA i) (hA j)).ι

/-- The isomorphism of the overlap of `A i` with `A j` and the overlap of `A j` with `A i`. -/
noncomputable abbrev t (i j : J) : V A hA i j ⟶ V A hA j i :=
  (overlapIso (hA i) (hA j)).hom

/-- A point of the overlaps of `A i` with `A j` and with `A l` is in the overlap of `A j` with `A l` after the map `t i j`. -/
theorem range_fst_t_f_subset (i j l : J) :
    Set.range ⇑(pullback.fst (f A hA i j) (f A hA i l) ≫ t A hA i j ≫ f A hA j i) ⊆
      Set.range ⇑(f A hA j l) := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι]
  set p := pullback.fst (f A hA i j) (f A hA i l) x
  set q := pullback.snd (f A hA i j) (f A hA i l) x
  have hpq : (f A hA i j) p = (f A hA i l) q := by
    simp only [p, q, ← Scheme.Hom.comp_apply, pullback.condition]
  obtain ⟨R, hR⟩ := q.2
  refine ⟨R, ?_⟩
  change localSubalgebra (A j) (prime ((overlapOpens (hA j) (hA i)).ι
    ((overlapIso (hA i) (hA j)).hom p))) = _
  rw [overlapIso_hom_apply, localSubalgebra_overlapMap]
  change localSubalgebra (A i) (prime ((f A hA i j) p)) = _
  rw [hpq]
  exact hR

/-- The map `t' i j l` from the triple overlap of `A i` with `A j` and `A l` to the triple overlap of `A j` with `A l` and `A i`. It is `t i j` on the first factor. -/
noncomputable def t' (i j l : J) :
    pullback (f A hA i j) (f A hA i l) ⟶ pullback (f A hA j l) (f A hA j i) :=
  pullback.lift
    (IsOpenImmersion.lift (f A hA j l) _ (range_fst_t_f_subset A hA i j l))
    (pullback.fst _ _ ≫ t A hA i j) (by rw [IsOpenImmersion.lift_fac, Category.assoc])

/-- The map `t' i j l` is compatible with `t i j`. -/
theorem t'_snd (i j l : J) :
    t' A hA i j l ≫ pullback.snd _ _ = pullback.fst _ _ ≫ t A hA i j :=
  pullback.lift_snd _ _ _

/-- The map `t' i j l`, followed by the map to `Spec (A j)`, is `t i j` followed by the map to `Spec (A j)`. -/
theorem t'_fst_f (i j l : J) :
    t' A hA i j l ≫ pullback.fst _ _ ≫ f A hA j l =
      pullback.fst _ _ ≫ t A hA i j ≫ f A hA j i := by
  rw [t', pullback.lift_fst_assoc, IsOpenImmersion.lift_fac]

/-- The values in `K` of the stalks of a triple overlap, from its open immersion in `Spec (A i)`. -/
noncomputable def tripleValues (i j l : J) :
    ∀ x : (pullback (f A hA i j) (f A hA i l) : Scheme.{u}),
      (pullback (f A hA i j) (f A hA i l)).presheaf.stalk x →+* K :=
  pullValues (pullback.fst (f A hA i j) (f A hA i l) ≫ f A hA i j) (specValues (A i))

/-- The values on a triple overlap are injective. -/
theorem tripleValues_injective (i j l : J)
    (x : (pullback (f A hA i j) (f A hA i l) : Scheme.{u})) :
    Function.Injective (tripleValues A hA i j l x) :=
  pullValues_injective _ (specValues_injective (A i)) x

/-- The open immersion of a triple overlap in `Spec (A i)` is a `K`-map. -/
theorem isKMap_fst_f (i j l : J) :
    IsKMap (tripleValues A hA i j l) (specValues (A i))
      (pullback.fst (f A hA i j) (f A hA i l) ≫ f A hA i j) :=
  isKMap_pullValues _ _

/-- The map `t' i j l` of the triple overlaps is a `K`-map. -/
theorem isKMap_t' (i j l : J) :
    IsKMap (tripleValues A hA i j l) (tripleValues A hA j l i) (t' A hA i j l) := by
  refine isKMap_of_comp _ ?_
  rw [t'_fst_f]
  refine isKMap_comp (isKMap_of_comp (f A hA i j) (isKMap_fst_f A hA i j l)) ?_
  exact isKMap_comp (isKMap_overlapIso_hom (hA i) (hA j)) (isKMap_overlapOpens_ι (hA j) (hA i))

/-- **The cocycle condition.** The three maps `t'` around the triple overlaps of `A i`, `A j` and `A l` compose to the identity. Both sides are `K`-maps into `Spec (A i)`, so they are equal by `ext_of_isKMap`. -/
theorem cocycle (i j l : J) :
    t' A hA i j l ≫ t' A hA j l i ≫ t' A hA l i j = 𝟙 _ := by
  rw [← cancel_mono (pullback.fst (f A hA i j) (f A hA i l) ≫ f A hA i j), Category.id_comp]
  exact ext_of_isKMap (tripleValues_injective A hA i j l)
    (isKMap_comp (isKMap_comp (isKMap_t' A hA i j l)
      (isKMap_comp (isKMap_t' A hA j l i) (isKMap_t' A hA l i j))) (isKMap_fst_f A hA i j l))
    (isKMap_fst_f A hA i j l)

/-- The overlap of a chart with itself is the whole chart. -/
theorem isIso_f_self (i : J) : IsIso (f A hA i i) := by
  refine isIso_of_isOpenImmersion_of_opensRange_eq_top _ ?_
  rw [Scheme.Opens.opensRange_ι]
  exact TopologicalSpace.Opens.ext (overlap_self (A i))

/-- **The gluing data of a family of charts.** The schemes `Spec (A i)` are glued along the overlaps. -/
noncomputable def glueData : Scheme.GlueData.{u} where
  J := J
  U i := Spec (CommRingCat.of (A i))
  V p := V A hA p.1 p.2
  f := f A hA
  f_id := isIso_f_self A hA
  t := t A hA
  t_id i := overlapIso_self_hom (hA i)
  t' := t' A hA
  t_fac := t'_snd A hA
  cocycle := cocycle A hA
  f_open _ _ := inferInstance

end Glue

/-! ### The glued scheme of a family of charts -/

section Glued

variable {J : Type u} (A : J → Subalgebra k K) (hA : ∀ i, (A i).FG)

/-- The scheme glued from the charts `Spec (A i)` along their overlaps. -/
noncomputable def gluedScheme : Scheme.{u} :=
  (glueData A hA).glued

/-- The open immersion of the chart `Spec (A i)` in the glued scheme. -/
noncomputable def chartι (i : J) : Spec (CommRingCat.of (A i)) ⟶ gluedScheme A hA :=
  (glueData A hA).ι i

instance (i : J) : IsOpenImmersion (chartι A hA i) :=
  Scheme.GlueData.ι_isOpenImmersion (glueData A hA) i

/-- The charts cover the glued scheme. -/
noncomputable def openCover : (gluedScheme A hA).OpenCover :=
  (glueData A hA).openCover

/-- Each point of the glued scheme is in a chart. -/
theorem exists_chartι_eq (x : gluedScheme A hA) : ∃ i y, chartι A hA i y = x :=
  (glueData A hA).ι_jointly_surjective x

/-- **Two points of the charts are the same point of the glued scheme if and only if they have the same local ring in `K`.** -/
theorem chartι_eq_iff {i j : J} (y : Spec (CommRingCat.of (A i)))
    (z : Spec (CommRingCat.of (A j))) :
    chartι A hA i y = chartι A hA j z ↔
      localSubalgebra (A i) (prime y) = localSubalgebra (A j) (prime z) := by
  refine ((glueData A hA).ι_eq_iff i j y z).trans ?_
  constructor
  · rintro ⟨x, hx, hxz⟩
    have hx' : (overlapOpens (hA i) (hA j)).ι x = y := hx
    have hz' : (overlapOpens (hA j) (hA i)).ι ((overlapIso (hA i) (hA j)).hom x) = z := hxz
    rw [← hx', ← hz']
    exact (localSubalgebra_overlapIso (hA i) (hA j) x).symm
  · intro h
    have hy : y ∈ overlapOpens (hA i) (hA j) :=
      show prime y ∈ overlap (A i) (A j) from ⟨z, h⟩
    refine ⟨⟨y, hy⟩, rfl, ?_⟩
    apply localSubalgebra_injective (A j)
    exact (localSubalgebra_overlapIso (hA i) (hA j) ⟨y, hy⟩).trans h

/-- The local ring in `K` of a point of the glued scheme: the local ring `A_P` of a chart `A` at a prime `P` over the point. -/
noncomputable def localRing (x : gluedScheme A hA) : Subalgebra k K :=
  localSubalgebra (A (exists_chartι_eq A hA x).choose)
    (prime (exists_chartι_eq A hA x).choose_spec.choose)

/-- The local ring of the image of `P` in the glued scheme is `A_P`. -/
theorem localRing_chartι (i : J) (y : Spec (CommRingCat.of (A i))) :
    localRing A hA (chartι A hA i y) = localSubalgebra (A i) (prime y) :=
  (chartι_eq_iff A hA _ y).mp (exists_chartι_eq A hA (chartι A hA i y)).choose_spec.choose_spec

/-- **A point of the glued scheme is determined by its local ring in `K`.** -/
theorem localRing_injective : Function.Injective (localRing A hA) := by
  intro x x' h
  obtain ⟨i, y, rfl⟩ := exists_chartι_eq A hA x
  obtain ⟨j, z, rfl⟩ := exists_chartι_eq A hA x'
  rw [localRing_chartι, localRing_chartι] at h
  exact (chartι_eq_iff A hA y z).mpr h

/-- **The points of the glued scheme are the local rings of the charts.** -/
theorem range_localRing :
    Set.range (localRing A hA) =
      {L | ∃ (i : J) (P : PrimeSpectrum (A i)), localSubalgebra (A i) P = L} := by
  ext L
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨i, y, rfl⟩ := exists_chartι_eq A hA x
    exact ⟨i, y, (localRing_chartι A hA i y).symm⟩
  · rintro ⟨i, P, rfl⟩
    exact ⟨chartι A hA i P, localRing_chartι A hA i P⟩

/-- The stalk of the glued scheme at the image of `y` is the stalk of the chart at `y`. -/
noncomputable def stalkChartEquiv (i : J) (y : Spec (CommRingCat.of (A i))) :
    (gluedScheme A hA).presheaf.stalk (chartι A hA i y) ≃+*
      (Spec (CommRingCat.of (A i))).presheaf.stalk y :=
  (asIso ((chartι A hA i).stalkMap y)).commRingCatIsoToRingEquiv

/-- **The glued scheme is regular if and only if each chart is regular.** -/
theorem isRegularScheme_gluedScheme_iff :
    IsRegularScheme (gluedScheme A hA) ↔
      ∀ i, IsRegularScheme (Spec (CommRingCat.of (A i))) := by
  constructor
  · intro h i y
    have := h (chartι A hA i y)
    exact IsRegularLocalRing.of_ringEquiv (stalkChartEquiv A hA i y)
  · intro h x
    obtain ⟨i, y, rfl⟩ := exists_chartι_eq A hA x
    have := h i y
    exact IsRegularLocalRing.of_ringEquiv (stalkChartEquiv A hA i y).symm

end Glued

/-! ### The scheme of a model -/

section Model

variable {M : Set (Subalgebra k K)}

/-- The charts of a model are finitely generated over `k`. -/
theorem fg_of_isModel (hM : IsModel k M) (A : M) : (A : Subalgebra k K).FG :=
  (hM.2.2.1 A A.2).1

variable (hM : IsModel k M)

/-- **The gluing data of a model.** The charts `Spec A`, for `A` in `M`, glued along the overlaps. -/
noncomputable def modelGlueData : Scheme.GlueData.{u} :=
  glueData (fun A : M => (A : Subalgebra k K)) (fg_of_isModel hM)

/-- **The scheme of a model.** It is glued from the charts `Spec A`, for `A` in `M`. -/
noncomputable def modelScheme : Scheme.{u} :=
  (modelGlueData hM).glued

/-- The open immersion of the chart `Spec A` in the scheme of the model. -/
noncomputable def modelChartι (A : M) :
    Spec (CommRingCat.of (A : Subalgebra k K)) ⟶ modelScheme hM :=
  chartι _ (fg_of_isModel hM) A

instance (A : M) : IsOpenImmersion (modelChartι hM A) :=
  inferInstanceAs (IsOpenImmersion (chartι _ _ A))

/-- The charts cover the scheme of the model. -/
noncomputable def modelOpenCover : (modelScheme hM).OpenCover :=
  (modelGlueData hM).openCover

/-- The local ring in `K` of a point of the scheme of a model. -/
noncomputable def modelLocalRing (x : modelScheme hM) : Subalgebra k K :=
  localRing _ (fg_of_isModel hM) x

/-- The local ring of the image of a prime `P` of a chart `A` is `A_P`. -/
theorem modelLocalRing_modelChartι (A : M) (P : Spec (CommRingCat.of (A : Subalgebra k K))) :
    modelLocalRing hM (modelChartι hM A P) = localSubalgebra (A : Subalgebra k K) (prime P) :=
  localRing_chartι _ _ A P

/-- **A point of the scheme of a model is determined by its local ring in `K`.** -/
theorem modelLocalRing_injective : Function.Injective (modelLocalRing hM) :=
  localRing_injective _ _

/-- **The points of the scheme of a model are the local rings of the model.** Each local ring `A_P` of a chart `A` at a prime `P` is the local ring of exactly one point. -/
theorem range_modelLocalRing :
    Set.range (modelLocalRing hM) =
      {L | ∃ A ∈ M, ∃ P : PrimeSpectrum A, localSubalgebra A P = L} := by
  refine (range_localRing _ (fg_of_isModel hM)).trans (Set.ext fun L => ?_)
  constructor
  · rintro ⟨A, P, hP⟩
    exact ⟨A, A.2, P, hP⟩
  · rintro ⟨A, hA, P, hP⟩
    exact ⟨⟨A, hA⟩, P, hP⟩

/-- **The scheme of a model is regular if and only if the model is regular.** -/
theorem isRegularScheme_modelScheme_iff :
    IsRegularScheme (modelScheme hM) ↔ IsRegularModel M := by
  refine (isRegularScheme_gluedScheme_iff _ (fg_of_isModel hM)).trans ?_
  constructor
  · intro h A hA P
    exact (T8ModelScheme.isRegularScheme_spec_iff _).mp (h ⟨A, hA⟩) P
  · intro h A
    exact (T8ModelScheme.isRegularScheme_spec_iff _).mpr (h A A.2)

end Model

end Singularity.T8ModelSchemeData

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.BlowupCenter
import Singularity.Monomialization.Valuation.ModelLimit
import Singularity.Monomialization.Valuation.ValuativeCriterion

/-!
# The charts of a proper scheme model

Proposition 4.2.5 of Volume 10 of the handbook compares the proper models of `K/k`, which are schemes, with the proper models of Zariski and Samuel, which are finite sets of affine charts in `K` (`Singularity.Monomialization.IsProperModel`). This file proves one direction of the comparison: the charts of a proper scheme model form a proper model of Zariski and Samuel.

Let `X` be an integral scheme, proper over `Spec k`, with an isomorphism `e` from its function field to `K` that is the identity on `k`. For an affine open set `U` of `X` that contains the generic point, the chart `sectionChart f e he U hη` is the image in `K` of the sections of `X` over `U`. Then:

* each chart is an affine model of `K/k`: a finitely generated `k`-algebra with fraction field `K` (`isAffineModel_sectionChart`);
* a point `V` of `ZR(K/k)` contains the chart of `U` if and only if `V` has a centre on `X` in `U` (`sectionChart_le_iff`);
* if `V` contains the charts of `U` and `U'`, then the chart of `U` lies in the local ring of the chart of `U'` at the centre of `V` (`sectionChart_subset_centerLocalRing`), since the centre of `V` on `X` is unique;
* every point of `ZR(K/k)` has a centre on `X` (`exists_isCenter_of_isProper`), by the valuative criterion of Theorem 4.2.3.

So the charts of a finite cover of `X` by affine open sets form a proper model of Zariski and Samuel (`isProperModel_schemeCharts`, `exists_properModel_of_isProper`).

## The hypothesis on `k`

The structure morphism `f : X ⟶ Spec k` gives a map `schemeFieldMap f` from `k` to the function field of `X`: a constant `c` goes to the germ at the generic point of the global section `f^*(c)`. The isomorphism `e` is the identity on `k` when it sends `schemeFieldMap f c` to `c` for each `c ∈ k`. On the generic point, `f` is then the map `Spec (K(X)) ⟶ Spec k` of `schemeFieldMap f` (`fromSpecStalk_genericPoint_comp`).

## Main results

* `Singularity.Monomialization.sectionChart`: the image in `K` of the sections over an affine open set.
* `Singularity.Monomialization.isAffineModel_sectionChart`: the chart is an affine model of `K/k`.
* `Singularity.Monomialization.sectionChart_le_iff`: `V` contains the chart of `U` if and only if `V` has a centre in `U`.
* `Singularity.Monomialization.sectionChart_subset_centerLocalRing`: the separation condition of [ZS2].
* `Singularity.Monomialization.exists_isCenter_of_isProper`: every point of `ZR(K/k)` has a centre on `X`.
* `Singularity.Monomialization.isProperModel_schemeCharts`, `Singularity.Monomialization.exists_properModel_of_isProper`: **Proposition 4.2.5**, the charts of a proper scheme model form a proper model of Zariski and Samuel.

## What is not proved

This file does not show that `X` is isomorphic to the scheme glued from the charts of this proper model.

## References

* [ZS60] O. Zariski and P. Samuel, *Commutative algebra, Volume II*, 1960, Chapter VI, Section 17.
* The handbook, Volume 10, Proposition 4.2.5.
-/

open CategoryTheory AlgebraicGeometry IsLocalRing Opposite Singularity.Scheme

universe u

namespace Singularity.Monomialization

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {X : AlgebraicGeometry.Scheme.{u}} [IsIntegral X]

omit [IsIntegral X] in
/-- A morphism `g : X ⟶ Spec R`, after the map from the spectrum of the stalk at `x`, is the spectrum of the map `R → 𝒪_{X,x}` given by the global sections. -/
theorem fromSpecStalk_comp_eq {R : CommRingCat.{u}} (g : X ⟶ Spec R) (x : X) :
    X.fromSpecStalk x ≫ g =
      Spec.map ((Scheme.ΓSpecIso R).inv ≫ g.appTop ≫ X.presheaf.germ ⊤ x trivial) := by
  rw [Spec.map_comp, Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ_assoc]
  simp only [Category.assoc]
  rw [← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

variable (f : X ⟶ Spec (CommRingCat.of k))

/-- The map from `k` to the function field of `X` given by the structure morphism `f`: the germ at the generic point of the global section `f^*(c)`. -/
noncomputable def schemeFieldMap : k →+* X.functionField :=
  (X.presheaf.germ ⊤ (genericPoint X) trivial).hom.comp
    (f.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)

/-- On the generic point, the structure morphism is the map `Spec K(X) ⟶ Spec k` of `schemeFieldMap f`. -/
theorem fromSpecStalk_genericPoint_comp :
    X.fromSpecStalk (genericPoint X) ≫ f = Spec.map (CommRingCat.ofHom (schemeFieldMap f)) := by
  rw [fromSpecStalk_comp_eq]
  rfl

variable (e : X.functionField ≃+* K) (he : ∀ c : k, e (schemeFieldMap f c) = algebraMap k K c)

include he in
/-- The image in `K` of the section `f^*(c)` over an open set that contains the generic point is `c`. -/
theorem germ_appLE_eq (U : X.Opens) (hη : genericPoint X ∈ U) (c : k) :
    e ((X.presheaf.germ U _ hη).hom
      ((f.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c))) =
      algebraMap k K c := by
  rw [← he]
  congr 1
  exact X.presheaf.germ_res_apply (homOfLE le_top) _ hη _

/-- **The chart of an open set.** The image in `K` of the sections of `X` over `U`, through the germ at the generic point and the isomorphism `e`. -/
noncomputable def sectionChart (U : X.Opens) (hη : genericPoint X ∈ U) : Subalgebra k K :=
  { (e.toRingHom.comp (X.presheaf.germ U _ hη).hom).range with
    algebraMap_mem' := fun c => ⟨_, germ_appLE_eq f e he U hη c⟩ }

/-- The elements of the chart of `U` are the images of the sections over `U`. -/
theorem mem_sectionChart {U : X.Opens} {hη : genericPoint X ∈ U} {z : K} :
    z ∈ sectionChart f e he U hη ↔ ∃ s : Γ(X, U), e ((X.presheaf.germ U _ hη).hom s) = z :=
  Iff.rfl

/-- **The chart of an affine open set is an affine model.** If `X` is locally of finite type over `k`, the chart of an affine open set `U` that contains the generic point is a finitely generated `k`-algebra, and its fraction field is `K`. -/
theorem isAffineModel_sectionChart [LocallyOfFiniteType f] {U : X.Opens} (hU : IsAffineOpen U)
    (hη : genericPoint X ∈ U) : IsAffineModel (sectionChart f e he U hη) := by
  constructor
  · let g : k →+* Γ(X, U) :=
      (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    have hg : g.FiniteType :=
      RingHom.FiniteType.comp (f.finiteType_appLE (isAffineOpen_top _) hU le_top)
        (RingHom.FiniteType.of_surjective _
          ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).2)
    let := g.toAlgebra
    let ψ : Γ(X, U) →ₐ[k] K :=
      { e.toRingHom.comp (X.presheaf.germ U _ hη).hom with
        commutes' := fun c => germ_appLE_eq f e he U hη c }
    have h := (hg.out : (⊤ : Subalgebra k Γ(X, U)).FG).map ψ
    rw [Algebra.map_top] at h
    convert h using 1
    exact Subalgebra.ext fun _ => Iff.rfl
  · have : FaithfulSMul (sectionChart f e he U hη) K :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
    refine IsFractionRing.of_field _ _ fun z => ?_
    have : Nonempty U := ⟨⟨_, hη⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(X, U)) (e.symm z)
    refine ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, ?_⟩
    apply e.symm.injective
    rw [← hab]
    simp only [map_div₀]
    congr 1
    · exact (e.symm_apply_apply ((X.presheaf.germ U _ hη).hom a)).symm
    · exact (e.symm_apply_apply ((X.presheaf.germ U _ hη).hom b)).symm

/-- The valuation ring of the function field of `X` given by a valuation ring `V` of `K`. -/
noncomputable def schemeValuationSubring (V : ValuationSubring K) : ValuationSubring X.functionField :=
  V.comap e.toRingHom

theorem mem_schemeValuationSubring {V : ValuationSubring K} {z : X.functionField} :
    z ∈ schemeValuationSubring e V ↔ e z ∈ V :=
  Iff.rfl

/-- **The charts in a valuation ring.** A point `V` of `ZR(K/k)` contains the chart of an affine open set `U` if and only if `V` has a centre on `X` in `U`. -/
theorem sectionChart_le_iff {U : X.Opens} (hU : IsAffineOpen U) (hη : genericPoint X ∈ U)
    (V : ZariskiRiemann k K) :
    sectionChart f e he U hη ≤ pointSubalgebra V ↔
      ∃ x ∈ U, IsCenter (schemeValuationSubring e V.toValuationSubring) x := by
  constructor
  · intro h
    obtain ⟨x, hx, hc⟩ := exists_isCenter_of_isAffineOpen hU hη
      (schemeValuationSubring e V.toValuationSubring) fun s => mem_pointSubalgebra.1 (h ⟨s, rfl⟩)
    exact ⟨x, hx, hc⟩
  · rintro ⟨x, hx, hc⟩ _ ⟨s, rfl⟩
    exact ((isCenter_iff_of_isAffineOpen hU hη _ x hx).1 hc).1 s

/-- **The separation condition.** Let `X` be separated over `k`, and let a point `V` of `ZR(K/k)` contain the charts of the affine open sets `U` and `U'`. Then the chart of `U` lies in the local ring of the chart of `U'` at the centre of `V`: both charts lie in the local ring of `X` at the centre of `V`, which is unique. -/
theorem sectionChart_subset_centerLocalRing [IsSeparated f] {U U' : X.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (hη : genericPoint X ∈ U) (hη' : genericPoint X ∈ U')
    (V : ZariskiRiemann k K) (h : sectionChart f e he U hη ≤ pointSubalgebra V)
    (h' : sectionChart f e he U' hη' ≤ pointSubalgebra V) :
    (sectionChart f e he U hη : Set K) ⊆
      centerLocalRing V.toValuationSubring (sectionChart f e he U' hη') := by
  obtain ⟨x, hx, hc⟩ := (sectionChart_le_iff f e he hU hη V).1 h
  obtain ⟨x', hx', hc'⟩ := (sectionChart_le_iff f e he hU' hη' V).1 h'
  obtain rfl : x = x' := subsingleton_isCenter_of_isSeparated f _ hc hc'
  rintro _ ⟨s, rfl⟩
  obtain ⟨a, t, ht, hz⟩ := (mem_range_stalk_iff_of_isAffineOpen hU' hη' x hx' _).1
    ⟨_, algebraMap_stalk_germ hη x hx s⟩
  have ht0 : (X.presheaf.germ U' _ hη').hom t ≠ 0 := by
    intro h0
    rw [← map_zero (X.presheaf.germ U' _ hη').hom] at h0
    rw [germ_injective_of_isIntegral X _ hη' h0] at ht
    exact ht (Ideal.zero_mem _)
  have hmem := ((isCenter_iff_of_isAffineOpen hU' hη' _ x hx').1 hc').2 t
  have hinv : ((X.presheaf.germ U' _ hη').hom t)⁻¹ ∈
      schemeValuationSubring e V.toValuationSubring := by
    have hlt : ¬ (schemeValuationSubring e V.toValuationSubring).valuation
        ((X.presheaf.germ U' _ hη').hom t) < 1 := fun hlt => ht (hmem.2 hlt)
    rw [valuation_lt_one_iff_eq_zero_or_inv_notMem] at hlt
    push Not at hlt
    exact hlt.2
  refine ⟨e ((X.presheaf.germ U' _ hη').hom a), ⟨a, rfl⟩,
    e ((X.presheaf.germ U' _ hη').hom t), ⟨t, rfl⟩, e.map_ne_zero_iff.2 ht0, ?_, ?_⟩
  · rw [← map_inv₀]
    exact hinv
  · simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
      Function.comp_apply]
    rw [hz, map_div₀]

include he in
/-- **Every valuation of `K/k` has a centre on a proper model.** This is the valuative criterion of properness, Theorem 4.2.3(b). -/
theorem exists_isCenter_of_isProper [IsProper f] (V : ZariskiRiemann k K) :
    ∃ x : X, IsCenter (schemeValuationSubring e V.toValuationSubring) x := by
  let φ : CommRingCat.of k ⟶ CommRingCat.of (schemeValuationSubring e V.toValuationSubring) :=
    CommRingCat.ofHom ((schemeFieldMap f).codRestrict
      (schemeValuationSubring e V.toValuationSubring).toSubring fun c => by
        show e (schemeFieldMap f c) ∈ V.toValuationSubring
        rw [he]
        exact V.algebraMap_mem c)
  obtain ⟨x, hx, -⟩ := existsUnique_isCenter_of_isProper_spec f φ
    ((fromSpecStalk_genericPoint_comp f).trans rfl)
  exact ⟨x, hx⟩

/-- **A finite affine cover.** A quasi-compact integral scheme is covered by finitely many affine open sets, each of which contains the generic point. -/
theorem exists_finset_affineOpens [CompactSpace X] :
    ∃ t : Finset {U : X.affineOpens // genericPoint X ∈ (U : X.Opens)},
      ∀ x : X, ∃ U ∈ t, x ∈ (U.1 : X.Opens) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun U : {U : X.affineOpens // genericPoint X ∈ (U : X.Opens)} => ((U.1 : X.Opens) : Set X))
    (fun U => U.1.1.isOpen) fun x _ => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      have hη : genericPoint X ∈ U :=
        ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hxU⟩
      exact Set.mem_iUnion.2 ⟨⟨⟨U, hU⟩, hη⟩, hxU⟩
  refine ⟨t, fun x => ?_⟩
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact ⟨U, hU, hxU⟩

open Classical in
/-- The charts of a finite set of affine open sets of `X` that contain the generic point. -/
noncomputable def schemeCharts (t : Finset {U : X.affineOpens // genericPoint X ∈ (U : X.Opens)}) :
    Finset (Subalgebra k K) :=
  t.image fun U => sectionChart f e he U.1 U.2

theorem mem_schemeCharts {t : Finset {U : X.affineOpens // genericPoint X ∈ (U : X.Opens)}}
    {A : Subalgebra k K} :
    A ∈ schemeCharts f e he t ↔ ∃ U ∈ t, sectionChart f e he U.1 U.2 = A := by
  classical
  unfold schemeCharts
  convert Finset.mem_image

/-- **Proposition 4.2.5, the charts of a proper scheme model.** Let `X` be an integral scheme, proper over `k`, with function field `K` over `k`. The charts of a finite cover of `X` by affine open sets form a proper model of `K/k` in the sense of Zariski and Samuel. -/
theorem isProperModel_schemeCharts [IsProper f]
    (t : Finset {U : X.affineOpens // genericPoint X ∈ (U : X.Opens)})
    (ht : ∀ x : X, ∃ U ∈ t, x ∈ (U.1 : X.Opens)) : IsProperModel (schemeCharts f e he t) where
  isAffineModel A hA := by
    obtain ⟨U, -, rfl⟩ := (mem_schemeCharts f e he).1 hA
    exact isAffineModel_sectionChart f e he U.1.2 U.2
  complete V := by
    obtain ⟨x, hx⟩ := exists_isCenter_of_isProper f e he V
    obtain ⟨U, hUt, hxU⟩ := ht x
    exact ⟨_, (mem_schemeCharts f e he).2 ⟨U, hUt, rfl⟩,
      (sectionChart_le_iff f e he U.1.2 U.2 V).2 ⟨x, hxU, hx⟩⟩
  separated V A hA B hB hAV hBV := by
    obtain ⟨U, -, rfl⟩ := (mem_schemeCharts f e he).1 hA
    obtain ⟨U', -, rfl⟩ := (mem_schemeCharts f e he).1 hB
    exact sectionChart_subset_centerLocalRing f e he U.1.2 U'.1.2 U.2 U'.2 V hAV hBV

/-- **Proposition 4.2.5: every proper scheme model gives a proper model of Zariski and Samuel.** Let `X` be an integral scheme, proper over `k`, with function field `K` over `k`. There is a proper model of `K/k` in the sense of Zariski and Samuel whose charts are the images in `K` of the sections of `X` over the affine open sets of a finite cover. -/
theorem exists_properModel_of_isProper [IsProper f] :
    ∃ (𝒜 : ProperModel k K) (t : Finset {U : X.affineOpens // genericPoint X ∈ (U : X.Opens)}),
      (∀ x : X, ∃ U ∈ t, x ∈ (U.1 : X.Opens)) ∧ 𝒜.charts = schemeCharts f e he t := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨t, ht⟩ := exists_finset_affineOpens (X := X)
  exact ⟨⟨_, isProperModel_schemeCharts f e he t ht⟩, t, ht, rfl⟩

end Singularity.Monomialization

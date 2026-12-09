/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.NormalLocus
import Singularity.Curves.Affine
import Singularity.Scheme.NormalDimOne
import Singularity.Hypotheses.Integral
import Singularity.Scheme.Reduction
import Singularity.Frames.ComponentNormalization
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Resolution of curves

Let `k` be a field of any characteristic, and let `X` be an integral variety over `k` of dimension at most 1. This file proves that the normalization `π : Y ⟶ X` is a resolution of singularities of `X`. This is Theorem 2.5.6 of Volume 1 of the handbook.

The normalization is the relative normalization of the generic point `Spec K ⟶ X` in Mathlib, where `K` is the function field of `X`. Over an affine open `U` of `X`, the ring of sections of `Y` is the integral closure of `Γ(X, U)` in `K`.

The proof has five steps.

1. `π` is finite, so it is proper. This is the theorem of E. Noether (`isFinite_normalizationHom`).
2. Over an affine open `V` with an integrally closed ring of sections, `π` is an isomorphism (`isIso_normalizationHom_restrict`).
3. A point `x` of `X` is regular if and only if it has such an affine neighbourhood. In one direction, the local ring at `x` is integrally closed, so the integral closure has a common denominator `s` with `x ∈ D(s)`. This is `Singularity.Algebra.exists_smul_mem_of_isIntegrallyClosed_localization`. Thus the regular locus is the open set `normalLocus X`, and `π` is an isomorphism over it.
4. `Y` is regular, because its rings of sections over affine opens are Dedekind domains.
5. `Y` is irreducible, and the preimage of the regular locus contains a point over the generic point. Thus the preimage is dense.

## Main results

* `isResolution_normalizationHom`: the normalization of an integral curve is a resolution.
* `integralResolutionInDim_one`: `IntegralResolutionInDim p 1` for each `p`.
* `resolutionInDim_one_of_reductionToIntegral`: `ResolutionInDim p 1` for each `p`, under the hypothesis `ReductionToIntegral`.
* `resolutionInDim_one`: `ResolutionInDim p 1` for each `p`. The reduction to integral varieties is `Singularity.Reduction.reductionToIntegral`, so this theorem takes no hypothesis.
* `exists_resolution_of_dim_le_one`: a reduced Noetherian scheme of finite type over a field, of
  dimension at most 1, has a resolution. It need not be separated, so it need not be a variety.
* `isResolution_normalizationHom_of_isFinite`: the normalization of a locally Noetherian integral scheme of dimension at most 1 is a resolution if it is finite. This is Theorem 1.1.6 of Volume 10 for an integral scheme with a finite normalization. The field `k` enters only through the finiteness of the normalization (`isFinite_normalizationHom`) and through local Noetherianity.
* `reducedNormalizationHom`: the normalization of a reduced Noetherian scheme, the disjoint union of the normalizations of its irreducible components (Definition 1.1.4 of Volume 10). If it is finite, it is a normalization in the sense of `IsNormalization` (`isNormalization_reducedNormalizationHom`).
* `isResolution_reducedNormalizationHom_of_hasFiniteNormalization`: the normalization of a reduced Noetherian scheme of dimension at most 1 is a resolution if it is finite (`HasFiniteNormalization`).
* `exists_resolution_of_hasFiniteNormalization`: a reduced Noetherian scheme of dimension at most 1 whose normalization is finite has a resolution. The excellent case is in `Singularity/Curves/Excellent.lean`.
-/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Singularity.Curves

section Generic

variable (X : Scheme.{u}) [IsIntegral X]

/-- The morphism from the spectrum of the function field to `X`. -/
noncomputable abbrev genericHom : Spec X.functionField ⟶ X :=
  X.fromSpecStalk (genericPoint X)

lemma genericPoint_mem (U : X.Opens) [h : Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using h)

lemma genericHom_preimage (U : X.Opens) [Nonempty U] : genericHom X ⁻¹ᵁ U = ⊤ := by
  refine eq_top_iff.mpr fun y _ => ?_
  have : y = IsLocalRing.closedPoint X.functionField :=
    Subsingleton.elim (α := PrimeSpectrum X.functionField) _ _
  subst this
  change X.fromSpecStalk (genericPoint X) (IsLocalRing.closedPoint _) ∈ U
  rw [Scheme.fromSpecStalk_closedPoint]
  exact genericPoint_mem X U

/-- The sections of `Spec K` over the preimage of `U` are the function field `K`. -/
noncomputable def genericIso (U : X.Opens) [Nonempty U] :
    X.functionField ≅ Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
  (Scheme.ΓSpecIso _).symm ≪≫
    (Spec X.functionField).presheaf.mapIso (eqToIso (genericHom_preimage X U)).op

lemma genericHom_app (U : X.Opens) [Nonempty U] :
    (genericHom X).app U = X.germToFunctionField U ≫ (genericIso X U).hom := by
  rw [Scheme.fromSpecStalk_app (genericPoint_mem X U)]
  simp only [genericIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom]
  rfl

/-- The function field and the sections of `Spec K` over the preimage of `U` are isomorphic as algebras over `Γ(X, U)`. -/
noncomputable def genericAlgEquiv (U : X.Opens) [Nonempty U] :
    letI := ((genericHom X).app U).hom.toAlgebra
    X.functionField ≃ₐ[Γ(X, U)] Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
  letI := ((genericHom X).app U).hom.toAlgebra
  AlgEquiv.ofRingEquiv (f := (genericIso X U).commRingCatIsoToRingEquiv) fun a => by
    change _ = ((genericHom X).app U).hom a
    rw [genericHom_app]
    rfl

lemma isFractionRing_genericHom (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U] :
    letI := ((genericHom X).app U).hom.toAlgebra
    IsFractionRing Γ(X, U) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
  letI := ((genericHom X).app U).hom.toAlgebra
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  IsLocalization.isLocalization_of_algEquiv _ (genericAlgEquiv X U)

end Generic

section Variety

variable {k : Type u} [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))

/-- The structure of a `k`-algebra on the sections of `X` over `U`. -/
noncomputable abbrev sectionAlgebra (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom.toAlgebra

lemma finiteType_sectionAlgebra [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U) :
    letI := sectionAlgebra X f U
    Algebra.FiniteType k Γ(X, U) := by
  have h := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_›
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have h' : (Scheme.ΓSpecIso (.of k)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
  exact RingHom.FiniteType.comp h h'

/-- If `X` has dimension at most 1, then so has the ring of sections over each affine open. -/
lemma ringKrullDim_sections_le (h : topologicalKrullDim X ≤ 1) (U : X.Opens)
    (hU : IsAffineOpen U) : ringKrullDim Γ(X, U) ≤ 1 := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
  change topologicalKrullDim (Spec Γ(X, U)) ≤ 1
  rw [← IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph]
  exact (topologicalKrullDim_subspace_le X U).trans h

end Variety

lemma dimensionLEOne_of_ringKrullDim_le {R : Type*} [CommRing R] [IsDomain R]
    (h : ringKrullDim R ≤ 1) : Ring.DimensionLEOne R := by
  have : Ring.KrullDimLE 1 R := Ring.krullDimLE_iff.mpr h
  exact ⟨fun hne hp => hp.isMaximal_of_ne_bot hne⟩

section Normalization

variable {k : Type u} [Field k] (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of k))

/-- The normalization of `X`: the relative normalization of the generic point. -/
noncomputable abbrev normalizationHom : (genericHom X).normalization ⟶ X :=
  (genericHom X).fromNormalization

lemma finite_integralClosure_sections [LocallyOfFiniteType f] (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] :
    letI := ((genericHom X).app U).hom.toAlgebra
    Module.Finite Γ(X, U) (integralClosure Γ(X, U) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U)) := by
  let := ((genericHom X).app U).hom.toAlgebra
  let := sectionAlgebra X f U
  have := finiteType_sectionAlgebra X f U hU
  have := isFractionRing_genericHom X U hU
  exact Singularity.Algebra.finite_integralClosure_of_isFractionRing k Γ(X, U) _

/-- Let `U` be an affine open of `X`. If `U` is nonempty, assume that the integral closure of `Γ(X, U)` in its field of fractions is a finite `Γ(X, U)`-module. Then the map of sections of the normalization over `U` is finite. -/
lemma finite_app_normalizationHom (U : X.Opens) (hU : IsAffineOpen U)
    (h : Nonempty U → Module.Finite Γ(X, U) (integralClosure Γ(X, U) (FractionRing Γ(X, U)))) :
    ((normalizationHom X).app U).hom.Finite := by
  rcases isEmpty_or_nonempty U with hU0 | hU0
  · have hU' : U = ⊥ := by
      ext x
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hU0.false ⟨x, hx⟩
    subst hU'
    have : Subsingleton Γ((genericHom X).normalization, normalizationHom X ⁻¹ᵁ ⊥) :=
      inferInstanceAs (Subsingleton Γ(_, ⊥))
    exact RingHom.Finite.of_surjective _ fun y => ⟨0, Subsingleton.elim _ _⟩
  · rw [Scheme.Hom.fromNormalization_app _ hU]
    let := ((genericHom X).app U).hom.toAlgebra
    have := isFractionRing_genericHom X U hU
    have := h hU0
    let e : FractionRing Γ(X, U) ≃ₐ[Γ(X, U)] Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
      IsLocalization.algEquiv (nonZeroDivisors _) _ _
    have : Module.Finite Γ(X, U)
        (integralClosure Γ(X, U) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U)) :=
      Module.Finite.equiv e.mapIntegralClosure.toLinearEquiv
    have h' : ((genericHom X).normalizationObjIso hU).inv.hom.Finite :=
      RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso _).2
    exact RingHom.Finite.comp h' (RingHom.finite_algebraMap.mpr this)

/-- If the normalization of `X` is finite, then the integral closure of `Γ(X, U)` in its field of fractions is a finite `Γ(X, U)`-module for each nonempty affine open `U`. -/
lemma finite_integralClosure_of_isFinite (hν : IsFinite (normalizationHom X)) (U : X.Opens)
    (hU : IsAffineOpen U) [Nonempty U] :
    Module.Finite Γ(X, U) (integralClosure Γ(X, U) (FractionRing Γ(X, U))) := by
  have h := (normalizationHom X).finite_app U hU
  rw [Scheme.Hom.fromNormalization_app _ hU] at h
  have h2 := RingHom.Finite.comp (RingHom.Finite.of_surjective _
    (ConcreteCategory.bijective_of_isIso ((genericHom X).normalizationObjIso hU).hom).2) h
  rw [← CommRingCat.hom_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h2
  let := ((genericHom X).app U).hom.toAlgebra
  have := isFractionRing_genericHom X U hU
  have := RingHom.finite_algebraMap.mp h2
  let e : FractionRing Γ(X, U) ≃ₐ[Γ(X, U)] Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
    IsLocalization.algEquiv (nonZeroDivisors _) _ _
  exact Module.Finite.equiv e.symm.mapIntegralClosure.toLinearEquiv

set_option backward.isDefEq.respectTransparency.types false in
/-- Let `X` be covered by affine opens `U i` such that, for each nonempty `U i`, the integral closure of `Γ(X, U i)` in its field of fractions is a finite `Γ(X, U i)`-module. Then the normalization of `X` is finite. -/
lemma isFinite_normalizationHom_of_iSup_eq_top {ι : Type*} (U : ι → X.affineOpens)
    (hU : ⨆ i, (U i : X.Opens) = ⊤)
    (h : ∀ i, Nonempty (U i : X.Opens) →
      Module.Finite Γ(X, U i) (integralClosure Γ(X, U i) (FractionRing Γ(X, U i)))) :
    IsFinite (normalizationHom X) := by
  refine HasAffineProperty.of_iSup_eq_top (P := @IsFinite)
    (Q := fun X _ f _ ↦ IsAffine X ∧ RingHom.Finite (f.appTop).hom) U hU fun i => ?_
  refine ⟨(U i).2.preimage (normalizationHom X), ?_⟩
  have key : ∀ V, V = (U i : X.Opens) → ((normalizationHom X).app V).hom.Finite := by
    rintro _ rfl
    exact finite_app_normalizationHom X _ (U i).2 (h i)
  rw [morphismRestrict_appTop]
  exact (RingHom.finite_respectsIso.cancel_right_isIso _ _).mpr
    (key _ (Scheme.Opens.ι_image_top _))

/-- The normalization of an integral variety is a finite morphism. -/
lemma isFinite_normalizationHom [LocallyOfFiniteType f] : IsFinite (normalizationHom X) := by
  refine ⟨fun U hU => finite_app_normalizationHom X U hU fun _ => ?_⟩
  let := sectionAlgebra X f U
  have := finiteType_sectionAlgebra X f U hU
  exact Singularity.Algebra.finite_integralClosure_of_isFractionRing k Γ(X, U) _

/-- Over an affine open `V` such that `Γ(X, V)` is integrally closed, the normalization is an isomorphism. -/
lemma isIso_normalizationHom_restrict (V : X.Opens) (hV : IsAffineOpen V) [Nonempty V]
    [IsIntegrallyClosed Γ(X, V)] : IsIso (normalizationHom X ∣_ V) := by
  rw [isIso_morphismRestrict_iff_isIso_app _ hV, Scheme.Hom.fromNormalization_app _ hV]
  let := ((genericHom X).app V).hom.toAlgebra
  have := isFractionRing_genericHom X V hV
  suffices IsIso (CommRingCat.ofHom (algebraMap Γ(X, V)
      (integralClosure Γ(X, V) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ V)))) from inferInstance
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨fun a b h => IsFractionRing.injective Γ(X, V) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ V)
    (congrArg Subtype.val h), fun b => ?_⟩
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.isIntegral_iff (R := Γ(X, V))
    (K := Γ(Spec X.functionField, genericHom X ⁻¹ᵁ V))).mp b.2
  exact ⟨a, Subtype.ext ha⟩

end Normalization

/-- A regular local ring of dimension at most 1 is integrally closed. -/
lemma isIntegrallyClosed_of_isRegularLocalRing {R : Type u} [CommRing R] [IsRegularLocalRing R]
    (h : ringKrullDim R ≤ 1) : IsIntegrallyClosed R := by
  have := Singularity.Algebra.isDomain_of_isRegularLocalRing R
  obtain ⟨n, hn⟩ := Singularity.Algebra.exists_ringKrullDim_eq_natCast R
  rw [hn] at h
  have hn1 : n ≤ 1 := by exact_mod_cast h
  interval_cases n
  · have : Ring.KrullDimLE 0 R := Ring.krullDimLE_iff.mpr (by rw [hn])
    exact (isIntegrallyClosed_iff (FractionRing R)).mpr fun {x} _ =>
      (IsFractionRing.surjective_iff_isField.mpr Ring.KrullDimLE.isField_of_isDomain) x
  · exact (Singularity.Algebra.isRegularLocalRing_iff_isIntegrallyClosed (by rw [hn]; rfl)).mp
      inferInstance

section RegularLocus

variable {X : Scheme.{u}} [IsIntegral X]

/-- A regular point of an integral scheme of dimension at most 1 with a finite normalization has an affine neighbourhood with an integrally closed ring of sections. -/
lemma exists_isIntegrallyClosed_of_mem_regularLocus (hν : IsFinite (normalizationHom X))
    (hX : topologicalKrullDim X ≤ 1) {x : X} (hx : x ∈ regularLocus X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ IsIntegrallyClosed Γ(X, V) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : Nonempty U := ⟨⟨x, hxU⟩⟩
  have : IsRegularLocalRing (X.presheaf.stalk x) := hx
  have : IsIntegrallyClosed (X.presheaf.stalk (⟨x, hxU⟩ : U)) :=
    isIntegrallyClosed_of_isRegularLocalRing ((ringKrullDim_stalk_le_topologicalKrullDim x).trans hX)
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  have := finite_integralClosure_of_isFinite X hν U hU
  let e : FractionRing Γ(X, U) ≃ₐ[Γ(X, U)] X.functionField :=
    IsLocalization.algEquiv (nonZeroDivisors _) _ _
  have : Module.Finite Γ(X, U) (integralClosure Γ(X, U) X.functionField) :=
    Module.Finite.equiv e.mapIntegralClosure.toLinearEquiv
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  have := functionField_isScalarTower X U ⟨x, hxU⟩
  obtain ⟨s, hs, hsK⟩ := Singularity.Algebra.exists_smul_mem_of_isIntegrallyClosed_localization
    (K := X.functionField) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal (X.presheaf.stalk (⟨x, hxU⟩ : U))
  have hxV : x ∈ X.basicOpen s := by
    have h : hU.fromSpec (hU.primeIdealOf ⟨x, hxU⟩) = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
    rw [← h]
    change hU.primeIdealOf ⟨x, hxU⟩ ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen s
    rw [hU.fromSpec_preimage_basicOpen]
    exact hs
  have : Nonempty (X.basicOpen s) := ⟨⟨x, hxV⟩⟩
  have := hU.isLocalization_basicOpen s
  have := functionField_isFractionRing_of_isAffineOpen X _ (hU.basicOpen s)
  have : IsScalarTower Γ(X, U) Γ(X, X.basicOpen s) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp]
    congr 1
    exact (X.presheaf.germ_res _ _ _).symm
  exact ⟨_, hU.basicOpen s, hxV,
    Singularity.Algebra.isIntegrallyClosed_of_isLocalization_away s hsK _⟩

/-- In a locally Noetherian integral scheme of dimension at most 1, a point with an affine neighbourhood whose ring of sections is integrally closed is a regular point. -/
lemma mem_regularLocus_of_isIntegrallyClosed [IsLocallyNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) {V : X.Opens} (hV : IsAffineOpen V)
    [IsIntegrallyClosed Γ(X, V)] {x : X} (hxV : x ∈ V) : x ∈ regularLocus X := by
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxV⟩
  have := hV.isLocalization_stalk ⟨x, hxV⟩
  have : IsIntegrallyClosed (X.presheaf.stalk (⟨x, hxV⟩ : V)) :=
    isIntegrallyClosed_of_isLocalization (R := Γ(X, V)) (S := X.presheaf.stalk (⟨x, hxV⟩ : V))
      (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl
      (Ideal.primeCompl_le_nonZeroDivisors _)
  exact isRegularLocalRing_of_isIntegrallyClosed
    ((ringKrullDim_stalk_le_topologicalKrullDim x).trans hX)

end RegularLocus

section Resolution

variable {X : Scheme.{u}} [IsIntegral X]

variable (X) in
/-- The affine opens of `X` that are nonempty and have an integrally closed ring of sections. -/
def NormalOpen : Type u :=
  {V : X.Opens // IsAffineOpen V ∧ Nonempty V ∧ IsIntegrallyClosed Γ(X, V)}

variable (X) in
/-- The union of the nonempty affine opens with an integrally closed ring of sections. -/
noncomputable def normalLocus : X.Opens :=
  ⨆ V : NormalOpen X, V.1

/-- For a locally Noetherian integral scheme of dimension at most 1 with a finite normalization, the open set `normalLocus X` is the regular locus. -/
lemma coe_normalLocus [IsLocallyNoetherian X] (hν : IsFinite (normalizationHom X)) (hX : topologicalKrullDim X ≤ 1) :
    (normalLocus X : Set X) = regularLocus X := by
  ext x
  change x ∈ normalLocus X ↔ _
  rw [normalLocus, Opens.mem_iSup]
  constructor
  · rintro ⟨⟨V, hV, _, _⟩, hxV⟩
    exact mem_regularLocus_of_isIntegrallyClosed hX hV hxV
  · intro hx
    obtain ⟨V, hV, hxV, hVc⟩ := exists_isIntegrallyClosed_of_mem_regularLocus hν hX hx
    exact ⟨⟨V, hV, ⟨⟨x, hxV⟩⟩, hVc⟩, hxV⟩

variable (X) in
/-- The normalization is an isomorphism over `normalLocus X`. -/
lemma isIso_normalizationHom_restrict_normalLocus :
    IsIso (normalizationHom X ∣_ normalLocus X) := by
  rw [← MorphismProperty.isomorphisms.iff]
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict fun x => ?_
  obtain ⟨⟨V, hV, hVne, hVc⟩, hxV⟩ := Opens.mem_iSup.mp x.2
  have hVW : V ≤ normalLocus X :=
    le_iSup (fun V : NormalOpen X => V.1) ⟨V, hV, hVne, hVc⟩
  refine ⟨(normalLocus X).ι ⁻¹ᵁ V, hxV, ?_⟩
  rw [(MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict _ _ _ ≪≫ morphismRestrictEq _ ?_)]
  · exact isIso_normalizationHom_restrict X V hV
  · rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr hVW]

/-- The normalization of a locally Noetherian integral scheme of dimension at most 1 is regular if it is finite. -/
lemma isRegularScheme_normalization [IsLocallyNoetherian X] (hν : IsFinite (normalizationHom X))
    (hX : topologicalKrullDim X ≤ 1) :
    IsRegularScheme (genericHom X).normalization := fun y => by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (normalizationHom X y)) isOpen_univ
  have : Nonempty U := ⟨⟨_, hyU⟩⟩
  let := ((genericHom X).app U).hom.toAlgebra
  have := isFractionRing_genericHom X U hU
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have := dimensionLEOne_of_ringKrullDim_le (ringKrullDim_sections_le X hX U hU)
  have := finite_integralClosure_of_isFinite X hν U hU
  have hD := isDedekindDomain_integralClosure_of_finite Γ(X, U)
  let e : FractionRing Γ(X, U) ≃ₐ[Γ(X, U)] Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U) :=
    IsLocalization.algEquiv (nonZeroDivisors _) _ _
  have : IsRegularRing (integralClosure Γ(X, U) Γ(Spec X.functionField, genericHom X ⁻¹ᵁ U)) :=
    IsRegularRing.of_ringEquiv e.mapIntegralClosure.toRingEquiv
  have hV : IsAffineOpen (normalizationHom X ⁻¹ᵁ U) := hU.preimage _
  have : IsRegularRing Γ((genericHom X).normalization, normalizationHom X ⁻¹ᵁ U) :=
    IsRegularRing.of_ringEquiv
      ((genericHom X).normalizationObjIso hU).commRingCatIsoToRingEquiv.symm
  let := ((genericHom X).normalization).presheaf.algebra_section_stalk
    (U := normalizationHom X ⁻¹ᵁ U) ⟨y, hyU⟩
  have := hV.isLocalization_stalk ⟨y, hyU⟩
  let P := (hV.primeIdealOf ⟨y, hyU⟩).asIdeal
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) _).toRingEquiv

/-- **Resolution of curves** (Theorem 1.1.6 of Volume 10, node SG0V100102, for an integral scheme). Let `X` be a locally Noetherian integral scheme of dimension at most 1 whose normalization is finite. Then the normalization is a resolution of singularities: its source is regular, it is proper, it is an isomorphism over the regular locus, and the preimage of the regular locus is dense. -/
theorem isResolution_normalizationHom_of_isFinite [IsLocallyNoetherian X]
    (hν : IsFinite (normalizationHom X)) (hX : topologicalKrullDim X ≤ 1) :
    IsResolution (normalizationHom X) where
  regular := isRegularScheme_normalization hν hX
  proper := inferInstance
  isIso_over := ⟨normalLocus X, coe_normalLocus hν hX, isIso_normalizationHom_restrict_normalLocus X⟩
  dense := by
    rw [← coe_normalLocus hν hX]
    refine ((normalLocus X).2.preimage (normalizationHom X).continuous).dense ?_
    refine ⟨(genericHom X).toNormalization (IsLocalRing.closedPoint X.functionField), ?_⟩
    have h : normalizationHom X ((genericHom X).toNormalization
        (IsLocalRing.closedPoint X.functionField)) = genericPoint X := by
      change ((genericHom X).toNormalization ≫ (genericHom X).fromNormalization) _ = _
      rw [Scheme.Hom.toNormalization_fromNormalization]
      exact Scheme.fromSpecStalk_closedPoint
    change normalizationHom X _ ∈ (normalLocus X : Set X)
    rw [h, coe_normalLocus hν hX]
    exact isRegularLocalRing_of_isField (Field.toIsField X.functionField)

/-- The normalization of an integral curve over a field is a resolution of singularities. -/
theorem isResolution_normalizationHom {k : Type u} [Field k] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hX : topologicalKrullDim X ≤ 1) :
    IsResolution (normalizationHom X) :=
  have := LocallyOfFiniteType.isLocallyNoetherian f
  isResolution_normalizationHom_of_isFinite (isFinite_normalizationHom X f) hX

end Resolution

section NonSeparated

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- **Resolution of curves, without separatedness.** The last sentence of Theorem 1.1.6 of the
handbook (node SG0V100102). Let `X` be a reduced Noetherian scheme, locally of finite type over a
field `k` (so of finite type over `k`), of dimension at most 1. Then `X` has a resolution. The
scheme `X` need not be separated or irreducible: the disjoint union of the normalizations of the
irreducible components is a resolution. -/
theorem exists_resolution_of_dim_le_one [IsReduced X] [IsNoetherian X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] (hX : topologicalKrullDim X ≤ 1) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π := by
  refine Reduction.resolution_of_componentResolution fun Z hZ => ?_
  exact ⟨_, normalizationHom _, isResolution_normalizationHom (X.irreducibleComponentι Z hZ ≫ f)
    (((X.irreducibleComponentι Z hZ).isClosedEmbedding.isInducing.topologicalKrullDim_le).trans hX)⟩

/-- A closed subscheme of a locally Noetherian scheme is locally Noetherian. -/
lemma isLocallyNoetherian_of_isClosedImmersion {Z Y : Scheme.{u}} (ι : Z ⟶ Y) [IsClosedImmersion ι]
    [IsLocallyNoetherian Y] : IsLocallyNoetherian Z := by
  refine isLocallyNoetherian_of_affine_cover
    (S := fun W : Y.affineOpens => (⟨ι ⁻¹ᵁ W, W.2.preimage ι⟩ : Z.affineOpens)) ?_ fun W => ?_
  · change ⨆ W : Y.affineOpens, ι ⁻¹ᵁ (W : Y.Opens) = ⊤
    rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top Y]
    rfl
  · have := IsLocallyNoetherian.component_noetherian W
    exact isNoetherianRing_of_surjective _ _ (ι.app W).hom (ι.app_surjective W W.2)

variable (X) in
/-- The normalization of the reduced Noetherian scheme `X` is finite: for each irreducible component `Z` of `X`, with its reduced structure, the normalization of `Z` is a finite morphism. The normalization of `X` is the disjoint union of these normalizations, so it is finite exactly when each of them is. -/
def HasFiniteNormalization [IsNoetherian X] [IsReduced X] : Prop :=
  ∀ (Z : Set X) (hZ : Z ∈ irreducibleComponents X),
    IsFinite (normalizationHom (X.irreducibleComponent Z hZ))

/-- The normalization of an integral quasi-separated scheme, if it is finite, is a normalization in the sense of `IsNormalization`: its local rings are integrally closed domains, and it is an isomorphism over a dense open set with dense inverse image. -/
theorem isNormalization_normalizationHom {Z : Scheme.{u}} [IsIntegral Z] [QuasiSeparatedSpace Z]
    (hν : IsFinite (normalizationHom Z)) : IsNormalization (normalizationHom Z) :=
  isNormalization_fromNormalization fun U hU _ => by
    have := functionField_isFractionRing_of_isAffineOpen Z U hU
    have := finite_integralClosure_of_isFinite Z hν U hU
    let e : FractionRing Γ(Z, U) ≃ₐ[Γ(Z, U)] Z.functionField :=
      IsLocalization.algEquiv (nonZeroDivisors _) _ _
    exact Module.Finite.equiv e.mapIntegralClosure.toLinearEquiv

open CategoryTheory.Limits in
variable (X) in
/-- **The normalization of a reduced Noetherian scheme** (Definition 1.1.4 of Volume 10, node SG0V100101, in the form of the discussion after it). Let `X_Z` be the irreducible components of `X`, with their reduced structures. The normalization `ν : X~ ⟶ X` is the disjoint union `X~` of the normalizations `normalizationHom X_Z` of the components, followed by the inclusions of the `X_Z` into `X`. The book identifies `X~` with this disjoint union: over an affine open `Spec A` of `X`, the integral closure of `A` in its total ring of fractions is the product of the integral closures of the quotients `A/p` by the minimal primes. If the normalization is finite, then `ν` is a normalization in the sense of `IsNormalization` (`isNormalization_reducedNormalizationHom`). -/
noncomputable def reducedNormalizationHom [IsReduced X] [IsNoetherian X] :
    (∐ fun Z : irreducibleComponents X =>
      (genericHom (X.irreducibleComponent Z.1 Z.2)).normalization) ⟶ X :=
  Sigma.desc fun Z => normalizationHom _ ≫ X.irreducibleComponentι Z.1 Z.2

/-- Let `X` be a reduced Noetherian scheme whose normalization is finite. Then `reducedNormalizationHom X` is a normalization of `X` in the sense of `IsNormalization`. In particular it is finite. -/
theorem isNormalization_reducedNormalizationHom [IsReduced X] [IsNoetherian X]
    (hν : HasFiniteNormalization X) : IsNormalization (reducedNormalizationHom X) :=
  isNormalization_sigmaDesc _ fun Z =>
    have := quasiSeparatedSpace_of_quasiSeparated (X.irreducibleComponentι Z.1 Z.2)
    isNormalization_normalizationHom (hν Z.1 Z.2)

/-- **Resolution of curves with a finite normalization** (Theorem 1.1.6 of Volume 10, node SG0V100102). Let `X` be a reduced Noetherian scheme of dimension at most 1 whose normalization is finite. Then the normalization `reducedNormalizationHom X` is a resolution of `X`: its source is regular, it is proper, it is an isomorphism over the regular locus, and the preimage of the regular locus is dense. The scheme `X` need not be separated or irreducible. -/
theorem isResolution_reducedNormalizationHom_of_hasFiniteNormalization [IsReduced X]
    [IsNoetherian X] (hν : HasFiniteNormalization X) (hX : topologicalKrullDim X ≤ 1) :
    IsResolution (reducedNormalizationHom X) :=
  Reduction.isResolution_sigmaDesc_of_componentResolution _ fun Z =>
    have := isLocallyNoetherian_of_isClosedImmersion (X.irreducibleComponentι Z.1 Z.2)
    isResolution_normalizationHom_of_isFinite (hν Z.1 Z.2)
      (((X.irreducibleComponentι Z.1 Z.2).isClosedEmbedding.isInducing.topologicalKrullDim_le).trans
        hX)

/-- **Resolution of curves with a finite normalization** (Theorem 1.1.6 of Volume 10, node SG0V100102). Let `X` be a reduced Noetherian scheme of dimension at most 1 whose normalization is finite. Then `X` has a resolution: the normalization, the disjoint union of the normalizations of the irreducible components (`isResolution_reducedNormalizationHom_of_hasFiniteNormalization`). The scheme `X` need not be separated. -/
theorem exists_resolution_of_hasFiniteNormalization [IsReduced X] [IsNoetherian X]
    (hν : HasFiniteNormalization X) (hX : topologicalKrullDim X ≤ 1) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), IsResolution π :=
  ⟨_, _, isResolution_reducedNormalizationHom_of_hasFiniteNormalization hν hX⟩

end NonSeparated

/-- Resolution of singularities for integral curves over a field of each characteristic. -/
theorem integralResolutionInDim_one (p : ℕ) : IntegralResolutionInDim.{u} p 1 := by
  intro k _ _ X f hV _ hX
  have := hV.finiteType
  exact ⟨_, normalizationHom X, isResolution_normalizationHom f (by exact_mod_cast hX)⟩

/-- Resolution of singularities for curves over a field of each characteristic, under the hypothesis `ReductionToIntegral`. -/
theorem resolutionInDim_one_of_reductionToIntegral (h : ReductionToIntegral.{u}) (p : ℕ) :
    ResolutionInDim.{u} p 1 :=
  h p 1 (integralResolutionInDim_one p)

/-- Resolution of singularities for curves over a field of each characteristic. Let `X` be a variety of dimension at most 1 over a field `k`. Then `X` has a resolution. The variety `X` need not be irreducible. -/
theorem resolutionInDim_one (p : ℕ) : ResolutionInDim.{u} p 1 :=
  resolutionInDim_one_of_reductionToIntegral Reduction.reductionToIntegral p

end Singularity.Curves

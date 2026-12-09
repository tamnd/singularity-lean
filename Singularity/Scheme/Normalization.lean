/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Singularity.Algebra.GenericNormality
import Singularity.Scheme.FiniteNormalization
import Singularity.Statements.Control

/-!
# The normalization of an integral scheme

Let `X` be an integral quasi-separated scheme with function field `K`, and let `η : Spec K ⟶ X` be the morphism from the spectrum of the local ring at the generic point. The relative normalization `ν : X' ⟶ X` of `η` has as its ring of sections over an affine open set `U` the integral closure of `Γ(X, U)` in `K`. This file proves that `ν` is a normalization in the sense of `IsNormalization` when each point of `X` has an affine open neighbourhood whose ring of sections has a finite integral closure (`isNormalization_fromNormalization`). This holds when `X` has universally finite normalizations locally (`LocallyUniversallyFiniteNormalization.exists_isNormalization`): for instance when `X` is locally of finite type over a field, by the theorem of E. Noether (`exists_isNormalization_of_locallyOfFiniteType`), or, given Theorem 6.2.4, when `X` is covered by spectra of quasi-excellent rings.

The local rings of `X'` are integrally closed domains, since they are localizations of integral closures. The morphism `ν` is integral, and finite by the hypothesis, since finiteness is local on the target. It is an isomorphism over the basic open set of a nonzero `g` in an affine open set `U` that makes `Γ(X, U)_g` integrally closed, and such a `g` exists because the integral closure is a finite module (`Singularity.Algebra.exists_isIntegrallyClosed_away`).

## Main results

* `isIntegrallyClosed_stalk_of_isAffineOpen`: the local rings of an integral scheme at the points of an affine open set with integrally closed ring of sections are integrally closed.
* `isNormalization_fromNormalization`: the relative normalization of the generic point of an integral scheme is a normalization when each point has an affine open neighbourhood whose ring of sections has a finite integral closure.
* `LocallyUniversallyFiniteNormalization.exists_isNormalization`: an integral quasi-separated scheme with universally finite normalizations locally has a normalization.
* `exists_isNormalization_of_locallyOfFiniteType`: an integral scheme that is quasi-separated and locally of finite type over a field has a normalization.
-/

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped nonZeroDivisors

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The local ring of an integral scheme `X` at a point `x` of an affine open set `V` is integrally closed if the ring of sections over `V` is integrally closed, since it is a localization of that ring. -/
theorem isIntegrallyClosed_stalk_of_isAffineOpen [IsIntegral X] {V : X.Opens} (hV : IsAffineOpen V)
    [IsIntegrallyClosed Γ(X, V)] (x : X) (hx : x ∈ V) : IsIntegrallyClosed (X.presheaf.stalk x) := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hx⟩
  have : Nonempty V := ⟨⟨x, hx⟩⟩
  have := hV.isLocalization_stalk ⟨x, hx⟩
  exact isIntegrallyClosed_of_isLocalization (R := Γ(X, V)) (X.presheaf.stalk x) _
    (hV.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl_le_nonZeroDivisors

/-- The inverse image of a nonempty open set of an integral scheme under the morphism from the spectrum of the function field is the whole spectrum. -/
theorem fromSpecStalk_genericPoint_preimage [IsIntegral X] (U : X.Opens) [Nonempty U] :
    X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U = ⊤ := by
  have hg : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  refine top_le_iff.mp fun p _ => ?_
  have h : X.fromSpecStalk (genericPoint X) p ∈ {y | y ⤳ genericPoint X} := by
    rw [← Scheme.range_fromSpecStalk]
    exact ⟨p, rfl⟩
  show X.fromSpecStalk (genericPoint X) p ∈ U
  exact Specializes.mem_open h U.isOpen hg

/-- The function field `K` of an integral scheme `X` and the ring of sections over the inverse image of a nonempty affine open set `U` under `η : Spec K ⟶ X` are isomorphic as `Γ(X, U)`-algebras, where the second ring is an algebra through `η`. -/
noncomputable def functionFieldAlgEquiv [IsIntegral X] (U : X.Opens) [Nonempty U] :
    letI := ((X.fromSpecStalk (genericPoint X)).app U).hom.toAlgebra
    X.functionField ≃ₐ[Γ(X, U)]
      Γ(Spec X.functionField, X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U) :=
  letI := ((X.fromSpecStalk (genericPoint X)).app U).hom.toAlgebra
  AlgEquiv.ofRingEquiv (f := ((Scheme.ΓSpecIso X.functionField).symm ≪≫
    (Spec X.functionField).presheaf.mapIso
      (eqToIso (fromSpecStalk_genericPoint_preimage U)).op).commRingCatIsoToRingEquiv)
    fun a => by
      have hg : genericPoint X ∈ U :=
        ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
      change _ = ((X.fromSpecStalk (genericPoint X)).app U).hom a
      rw [Scheme.fromSpecStalk_app hg]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- Let `X` be an integral quasi-separated scheme with function field `K` and let `η : Spec K ⟶ X` be the morphism from the spectrum of the local ring at the generic point. Suppose that each point of `X` has an affine open neighbourhood `U` such that the integral closure of `Γ(X, U)` in its field of fractions is a finite `Γ(X, U)`-module. Then the relative normalization of `η` is a normalization of `X`. -/
theorem isNormalization_fromNormalization [IsIntegral X] [QuasiSeparatedSpace X]
    (hX : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Module.Finite Γ(X, U) (integralClosure Γ(X, U) (FractionRing Γ(X, U)))) :
    IsNormalization (X.fromSpecStalk (genericPoint X)).fromNormalization := by
  set η := X.fromSpecStalk (genericPoint X)
  set ν := η.fromNormalization
  -- the sections of `Spec K` over the inverse image of a nonempty affine open set
  have hfr : ∀ U : X.Opens, IsAffineOpen U → ∀ [Nonempty U],
      letI := (η.app U).hom.toAlgebra
      IsFractionRing Γ(X, U) Γ(Spec X.functionField, η ⁻¹ᵁ U) := by
    intro U hU _
    let _ := (η.app U).hom.toAlgebra
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    exact IsLocalization.isLocalization_of_algEquiv Γ(X, U)⁰ (functionFieldAlgEquiv U)
  have hint : ∀ U : X.Opens, IsAffineOpen U → ∀ [Nonempty U],
      letI := (η.app U).hom.toAlgebra
      IsIntegrallyClosed (integralClosure Γ(X, U) Γ(Spec X.functionField, η ⁻¹ᵁ U)) := by
    intro U hU _
    let _ := (η.app U).hom.toAlgebra
    have := functionField_isFractionRing_of_isAffineOpen X U hU
    have : IsIntegrallyClosed (integralClosure Γ(X, U) X.functionField) :=
      integralClosure.isIntegrallyClosedOfFiniteExtension X.functionField
    exact IsIntegrallyClosed.of_equiv (functionFieldAlgEquiv U).mapIntegralClosure.toRingEquiv
  refine ⟨fun y => inferInstance, fun y => ?_, ?_, ?_⟩
  · obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ν y)) isOpen_univ
    have : Nonempty U := ⟨⟨_, hyU⟩⟩
    let _ := (η.app U).hom.toAlgebra
    have := hint U hU
    have : IsIntegrallyClosed Γ(η.normalization, ν ⁻¹ᵁ U) :=
      IsIntegrallyClosed.of_equiv (η.normalizationObjIso hU).symm.commRingCatIsoToRingEquiv
    exact isIntegrallyClosed_stalk_of_isAffineOpen (hU.preimage ν) y hyU
  · choose U hxU hU using hX
    refine HasAffineProperty.of_iSup_eq_top (P := @IsFinite)
      (Q := fun X _ f _ ↦ IsAffine X ∧ RingHom.Finite (f.appTop).hom) U
      (eq_top_iff.mpr fun x _ => Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x => ?_
    refine ⟨(U x).2.preimage ν, ?_⟩
    have : Nonempty (U x : X.Opens) := ⟨⟨x, hxU x⟩⟩
    have key : ∀ V, V = (U x : X.Opens) → (ν.app V).hom.Finite := by
      rintro _ rfl
      let _ := (η.app (U x)).hom.toAlgebra
      have := hfr _ (U x).2
      have := hU x
      have hfin : Module.Finite Γ(X, U x)
          (integralClosure Γ(X, U x) Γ(Spec X.functionField, η ⁻¹ᵁ U x)) :=
        Algebra.finite_integralClosure_of_algEquiv
          (IsLocalization.algEquiv Γ(X, U x)⁰ (FractionRing Γ(X, U x)) _)
      rw [η.fromNormalization_app (U x).2, CommRingCat.hom_comp]
      refine RingHom.Finite.comp ?_ ?_
      · exact RingHom.Finite.of_surjective _
          (η.normalizationObjIso (U x).2).commRingCatIsoToRingEquiv.symm.surjective
      · exact RingHom.finite_algebraMap.mpr hfin
    rw [morphismRestrict_appTop]
    exact (RingHom.finite_respectsIso.cancel_right_isIso _ _).mpr
      (key _ (Scheme.Opens.ι_image_top _))
  · obtain ⟨⟨U, hU⟩, hxU, hfin⟩ := hX (genericPoint X)
    have : Nonempty U := ⟨⟨_, hxU⟩⟩
    obtain ⟨g, hg, hS⟩ := Algebra.exists_isIntegrallyClosed_away Γ(X, U) (FractionRing Γ(X, U))
    set V := X.basicOpen g
    have hV : IsAffineOpen V := hU.basicOpen g
    have hVne : Nonempty V := by
      by_contra h
      apply hg
      rw [← basicOpen_eq_bot_iff]
      exact eq_bot_iff.mpr fun x hx => (h ⟨⟨x, hx⟩⟩).elim
    have : IsIntegrallyClosed Γ(X, V) := by
      let _ := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom.toAlgebra
      have := hU.isLocalization_basicOpen g
      exact hS _
    have hiso : IsIso (ν ∣_ V) := by
      rw [isIso_morphismRestrict_iff_isIso_app ν hV, η.fromNormalization_app hV]
      let _ := (η.app V).hom.toAlgebra
      have := hfr V hV
      have hb : Function.Bijective (algebraMap Γ(X, V)
          (integralClosure Γ(X, V) Γ(Spec X.functionField, η ⁻¹ᵁ V))) := by
        refine ⟨fun a b h => IsFractionRing.injective Γ(X, V) Γ(Spec X.functionField, η ⁻¹ᵁ V)
          (congrArg Subtype.val h), fun c => ?_⟩
        obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp c.2
        exact ⟨a, Subtype.ext ha⟩
      have : IsIso (CommRingCat.ofHom (algebraMap Γ(X, V)
          (integralClosure Γ(X, V) Γ(Spec X.functionField, η ⁻¹ᵁ V)))) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr hb
      infer_instance
    exact ⟨V, V.isOpen.dense ⟨_, hVne.some.2⟩,
      (ν ⁻¹ᵁ V).isOpen.dense ⟨_, (inv (ν ∣_ V) hVne.some).2⟩, hiso⟩

/-- Let `X` be an integral quasi-separated scheme with universally finite normalizations locally. Then `X` has a normalization. Each point has an affine open neighbourhood `U` with `Γ(X, U)` a domain of finite type over itself, so the integral closure of `Γ(X, U)` in its field of fractions is finite. -/
theorem LocallyUniversallyFiniteNormalization.exists_isNormalization [IsIntegral X]
    [QuasiSeparatedSpace X] (hN : LocallyUniversallyFiniteNormalization X) :
    ∃ (Y : Scheme.{u}) (ν : Y ⟶ X), IsNormalization ν := by
  refine ⟨_, _, isNormalization_fromNormalization fun x => ?_⟩
  obtain ⟨U, hxU, hU⟩ := hN x
  have : Nonempty (U : X.Opens) := ⟨⟨x, hxU⟩⟩
  exact ⟨U, hxU, hU Γ(X, U)⟩

/-- Let `X` be an integral quasi-separated scheme that is locally of finite type over a field `k`. Then `X` has a normalization, by the theorem of E. Noether. -/
theorem exists_isNormalization_of_locallyOfFiniteType {k : Type u} [Field k] [IsIntegral X]
    [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] :
    ∃ (Y : Scheme.{u}) (ν : Y ⟶ X), IsNormalization ν :=
  (LocallyUniversallyFiniteNormalization.of_field f).exists_isNormalization

end Singularity

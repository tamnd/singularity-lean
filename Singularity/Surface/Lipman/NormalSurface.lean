/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Basic
import Singularity.Scheme.NormalDimOne
import Singularity.Algebra.NormalizationCharP
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober
import Mathlib.Order.KrullDimension

/-!
# Normal surfaces as schemes

Handbook: Volume 4, Section 1.2 (Normal surfaces).

Volume 4, Section 1.2 of the handbook needs two facts for the process of Lipman. The normalization of a surface is finite (Theorem 1.2.2), and a normal surface has only finitely many singular points (Lemma 1.2.3 and Theorem 1.2.4). The file `Singularity/Surface/Lipman/IsolatedSingular.lean` proves the second fact for an affine scheme `Spec R`. This file proves both facts for schemes, in the cases that Mathlib supports.

The normalization of an integral scheme `X` is the relative normalization of `X` in its function field `K(X)`. In Mathlib this is `(X.fromSpecStalk (genericPoint X)).normalization`, the relative normalization of the morphism `Spec K(X) → X`. Over an affine open set `U` it is `Spec` of the integral closure of `Γ(X, U)` in `K(X)`.

## Main results

* `Singularity.isFinite_fromNormalization_of_finite`: let `f : X → Y` be quasi-compact and quasi-separated. If the integral closure of `Γ(Y, U)` in `Γ(X, f⁻¹ U)` is a finite `Γ(Y, U)`-module for each affine open set `U`, then the relative normalization of `f` is finite over `Y`.
* `Singularity.finite_integralClosure_of_ringEquiv`: the integral closure of a domain `R` in a ring `B` that is isomorphic over `R` to a field of fractions of `R` is finite when the normalization of `R` is finite.
* `Singularity.finite_integralClosure_fromSpecStalk_genericPoint`: let `X` be an integral scheme that is locally of finite type over a field. Then the integral closure of `Γ(X, U)` in the function field is a finite `Γ(X, U)`-module for each affine open set `U`.
* `Singularity.isFinite_normalization_of_locallyOfFiniteType`: the normalization of an integral locally Noetherian scheme that is locally of finite type over a field is a finite morphism (Theorem 1.2.2, part 1, for an integral scheme).
* `Singularity.finite_isClosed_of_ringKrullDim_stalk_eq_two`: let `X` be a Noetherian scheme and let `Z ⊆ X` be closed such that each local ring `𝒪_{X,z}` with `z ∈ Z` has dimension 2. Then `Z` is a finite set of closed points (Lemma 1.2.3). The bound `dim X ≤ 2` of the handbook is not necessary.
* `Singularity.ringKrullDim_stalk_eq_two_of_notMem_regularLocus`: let `X` be a locally Noetherian scheme with `dim X ≤ 2`. If `𝒪_{X,x}` is an integrally closed domain and not regular, then it has dimension 2 (proof of Theorem 1.2.4).
* `Singularity.finite_isClosed_compl_regularLocus`: let `X` be a normal Noetherian scheme with `dim X ≤ 2` such that `Reg(X)` is open. Then `Sing(X)` is a finite set of closed points, and each local ring at a point of `Sing(X)` has dimension 2 (Theorem 1.2.4).

## What is not proved

* Theorem 1.2.2, part 1, for a reduced scheme with several irreducible components. The normalization is then the disjoint union of the normalizations of the components. This file treats one integral scheme.
* Theorem 1.2.2, part 2, for excellent schemes. Mathlib has no excellent rings and no Nagata rings, so the finiteness of the normalization of an excellent scheme is not in Lean. The equality `dim X^ν = dim X` and the excellence of `X^ν` are not in Lean either.
* That `X^ν` is normal, that is, each local ring of `X^ν` is an integrally closed domain. Mathlib has no class for normal schemes.
* The theorems of this file take the openness of `Reg(X)` as a hypothesis. For an excellent scheme, `Singularity.regularLocus_isOpen_of_isExcellentScheme` in `Singularity/Surface/Lipman/NormalSurfaceExcellent.lean` gives it, and `Singularity.finite_isClosed_compl_regularLocus_of_isExcellentScheme` there is the last claim of Theorem 1.2.4, for each normal excellent surface. For a scheme that is locally of finite type over a field, `Singularity.regularLocus_isOpen_of_field` gives it.

## References

* [Stacks] The Stacks project, Tags 035P, 035S and 0BG3.
* [Mat89] H. Matsumura, *Commutative Ring Theory*, Section 33.
* [AM69] M. F. Atiyah, I. G. Macdonald, *Introduction to Commutative Algebra*, Chapter 5.
-/

open AlgebraicGeometry CategoryTheory Order Topology TopologicalSpace

universe u

namespace Singularity

section Normalization

/-- Let `f : X → Y` be a quasi-compact and quasi-separated morphism of schemes. If, for each affine open set `U` of `Y`, the integral closure of `Γ(Y, U)` in `Γ(X, f⁻¹ U)` is a finite `Γ(Y, U)`-module, then the relative normalization `f.normalization → Y` is a finite morphism. -/
theorem isFinite_fromNormalization_of_finite {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    [QuasiSeparated f]
    (h : ∀ U : Y.Opens, IsAffineOpen U →
      letI := (f.app U).hom.toAlgebra
      Module.Finite Γ(Y, U) (integralClosure Γ(Y, U) Γ(X, f ⁻¹ᵁ U))) :
    IsFinite f.fromNormalization := by
  refine (isFinite_iff _).mpr ⟨inferInstance, fun U hU => ?_⟩
  letI := (f.app U).hom.toAlgebra
  have hfin := h U hU
  rw [Scheme.Hom.fromNormalization_app f hU, CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  exact RingHom.Finite.comp
    (RingHom.Finite.of_surjective _ fun y => ⟨(f.normalizationObjIso hU).hom y, by simp⟩)
    (RingHom.finite_algebraMap.mpr hfin)

/-- Let `R` be a domain with field of fractions `K`, and let `B` be an `R`-algebra with a ring isomorphism `K ≃ B` over `R`. If the integral closure of `R` in `Frac R` is a finite `R`-module, then so is the integral closure of `R` in `B`. -/
theorem finite_integralClosure_of_ringEquiv {R K B : Type*} [CommRing R] [IsDomain R] [CommRing K]
    [CommRing B] [Algebra R K] [Algebra R B] [IsFractionRing R K] (e : K ≃+* B)
    (he : ∀ r : R, e (algebraMap R K r) = algebraMap R B r)
    (hfin : Module.Finite R (integralClosure R (FractionRing R))) :
    Module.Finite R (integralClosure R B) :=
  Module.Finite.equiv
    ((FractionRing.algEquiv R K).trans (AlgEquiv.ofRingEquiv he)).mapIntegralClosure.toLinearEquiv

variable {k : Type u} [Field k]

/-- Let `X` be an integral scheme that is locally of finite type over a field `k`, and let `U` be an affine open set of `X`. Then the integral closure of `Γ(X, U)` in the sections of `Spec K(X)` over the preimage of `U` is a finite `Γ(X, U)`-module. If `U` is not empty, these sections are the function field `K(X)`, and this is the theorem of E. Noether (`Singularity.Algebra.finite_integralClosure`). -/
theorem finite_integralClosure_fromSpecStalk_genericPoint (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U) :
    letI := ((X.fromSpecStalk (genericPoint X)).app U).hom.toAlgebra
    Module.Finite Γ(X, U)
      (integralClosure Γ(X, U) Γ(Spec X.functionField, X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U)) := by
  letI := ((X.fromSpecStalk (genericPoint X)).app U).hom.toAlgebra
  by_cases hη : genericPoint X ∈ U
  swap
  · have hU0 : U = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      exact absurd ((genericPoint_specializes x).mem_open U.isOpen hx) hη
    have : Subsingleton Γ(X, U) :=
      CommRingCat.subsingleton_of_isTerminal (X.sheaf.isTerminalOfEqEmpty hU0)
    have : Subsingleton (integralClosure Γ(X, U)
        Γ(Spec X.functionField, X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U)) :=
      Module.subsingleton Γ(X, U) _
    infer_instance
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  -- The preimage of `U` in `Spec K(X)` is everything.
  have hpre : X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : (X.fromSpecStalk (genericPoint X)) y ∈ Set.range (X.fromSpecStalk (genericPoint X)) :=
      ⟨y, rfl⟩
    rw [Scheme.range_fromSpecStalk, Set.mem_ofPred_eq] at hy
    have hyU : (X.fromSpecStalk (genericPoint X)) y ∈ (U : Set X) := hy.mem_open U.isOpen hη
    exact hyU
  -- The ring `Γ(X, U)` is of finite type over `k`.
  let φ : k →+* Γ(X, U) := (p.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  have hφ : φ.FiniteType := by
    refine RingHom.FiniteType.comp (HasRingHomProperty.appLE (P := @LocallyOfFiniteType) p
      ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top) ?_
    exact RingHom.FiniteType.of_surjective _ fun y => ⟨(Scheme.ΓSpecIso (.of k)).hom y, by simp⟩
  letI : Algebra k Γ(X, U) := φ.toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := hφ
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  -- The sections of `Spec K(X)` over the preimage of `U` are `K(X)`.
  have hres : IsIso ((Spec X.functionField).presheaf.map
      (homOfLE (le_top : X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U ≤ ⊤)).op) := by
    rw [Subsingleton.elim (homOfLE (le_top : X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U ≤ ⊤))
      (eqToHom hpre)]
    infer_instance
  let g : X.functionField ⟶ Γ(Spec X.functionField, X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso X.functionField).inv ≫ (Spec X.functionField).presheaf.map
      (homOfLE (le_top : X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U ≤ ⊤)).op
  have : IsIso g := inferInstance
  let e := (asIso g).commRingCatIsoToRingEquiv
  have he : ∀ r : Γ(X, U), e (algebraMap Γ(X, U) X.functionField r) =
      algebraMap Γ(X, U) Γ(Spec X.functionField, X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U) r := by
    intro r
    change g.hom ((X.germToFunctionField U).hom r) =
      ((X.fromSpecStalk (genericPoint X)).app U).hom r
    rw [Scheme.fromSpecStalk_app hη]
    rfl
  exact finite_integralClosure_of_ringEquiv e he (Singularity.Algebra.finite_integralClosure k _)

/-- **Finiteness of the normalization** (Volume 4, Theorem 1.2.2, part 1, of the handbook, for an integral scheme). Let `X` be an integral locally Noetherian scheme that is locally of finite type over a field `k`. Then the normalization of `X`, the relative normalization of `X` in its function field, is finite over `X`. -/
theorem isFinite_normalization_of_locallyOfFiniteType (X : Scheme.{u}) [IsIntegral X]
    [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] :
    IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
  isFinite_fromNormalization_of_finite _ fun _ hU =>
    finite_integralClosure_fromSpecStalk_genericPoint X p hU

end Normalization

section SingularPoints

/-- **Lemma 1.2.3 for schemes.** Let `X` be a Noetherian scheme, and let `Z ⊆ X` be a closed subset such that the local ring `𝒪_{X,z}` has dimension 2 for each `z ∈ Z`. Then `Z` is a finite set of closed points (Volume 4, Lemma 1.2.3 of the handbook). The bound `dim X ≤ 2` of the handbook is not necessary. -/
theorem finite_isClosed_of_ringKrullDim_stalk_eq_two {X : Scheme.{u}} [IsNoetherian X]
    {Z : Set X} (hZ : IsClosed Z) (h2 : ∀ z ∈ Z, ringKrullDim (X.presheaf.stalk z) = 2) :
    Z.Finite ∧ ∀ z ∈ Z, IsClosed ({z} : Set X) := by
  have hco : ∀ z ∈ Z, coheight z = 2 := fun z hz => by
    have h := (ringKrullDim_stalk_eq_coheight z).symm.trans (h2 z hz)
    exact (WithBot.coe_eq_ofNat 2 _).mp h
  have hcl : ∀ z ∈ Z, IsClosed ({z} : Set X) := by
    intro z hz
    refine closure_subset_iff_isClosed.mp fun w hw => ?_
    have hzw : z ⤳ w := specializes_iff_mem_closure.mpr hw
    have hwZ : w ∈ Z := (hZ.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hz)) hw
    by_contra hne
    have hlt : w < z := lt_iff_le_not_ge.mpr ⟨Scheme.le_iff_specializes.mpr hzw, fun hwz =>
      hne (Set.mem_singleton_iff.mpr ((Scheme.le_iff_specializes.mp hwz).antisymm hzw).eq)⟩
    have h := coheight_add_one_le hlt
    rw [hco z hz, hco w hwZ, ENat.add_one_le_iff (ENat.ofNat_ne_top 2)] at h
    exact lt_irrefl _ h
  refine ⟨?_, hcl⟩
  obtain ⟨S, hSf, hSc, hSi, hZS⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  have hsub : ∀ t ∈ S, t ⊆ Z := fun t ht => by
    rw [hZS]
    exact Set.subset_sUnion_of_mem ht
  rw [hZS]
  refine hSf.sUnion fun t ht => ?_
  obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
  rw [← hη.def, (hcl η (hsub t ht hη.mem)).closure_eq]
  exact Set.finite_singleton η

/-- Let `X` be a locally Noetherian scheme of dimension at most 2, and let `x` be a point such that `𝒪_{X,x}` is an integrally closed domain. If `x` is not in the regular locus, then `𝒪_{X,x}` has dimension 2 (Volume 4, proof of Theorem 1.2.4 of the handbook). -/
theorem ringKrullDim_stalk_eq_two_of_notMem_regularLocus {X : Scheme.{u}} [IsLocallyNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) {x : X} [IsDomain (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)] (hx : x ∉ regularLocus X) :
    ringKrullDim (X.presheaf.stalk x) = 2 := by
  have hle := (ringKrullDim_stalk_le_topologicalKrullDim x).trans hdim
  rw [ringKrullDim_stalk_eq_coheight] at hle ⊢
  have hc : coheight x ≤ 2 := WithBot.coe_le_coe.mp (hle.trans_eq (WithBot.coe_ofNat 2).symm)
  have htop : coheight x ≠ ⊤ := ne_top_of_le_ne_top (ENat.ofNat_ne_top 2) hc
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
  rw [← hn] at hc ⊢
  have hn2 : n ≤ 2 := by exact_mod_cast hc
  by_contra hne
  have hn1 : n ≤ 1 := by
    have : n ≠ 2 := fun h => hne (by rw [h]; rfl)
    omega
  apply hx
  show IsRegularLocalRing (X.presheaf.stalk x)
  apply isRegularLocalRing_of_isIntegrallyClosed
  rw [ringKrullDim_stalk_eq_coheight, ← hn]
  exact (WithBot.coe_le_coe.mpr (by exact_mod_cast hn1) :
    ((n : ℕ∞) : WithBot ℕ∞) ≤ ((1 : ℕ∞) : WithBot ℕ∞))

/-- **Theorem 1.2.4 for schemes.** Let `X` be a Noetherian scheme of dimension at most 2 such that each local ring is an integrally closed domain, and let `Reg(X)` be open. Then `Sing(X) = X \ Reg(X)` is a finite set of closed points, and the local ring at each of them has dimension 2 (Volume 4, Theorem 1.2.4 of the handbook). -/
theorem finite_isClosed_compl_regularLocus {X : Scheme.{u}} [IsNoetherian X]
    (hdim : topologicalKrullDim X ≤ 2) (hd : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (hn : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (hreg : IsOpen (regularLocus X)) :
    (regularLocus X)ᶜ.Finite ∧ (∀ x ∈ (regularLocus X)ᶜ, IsClosed ({x} : Set X)) ∧
      ∀ x ∈ (regularLocus X)ᶜ, ringKrullDim (X.presheaf.stalk x) = 2 := by
  have h2 : ∀ x ∈ (regularLocus X)ᶜ, ringKrullDim (X.presheaf.stalk x) = 2 := fun x hx => by
    have := hd x
    have := hn x
    exact ringKrullDim_stalk_eq_two_of_notMem_regularLocus hdim hx
  obtain ⟨hfin, hcl⟩ := finite_isClosed_of_ringKrullDim_stalk_eq_two hreg.isClosed_compl h2
  exact ⟨hfin, hcl, h2⟩

end SingularPoints

end Singularity

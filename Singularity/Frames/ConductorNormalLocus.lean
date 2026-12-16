/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ConductorSupport

/-!
# The conductor cuts out the non-normal locus

This file proves the last part of Lemma 12.2.1 of Volume 10. Let `X` be a reduced locally Noetherian scheme, `ν : X̃ ⟶ X` its normalization and `𝔢` the conductor ideal sheaf of `ν`. Then the support `V(𝔢)` is the non-normal locus: a point `x` lies off `V(𝔢)` exactly when the local ring of `X` at `x` is an integrally closed domain.

The argument is pointwise, so it does not use the openness of the normal locus. Fix an affine open `V` around `x`, with `R = Γ(X, V)` and `S = Γ(X̃, ν⁻¹ V)`.

* If `x` lies off `V(𝔢)`, some `c` in the conductor of `R → S` is a unit at `x`. Over the basic open set `D(c)` the conductor is the unit ideal, so `Γ(X, D(c)) → Γ(X̃, ν⁻¹ D(c))` is surjective. It is injective because `X` is reduced and `ν` is an isomorphism over a dense open set. So `ν` is an isomorphism over `D(c)`, and the local ring of `X` at `x` is a local ring of `X̃`.
* If the local ring at `x` is a domain, `x` has an irreducible open neighbourhood, and we take `V` inside it, so `R` is a domain. The ring `S` embeds into the local ring `K` of `X` at the generic point of `V`, which is the fraction field of `R` and of the local ring `R_x`. An element of `S` is integral over `R`, so if `R_x` is integrally closed it is a fraction with denominator outside the prime of `x`. This is the localization of the conductor at `x` (`notMem_zeroLocus_conductor_iff`).

## Main results

* `Singularity.OneBlowup.exists_mul_eq_of_isIntegrallyClosed`: the algebra behind the second step.
* `Singularity.IsNormalization.injective_app`: over a reduced scheme the normalization is injective on sections.
* `Singularity.OneBlowup.isIso_restrict_basicOpen_of_mem_conductorSheaf`: the normalization is an isomorphism over the basic open set of a section of the conductor.
* `Singularity.OneBlowup.isDomain_and_isIntegrallyClosed_of_notMem_support`: off `V(𝔢)` the local rings are integrally closed domains.
* `Singularity.OneBlowup.notMem_support_conductorSheaf`: at a point with integrally closed local domain, `x` lies off `V(𝔢)`.
* `Singularity.OneBlowup.mem_support_conductorSheaf_iff`: Lemma 12.2.1, `V(𝔢)` is the non-normal locus.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X X' : Scheme.{u}}

/-- Let `ν : X̃ ⟶ X` be a normalization of a reduced scheme. Then every map `Γ(X, W) → Γ(X̃, ν⁻¹ W)` is injective. Over `W ∩ U`, for `U` a dense open set over which `ν` is an isomorphism, the map is bijective, and restriction from `W` to the dense open subset `W ∩ U` is injective since `X` is reduced. -/
theorem IsNormalization.injective_app [IsReduced X] {ν : X' ⟶ X} (hν : IsNormalization ν)
    (W : X.Opens) : Function.Injective (ν.app W).hom := by
  obtain ⟨U, hU, -, _⟩ := hν.birational
  have : IsIso (ν ∣_ (W ⊓ U)) := Reduction.isIso_restrict_of_le ν inf_le_right
  have : IsIso (ν.app (W ⊓ U)) := isIso_app_of_isIso_morphismRestrict ν _
  have hres := presheaf_map_injective_of_subset_closure (homOfLE (inf_le_left : W ⊓ U ≤ W))
    (hU.open_subset_closure_inter W.isOpen)
  have hn := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (ν.naturality (homOfLE (inf_le_left : W ⊓ U ≤ W)).op))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hn
  refine fun a b hab => hres ((ConcreteCategory.bijective_of_isIso (ν.app (W ⊓ U))).1 ?_)
  exact (hn a).trans ((congrArg _ hab).trans (hn b).symm)

namespace OneBlowup

/-- Let `φ : R → S` be integral, `K` a fraction field of a localization `T` of `R` at a prime `P`, with `T` integrally closed, and `ψ : S → K` injective with `ψ ∘ φ` the map `R → K`. Then every `s ∈ S` has `φ c * s = φ a` for some `a` and some `c ∉ P`: the element `ψ s` of `K` is integral over `T`, so it lies in `T`. -/
theorem exists_mul_eq_of_isIntegrallyClosed {R S T K : Type*} [CommRing R] [CommRing S]
    [CommRing T] [CommRing K] [Algebra R T] [Algebra R K] [Algebra T K] [IsScalarTower R T K]
    [IsIntegrallyClosed T] [IsFractionRing T K] (P : Ideal R) [P.IsPrime]
    [IsLocalization.AtPrime T P] (φ : R →+* S) (hφ : φ.IsIntegral) (ψ : S →+* K)
    (hψ : Function.Injective ψ) (h : ψ.comp φ = algebraMap R K) (s : S) :
    ∃ c ∉ P, ∃ a, φ a = φ c * s := by
  have h' : ∀ r, ψ (φ r) = algebraMap R K r := fun r => RingHom.congr_fun h r
  obtain ⟨p, hp, hps⟩ := hφ s
  have hint : IsIntegral T (ψ s) := IsIntegral.tower_top (A := T) ⟨p, hp, by
    rw [← h, ← Polynomial.hom_eval₂, hps, map_zero]⟩
  obtain ⟨t, ht⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  obtain ⟨⟨a, c⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl t
  refine ⟨c, c.2, a, hψ ?_⟩
  rw [map_mul, h', h', ← ht, IsScalarTower.algebraMap_apply R T K a,
    IsScalarTower.algebraMap_apply R T K c, ← map_mul, IsLocalization.mk'_spec']

/-- Let `ν : X̃ ⟶ X` be a normalization of a reduced scheme and `c` a section of the conductor ideal sheaf over an affine open set `V`. Then `ν` is an isomorphism over the basic open set `D(c)`. There the conductor contains the unit `c`, so `Γ(X, D(c)) → Γ(X̃, ν⁻¹ D(c))` is surjective, and it is injective by `IsNormalization.injective_app`. -/
theorem isIso_restrict_basicOpen_of_mem_conductorSheaf [IsReduced X] {ν : X' ⟶ X}
    (hν : IsNormalization ν) (V : X.affineOpens) {c : Γ(X, V.1)}
    (hc : c ∈ (conductorSheaf ν).ideal V) : IsIso (ν ∣_ X.basicOpen c) := by
  have := hν.isFinite
  rw [isIso_morphismRestrict_iff_isIso_app ν (V.2.basicOpen c),
    ConcreteCategory.isIso_iff_bijective]
  refine ⟨hν.injective_app _, ?_⟩
  have htop : (conductorSheaf ν).ideal (X.affineBasicOpen c) = ⊤ := by
    rw [← (conductorSheaf ν).map_ideal_basicOpen V c]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hc)
      (X.toRingedSpace.isUnit_res_basicOpen c)
  exact (@conductor_eq_top_iff _ _ _ _ (ν.app (X.basicOpen c)).hom.toAlgebra).1
    ((ideal_conductorSheaf ν (X.affineBasicOpen c)).symm.trans htop)

/-- Let `ν : X̃ ⟶ X` be a normalization that is an isomorphism over an open set `W`. Then the local rings of `X` at points of `W` are integrally closed domains, since they are local rings of `X̃`. -/
theorem isDomain_and_isIntegrallyClosed_of_isIso {ν : X' ⟶ X} (hν : IsNormalization ν)
    (W : X.Opens) [IsIso (ν ∣_ W)] {x : X} (hx : x ∈ W) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨y, hy⟩ := (ν ∣_ W).surjective ⟨x, hx⟩
  have hxy : ν y.1 = x := by rw [← morphismRestrict_base_coe, hy]
  have : IsIso (ν.stalkMap y.1) := (MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap ν W y) |>.mp (inferInstanceAs (IsIso ((ν ∣_ W).stalkMap y)))
  have := hν.isDomain y.1
  have := hν.isIntegrallyClosed y.1
  let e := (asIso (ν.stalkMap y.1)).commRingCatIsoToRingEquiv
  rw [← hxy]
  exact ⟨e.injective.isDomain e.toRingHom, IsIntegrallyClosed.of_equiv e.symm⟩

/-- Lemma 12.2.1 of Volume 10, one inclusion. Let `ν : X̃ ⟶ X` be a normalization of a reduced scheme and `𝔢` its conductor ideal sheaf. At a point `x` off the support of `𝔢` the local ring of `X` is an integrally closed domain. Some section `c` of `𝔢` near `x` is a unit at `x`, and `ν` is an isomorphism over `D(c)`. -/
theorem isDomain_and_isIntegrallyClosed_of_notMem_support [IsReduced X] {ν : X' ⟶ X}
    (hν : IsNormalization ν) {x : X} (hx : x ∉ (conductorSheaf ν).support) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨V, hxV⟩ := exists_affineOpens_mem x
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxV, Scheme.mem_zeroLocus_iff] at hx
  push Not at hx
  obtain ⟨c, hc, hxc⟩ := hx
  have := isIso_restrict_basicOpen_of_mem_conductorSheaf hν V hc
  exact isDomain_and_isIntegrallyClosed_of_isIso hν _ hxc

set_option backward.isDefEq.respectTransparency false in
/-- Lemma 12.2.1 of Volume 10, the other inclusion. Let `ν : X̃ ⟶ X` be a normalization of a reduced locally Noetherian scheme and `𝔢` its conductor ideal sheaf. A point `x` whose local ring is an integrally closed domain lies off the support of `𝔢`.

Take an affine open `V ∋ x` inside an irreducible open set, so `R = Γ(X, V)` is a domain, and let `K` be the local ring at the generic point `η` of `V`, a fraction field of `R` and of the local ring `R_x` at `x`. The ring `S = Γ(X̃, ν⁻¹ V)` embeds into `K`: restrict to the dense open set over `V ∩ U`, for `U` an open set over which `ν` is an isomorphism, go back to `Γ(X, V ∩ U)` and take the germ at `η`, which is injective because every point of `V` specializes from `η`. By `exists_mul_eq_of_isIntegrallyClosed` each element of `S` is a fraction of `R` with denominator outside the prime of `x`, so the conductor is not inside that prime. -/
theorem notMem_support_conductorSheaf [IsReduced X] [IsLocallyNoetherian X] {ν : X' ⟶ X}
    (hν : IsNormalization ν) {x : X} [IsDomain (X.presheaf.stalk x)]
    [IsIntegrallyClosed (X.presheaf.stalk x)] : x ∉ (conductorSheaf ν).support := by
  have := hν.isFinite
  have := hν.isReduced
  obtain ⟨U, hU, hd, _⟩ := hν.birational
  obtain ⟨W, hxW, hW⟩ := exists_isIrreducible_open_of_isDomain x
  obtain ⟨V, hV, hxV, hVW⟩ := exists_isAffineOpen_mem_and_subset hxW
  have : IrreducibleSpace V :=
    isIrreducible_iff_irreducibleSpace.mp ⟨⟨x, hxV⟩, hW.2.open_subset V.isOpen hVW⟩
  have : IsIntegral V.toScheme := isIntegral_of_irreducibleSpace_of_isReduced V.toScheme
  let eV := V.topIso.commRingCatIsoToRingEquiv
  have : IsDomain Γ(X, V) := eV.symm.injective.isDomain eV.symm.toRingHom
  -- the generic point `η` of `V`
  let η := hV.fromSpec ⟨⊥, Ideal.isPrime_bot⟩
  have hηV : η ∈ V := by
    have h := hV.range_fromSpec
    rw [Set.ext_iff] at h
    exact (h _).mp ⟨_, rfl⟩
  have hgen : ∀ z ∈ V, η ⤳ z := fun z hz => by
    obtain ⟨q, rfl⟩ : ∃ q, hV.fromSpec q = z := ⟨_, hV.fromSpec_primeIdealOf ⟨z, hz⟩⟩
    exact ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le).map hV.fromSpec.continuous
  have hηU : η ∈ U := by
    obtain ⟨z, hzV, hzU⟩ := hU.inter_open_nonempty V V.isOpen ⟨x, hxV⟩
    exact (hgen z hzV).mem_open U.isOpen hzU
  have hηW : η ∈ V ⊓ U := ⟨hηV, hηU⟩
  -- `K` is a fraction field of `Γ(X, V)` and of the local ring at `x`
  let _ : Algebra Γ(X, V) (X.presheaf.stalk η) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨η, hηV⟩
  have : IsFractionRing Γ(X, V) (X.presheaf.stalk η) := by
    have h := hV.isLocalization_stalk' ⟨⊥, Ideal.isPrime_bot⟩ hηV
    change IsLocalization (⊥ : Ideal Γ(X, V)).primeCompl _ at h
    rwa [Ideal.primeCompl_bot] at h
  let P := (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let _ : Algebra Γ(X, V) (X.presheaf.stalk x) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) P := hV.isLocalization_stalk ⟨x, hxV⟩
  let _ : Algebra (X.presheaf.stalk x) (X.presheaf.stalk η) :=
    (X.presheaf.stalkSpecializes (hgen x hxV)).hom.toAlgebra
  have : IsScalarTower Γ(X, V) (X.presheaf.stalk x) (X.presheaf.stalk η) :=
    IsScalarTower.of_algebraMap_eq fun r =>
      (X.presheaf.germ_stalkSpecializes_apply hxV (hgen x hxV) r).symm
  have : IsFractionRing (X.presheaf.stalk x) (X.presheaf.stalk η) :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl _ _
  -- the embedding `ψ : Γ(X̃, ν⁻¹ V) → K`
  have : IsIso (ν ∣_ (V ⊓ U)) := Reduction.isIso_restrict_of_le ν inf_le_right
  have : IsIso (ν.app (V ⊓ U)) := isIso_app_of_isIso_morphismRestrict ν _
  have hle : ν ⁻¹ᵁ (V ⊓ U) ≤ ν ⁻¹ᵁ V := ν.preimage_mono inf_le_left
  let ψ := X'.presheaf.map (homOfLE hle).op ≫ inv (ν.app (V ⊓ U)) ≫
    X.presheaf.germ (V ⊓ U) η hηW
  have hcat : ν.app V ≫ ψ = X.presheaf.germ V η hηV := by
    have hn : X.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op ≫ ν.app (V ⊓ U) =
        ν.app V ≫ X'.presheaf.map (homOfLE hle).op := ν.naturality _
    rw [← Category.assoc, ← hn, Category.assoc, IsIso.hom_inv_id_assoc]
    exact X.presheaf.germ_res _ _ _
  have hres := presheaf_map_injective_of_subset_closure (homOfLE hle)
    (hd.open_subset_closure_inter (ν ⁻¹ᵁ V).isOpen)
  have hinv : Function.Injective (inv (ν.app (V ⊓ U))).hom := Function.LeftInverse.injective
    (g := (ν.app (V ⊓ U)).hom) fun s => by
      rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]
  have hgerm : Function.Injective (X.presheaf.germ (V ⊓ U) η hηW).hom := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨N, hηN, iN, iN', hN⟩ := X.presheaf.germ_eq η hηW hηW f 0 (by rw [hf, map_zero])
    have h0 : (X.presheaf.map iN.op).hom f = (X.presheaf.map iN.op).hom 0 := by
      rw [map_zero]
      exact hN.trans (map_zero _)
    refine presheaf_map_injective_of_subset_closure iN (fun z hz => ?_) h0
    exact closure_mono (Set.singleton_subset_iff.2 hηN)
      (specializes_iff_mem_closure.1 (hgen z hz.1))
  have hψ : Function.Injective ψ.hom := by
    simp only [ψ, CommRingCat.hom_comp, RingHom.coe_comp]
    exact hgerm.comp (hinv.comp hres)
  -- the conductor is not inside the prime of `x`
  let _ : Algebra Γ(X, V) Γ(X', ν ⁻¹ᵁ V) := (ν.app V).hom.toAlgebra
  have : Module.Finite Γ(X, V) Γ(X', ν ⁻¹ᵁ V) := ν.finite_app V hV
  have := hν.isIntegralHom
  have hP : hV.primeIdealOf ⟨x, hxV⟩ ∉
      PrimeSpectrum.zeroLocus (conductor Γ(X, V) Γ(X', ν ⁻¹ᵁ V) : Set Γ(X, V)) :=
    (notMem_zeroLocus_conductor_iff _).2 fun s => by
      obtain ⟨c, hc, a, ha⟩ := exists_mul_eq_of_isIntegrallyClosed (T := X.presheaf.stalk x) P
        (ν.app V).hom (ν.isIntegral_app V hV) ψ.hom hψ
        (by rw [← CommRingCat.hom_comp, hcat]; rfl) s
      exact ⟨c, hc, a, ha⟩
  obtain ⟨c, hc, hcP⟩ := Set.not_subset.1 ((PrimeSpectrum.mem_zeroLocus _ _).not.1 hP)
  intro hx
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hxV,
    Scheme.mem_zeroLocus_iff] at hx
  refine hx c ?_ ((X.mem_basicOpen c x hxV).2 ?_)
  · rw [SetLike.mem_coe, ideal_conductorSheaf]
    exact hc
  · exact IsLocalization.map_units (X.presheaf.stalk x) (⟨c, hcP⟩ : P.primeCompl)

/-- Lemma 12.2.1 of Volume 10, the support of the conductor is the non-normal locus. Let `ν : X̃ ⟶ X` be a normalization of a reduced locally Noetherian scheme and `𝔢` its conductor ideal sheaf. A point `x` lies in the support of `𝔢` exactly when the local ring of `X` at `x` is not an integrally closed domain. -/
theorem mem_support_conductorSheaf_iff [IsReduced X] [IsLocallyNoetherian X] {ν : X' ⟶ X}
    (hν : IsNormalization ν) (x : X) :
    x ∈ (conductorSheaf ν).support ↔
      ¬ (IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) := by
  refine ⟨fun hx h => ?_, fun h => Classical.byContradiction fun hx =>
    h (isDomain_and_isIntegrallyClosed_of_notMem_support hν hx)⟩
  obtain ⟨_, _⟩ := h
  exact notMem_support_conductorSheaf hν hx

end OneBlowup

end Singularity

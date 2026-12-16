/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Polynomial.RationalRoot
import Singularity.Algebra.RegularUFD
import Singularity.Frames.ConductorSheaf
import Singularity.Scheme.NormalIsoCriterion

/-!
# The support of the conductor

This file proves Lemma 12.2.1 of Volume 10 at the level of schemes. Let `X` be a locally Noetherian scheme, `ν : X̃ ⟶ X` its normalization and `B` an ideal sheaf on `X` whose support contains the singular locus of `X`. Let `𝔢` be the conductor ideal sheaf of `ν`. Then the support of `𝔢` lies in the support of `B`, and if `X` is quasi-compact then `B ^ N ⊆ 𝔢` for some `N`.

Off the support of `B` the local rings of `X` are regular, so they are integrally closed domains, and `ν` is an isomorphism there (`isIso_morphismRestrict_of_isDomain`). On an affine open `U` where `ν` is an isomorphism the conductor of `Γ(X, U) → Γ(X̃, ν⁻¹ U)` is the unit ideal, and it is the ideal of `𝔢` on `U` (`ideal_conductorSheaf`). So `B` lies in the radical of `𝔢`, and a power of `B` lies in `𝔢` on each of finitely many affine opens that cover `X`.

## Main results

* `Singularity.OneBlowup.isIso_restrict_supportCompl_of_isNormalization`: the normalization is an isomorphism off the support of `B`.
* `Singularity.OneBlowup.support_conductorSheaf_subset`: the support of the conductor lies in the support of `B`.
* `Singularity.OneBlowup.exists_pow_le_conductorSheaf`: `B ^ N ⊆ 𝔢` for some `N`.
* `Singularity.OneBlowup.exists_pow_comap_le_comap_conductorSheaf`: `(B 𝒪_X̃) ^ s ⊆ 𝔢 𝒪_X̃` for some `s ≥ 1`, the form used in Proposition 12.2.6.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity.OneBlowup

variable {X X' : Scheme.{u}}

/-- The source of a normalization is reduced, since its local rings are domains. -/
theorem _root_.Singularity.IsNormalization.isReduced {ν : X' ⟶ X} (hν : IsNormalization ν) :
    IsReduced X' := by
  have : ∀ y : X', _root_.IsReduced (X'.presheaf.stalk y) := fun y => by
    have := hν.isDomain y
    infer_instance
  exact isReduced_of_isReduced_stalk X'

/-- Let `X` be locally Noetherian, `ν : X̃ ⟶ X` its normalization and `B` an ideal sheaf on `X` whose support contains the singular locus. Then `ν` is an isomorphism over the complement of the support of `B`: the local rings of `X` there are regular, hence integrally closed domains (`isIso_morphismRestrict_of_isDomain`). -/
theorem isIso_restrict_supportCompl_of_isNormalization [IsLocallyNoetherian X] {ν : X' ⟶ X}
    (hν : IsNormalization ν) {B : X.IdealSheafData} (hB : (regularLocus X)ᶜ ⊆ B.support) :
    IsIso (ν ∣_ supportCompl B) := by
  have := hν.isIntegralHom
  have := hν.isReduced
  obtain ⟨U₀, hU₀, hd, _⟩ := hν.birational
  have hreg : ∀ x ∈ supportCompl B, IsRegularLocalRing (X.presheaf.stalk x) := fun x hx => by
    by_contra h
    exact hx (hB h)
  exact isIso_morphismRestrict_of_isDomain ν _
    (fun x hx => by
      have := hreg x hx
      exact Algebra.isDomain_of_isRegularLocalRing _)
    (fun x hx => by
      have := hreg x hx
      have := Algebra.isDomain_of_isRegularLocalRing (X.presheaf.stalk x)
      have := Algebra.uniqueFactorizationMonoid_of_isRegularLocalRing (X.presheaf.stalk x)
      infer_instance) U₀ hU₀ hd

/-- Lemma 12.2.1, the support of the conductor. Let `X` be locally Noetherian, `ν : X̃ ⟶ X` its normalization and `B` an ideal sheaf on `X` whose support contains the singular locus. Then the support of the conductor ideal sheaf of `ν` lies in the support of `B`. Off the support of `B` the local rings of `X` are regular, hence integrally closed domains, so `ν` is an isomorphism there and the conductor is the unit ideal. -/
theorem support_conductorSheaf_subset [IsLocallyNoetherian X] {ν : X' ⟶ X}
    (hν : IsNormalization ν) {B : X.IdealSheafData} (hB : (regularLocus X)ᶜ ⊆ B.support) :
    ((conductorSheaf ν).support : Set X) ⊆ B.support := by
  have := hν.isFinite
  have := isIso_restrict_supportCompl_of_isNormalization hν hB
  intro x hx
  by_contra hxB
  obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset (U := supportCompl B) hxB
  have : IsIso (ν ∣_ U) := Reduction.isIso_restrict_of_le ν hUW
  have : IsIso (ν.app U) := (isIso_morphismRestrict_iff_isIso_app ν hU).1 this
  have htop : (conductorSheaf ν).ideal ⟨U, hU⟩ = ⊤ := (ideal_conductorSheaf ν ⟨U, hU⟩).trans
    ((@conductor_eq_top_iff _ _ _ _ (ν.app U).hom.toAlgebra).2
      (ConcreteCategory.bijective_of_isIso (ν.app U)).2)
  have hx : x ∈ (conductorSheaf ν).support := hx
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU, htop,
    Submodule.top_coe, Scheme.zeroLocus_univ] at hx
  exact hx hxU

/-- Lemma 12.2.1, a power of `B` lies in the conductor. Let `X` be quasi-compact and locally Noetherian, `ν : X̃ ⟶ X` its normalization and `B` an ideal sheaf on `X` whose support contains the singular locus. Then `B ^ N` lies in the conductor ideal sheaf of `ν` for some `N`. By `support_conductorSheaf_subset`, `B` lies in the radical of the conductor, and on each of finitely many affine opens that cover `X` a power of the finitely generated ideal of `B` lies in the conductor. -/
theorem exists_pow_le_conductorSheaf [IsLocallyNoetherian X] [CompactSpace X] {ν : X' ⟶ X}
    (hν : IsNormalization ν) {B : X.IdealSheafData} (hB : (regularLocus X)ᶜ ⊆ B.support) :
    ∃ N : ℕ, B ^ N ≤ conductorSheaf ν := by
  have hrad : B ≤ (conductorSheaf ν).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    exact (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp le_rfl).trans
      (Scheme.IdealSheafData.vanishingIdeal_antimono (support_conductorSheaf_subset hν hB))
  have hN : ∀ U : X.affineOpens, ∃ N : ℕ, B.ideal U ^ N ≤ (conductorSheaf ν).ideal U :=
    fun U => by
      have := IsLocallyNoetherian.component_noetherian U
      exact Ideal.exists_pow_le_of_le_radical_of_fg (hrad U) (IsNoetherian.noetherian _)
  choose N hN using hN
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens => (U.1 : Set X))
    (fun U => U.1.isOpen) fun x _ => by
      obtain ⟨U, hU⟩ := exists_affineOpens_mem x
      exact Set.mem_iUnion.2 ⟨U, hU⟩
  refine ⟨t.sup N, Scheme.IdealSheafData.le_of_iSup_eq_top (fun U : t => U.1) ?_ fun U => ?_⟩
  · refine top_le_iff.mp fun x _ => ?_
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨U, hU⟩, hxU⟩
  · rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    exact (Ideal.pow_le_pow_right (Finset.le_sup U.2)).trans (hN U.1)

/-- Lemma 12.2.1 in the form used by Proposition 12.2.6. Let `X` be quasi-compact and locally Noetherian, `ν : X̃ ⟶ X` its normalization and `B` an ideal sheaf on `X` whose support contains the singular locus. Then `(B 𝒪_X̃) ^ s` lies in `𝔢 𝒪_X̃` for some `s ≥ 1`, where `𝔢` is the conductor ideal sheaf of `ν`. -/
theorem exists_pow_comap_le_comap_conductorSheaf [IsLocallyNoetherian X] [CompactSpace X]
    {ν : X' ⟶ X} (hν : IsNormalization ν) {B : X.IdealSheafData}
    (hB : (regularLocus X)ᶜ ⊆ B.support) :
    ∃ s : ℕ, 1 ≤ s ∧ B.comap ν ^ s ≤ (conductorSheaf ν).comap ν := by
  obtain ⟨N, hN⟩ := exists_pow_le_conductorSheaf hν hB
  have hle : B ^ (N + 1) ≤ B ^ N := Scheme.IdealSheafData.le_def.2 fun U => by
    simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply]
    exact Ideal.pow_le_pow_right N.le_succ
  refine ⟨N + 1, Nat.le_add_left 1 N, le_trans ?_ (Scheme.IdealSheafData.comap_mono ν (hle.trans hN))⟩
  refine le_of_stalkIdeal_le fun y => ?_
  rw [stalkIdeal_pow, stalkIdeal_comap, stalkIdeal_comap, pullbackIdealAt, pullbackIdealAt,
    stalkIdeal_pow, Ideal.map_pow]

end Singularity.OneBlowup

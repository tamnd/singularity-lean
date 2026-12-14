/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Stalk

/-!
# Generizations and the primes of a local ring

This file collects the facts about generizations of a point of a scheme that the proof of Theorem 12.1.3 of Volume 10 (Kato row 3) uses. If `s ⤳ t`, the specialization map of stalks sends the local ring at `t` to the local ring at `s`, and the inverse image of the maximal ideal of the local ring at `s` is a prime of the local ring at `t` (`generizationPrime`).

The map `Spec 𝒪_{X, t} ⟶ X` is an embedding whose image is the set of generizations of `t`. So the generizations of `t` correspond to the primes of the local ring at `t`, with the order of specialization reversed. The local ring at `s` is the localization of the local ring at `t` at the prime of `s`: on an affine open set containing `t` both local rings are localizations of the ring of sections.

## Main results

* `Singularity.generizationPrime`: the prime of the local ring at `t` given by a generization `s` of `t`.
* `Singularity.isLocalization_stalkSpecializes`: the local ring at `s` is the localization of the local ring at `t` at this prime.
* `Singularity.generizationEquiv`: the ring isomorphism from this localization to the local ring at `s`.
* `Singularity.exists_generizationPrime_eq`: every prime of the local ring at `t` comes from a generization of `t`.
* `Singularity.generizationPrime_le_iff`: the primes are ordered as the generizations, in reverse.
* `Singularity.eq_of_generizationPrime_eq`: different generizations give different primes.
* `Singularity.isUnit_stalkSpecializes_iff`: an element of the local ring at `t` maps to a unit at `s` exactly when it lies outside the prime of `s`.
-/

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

namespace Singularity

variable {X : Scheme.{u}}

/-- The prime of the local ring at `t` given by a generization `s` of `t` (Theorem 12.1.3 of
Volume 10, Kato row 3): the inverse image of the maximal ideal of the local ring at `s` under the
specialization map. -/
noncomputable def generizationPrime {s t : X} (h : s ⤳ t) : Ideal (X.presheaf.stalk t) :=
  (IsLocalRing.maximalIdeal (X.presheaf.stalk s)).comap (X.presheaf.stalkSpecializes h).hom

instance isPrime_generizationPrime {s t : X} (h : s ⤳ t) : (generizationPrime h).IsPrime :=
  Ideal.comap_isPrime _ _

/-- An element of the local ring at `t` maps to a unit of the local ring at a generization `s`
exactly when it lies outside the prime of `s`. -/
theorem isUnit_stalkSpecializes_iff {s t : X} (h : s ⤳ t) (g : X.presheaf.stalk t) :
    IsUnit ((X.presheaf.stalkSpecializes h).hom g) ↔ g ∉ generizationPrime h := by
  rw [generizationPrime, Ideal.mem_comap, IsLocalRing.notMem_maximalIdeal]

/-- The point of `Spec 𝒪_{X, t}` given by the prime of a generization `s` lies over `s`. -/
theorem fromSpecStalk_generizationPrime {s t : X} (h : s ⤳ t) :
    X.fromSpecStalk t ⟨generizationPrime h, inferInstance⟩ = s := by
  have := Scheme.fromSpecStalk_closedPoint (X := X) (x := s)
  rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h] at this
  exact this

/-- Every prime of the local ring at `t` is the prime of a generization of `t`. -/
theorem exists_generizationPrime_eq (t : X) (𝔮 : Ideal (X.presheaf.stalk t)) [𝔮.IsPrime] :
    ∃ (s : X) (h : s ⤳ t), generizationPrime h = 𝔮 := by
  have hs : X.fromSpecStalk t ⟨𝔮, inferInstance⟩ ∈ Set.range (X.fromSpecStalk t) := ⟨_, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hs
  refine ⟨_, hs, ?_⟩
  have := (X.fromSpecStalk t).isEmbedding.injective (fromSpecStalk_generizationPrime hs)
  exact congrArg PrimeSpectrum.asIdeal this

/-- The primes of two generizations `s` and `s'` of `t` satisfy `𝔭_s ≤ 𝔭_s'` exactly when `s'`
is a specialization of `s`. -/
theorem generizationPrime_le_iff {s s' t : X} (h : s ⤳ t) (h' : s' ⤳ t) :
    generizationPrime h ≤ generizationPrime h' ↔ s ⤳ s' := by
  have e := (X.fromSpecStalk t).isEmbedding.isInducing.specializes_iff
    (x := ⟨generizationPrime h, inferInstance⟩) (y := ⟨generizationPrime h', inferInstance⟩)
  rw [fromSpecStalk_generizationPrime, fromSpecStalk_generizationPrime] at e
  rw [e]
  exact PrimeSpectrum.le_iff_specializes (R := X.presheaf.stalk t)
    ⟨generizationPrime h, inferInstance⟩ ⟨generizationPrime h', inferInstance⟩

/-- Two generizations of `t` with the same prime are equal. -/
theorem eq_of_generizationPrime_eq {s s' t : X} (h : s ⤳ t) (h' : s' ⤳ t)
    (e : generizationPrime h = generizationPrime h') : s = s' := by
  have hp : (⟨generizationPrime h, inferInstance⟩ : PrimeSpectrum (X.presheaf.stalk t)) =
      ⟨generizationPrime h', inferInstance⟩ := PrimeSpectrum.ext e
  calc s = X.fromSpecStalk t ⟨generizationPrime h, inferInstance⟩ :=
        (fromSpecStalk_generizationPrime h).symm
    _ = X.fromSpecStalk t ⟨generizationPrime h', inferInstance⟩ := congrArg _ hp
    _ = s' := fromSpecStalk_generizationPrime h'

/-- The local ring at a generization `s` of `t` is the localization of the local ring at `t` at
the prime of `s` (Theorem 12.1.3 of Volume 10, Kato row 3). On an affine open set `U` containing
`t` both local rings are localizations of the sections over `U`, at primes `𝔭_s ≤ 𝔭_t`. -/
theorem isLocalization_stalkSpecializes {s t : X} (h : s ⤳ t) :
    letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk s) (generizationPrime h) := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  obtain ⟨U, hU, htU, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top t)
  have hsU : s ∈ U := h.mem_open U.2 htU
  let : Algebra Γ(X, U) (X.presheaf.stalk t) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨t, htU⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk s) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨s, hsU⟩
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk t) (X.presheaf.stalk s) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    change (X.presheaf.germ U s hsU).hom =
      (X.presheaf.stalkSpecializes h).hom.comp (X.presheaf.germ U t htU).hom
    rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  have := hU.isLocalization_stalk ⟨t, htU⟩
  have := hU.isLocalization_stalk ⟨s, hsU⟩
  have hPs : (hU.primeIdealOf ⟨s, hsU⟩).asIdeal =
      (generizationPrime h).comap (X.presheaf.germ U t htU).hom := by
    rw [hU.primeIdealOf_eq_map_closedPoint]
    change Ideal.comap (X.presheaf.germ U s hsU).hom (IsLocalRing.maximalIdeal _) = _
    rw [generizationPrime, Ideal.comap_comap, ← CommRingCat.hom_comp,
      TopCat.Presheaf.germ_stalkSpecializes]
  have hPt : (hU.primeIdealOf ⟨t, htU⟩).asIdeal =
      (IsLocalRing.maximalIdeal _).comap (X.presheaf.germ U t htU).hom := by
    rw [hU.primeIdealOf_eq_map_closedPoint]
    rfl
  have hle : (hU.primeIdealOf ⟨s, hsU⟩).asIdeal ≤ (hU.primeIdealOf ⟨t, htU⟩).asIdeal := by
    rw [hPs, hPt]
    exact Ideal.comap_mono (IsLocalRing.le_maximalIdeal_of_isPrime _)
  have := IsLocalization.isLocalization_of_submonoid_le (X.presheaf.stalk t)
    (X.presheaf.stalk s) (hU.primeIdealOf ⟨t, htU⟩).asIdeal.primeCompl
    (hU.primeIdealOf ⟨s, hsU⟩).asIdeal.primeCompl (fun x hx hxs => hx (hle hxs))
  refine IsLocalization.of_le (M := ((hU.primeIdealOf ⟨s, hsU⟩).asIdeal.primeCompl.map
    (algebraMap Γ(X, U) (X.presheaf.stalk t)))) _ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩ hmem
    apply hy
    rw [hPs]
    exact hmem
  · intro r hr
    exact (isUnit_stalkSpecializes_iff h r).2 hr

/-- The ring isomorphism from the localization of the local ring at `t` at the prime of a
generization `s` to the local ring at `s`. -/
noncomputable def generizationEquiv {s t : X} (h : s ⤳ t) :
    Localization.AtPrime (generizationPrime h) ≃+* X.presheaf.stalk s :=
  letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  haveI := isLocalization_stalkSpecializes h
  (IsLocalization.algEquiv (generizationPrime h).primeCompl _ (X.presheaf.stalk s)).toRingEquiv

/-- The isomorphism `generizationEquiv` sends the image of `g` to its image under the
specialization map. -/
theorem generizationEquiv_algebraMap {s t : X} (h : s ⤳ t) (g : X.presheaf.stalk t) :
    generizationEquiv h (algebraMap _ _ g) = (X.presheaf.stalkSpecializes h).hom g := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isLocalization_stalkSpecializes h
  exact (IsLocalization.algEquiv (generizationPrime h).primeCompl
    (Localization.AtPrime (generizationPrime h)) (X.presheaf.stalk s)).commutes g

end Singularity

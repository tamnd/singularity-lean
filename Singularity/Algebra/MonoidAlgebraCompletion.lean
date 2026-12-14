/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompletionCores
import Singularity.Algebra.CompletionMap
import Singularity.Algebra.GradedMonoidAlgebraNormal
import Singularity.Algebra.MonoidAlgebraDimension
import Mathlib.RingTheory.Flat.Localization

/-!
# Flatness of a local ring over a graded monoid algebra

Let `K` be a field and `M` a finitely generated commutative monoid with a grading `deg : M → ℕ` that vanishes only at `0`, and with an embedding `M → ℤ^ι`, `ι` finite. Let `𝔫` be the ideal of `K[M]` spanned by the monomials of positive degree. This file proves that a ring map `θ : K[M] → T` to a Noetherian local ring `T` is flat when `θ(𝔫) T = m_T`, the residue field of `T` is the image of `K[M]`, and `dim T ≥ |ι|`.

This is Step 1 of the proof of Theorem 9.1.4 of Volume 10 of the handbook, for `M = Q ⊕ ℕ^c`, `T = R̂` and `θ` the map `κ[Q ⊕ ℕ^c] → R̂` given by a coefficient field and the log chart. The map from the localization `S` of `K[M]` at `𝔫` to `T` gives a surjection `Ŝ → T̂` of the completions. The ring `Ŝ` is a domain and `dim Ŝ = dim S ≤ |ι| ≤ dim T = dim T̂`, so this surjection is injective. So `T` is flat over `S`, and `S` is flat over `K[M]`. The bijection `Ŝ ≅ T̂` also shows that `T̂` is a domain, and that it is integrally closed when `K[M]` is (`isIntegrallyClosed_adicCompletion`), which gives Theorem 6.3.5(1) in characteristic `p`.

## Main results

* `flat_of_map_degIdeal_eq`: `θ : K[M] → T` is flat.
* `flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq`: moreover `T̂` is a domain, integrally closed if `K[M]` is.
-/

open IsLocalRing AddMonoidAlgebra

namespace Singularity.Algebra

/-- **A local ring with the residue field and the maximal ideal of a graded monoid algebra is flat over it, and its completion is a domain.** Let `K` be a field and `M` a finitely generated commutative monoid with a grading `deg` that vanishes only at `0` and an embedding `φ : M → ℤ^ι`, `ι` finite. Let `θ : K[M] → T` be a ring map to a Noetherian local ring with `θ(𝔫) T = m_T`, where `𝔫` is spanned by the monomials of positive degree, such that each element of `T` is congruent modulo `m_T` to an element of the image of `θ`, and with `|ι| ≤ dim T`. Then `T` is flat over `K[M]`, and `T̂` is a domain, integrally closed if `K[M]` is: it is isomorphic to the completion of `K[M]` at `𝔫`. -/
theorem flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq {K M ι T : Type*} [Field K]
    [AddCommMonoid M] [AddMonoid.FG M] [Fintype ι] (deg : M →+ ℕ) (hdeg : ∀ m, deg m = 0 → m = 0) (φ : M →+ (ι → ℤ))
    (hφ : Function.Injective φ) [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    (θ : AddMonoidAlgebra K M →+* T) (hmap : (degIdeal deg 1).map θ = maximalIdeal T)
    (hres : ∀ t : T, ∃ x, t - θ x ∈ maximalIdeal T)
    (hdim : (Fintype.card ι : WithBot ℕ∞) ≤ ringKrullDim T) :
    θ.Flat ∧ IsDomain (AdicCompletion (maximalIdeal T) T) ∧
      (IsIntegrallyClosed (AddMonoidAlgebra K M) →
        IsIntegrallyClosed (AdicCompletion (maximalIdeal T) T)) := by
  classical
  have := isDomain_addMonoidAlgebra_of_injective K φ hφ
  have := isMaximal_degIdeal_one (K := K) deg hdeg
  have : IsNoetherianRing (AddMonoidAlgebra K M) :=
    Algebra.FiniteType.isNoetherianRing K (AddMonoidAlgebra K M)
  set 𝔫 := degIdeal (k := K) deg 1 with h𝔫
  -- `θ⁻¹(m_T) = 𝔫`, so `θ` maps the complement of `𝔫` to units
  have hcomap : (maximalIdeal T).comap θ = 𝔫 :=
    (Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.ne_top inferInstance)
      (hmap ▸ Ideal.le_comap_map)).symm
  let S := Localization.AtPrime 𝔫
  have hunit : ∀ y : 𝔫.primeCompl, IsUnit (θ y) := fun y => by
    rw [← notMem_maximalIdeal, ← Ideal.mem_comap, hcomap]
    exact y.2
  let _ : Algebra S T := (IsLocalization.lift (M := 𝔫.primeCompl) (S := S) hunit).toAlgebra
  have hcomp : (algebraMap S T).comp (algebraMap (AddMonoidAlgebra K M) S) = θ :=
    IsLocalization.lift_comp hunit
  have : IsNoetherianRing S := IsLocalization.isNoetherianRing 𝔫.primeCompl S inferInstance
  have hmapS : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hcomp, hmap]
  have hresS : ∀ t : T, ∃ s : S, t - algebraMap S T s ∈ maximalIdeal T := fun t => by
    obtain ⟨x, hx⟩ := hres t
    exact ⟨algebraMap _ S x, by rwa [← RingHom.comp_apply, hcomp]⟩
  obtain ⟨s₀, hs₀, hfin⟩ := AddMonoid.fg_iff.mp (inferInstance : AddMonoid.FG M)
  have hs : AddSubmonoid.closure (hfin.toFinset : Set M) = ⊤ := by
    rw [Set.Finite.coe_toFinset]
    exact hs₀
  have := isDomain_adicCompletion_atPrime (K := K) deg hs hdeg S
  have hdS : ringKrullDim S ≤ Fintype.card ι :=
    ringKrullDim_localization_addMonoidAlgebra_le_of_injective K φ hφ 𝔫 S
  have hsurj := completionMap_surjective hmapS hresS
  have hinj : Function.Injective (completionMap hmapS) := by
    refine injective_of_ringKrullDim_le (completionMap hmapS).toRingHom hsurj ?_ ?_
    · rw [ringKrullDim_adicCompletion S]
      exact hdS.trans_lt (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
    · rw [ringKrullDim_adicCompletion S, ringKrullDim_adicCompletion T]
      exact hdS.trans hdim
  have hflat : Module.Flat S T := flat_of_completionMap_bijective hmapS ⟨hinj, hsurj⟩
  let e := AlgEquiv.ofBijective (completionMap hmapS) ⟨hinj, hsurj⟩
  have hnorm (_ : IsIntegrallyClosed (AddMonoidAlgebra K M)) :
      IsIntegrallyClosed (AdicCompletion (maximalIdeal T) T) := by
    have := isIntegrallyClosed_adicCompletion (k := K) deg hs hdeg
    exact IsIntegrallyClosed.of_equiv ((adicCompletionAtPrimeEquiv 𝔫 S).symm.trans e.toRingEquiv)
  refine ⟨?_, Function.Injective.isDomain e.symm.toRingHom e.symm.injective, hnorm⟩
  rw [← hcomp]
  exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat S 𝔫.primeCompl))
    (RingHom.flat_algebraMap_iff.mpr hflat)

/-- **A local ring with the residue field and the maximal ideal of a graded monoid algebra is flat over it**, under the hypotheses of `flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq`. -/
theorem flat_of_map_degIdeal_eq {K M ι T : Type*} [Field K] [AddCommMonoid M] [AddMonoid.FG M]
    [Fintype ι] (deg : M →+ ℕ) (hdeg : ∀ m, deg m = 0 → m = 0) (φ : M →+ (ι → ℤ))
    (hφ : Function.Injective φ) [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    (θ : AddMonoidAlgebra K M →+* T) (hmap : (degIdeal deg 1).map θ = maximalIdeal T)
    (hres : ∀ t : T, ∃ x, t - θ x ∈ maximalIdeal T)
    (hdim : (Fintype.card ι : WithBot ℕ∞) ≤ ringKrullDim T) : θ.Flat :=
  (flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq deg hdeg φ hφ θ hmap hres hdim).1

end Singularity.Algebra

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Singularity.Algebra.FFiniteGRing
import Singularity.Algebra.FlatAscent
import Singularity.Algebra.GRingPermanence
import Singularity.Algebra.MonoidAlgebraCompletion

/-!
# Regular local rings of the completion of a graded monoid algebra

Let `K` be a field and `M` a finitely generated commutative monoid with a grading `deg : M → ℕ` that vanishes only at `0`, and with an embedding `M → ℤ^ι`, `ι` finite. Let `𝔫` be the ideal of `K[M]` spanned by the monomials of positive degree, and let `θ : K[M] → T` be a map to a Noetherian local ring as in `flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq`. That proof shows that the completion `Ŝ` of `S = K[M]_𝔫` is isomorphic to the completion `T̂` of `T`. This file exposes the isomorphism and deduces: if `K[M]` is a G-ring, then `T̂_P` is regular for each prime `P` of `T̂` whose contraction `p` to `K[M]` has `K[M]_p` regular. This holds when `K` is F-finite of characteristic `p`.

The general step is flat ascent: if `B` is a regular `A`-algebra and `P` is a prime of `B` over `p`, then `A_p → B_P` is flat and local, and its closed fibre is a local ring of the fibre `κ(p) ⊗_A B`, which is regular. So `B_P` is regular when `A_p` is.

This is used for Kato's generization statement (7.1) in characteristic `p`, in the proof of Appendix A.3.2 of Volume 10 of the handbook.

## Main results

* `exists_adicCompletionRingEquiv_of_map_degIdeal_eq`: the isomorphism `Ŝ ≅ T̂`, compatible with the maps from `K[M]`.
* `isRegularLocalRing_localization_of_isRegularAlgebra`: for a regular `A`-algebra `B` and a prime `P` of `B` over `p`, `B_P` is regular when `A_p` is.
* `isRegularLocalRing_localization_adicCompletion_of_isGRing`: the same for the completion of a local ring of a G-ring.
* `isRegularLocalRing_localization_of_map_degIdeal_eq_of_isGRing`, `isRegularLocalRing_localization_of_map_degIdeal_eq`: `T̂_P` is regular when `K[M]_p` is, for `K[M]` a G-ring, or `K` an F-finite field.
-/

open IsLocalRing AddMonoidAlgebra Algebra.TensorProduct

universe u

namespace Singularity.Algebra

/-! ### Regular local rings of a regular algebra -/

/-- Equal primes have the same local ring. -/
private theorem isRegularLocalRing_localization_of_eq {R : Type*} [CommRing R] {P P' : Ideal R}
    [P.IsPrime] [P'.IsPrime] (h : P = P') [IsRegularLocalRing (Localization.AtPrime P)] :
    IsRegularLocalRing (Localization.AtPrime P') := by
  subst h
  infer_instance

/-- The local ring of `B` at the prime under a prime `q` of the fibre `κ(p) ⊗_A B` is regular, when `B` is flat over `A`, `A_p` is regular and the fibre is a regular ring. -/
private theorem isRegularLocalRing_localization_comap_includeRight {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [IsNoetherianRing B] [Module.Flat A B] (p : Ideal A) [p.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime p)] [IsRegularRing (p.Fiber B)]
    (q : Ideal (p.Fiber B)) [q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime (q.comap (includeRight (R := A)
      (A := p.ResidueField) (B := B)))) := by
  set P := q.comap (includeRight (R := A) (A := p.ResidueField) (B := B)) with hPdef
  have : P.LiesOver p := ⟨by
    ext a
    rw [Ideal.under_def, Ideal.mem_comap, hPdef, Ideal.mem_comap, AlgHom.commutes]
    exact Ideal.mem_of_liesOver q p a⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p P
  have hfib : (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime P)) =
        p.map (algebraMap A (Localization.AtPrime P)) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
  have : IsRegularLocalRing (Localization.AtPrime P ⧸ (maximalIdeal (Localization.AtPrime p)).map
      (algebraMap (Localization.AtPrime p) (Localization.AtPrime P))) := by
    rw [hfib]
    have e : Localization.AtPrime q ≃+* _ :=
      (Ideal.Fiber.localizationAlgEquivQuotient p q).toRingEquiv
    exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime q) e
  exact isRegularLocalRing_of_flat_of_closedFibre (A := Localization.AtPrime p)

/-- **Flat ascent of regularity along a regular algebra.** Let `B` be a Noetherian regular `A`-algebra and `P` a prime of `B` over `p`. If `A_p` is regular, then `B_P` is regular. The map `A_p → B_P` is flat and local, and its closed fibre `B_P / p B_P` is a local ring of the fibre `κ(p) ⊗_A B`, which is regular since it is geometrically regular. -/
theorem isRegularLocalRing_localization_of_isRegularAlgebra {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [IsNoetherianRing B] (h : IsRegularAlgebra A B) (P : Ideal B)
    [P.IsPrime] [IsRegularLocalRing (Localization.AtPrime (P.comap (algebraMap A B)))] :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have := h.1
  have := (h.2 (P.comap (algebraMap A B))).isRegularRing
  let x : (P.comap (algebraMap A B)).primesOver B := ⟨P, inferInstance, ⟨rfl⟩⟩
  let q := (PrimeSpectrum.primesOverOrderIsoFiber A B (P.comap (algebraMap A B)) x).asIdeal
  have hq : q.comap (includeRight (R := A) (A := (P.comap (algebraMap A B)).ResidueField)
      (B := B)) = P := by
    have := congrArg Subtype.val
      ((PrimeSpectrum.primesOverOrderIsoFiber A B (P.comap (algebraMap A B))).symm_apply_apply x)
    rwa [PrimeSpectrum.coe_primesOverOrderIsoFiber_symm_apply] at this
  have := isRegularLocalRing_localization_comap_includeRight (B := B) (P.comap (algebraMap A B)) q
  exact isRegularLocalRing_localization_of_eq hq

/-- **The local rings of the completion of a local ring of a G-ring.** Let `A` be a Noetherian G-ring, `𝔫` a prime of `A` and `P` a prime of the completion of `A_𝔫`. If `A_p` is regular for the contraction `p` of `P` to `A`, then the completion is regular at `P`. The map from `A_𝔫` to its completion is regular, and `A_p` is the local ring of `A_𝔫` under `P`. -/
theorem isRegularLocalRing_localization_adicCompletion_of_isGRing {A : Type u} [CommRing A]
    [IsNoetherianRing A] (hG : IsGRing A) (𝔫 : Ideal A) [𝔫.IsPrime]
    (P : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime 𝔫)) (Localization.AtPrime 𝔫)))
    [P.IsPrime]
    (hP : IsRegularLocalRing (Localization.AtPrime (P.comap ((algebraMap (Localization.AtPrime 𝔫)
      (AdicCompletion (maximalIdeal (Localization.AtPrime 𝔫)) (Localization.AtPrime 𝔫))).comp
        (algebraMap A (Localization.AtPrime 𝔫)))))) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have : IsNoetherianRing (Localization.AtPrime 𝔫) :=
    IsLocalization.isNoetherianRing 𝔫.primeCompl _ inferInstance
  have : IsRegularLocalRing (Localization.AtPrime (P.comap (algebraMap (Localization.AtPrime 𝔫)
      (AdicCompletion (maximalIdeal (Localization.AtPrime 𝔫)) (Localization.AtPrime 𝔫))))) := by
    have : IsRegularLocalRing (Localization.AtPrime ((P.comap (algebraMap (Localization.AtPrime 𝔫)
        (AdicCompletion (maximalIdeal (Localization.AtPrime 𝔫)) (Localization.AtPrime 𝔫)))).comap
          (algebraMap A (Localization.AtPrime 𝔫)))) :=
      isRegularLocalRing_localization_of_eq (Ideal.comap_comap _ _).symm
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.localizationLocalizationAtPrimeIsoLocalization 𝔫.primeCompl _).toRingEquiv
  exact isRegularLocalRing_localization_of_isRegularAlgebra (hG 𝔫) P

/-- **The local rings of the completion of a local ring of an F-finite ring.** The case of `isRegularLocalRing_localization_adicCompletion_of_isGRing` where `A` is Noetherian and F-finite of characteristic `p`, so a G-ring. -/
theorem isRegularLocalRing_localization_adicCompletion_of_isFFinite {A : Type u} [CommRing A]
    [IsNoetherianRing A] {p : ℕ} [Fact p.Prime] [CharP A p] (hA : IsFFinite A p) (𝔫 : Ideal A)
    [𝔫.IsPrime]
    (P : Ideal (AdicCompletion (maximalIdeal (Localization.AtPrime 𝔫)) (Localization.AtPrime 𝔫)))
    [P.IsPrime]
    (hP : IsRegularLocalRing (Localization.AtPrime (P.comap ((algebraMap (Localization.AtPrime 𝔫)
      (AdicCompletion (maximalIdeal (Localization.AtPrime 𝔫)) (Localization.AtPrime 𝔫))).comp
        (algebraMap A (Localization.AtPrime 𝔫)))))) :
    IsRegularLocalRing (Localization.AtPrime P) :=
  isRegularLocalRing_localization_adicCompletion_of_isGRing (isGRing_of_isFFinite hA) 𝔫 P hP

/-! ### The completion of a graded monoid algebra -/

/-- **The completion of `K[M]_𝔫` is the completion of `T`.** Under the hypotheses of `flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq`, the map `Ŝ → T̂` of the completions, for `S = K[M]_𝔫`, is a ring isomorphism compatible with the maps from `K[M]`. -/
theorem exists_adicCompletionRingEquiv_of_map_degIdeal_eq {K M ι T : Type*} [Field K]
    [AddCommMonoid M] [AddMonoid.FG M] [Fintype ι] (deg : M →+ ℕ)
    (hdeg : ∀ m, deg m = 0 → m = 0) (φ : M →+ (ι → ℤ)) (hφ : Function.Injective φ) [CommRing T]
    [IsLocalRing T] [IsNoetherianRing T] (θ : AddMonoidAlgebra K M →+* T)
    (hmap : (degIdeal deg 1).map θ = maximalIdeal T) (hres : ∀ t : T, ∃ x, t - θ x ∈ maximalIdeal T)
    (hdim : (Fintype.card ι : WithBot ℕ∞) ≤ ringKrullDim T) [(degIdeal (k := K) deg 1).IsPrime] :
    ∃ e : AdicCompletion (maximalIdeal (Localization.AtPrime (degIdeal (k := K) deg 1)))
        (Localization.AtPrime (degIdeal (k := K) deg 1)) ≃+* AdicCompletion (maximalIdeal T) T,
      ∀ x, e (algebraMap _ _ (algebraMap (AddMonoidAlgebra K M)
        (Localization.AtPrime (degIdeal (k := K) deg 1)) x)) =
          algebraMap T (AdicCompletion (maximalIdeal T) T) (θ x) := by
  classical
  have := isDomain_addMonoidAlgebra_of_injective K φ hφ
  have := isMaximal_degIdeal_one (K := K) deg hdeg
  have : IsNoetherianRing (AddMonoidAlgebra K M) :=
    Algebra.FiniteType.isNoetherianRing K (AddMonoidAlgebra K M)
  set 𝔫 := degIdeal (k := K) deg 1 with h𝔫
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
  refine ⟨(AlgEquiv.ofBijective (completionMap hmapS) ⟨hinj, hsurj⟩).toRingEquiv, fun x => ?_⟩
  change completionMap hmapS (algebraMap S _ (algebraMap _ S x)) = _
  rw [AlgHom.commutes, algebraMap_completion_apply, ← hcomp]
  rfl

/-- **The completion of `T` is regular at the primes over regular points of a G-ring `K[M]`.** Under the hypotheses of `flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq`, let `P` be a prime of `T̂` and `p` its contraction to `K[M]`. If `K[M]` is a G-ring and `K[M]_p` is regular, then `T̂_P` is regular. The ring `T̂` is the completion of `K[M]_𝔫`, by `exists_adicCompletionRingEquiv_of_map_degIdeal_eq`. -/
theorem isRegularLocalRing_localization_of_map_degIdeal_eq_of_isGRing {K : Type u} {M : Type}
    {ι : Type*} {T : Type u} [Field K] [AddCommMonoid M] [AddMonoid.FG M] [Fintype ι]
    (deg : M →+ ℕ) (hdeg : ∀ m, deg m = 0 → m = 0) (φ : M →+ (ι → ℤ))
    (hφ : Function.Injective φ) [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    (θ : AddMonoidAlgebra K M →+* T) (hmap : (degIdeal deg 1).map θ = maximalIdeal T)
    (hres : ∀ t : T, ∃ x, t - θ x ∈ maximalIdeal T)
    (hdim : (Fintype.card ι : WithBot ℕ∞) ≤ ringKrullDim T) (hG : IsGRing (AddMonoidAlgebra K M))
    (P : Ideal (AdicCompletion (maximalIdeal T) T)) [P.IsPrime]
    (hP : IsRegularLocalRing (Localization.AtPrime
      (P.comap ((algebraMap T (AdicCompletion (maximalIdeal T) T)).comp θ)))) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have := (isMaximal_degIdeal_one (K := K) deg hdeg).isPrime
  have : IsNoetherianRing (AddMonoidAlgebra K M) :=
    Algebra.FiniteType.isNoetherianRing K (AddMonoidAlgebra K M)
  obtain ⟨e, he⟩ := exists_adicCompletionRingEquiv_of_map_degIdeal_eq deg hdeg φ hφ θ hmap hres hdim
  have : IsRegularLocalRing (Localization.AtPrime (P.comap e)) := by
    refine isRegularLocalRing_localization_adicCompletion_of_isGRing hG _ (P.comap e) ?_
    have hc : P.comap ((algebraMap T (AdicCompletion (maximalIdeal T) T)).comp θ) =
        (P.comap e).comap ((algebraMap (Localization.AtPrime (degIdeal (k := K) deg 1)) _).comp
          (algebraMap (AddMonoidAlgebra K M) _)) := by
      ext x
      simp only [Ideal.mem_comap, RingHom.comp_apply]
      rw [he]
    exact isRegularLocalRing_localization_of_eq hc
  exact IsRegularLocalRing.of_ringEquiv (Localization.localRingEquiv (P.comap e) P e rfl)

/-- **The completion of `T` is regular at the primes over regular points of `K[M]`, for `K` F-finite.** The case of `isRegularLocalRing_localization_of_map_degIdeal_eq_of_isGRing` where `K` is an F-finite field of characteristic `p`: then `K[M]` is F-finite, so a G-ring. -/
theorem isRegularLocalRing_localization_of_map_degIdeal_eq {K : Type u} {M : Type} {ι : Type*}
    {T : Type u} [Field K] [AddCommMonoid M] [AddMonoid.FG M] [Fintype ι] (deg : M →+ ℕ)
    (hdeg : ∀ m, deg m = 0 → m = 0) (φ : M →+ (ι → ℤ)) (hφ : Function.Injective φ) [CommRing T]
    [IsLocalRing T] [IsNoetherianRing T] (θ : AddMonoidAlgebra K M →+* T)
    (hmap : (degIdeal deg 1).map θ = maximalIdeal T) (hres : ∀ t : T, ∃ x, t - θ x ∈ maximalIdeal T)
    (hdim : (Fintype.card ι : WithBot ℕ∞) ≤ ringKrullDim T) {p : ℕ} [Fact p.Prime] [CharP K p]
    (hK : IsFFinite K p) (P : Ideal (AdicCompletion (maximalIdeal T) T)) [P.IsPrime]
    (hP : IsRegularLocalRing (Localization.AtPrime
      (P.comap ((algebraMap T (AdicCompletion (maximalIdeal T) T)).comp θ)))) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  have : IsNoetherianRing (AddMonoidAlgebra K M) :=
    Algebra.FiniteType.isNoetherianRing K (AddMonoidAlgebra K M)
  have : CharP (AddMonoidAlgebra K M) p :=
    charP_of_injective_algebraMap (algebraMap K (AddMonoidAlgebra K M)).injective p
  exact isRegularLocalRing_localization_of_map_degIdeal_eq_of_isGRing deg hdeg φ hφ θ hmap hres
    hdim (isGRing_of_isFFinite (hK.of_finiteType (B := AddMonoidAlgebra K M))) P hP

end Singularity.Algebra

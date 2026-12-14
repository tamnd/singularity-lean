/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenMacaulayFlat
import Singularity.Algebra.MonoidAlgebraCompletion

/-!
# Cohen-Macaulay local rings with the maximal ideal of a graded monoid algebra

Let `K[M]` be a graded monoid algebra over a field `K`, with monomial ideal `𝔫 = S_1`, and let `θ : K[M] → T` be a map to a Noetherian local ring that sends `𝔫` onto the maximal ideal of `T`, induces a surjection on residue fields, and has `dim T ≥ n` for an embedding `M ⊆ ℤ^n`. Then `T` is flat over `K[M]_𝔫` (`flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq`), with `m T = m_T`. This file proves that if `K[M]_𝔫` is a Cohen-Macaulay local ring, then so is `T` (`isCohenMacaulayLocalRing_of_flat`). This is the transfer step of the proof in characteristic `p` of the Cohen-Macaulay part of Theorem 6.3.5(1) of Volume 10 of the handbook (item A.3.1(a) of Appendix A).

## Main results

* `Singularity.Algebra.isCohenMacaulayLocalRing_of_map_degIdeal_eq`: if `K[M]_𝔫` is Cohen-Macaulay, then so is `T`.
-/

open IsLocalRing

universe u

namespace Singularity.Algebra

/-- **Cohen-Macaulay rings along the completion identification.** Under the hypotheses of `flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq`, if the localization of the graded monoid algebra `K[M]` at its monomial ideal `S_1` is a Cohen-Macaulay local ring, then so is `T`. The map `K[M]_{S_1} → T` is flat and sends the maximal ideal onto the maximal ideal of `T`. -/
theorem isCohenMacaulayLocalRing_of_map_degIdeal_eq {K T : Type u} {M : Type} {ι : Type*}
    [Field K] [AddCommMonoid M] [AddMonoid.FG M] [Fintype ι] (deg : M →+ ℕ)
    (hdeg : ∀ m, deg m = 0 → m = 0) (φ : M →+ (ι → ℤ)) (hφ : Function.Injective φ)
    [CommRing T] [IsLocalRing T] [IsNoetherianRing T] (θ : AddMonoidAlgebra K M →+* T)
    (hmap : (degIdeal deg 1).map θ = maximalIdeal T)
    (hres : ∀ t : T, ∃ x, t - θ x ∈ maximalIdeal T)
    (hdim : (Fintype.card ι : WithBot ℕ∞) ≤ ringKrullDim T)
    [(degIdeal (k := K) deg 1).IsMaximal]
    (hCM : IsCohenMacaulayLocalRing (Localization.AtPrime (degIdeal (k := K) deg 1))) :
    IsCohenMacaulayLocalRing T := by
  have hθ : θ.Flat :=
    (flat_and_isDomain_and_isIntegrallyClosed_of_map_degIdeal_eq deg hdeg φ hφ θ hmap hres hdim).1
  set 𝔫 := degIdeal (k := K) deg 1 with h𝔫
  let S := Localization.AtPrime 𝔫
  have hcomap : (maximalIdeal T).comap θ = 𝔫 :=
    (Ideal.IsMaximal.eq_of_le inferInstance (Ideal.IsPrime.ne_top inferInstance)
      (hmap ▸ Ideal.le_comap_map)).symm
  have hunit : ∀ y : 𝔫.primeCompl, IsUnit (θ y) := fun y => by
    rw [← notMem_maximalIdeal, ← Ideal.mem_comap, hcomap]
    exact y.2
  let _ : Algebra (AddMonoidAlgebra K M) T := θ.toAlgebra
  let _ : Algebra S T := (IsLocalization.lift (M := 𝔫.primeCompl) (S := S) hunit).toAlgebra
  have hcomp : (algebraMap S T).comp (algebraMap (AddMonoidAlgebra K M) S) = θ :=
    IsLocalization.lift_comp hunit
  have : IsScalarTower (AddMonoidAlgebra K M) S T := IsScalarTower.of_algebraMap_eq' hcomp.symm
  have : Module.Flat (AddMonoidAlgebra K M) T := hθ
  have : Module.Flat S T := (Module.flat_iff_of_isLocalization S 𝔫.primeCompl T).mpr inferInstance
  have hmapS : (maximalIdeal S).map (algebraMap S T) = maximalIdeal T := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, hcomp, hmap]
  have : IsLocalHom (algebraMap S T) := ⟨fun a ha => by
    by_contra h
    have hmem : algebraMap S T a ∈ maximalIdeal T :=
      hmapS ▸ Ideal.mem_map_of_mem _ ((mem_maximalIdeal a).mpr h)
    exact (mem_maximalIdeal _).mp hmem ha⟩
  exact isCohenMacaulayLocalRing_of_flat hmapS

end Singularity.Algebra

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.AllFields.RegularMap
import Singularity.Algebra.CompletionCores
import Singularity.Algebra.FFiniteRegularLocus
import Singularity.Algebra.FrobeniusCompletion
import Singularity.Algebra.FrobeniusFibreRegular
import Singularity.Algebra.FrobeniusRankCompletion

/-!
# F-finite Noetherian rings are G-rings

This file proves the G-ring part of Theorem 3.4.5 of Volume 10 of the handbook (Kunz [Kunz76, Theorem 2.5]): an F-finite Noetherian ring of characteristic `p` is a G-ring.

## Main results

* `Singularity.Algebra.isGRing_of_isFFinite`: an F-finite Noetherian ring of characteristic `p` is a G-ring.
* `Singularity.Algebra.isQuasiExcellent_of_isFFinite`: an F-finite Noetherian ring of characteristic `p` is quasi-excellent. The J-2 part is `Singularity.Algebra.isJ2_of_isFFinite`.

## The proof

Let `P` be a prime of `A`, let `L = A_P` and let `L̂` be the completion of `L` at its maximal ideal. The ring `L` is F-finite (Proposition 3.4.2(b)), so the relative Frobenius `L̂ ⊗_L F_* L → F_* L̂` is bijective (`Singularity.Algebra.bijective_adicCompletion_tensorProduct_frobeniusPushforward`). The ring `L̂` is Noetherian and flat over `L`, so `L → L̂` is a regular map (`Singularity.Algebra.isRegularAlgebra_of_bijective`): for each field `k'` over `L`, the Frobenius of `L̂ ⊗_L k'` is a base change of the flat Frobenius of `k'`, so it is flat, and `L̂ ⊗_L k'` is regular by the theorem of Kunz.

## References

* [Kunz76] E. Kunz, On Noetherian rings of characteristic p, Amer. J. Math. 98 (1976).
-/

open IsLocalRing

universe u

namespace Singularity.Algebra

open FrobeniusPushforward

/-- **Theorem 3.4.5, the G-ring part (Kunz).** An F-finite Noetherian ring of characteristic `p` is a G-ring: for each prime `P` of `A`, the map from `A_P` to its completion is regular. -/
theorem isGRing_of_isFFinite {A : Type u} [CommRing A] [IsNoetherianRing A] {p : ℕ}
    [Fact p.Prime] [CharP A p] (hA : IsFFinite A p) : IsGRing A := by
  intro P _
  have : CharP (Localization.AtPrime P) p := by
    let _ : Algebra (ZMod p) (Localization.AtPrime P) :=
      ((algebraMap A (Localization.AtPrime P)).comp (ZMod.castHom dvd_rfl A)).toAlgebra
    exact (Algebra.charP_iff (ZMod p) (Localization.AtPrime P) p).mp inferInstance
  have hL : IsFFinite (Localization.AtPrime P) p :=
    hA.localization P.primeCompl (Localization.AtPrime P)
  have : IsNoetherianRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)) :=
    isNoetherianRing_adicCompletion _
  have : CharP
      (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)) p :=
    charP_adicCompletion_maximalIdeal _ p
  refine isRegularAlgebra_of_bijective _ _ p ?_
  let g := ((of (AdicCompletion (maximalIdeal (Localization.AtPrime P))
    (Localization.AtPrime P)) p).symm.toRingHom.toAddMonoidHom).comp
      (linearRelativeFrobenius (Localization.AtPrime P)
        (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P))
          p).toAddMonoidHom
  have hg := bijective_adicCompletion_tensorProduct_frobeniusPushforward hL
    (maximalIdeal (Localization.AtPrime P)) g fun t a => by
      simp [g, linearRelativeFrobenius_tmul]
  have h : ⇑(linearRelativeFrobenius (Localization.AtPrime P)
      (AdicCompletion (maximalIdeal (Localization.AtPrime P)) (Localization.AtPrime P)) p) =
        of _ p ∘ g := funext fun x => by simp [g]
  rw [h]
  exact (of _ p).bijective.comp hg

/-- **Theorem 3.4.5, the quasi-excellent part (Kunz).** An F-finite Noetherian ring of characteristic `p` is quasi-excellent: it is a G-ring and it is J-2. -/
theorem isQuasiExcellent_of_isFFinite {A : Type u} [CommRing A] [IsNoetherianRing A] {p : ℕ}
    [Fact p.Prime] [CharP A p] (hA : IsFFinite A p) : IsQuasiExcellent A :=
  ⟨inferInstance, isGRing_of_isFFinite hA, isJ2_of_isFFinite hA⟩

end Singularity.Algebra

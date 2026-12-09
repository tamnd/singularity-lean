/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Completion
import Singularity.Algebra.GRingPermanence
import Singularity.Algebra.NagataReduced

/-!
# A local G-domain with a Nagata completion is Japanese

This file proves the local step of the theorem that a quasi-excellent ring is a Nagata ring (Appendix A.1.19 of the handbook, and the first clause of Volume 10, Theorem 6.2.4). Let `R` be a Noetherian local domain such that the map `R → R̂` to its completion is regular, for instance a local G-ring. If `R̂` is a Nagata ring, then `R` is Japanese.

The proof has two steps.

First, let `C` be a regular `R`-algebra, let `K` be the field of fractions of `R` and `L` a finite extension of `K`. The generic fibre `K ⊗_R C` is geometrically regular over `K`, so `(K ⊗_R C) ⊗_K L` is a regular ring, hence reduced. This ring is isomorphic to `C ⊗_R L`, so `C ⊗_R L` is reduced.

Second, `R̂` is faithfully flat over `R`. If `R̂` is a Nagata ring and `R̂ ⊗_R L` is reduced, the integral closure of `R` in `L` is a finite `R`-module (`Singularity.Algebra.IsNagataRing.module_finite_integralClosure_of_faithfullyFlat`).

## Main results

* `Singularity.Algebra.isReduced_tensorProduct_of_isRegularAlgebra`: if `C` is a regular algebra over a domain `R` and `L` is a finite extension of the field of fractions of `R`, then `C ⊗_R L` is reduced.
* `Singularity.Algebra.isJapanese_of_isRegularAlgebra`: a domain `R` with a faithfully flat regular algebra that is a Nagata ring is Japanese.
* `Singularity.Algebra.isJapanese_of_isRegularAlgebra_adicCompletion`: a Noetherian local domain `R` with `R → R̂` regular and `R̂` a Nagata ring is Japanese.
* `Singularity.Algebra.IsGRing.isJapanese_of_isNagataRing_adicCompletion`: a Noetherian local domain that is a G-ring and whose completion is a Nagata ring is Japanese.

## References

* [Mat80] H. Matsumura, Commutative Algebra, second edition, Theorem 78 in Section 34.
* [Stacks] The Stacks project, Lemma 15.52.5 (tag 07QV) and Lemma 10.162.13 (tag 0331).
-/

universe u

namespace Singularity.Algebra

open IsLocalRing TensorProduct

/-- Let `R` be a domain with field of fractions `K`, let `C` be a regular `R`-algebra, and let `L` be a finite extension of `K`. Then `C ⊗_R L` is reduced. The generic fibre `K ⊗_R C` is geometrically regular over `K`, so `(K ⊗_R C) ⊗_K L` is regular, hence reduced, and it is isomorphic to `C ⊗_R L`. -/
theorem isReduced_tensorProduct_of_isRegularAlgebra {R C : Type u} [CommRing R] [IsDomain R]
    [CommRing C] [Algebra R C] (h : IsRegularAlgebra R C) (L : Type u) [Field L]
    [Algebra (FractionRing R) L] [FiniteDimensional (FractionRing R) L] [Algebra R L]
    [IsScalarTower R (FractionRing R) L] : IsReduced (C ⊗[R] L) := by
  let κ := (⊥ : Ideal R).ResidueField
  let σ : κ ≃+* FractionRing R := (FractionRing.algEquiv R κ).symm.toRingEquiv
  have hσ : ∀ r : R, σ (algebraMap R κ r) = algebraMap R (FractionRing R) r :=
    fun r => (FractionRing.algEquiv R κ).symm.commutes r
  obtain ⟨e, he⟩ := exists_tensorProduct_ringEquiv (RingEquiv.refl R) σ (RingEquiv.refl C) hσ
    (fun _ => rfl)
  have hG : IsGeometricallyRegular (FractionRing R) (FractionRing R ⊗[R] C) :=
    (h.2 ⊥).of_ringEquiv σ e fun c => by
      simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, he, map_one]
  have := hG L
  have := isReduced_of_isRegularRing ((FractionRing R ⊗[R] C) ⊗[FractionRing R] L)
  let f : C ⊗[R] L ≃+* (FractionRing R ⊗[R] C) ⊗[FractionRing R] L :=
    ((Algebra.TensorProduct.comm R C L).toRingEquiv.trans
      (Algebra.TensorProduct.cancelBaseChange R (FractionRing R) (FractionRing R) L
        C).symm.toRingEquiv).trans
      (Algebra.TensorProduct.comm (FractionRing R) L (FractionRing R ⊗[R] C)).toRingEquiv
  exact isReduced_of_injective f f.injective

/-- Let `R` be a domain and `C` a faithfully flat regular `R`-algebra that is a Nagata ring. Then `R` is Japanese. For a finite extension `L` of the field of fractions of `R`, the ring `C ⊗_R L` is reduced, so the integral closure of `R` in `L` is finite by descent along `R → C`. -/
theorem isJapanese_of_isRegularAlgebra {R C : Type u} [CommRing R] [IsDomain R] [CommRing C]
    [Algebra R C] [Module.FaithfullyFlat R C] (hC : IsNagataRing C)
    (h : IsRegularAlgebra R C) : IsJapanese R := by
  intro L _ _ _ _ _
  have := isReduced_tensorProduct_of_isRegularAlgebra h L
  exact hC.module_finite_integralClosure_of_faithfullyFlat

/-- Let `R` be a Noetherian local domain such that `R → R̂` is regular. If the completion `R̂` is a Nagata ring, then `R` is Japanese. The completion is faithfully flat over `R`. -/
theorem isJapanese_of_isRegularAlgebra_adicCompletion {R : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] [IsNoetherianRing R] (hC : IsNagataRing (AdicCompletion (maximalIdeal R) R))
    (h : IsRegularAlgebra R (AdicCompletion (maximalIdeal R) R)) : IsJapanese R := by
  have : Module.FaithfullyFlat R (AdicCompletion (maximalIdeal R) R) :=
    (faithfullyFlat_adicCompletion.{u, u} R).1
  exact isJapanese_of_isRegularAlgebra hC h

/-- Let `R` be a Noetherian local domain that is a G-ring. If the completion `R̂` is a Nagata ring, then `R` is Japanese. The formal fibres of `R` are geometrically regular. -/
theorem IsGRing.isJapanese_of_isNagataRing_adicCompletion {R : Type u} [CommRing R]
    [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (hR : IsGRing R)
    (hC : IsNagataRing (AdicCompletion (maximalIdeal R) R)) : IsJapanese R :=
  isJapanese_of_isRegularAlgebra_adicCompletion hC hR.isRegularAlgebra_adicCompletion

end Singularity.Algebra

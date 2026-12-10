/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
import Singularity.Algebra.CompletionCores
import Singularity.Algebra.GRingQuotient
import Singularity.Algebra.SeparableRegular

/-!
# G-rings over a field of characteristic 0, from the formal fibres

Let `k` be a field of characteristic `0`. This file reduces the statement that finitely generated `k`-algebras are G-rings (Matsumura, Theorem 32.4, for a field of characteristic `0`) to a statement about the formal fibres of the polynomial rings: for each prime `P` of `A = k[x_1, ..., x_n]`, with `L = A_P` and `L̂` the completion of `L`, and for each prime `𝔔` of `L̂` over the prime `q` of `L`, the local ring `L̂_𝔔 ⧸ q L̂_𝔔` of the fibre of `L → L̂` at `q` is regular.

## Main results

* `isGeometricallyRegular_of_isRegularRing_of_charZero`: a regular ring over a field of characteristic `0` is geometrically regular.
* `isNoetherianRing_fiber`: the fibre `κ(p) ⊗_A B` of a Noetherian `A`-algebra `B` is Noetherian.
* `isRegularRing_fiber_of_isRegularLocalRing_quotient`: the fibre `κ(p) ⊗_A B` is a regular ring when `B_Q ⧸ p B_Q` is regular for each prime `Q` of `B` over `p`.
* `isRegularAlgebra_of_isRegularLocalRing_quotient_of_charZero`: a flat Noetherian `A`-algebra `B`, with `A` an algebra over a field of characteristic `0`, is regular when `B_Q ⧸ q B_Q` is regular for each prime `Q` of `B`, with `q` the prime of `A` under `Q`.
* `isGRing_of_formalFibre_of_charZero`: a Noetherian algebra over a field of characteristic `0` whose formal fibres have regular local rings is a G-ring.
* `isGRing_of_finiteType_of_formalFibre`: a finitely generated algebra over a field `k` of characteristic `0` is a G-ring, if the formal fibres of the polynomial rings `k[x_1, ..., x_n]` have regular local rings.

## The argument

The completion `L̂` of the Noetherian local ring `L` is Noetherian and flat over `L`. Let `q` be a prime of `L`. The local rings of the fibre `κ(q) ⊗_L L̂` are the rings `L̂_𝔔 ⧸ q L̂_𝔔`, for the primes `𝔔` of `L̂` over `q` (`Ideal.Fiber.localizationAlgEquivQuotient`), so the fibre is a regular ring. The field `κ(q)` has characteristic `0`, so each finite extension `k'` of `κ(q)` is separable, and regularity passes to the fibre tensored with `k'` (`isRegularLocalRing_localization_tensorProduct_iff`). So the fibre is geometrically regular and `L → L̂` is regular. For a finitely generated algebra, write it as a quotient of a polynomial ring and use that quotients of Noetherian G-rings are G-rings (`IsGRing.of_surjective`).

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

open IsLocalRing Algebra.TensorProduct

open scoped TensorProduct

universe u

namespace Singularity.Algebra

/-! ### Geometric regularity in characteristic 0 -/

/-- Let `K` be a field of characteristic `0` and let `B` be a regular `K`-algebra. Then `B` is geometrically regular over `K`. For a finite extension `k'` of `K`, the ring `B ⊗_K k'` is finite over `B`, so it is Noetherian, and `k'` is separable over `K`, so `B ⊗_K k'` is regular at each prime since `B` is regular at the prime under it (`isRegularLocalRing_localization_tensorProduct_iff`). -/
theorem isGeometricallyRegular_of_isRegularRing_of_charZero {K B : Type u} [Field K] [CharZero K]
    [CommRing B] [Algebra K B] [IsRegularRing B] : IsGeometricallyRegular K B := by
  intro k' _ _ _
  have : IsNoetherianRing (B ⊗[K] k') := IsNoetherianRing.of_finite B (B ⊗[K] k')
  rw [isRegularRing_iff]
  intro Q _
  exact (isRegularLocalRing_localization_tensorProduct_iff (K₀ := K) (K := k') (A := B) Q).mp
    inferInstance

/-! ### Regular fibres -/

/-- Let `B` be a Noetherian `A`-algebra and let `p` be a prime of `A`. Then the fibre `κ(p) ⊗_A B` is Noetherian: it is a quotient of a localization of `B` (`Ideal.Fiber.algEquivQuotient`). -/
theorem isNoetherianRing_fiber {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing B] (p : Ideal A) [p.IsPrime] : IsNoetherianRing (p.Fiber B) := by
  have : IsNoetherianRing (Localization (Algebra.algebraMapSubmonoid B p.primeCompl)) :=
    IsLocalization.isNoetherianRing (Algebra.algebraMapSubmonoid B p.primeCompl) _ inferInstance
  let : Algebra B (p.Fiber B) := Algebra.TensorProduct.rightAlgebra
  exact isNoetherianRing_of_ringEquiv _ (Ideal.Fiber.algEquivQuotient p (S := B)).toRingEquiv.symm

/-- Let `B` be a Noetherian `A`-algebra and let `p` be a prime of `A`. If `B_Q ⧸ p B_Q` is a regular local ring for each prime `Q` of `B` over `p`, then the fibre `κ(p) ⊗_A B` is a regular ring. The local ring of the fibre at a prime `q` is `B_Q ⧸ p B_Q`, for the prime `Q` of `B` under `q` (`Ideal.Fiber.localizationAlgEquivQuotient`). -/
theorem isRegularRing_fiber_of_isRegularLocalRing_quotient {A B : Type u} [CommRing A]
    [CommRing B] [Algebra A B] [IsNoetherianRing B] (p : Ideal A) [p.IsPrime]
    (h : ∀ (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p],
      IsRegularLocalRing (Localization.AtPrime Q ⧸ p.map (algebraMap A (Localization.AtPrime Q)))) :
    IsRegularRing (p.Fiber B) := by
  have := isNoetherianRing_fiber (B := B) p
  rw [isRegularRing_iff]
  intro q _
  set P := q.comap (includeRight (R := A) (A := p.ResidueField) (B := B)) with hPdef
  have : P.LiesOver p := ⟨by
    ext a
    rw [Ideal.under_def, Ideal.mem_comap, hPdef, Ideal.mem_comap, AlgHom.commutes]
    exact Ideal.mem_of_liesOver q p a⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p P
  have := h P
  exact IsRegularLocalRing.of_ringEquiv
    (Ideal.Fiber.localizationAlgEquivQuotient p q).toRingEquiv.symm

/-- Let `k` be a field of characteristic `0`, let `A` be a `k`-algebra and let `B` be a flat Noetherian `A`-algebra. Assume that `B_Q ⧸ q B_Q` is a regular local ring for each prime `Q` of `B`, where `q` is the prime of `A` under `Q`. Then `B` is a regular `A`-algebra. Each fibre `κ(p) ⊗_A B` is a regular ring (`isRegularRing_fiber_of_isRegularLocalRing_quotient`), and `κ(p)` has characteristic `0`, so the fibre is geometrically regular (`isGeometricallyRegular_of_isRegularRing_of_charZero`). -/
theorem isRegularAlgebra_of_isRegularLocalRing_quotient_of_charZero {k A B : Type u} [Field k]
    [CharZero k] [CommRing A] [Algebra k A] [CommRing B] [Algebra A B] [IsNoetherianRing B]
    [Module.Flat A B]
    (h : ∀ (Q : Ideal B) [Q.IsPrime], IsRegularLocalRing (Localization.AtPrime Q ⧸
      (Q.comap (algebraMap A B)).map (algebraMap A (Localization.AtPrime Q)))) :
    IsRegularAlgebra A B := by
  refine ⟨inferInstance, fun p _ => ?_⟩
  have : CharZero p.ResidueField :=
    charZero_of_injective_ringHom (f := (algebraMap A p.ResidueField).comp (algebraMap k A))
      (RingHom.injective _)
  have : IsRegularRing (p.Fiber B) := by
    refine isRegularRing_fiber_of_isRegularLocalRing_quotient p fun Q _ _ => ?_
    have hp : Q.comap (algebraMap A B) = p := (Ideal.over_def Q p).symm
    have := h Q
    rwa [hp] at this
  exact isGeometricallyRegular_of_isRegularRing_of_charZero

/-! ### G-rings -/

/-- Let `k` be a field of characteristic `0` and let `A` be a Noetherian `k`-algebra. Assume that for each prime `P` of `A`, with `L = A_P` and `L̂` its completion, and for each prime `𝔔` of `L̂` over the prime `q` of `L`, the ring `L̂_𝔔 ⧸ q L̂_𝔔` is a regular local ring. Then `A` is a G-ring. The completion `L̂` is Noetherian and flat over `L`, so `isRegularAlgebra_of_isRegularLocalRing_quotient_of_charZero` applies. -/
theorem isGRing_of_formalFibre_of_charZero {k A : Type u} [Field k] [CharZero k] [CommRing A]
    [Algebra k A] [IsNoetherianRing A]
    (h : ∀ (P : Ideal A) [P.IsPrime]
      (𝔔 : Ideal (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P))
        (Localization.AtPrime P))) [𝔔.IsPrime],
      IsRegularLocalRing (Localization.AtPrime 𝔔 ⧸
        (𝔔.comap (algebraMap (Localization.AtPrime P)
          (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P))
            (Localization.AtPrime P)))).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime 𝔔)))) :
    IsGRing A := by
  intro P _
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  exact isRegularAlgebra_of_isRegularLocalRing_quotient_of_charZero (k := k) (h P)

/-- **Finitely generated algebras over a field of characteristic `0` are G-rings, given the formal fibres of the polynomial rings.** Let `K` be a field of characteristic `0` and let `A` be a finitely generated `K`-algebra. Assume that for each `n`, each prime `P` of `K[x_1, ..., x_n]`, with `L` the local ring at `P` and `L̂` its completion, and each prime `𝔔` of `L̂` over the prime `q` of `L`, the ring `L̂_𝔔 ⧸ q L̂_𝔔` is a regular local ring. Then `A` is a G-ring. The polynomial rings are G-rings by `isGRing_of_formalFibre_of_charZero`, and `A` is a quotient of one of them (`IsGRing.of_surjective`). -/
theorem isGRing_of_finiteType_of_formalFibre {K A : Type u} [Field K] [CharZero K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A]
    (h : ∀ (n : ℕ) (P : Ideal (MvPolynomial (Fin n) K)) [P.IsPrime]
      (𝔔 : Ideal (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P))
        (Localization.AtPrime P))) [𝔔.IsPrime],
      IsRegularLocalRing (Localization.AtPrime 𝔔 ⧸
        (𝔔.comap (algebraMap (Localization.AtPrime P)
          (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime P))
            (Localization.AtPrime P)))).map
          (algebraMap (Localization.AtPrime P) (Localization.AtPrime 𝔔)))) :
    IsGRing A := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  exact (isGRing_of_formalFibre_of_charZero (k := K) (h n)).of_surjective
    (f : MvPolynomial (Fin n) K →+* A) hf

end Singularity.Algebra

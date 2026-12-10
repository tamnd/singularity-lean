/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PolynomialAlgebra
import Singularity.Algebra.GeomRegularBaseChange
import Singularity.Algebra.GRingPermanence
import Singularity.Algebra.RegularMapCharZero

/-!
# Base change of regular maps in characteristic 0

Let `k` be a field of characteristic `0`, let `A` be a `k`-algebra and let `A → B` be a regular map. This file proves that the base change `A' → A' ⊗_A B` is regular for each `A`-algebra `A'` of finite type, and deduces that `A[X] → B[X]` is regular. For a local G-ring `A` with completion `Â`, it follows that `A[X]_Q → Â[X]_Q'` is regular for each prime `Q'` of `Â[X]` over the prime `Q` of `A[X]`. This is stage G3 of the proof of clause 2 of Theorem 6.2.4 of Volume 10 of the handbook, which is Theorem 32.4 of [Mat89].

## Main results

* `IsRegularAlgebra.baseChange_of_charZero`: if `A → B` is regular and `A'` is an `A`-algebra of finite type, then `A' → A' ⊗_A B` is regular.
* `IsRegularAlgebra.polynomial_of_charZero`: if `A → B` is regular, then so is `A[X] → B[X]`.
* `IsGRing.isRegularAlgebra_localization_polynomial_adicCompletion`: for a local G-ring `A` with completion `Â` and a prime `Q'` of `Â[X]` over the prime `Q` of `A[X]`, the map `A[X]_Q → Â[X]_Q'` is regular.

## The argument

Let `P` be a prime of `A'` over the prime `p` of `A`. The fibre of `A' → A' ⊗_A B` at `P` is `κ(P) ⊗_A' (A' ⊗_A B) = κ(P) ⊗_A B = κ(P) ⊗_κ(p) (κ(p) ⊗_A B)`. The field `κ(P)` is a finitely generated extension of `κ(p)`, and the fibre `κ(p) ⊗_A B` is geometrically regular over `κ(p)`, so `κ(P) ⊗_κ(p) (κ(p) ⊗_A B)` is geometrically regular over `κ(P)` (`IsGeometricallyRegular.tensorProduct_of_charZero`). The ring `B[X]` is the base change of `B` along `A → A[X]`. For a local G-ring `A`, the map `A → Â` is regular, so `A[X] → Â[X]` is regular, and regular maps pass to local rings (`IsRegularAlgebra.localization_of_charZero`).

## The choices

[Mat89, Theorem 32.4] uses that regular maps are stable under base change by algebras of finite type, which holds in any characteristic once geometric regularity is preserved by finitely generated field extensions. Here the base field has characteristic `0`, where a finitely generated field extension preserves geometric regularity because it is separable.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

open IsLocalRing Algebra.TensorProduct Polynomial TensorProduct

universe u

namespace Singularity.Algebra

attribute [local instance] Localization.AtPrime.algebraOfLiesOver Polynomial.algebra

section BaseChange

variable (k : Type u) {A A' B : Type u} [Field k] [CharZero k] [CommRing A] [CommRing A']
  [CommRing B] [Algebra k A] [Algebra A A'] [Algebra A B]

include k in
/-- **Base change of a regular map, in characteristic `0`.** Let `k` be a field of characteristic `0`, let `A` be a `k`-algebra, let `A → B` be a regular map and let `A'` be an `A`-algebra of finite type. Then `A' → A' ⊗_A B` is regular. The fibre at a prime `P` of `A'` over the prime `p` of `A` is `κ(P) ⊗_κ(p) (κ(p) ⊗_A B)`, and `κ(P)` is a finitely generated field extension of `κ(p)`. -/
theorem IsRegularAlgebra.baseChange_of_charZero [Algebra.FiniteType A A']
    (h : IsRegularAlgebra A B) : IsRegularAlgebra A' (A' ⊗[A] B) := by
  have := h.1
  refine ⟨inferInstance, fun P _ => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p, P.comap (algebraMap A A') = p := ⟨_, rfl⟩
  have : p.IsPrime := hp ▸ Ideal.IsPrime.comap _
  have : P.LiesOver p := ⟨hp.symm⟩
  have : CharZero p.ResidueField :=
    charZero_of_injective_ringHom (f := (algebraMap A p.ResidueField).comp (algebraMap k A))
      (RingHom.injective _)
  exact ((h.2 p).tensorProduct_of_charZero (K := P.ResidueField)).of_algEquiv
    ((cancelBaseChange A p.ResidueField P.ResidueField P.ResidueField B).trans
      (cancelBaseChange A A' P.ResidueField P.ResidueField B).symm)

include k in
/-- **Regular maps and polynomial rings, in characteristic `0`.** Let `k` be a field of characteristic `0`, let `A` be a `k`-algebra and let `A → B` be a regular map. Then `A[X] → B[X]` is regular, since `B[X]` is the base change `A[X] ⊗_A B`. -/
theorem IsRegularAlgebra.polynomial_of_charZero (h : IsRegularAlgebra A B) :
    IsRegularAlgebra A[X] B[X] :=
  (h.baseChange_of_charZero k (A' := A[X])).of_ringEquiv (RingEquiv.refl _)
    (Algebra.IsPushout.equiv A A[X] B B[X]).toRingEquiv fun a =>
      (Algebra.IsPushout.equiv A A[X] B B[X]).commutes a

end BaseChange

section Completion

variable (k : Type u) {A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  [IsLocalRing A] [IsNoetherianRing A]

include k in
/-- **The polynomial ring over a local G-ring and over its completion.** Let `k` be a field of characteristic `0` and let `A` be a Noetherian local G-ring containing `k`, with completion `Â`. Let `Q` be a prime of `A[X]` and let `Q'` be a prime of `Â[X]` over `Q`. Then `A[X]_Q → Â[X]_Q'` is regular. The map `A → Â` is regular, hence so is `A[X] → Â[X]`, and regular maps pass to local rings. -/
theorem IsGRing.isRegularAlgebra_localization_polynomial_adicCompletion (hA : IsGRing A)
    (Q : Ideal A[X]) [Q.IsPrime] (Q' : Ideal (AdicCompletion (maximalIdeal A) A)[X]) [Q'.IsPrime]
    [Q'.LiesOver Q] :
    IsRegularAlgebra (Localization.AtPrime Q) (Localization.AtPrime Q') := by
  have : IsNoetherianRing (AdicCompletion (maximalIdeal A) A) :=
    isNoetherianRing_adicCompletion _
  exact (hA.isRegularAlgebra_adicCompletion.polynomial_of_charZero k).localization_of_charZero k
    Q Q'

end Completion

end Singularity.Algebra

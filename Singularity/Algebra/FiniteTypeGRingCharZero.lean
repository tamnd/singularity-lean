/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.GRingCompleteFiniteType
import Singularity.Algebra.PolynomialCompletionComparison

/-!
# Finitely generated algebras over a G-ring containing a field of characteristic `0`

This file proves Theorem 32.4 of [Mat89] (EGA IV 7.4.4) for rings containing a field of
characteristic `0`: a finitely generated algebra over a Noetherian G-ring that contains a field
of characteristic `0` is a G-ring. As a consequence, a finitely generated algebra over a
quasi-excellent (or excellent) ring containing a field of characteristic `0` is quasi-excellent
(or excellent). This is clause 2 of Theorem 6.2.4 of Volume 10 of the handbook for such rings,
with no G-ring hypothesis on the algebra.

## Main results

* `IsGRing.isGRingAt_polynomial_of_charZero`: let `A` be a Noetherian local G-ring containing a
  field of characteristic `0`, and let `Q` be a prime of `A[X]` over the maximal ideal of `A`.
  Then `A[X]_Q → (A[X]_Q)^` is regular.
* `IsGRing.of_finiteType_of_charZero`: a finitely generated algebra over a Noetherian G-ring
  containing a field of characteristic `0` is a G-ring.
* `IsQuasiExcellent.of_finiteType_of_charZero`, `IsExcellent.of_finiteType_of_charZero`: the
  same for quasi-excellent and excellent rings.

## The argument

The reduction of the theorem to one prime of `A[X]` for a local G-ring `A` is stage G6
(`isGRing_of_finiteType_of_isLocalRing`). Let `Â` be the completion of `A`. Its residue field is
that of `A`, so it has characteristic `0`, and `Â[X]` is a G-ring by stage G5
(`isGRing_of_finiteType_of_isAdicComplete_of_charZero`). Stage G4
(`IsGRing.isGRingAt_polynomial_of_adicCompletion`), which uses the regular map
`A[X]_Q → Â[X]_Q'` of stage G3, passes this from `Â[X]` to `A[X]`.

## References

* [EGA4] A. Grothendieck, J. Dieudonné, Éléments de géométrie algébrique IV, Section 7.4.
* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

universe u

namespace Singularity.Algebra

open IsLocalRing Polynomial

section Local

variable (k : Type u) {A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
  [IsLocalRing A] [IsNoetherianRing A]

include k in
/-- Let `A` be a Noetherian local ring containing a field `k` of characteristic `0`, with
completion `Â`. Then `Â` is a Noetherian local ring, complete for its maximal ideal, whose
residue field has characteristic `0`. The maximal ideal of `Â` is `m Â`, and `k` maps into the
residue field of `Â`. -/
theorem adicCompletion_isAdicComplete_charZero :
    IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
        (AdicCompletion (maximalIdeal A) A) ∧
      CharZero (ResidueField (AdicCompletion (maximalIdeal A) A)) := by
  refine ⟨isNoetherianRing_adicCompletion _, ?_, ?_⟩
  · rw [AdicCompletion.maximalIdeal_eq_map]
    exact AdicCompletion.isAdicComplete_self _ (IsNoetherian.noetherian _)
  · let f : k →+* ResidueField (AdicCompletion (maximalIdeal A) A) :=
      (residue _).comp ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp (algebraMap k A))
    exact (RingHom.charZero_iff f.injective).1 inferInstance

include k in
/-- **The step of Theorem 32.4 in characteristic `0`.** Let `A` be a Noetherian local G-ring
containing a field `k` of characteristic `0`, and let `Q` be a prime of `A[X]` over the maximal
ideal of `A`. Then `A[X]_Q → (A[X]_Q)^` is regular. The ring `Â[X]` is a G-ring by stage G5, and
stage G4 passes this to `A[X]`. -/
theorem IsGRing.isGRingAt_polynomial_of_charZero (hA : IsGRing A) (Q : Ideal A[X]) [Q.IsPrime]
    (hQ : Q.comap C = maximalIdeal A) : IsGRingAt Q := by
  obtain ⟨_, _, _⟩ := adicCompletion_isAdicComplete_charZero k (A := A)
  exact hA.isGRingAt_polynomial_of_adicCompletion k (fun Q' _ _ =>
    isGRing_of_finiteType_of_isAdicComplete_of_charZero (AdicCompletion (maximalIdeal A) A)
      (AdicCompletion (maximalIdeal A) A)[X] Q') Q hQ

end Local

variable (k : Type u) {A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

include k in
/-- **Theorem 32.4 of [Mat89] in characteristic `0`.** Let `A` be a Noetherian G-ring containing
a field `k` of characteristic `0`, and let `B` be a finitely generated `A`-algebra. Then `B` is a
G-ring. For `A` of type `Type`, one can take `k = ℚ` when `A` contains `ℚ`. -/
theorem IsGRing.of_finiteType_of_charZero [IsNoetherianRing A] (hA : IsGRing A) (B : Type u)
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] : IsGRing B :=
  isGRing_of_finiteType_of_isLocalRing k
    (fun _ _ _ _ _ hA Q _ hQ => hA.isGRingAt_polynomial_of_charZero k Q hQ) hA

include k in
/-- **Finitely generated algebras over a quasi-excellent ring of characteristic `0`** (clause 2
of Theorem 6.2.4 of Volume 10 for rings containing a field of characteristic `0`). Let `A` be a
quasi-excellent ring containing a field `k` of characteristic `0`, and let `B` be a finitely
generated `A`-algebra. Then `B` is quasi-excellent. -/
theorem IsQuasiExcellent.of_finiteType_of_charZero (h : IsQuasiExcellent A) (B : Type u)
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] : IsQuasiExcellent B :=
  IsQuasiExcellent.of_finiteType_of_isLocalRing k
    (fun _ _ _ _ _ hA Q _ hQ => hA.isGRingAt_polynomial_of_charZero k Q hQ) h B

include k in
/-- **Finitely generated algebras over an excellent ring of characteristic `0`** (clause 2 of
Theorem 6.2.4 of Volume 10 for rings containing a field of characteristic `0`). Let `A` be an
excellent ring containing a field `k` of characteristic `0`, and let `B` be a finitely generated
`A`-algebra. Then `B` is excellent. -/
theorem IsExcellent.of_finiteType_of_charZero (h : IsExcellent A) (B : Type u) [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] : IsExcellent B :=
  IsExcellent.of_finiteType_of_isLocalRing k
    (fun _ _ _ _ _ hA Q _ hQ => hA.isGRingAt_polynomial_of_charZero k Q hQ) h B

end Singularity.Algebra

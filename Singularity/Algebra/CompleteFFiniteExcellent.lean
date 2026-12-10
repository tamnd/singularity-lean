/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CohenStructure
import Singularity.Algebra.CompleteNagataCharP
import Singularity.Algebra.ExcellentPermanence
import Singularity.Algebra.FFiniteCompletion
import Singularity.Algebra.FFiniteExcellent

/-!
# Complete local rings of characteristic `p` with an F-finite residue field

Let `R` be a Noetherian local ring of characteristic `p`, complete for its maximal ideal, whose
residue field `κ` is F-finite. This file proves that `R` is F-finite, so excellent by the theorem
of Kunz, and that every finitely generated `R`-algebra is excellent. This is stage G5 of the proof
of Theorem 32.4 of [Mat89] in characteristic `p` for complete local rings with an F-finite
residue field. It applies to the completion of every Noetherian local ring of characteristic `p`
with an F-finite residue field.

## Main results

* `isFFinite_of_isAdicComplete`: `R` is F-finite.
* `isExcellent_of_isAdicComplete_of_isFFinite`: `R` is excellent.
* `isGRing_of_finiteType_of_isAdicComplete_of_isFFinite`,
  `isExcellent_of_finiteType_of_isAdicComplete_of_isFFinite`: a finitely generated `R`-algebra is
  a G-ring, and it is excellent.
* `isExcellent_adicCompletion_of_isFFinite`: the completion of a Noetherian local ring of
  characteristic `p` with an F-finite residue field is excellent.

## The argument

The ring `R` contains a field, since its characteristic equals that of `κ`. By the theorem of
Cohen, `R` is a quotient of `κ[[X_1, ..., X_e]]`, which is F-finite as `κ` is. A quotient and a
finitely generated algebra of an F-finite ring are F-finite, and an F-finite Noetherian ring of
characteristic `p` is excellent by the theorem of Kunz (`isExcellent_of_isFFinite`).

## References

* [Kunz76] E. Kunz, On Noetherian rings of characteristic p, Amer. J. Math. 98 (1976).
* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

universe u

namespace Singularity.Algebra

open IsLocalRing

attribute [local instance] charP_mvPowerSeries

section Complete

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Let `R` be a Noetherian local ring of characteristic `p`, complete for its maximal ideal, with
an F-finite residue field `κ`. Then `R` is F-finite. By the theorem of Cohen, `R` is a quotient of
`κ[[X_1, ..., X_e]]`, which is F-finite. -/
theorem isFFinite_of_isAdicComplete [CharP (ResidueField R) p]
    (hk : IsFFinite (ResidueField R) p) : IsFFinite R p := by
  have hR : ∃ K : Subring R, IsField K := exists_isField_subring_iff_ringChar_eq.mpr (by
    rw [ringChar.eq R p, ringChar.eq (ResidueField R) p])
  obtain ⟨φ, hφ⟩ := cohen_quotient hR
  exact (hk.mvPowerSeries _).of_surjective φ hφ

/-- **Complete local rings with an F-finite residue field are excellent** (Kunz). Let `R` be a
Noetherian local ring of characteristic `p`, complete for its maximal ideal, with an F-finite
residue field. Then `R` is excellent. -/
theorem isExcellent_of_isAdicComplete_of_isFFinite [CharP (ResidueField R) p]
    (hk : IsFFinite (ResidueField R) p) : IsExcellent R :=
  isExcellent_of_isFFinite (isFFinite_of_isAdicComplete p hk)

/-- **Stage G5 of [Mat89, Theorem 32.4] in characteristic `p`, with an F-finite residue field.**
Let `R` be a Noetherian local ring of characteristic `p`, complete for its maximal ideal, with an
F-finite residue field, and let `B` be a finitely generated `R`-algebra. Then `B` is a G-ring.
The ring `B` is F-finite, and it has characteristic `p` unless it is zero. -/
theorem isGRing_of_finiteType_of_isAdicComplete_of_isFFinite [CharP (ResidueField R) p]
    (hk : IsFFinite (ResidueField R) p) (B : Type u) [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B] : IsGRing B := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · intro P hP
    exact (hP.ne_top (Subsingleton.elim _ _)).elim
  · have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
    have : CharP B p := charP_of_ringHom_of_prime (algebraMap R B) p
    exact isGRing_of_isFFinite ((isFFinite_of_isAdicComplete p hk).of_finiteType (B := B))

/-- **Finitely generated algebras over a complete local ring with an F-finite residue field are
excellent.** Let `R` be a Noetherian local ring of characteristic `p`, complete for its maximal
ideal, with an F-finite residue field, and let `B` be a finitely generated `R`-algebra. Then `B`
is excellent. -/
theorem isExcellent_of_finiteType_of_isAdicComplete_of_isFFinite [CharP (ResidueField R) p]
    (hk : IsFFinite (ResidueField R) p) (B : Type u) [CommRing B] [Algebra R B]
    [Algebra.FiniteType R B] : IsExcellent B :=
  (isExcellent_of_isAdicComplete_of_isFFinite p hk).of_finiteType B
    (isGRing_of_finiteType_of_isAdicComplete_of_isFFinite p hk B)

end Complete

/-- **The completion of a local ring with an F-finite residue field is excellent.** Let `A` be a
Noetherian local ring of characteristic `p` with an F-finite residue field. Then the completion
`Â` of `A` is excellent. The ring `Â` is complete for its maximal ideal `m Â`, and its residue
field is that of `A`. -/
theorem isExcellent_adicCompletion_of_isFFinite {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (p : ℕ) [Fact p.Prime] [CharP A p] [CharP (ResidueField A) p]
    (hk : IsFFinite (ResidueField A) p) : IsExcellent (AdicCompletion (maximalIdeal A) A) := by
  have : IsNoetherianRing (AdicCompletion (maximalIdeal A) A) := isNoetherianRing_adicCompletion _
  have : IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
      (AdicCompletion (maximalIdeal A) A) := by
    rw [AdicCompletion.maximalIdeal_eq_map]
    exact AdicCompletion.isAdicComplete_self _ (IsNoetherian.noetherian _)
  have : CharP (AdicCompletion (maximalIdeal A) A) p := charP_adicCompletion_maximalIdeal A p
  have : CharP (ResidueField (AdicCompletion (maximalIdeal A) A)) p :=
    charP_of_ringHom_of_prime (residue _) p
  exact isExcellent_of_isAdicComplete_of_isFFinite p
    (hk.of_surjective _ (AdicCompletion.residueField_map_bijective A).2)

end Singularity.Algebra

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.DedekindCatenary
import Singularity.Algebra.ExcellentPermanence
import Singularity.Algebra.GRingCharZero

/-!
# Finitely generated algebras over a field of characteristic 0 are excellent

The second clause of Theorem 6.2.4 of Volume 10 says that a scheme of finite type over a
quasi-excellent scheme is quasi-excellent. Its ring form,
`Singularity.Algebra.IsQuasiExcellent.of_finiteType`, asks that the algebra is a G-ring. Over a
field of characteristic `0` this holds by `Singularity.Algebra.isGRing_of_finiteType_of_charZero`
([Mat89, Theorem 32.6]). As a field is excellent (`Singularity.Algebra.isExcellent_of_field`),
every finitely generated algebra over a field of characteristic `0` is excellent, with no
hypothesis. The same holds for a finitely generated algebra over a finitely generated algebra over
such a field, and for a localization of a finitely generated algebra over such a field
(Volume 10, Definition 1.1.2 and Theorem 1.1.6, Step 5).

## Main results

* `Singularity.Algebra.isExcellent_of_finiteType_of_charZero`,
  `Singularity.Algebra.isQuasiExcellent_of_finiteType_of_charZero`: a finitely generated algebra
  over a field of characteristic `0` is excellent, hence quasi-excellent.
* `Singularity.Algebra.isExcellent_of_finiteType_of_finiteType_of_charZero`,
  `Singularity.Algebra.isQuasiExcellent_of_finiteType_of_finiteType_of_charZero`: the same for a
  finitely generated algebra over a finitely generated algebra over such a field.
* `Singularity.Algebra.isExcellent_of_isLocalization_of_finiteType_of_charZero`: a localization of a
  finitely generated algebra over a field of characteristic `0` is excellent.

## What is not proved

For a finitely generated algebra over an arbitrary quasi-excellent ring of characteristic `0`, the
G-ring property is Theorem 5.1.7, part 2 ([Mat89, Theorem 32.4]). It is not proved, so
`Singularity.Algebra.IsQuasiExcellent.of_finiteType` still asks for it.

## References

* [Mat89] H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1989.
-/

universe u

namespace Singularity.Algebra

/-- **Finitely generated algebras over a field of characteristic `0` are excellent.** -/
theorem isExcellent_of_finiteType_of_charZero (K : Type u) [Field K] [CharZero K] (B : Type u)
    [CommRing B] [Algebra K B] [Algebra.FiniteType K B] : IsExcellent B :=
  (isExcellent_of_field K).of_finiteType B (isGRing_of_finiteType_of_charZero (K := K))

/-- **Finitely generated algebras over a field of characteristic `0` are quasi-excellent.** This
is the second clause of Theorem 6.2.4 of Volume 10 over a field of characteristic `0`. -/
theorem isQuasiExcellent_of_finiteType_of_charZero (K : Type u) [Field K] [CharZero K]
    (B : Type u) [CommRing B] [Algebra K B] [Algebra.FiniteType K B] : IsQuasiExcellent B :=
  (isExcellent_of_finiteType_of_charZero K B).isQuasiExcellent

/-- Let `K` be a field of characteristic `0`, let `A` be a finitely generated `K`-algebra and let
`B` be a finitely generated `A`-algebra. Then `B` is excellent. -/
theorem isExcellent_of_finiteType_of_finiteType_of_charZero (K : Type u) [Field K] [CharZero K]
    (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra A B] [Algebra K B]
    [IsScalarTower K A B] [Algebra.FiniteType K A] [Algebra.FiniteType A B] : IsExcellent B :=
  haveI : Algebra.FiniteType K B := Algebra.FiniteType.trans (S := A) ‹_› ‹_›
  isExcellent_of_finiteType_of_charZero K B

/-- Let `K` be a field of characteristic `0`, let `A` be a finitely generated `K`-algebra and let
`B` be a finitely generated `A`-algebra. Then `B` is quasi-excellent. -/
theorem isQuasiExcellent_of_finiteType_of_finiteType_of_charZero (K : Type u) [Field K]
    [CharZero K] (A B : Type u) [CommRing A] [CommRing B] [Algebra K A] [Algebra A B]
    [Algebra K B] [IsScalarTower K A B] [Algebra.FiniteType K A] [Algebra.FiniteType A B] :
    IsQuasiExcellent B :=
  (isExcellent_of_finiteType_of_finiteType_of_charZero K A B).isQuasiExcellent

/-- Let `K` be a field of characteristic `0`, let `B` be a finitely generated `K`-algebra and let
`L` be a localization of `B`. Then `L` is excellent. -/
theorem isExcellent_of_isLocalization_of_finiteType_of_charZero (K : Type u) [Field K]
    [CharZero K] {B : Type u} [CommRing B] [Algebra K B] [Algebra.FiniteType K B]
    (M : Submonoid B) (L : Type u) [CommRing L] [Algebra B L] [IsLocalization M L] :
    IsExcellent L :=
  (isExcellent_of_finiteType_of_charZero K B).of_isLocalization M L

end Singularity.Algebra

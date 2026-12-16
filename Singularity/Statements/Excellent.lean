/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.ExcellenceCores
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Excellent rings are Nagata rings

This file states, as a cited result, the theorem that an excellent ring is a Nagata ring [Mat, Section 32], [EGA4-7, Scholie 7.8.3]. Volume 10 of the handbook uses it after Definition 1.1.2 (node SG00000030), in the form that the normalization of a reduced excellent scheme is finite, and in Step 1 of the proof of Theorem 1.1.6 (node SG0V100102), in the form that the integral closure of an excellent domain in its field of fractions is a finite module.

## Main definitions

* `Singularity.Algebra.IsJapanese A`: for a domain `A`, the integral closure of `A` in each finite extension of its field of fractions is a finite `A`-module. This is a Japanese ring in the sense of Nagata, also called N-2 ([Stacks, Tag 032F]).
* `Singularity.Algebra.IsNagataRing A`: `A` is Noetherian, and each domain that is a quotient of `A` is Japanese ([Stacks, Tag 032R]).
* `Singularity.Algebra.excellent_isNagataRing`: an excellent ring is a Nagata ring. This is a cited result.

## The choices

Excellent rings are `Singularity.Algebra.IsExcellent` (Definition 5.2.7 of Volume 1, which is Definition 1.1.2 of Volume 10). A quotient domain of `A` is a domain `D` with an `A`-algebra structure whose structure map is surjective. This is the same as `A/p` for a prime ideal `p`, up to isomorphism, and it avoids the transport along the isomorphism `A/p ≅ D`.

The theorem holds for quasi-excellent rings ([Stacks, Tag 07QV]). The book states it for excellent rings, and so does this file.

## References

* [EGA4-7] A. Grothendieck, *Éléments de géométrie algébrique IV, seconde partie*, Publ. Math. IHÉS 24 (1965).
* [Mat] H. Matsumura, *Commutative ring theory*, 1989.
* [Stacks] The Stacks project authors, *The Stacks project*.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

/-- A domain `A` is Japanese (N-2) if, for each finite extension `L` of its field of fractions, the integral closure of `A` in `L` is a finite `A`-module ([Stacks, Tag 032F]). The fields `L` are taken in the universe of `A`. -/
def IsJapanese (A : Type u) [CommRing A] [IsDomain A] : Prop :=
  ∀ (L : Type u) [Field L] [Algebra (FractionRing A) L] [FiniteDimensional (FractionRing A) L]
    [Algebra A L] [IsScalarTower A (FractionRing A) L], Module.Finite A (integralClosure A L)

/-- A ring `A` is a Nagata ring if it is Noetherian and each domain `D` that is a quotient of `A` is Japanese ([Stacks, Tag 032R]). A quotient of `A` is an `A`-algebra whose structure map is surjective. The domains `D` are taken in the universe of `A`. -/
def IsNagataRing (A : Type u) [CommRing A] : Prop :=
  IsNoetherianRing A ∧ ∀ (D : Type u) [CommRing D] [IsDomain D] [Algebra A D],
    Function.Surjective (algebraMap A D) → IsJapanese D

/-- An excellent ring is a Nagata ring ([Mat, Section 32], [EGA4-7, Scholie 7.8.3]), cited in Volume 10 after Definition 1.1.2 (node SG00000030) and in Step 1 of the proof of Theorem 1.1.6 (node SG0V100102). Let `A` be an excellent ring. Then `A` is a Nagata ring. In particular, for each prime `p` of `A`, the integral closure of `A/p` in its field of fractions is a finite module, and the normalization of a reduced excellent scheme is finite. This is a cited result. `Singularity.Algebra.excellentIsNagataRing` in `Algebra/CompleteNagata.lean` proves it. -/
def excellent_isNagataRing : Prop :=
  ∀ (A : Type u) [CommRing A], IsExcellent A → IsNagataRing A

end Singularity.Algebra

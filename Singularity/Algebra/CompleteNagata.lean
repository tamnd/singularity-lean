/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompleteNagataCharP
import Singularity.Algebra.CompleteNagataMixed
import Singularity.Algebra.NagataBirationalLocal

/-!
# Complete local rings are Nagata, and quasi-excellent rings are Nagata

This file proves that a complete Noetherian local ring is a Nagata ring ([Mat89, Corollary 2 of Theorem 32.3], [Stacks, Tag 0335]), in every characteristic. With the global step `Singularity.Algebra.IsQuasiExcellent.isNagataRing` it proves that a quasi-excellent ring is a Nagata ring (Appendix A.1.19 of the handbook, and the first clause of Volume 10, Theorem 6.2.4 for an affine scheme). In particular an excellent ring is a Nagata ring, which is the cited statement `Singularity.Algebra.excellent_isNagataRing`.

Let `A` be a complete Noetherian local ring and `D` a quotient domain of `A`. Then `D` is a complete Noetherian local domain (`Singularity.Algebra.isAdicComplete_maximalIdeal_of_surjective`). It has characteristic `p` or `0`. In characteristic `p` it is Japanese by the lemma of Tate (`Singularity.Algebra.isJapanese_of_isAdicComplete_of_charP`). In characteristic `0` it is Japanese by the Noether normalization over a field or a Cohen ring (`Singularity.Algebra.isJapanese_of_isAdicComplete_of_charZero_ring`).

## Main results

* `Singularity.Algebra.isNagataRing_of_isAdicComplete`: a complete Noetherian local ring is a Nagata ring.
* `Singularity.Algebra.completeLocalNagataOf_zero`: the statement `Singularity.Algebra.CompleteLocalNagataOf 0` holds, which is the first of the two inputs of `Singularity.finiteNormalizationOverQuasiExcellent_of_completeLocalNagata`.
* `Singularity.Algebra.isNagataRing_of_isQuasiExcellent`: a quasi-excellent ring is a Nagata ring.
* `Singularity.Algebra.excellentIsNagataRing`: the statement `Singularity.Algebra.excellent_isNagataRing` holds.

## References

* [Mat89] H. Matsumura, Commutative Ring Theory, Section 32.
* [Stacks] The Stacks project, Section 10.162.
-/

universe u

namespace Singularity.Algebra

open IsLocalRing

/-- **A complete local ring is a Nagata ring** ([Mat89, Corollary 2 of Theorem 32.3]). Let `A` be a Noetherian local ring, complete for its maximal ideal. Each quotient domain of `A` is a complete Noetherian local domain of characteristic `p` or `0`, hence Japanese. -/
theorem isNagataRing_of_isAdicComplete {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] : IsNagataRing A := by
  refine ⟨inferInstance, fun D _ _ _ hsurj => ?_⟩
  have : IsLocalRing D := IsLocalRing.of_surjective' (algebraMap A D) hsurj
  have : IsNoetherianRing D := isNoetherianRing_of_surjective A D (algebraMap A D) hsurj
  have : IsAdicComplete (maximalIdeal D) D := isAdicComplete_maximalIdeal_of_surjective hsurj
  rcases CharP.char_is_prime_or_zero D (ringChar D) with hq | hq
  · have : Fact (ringChar D).Prime := ⟨hq⟩
    exact isJapanese_of_isAdicComplete_of_charP D (ringChar D)
  · have : CharP D 0 := ringChar.of_eq hq
    have : CharZero D := CharP.charP_to_charZero D
    exact isJapanese_of_isAdicComplete_of_charZero_ring D

/-- **Complete local rings are Nagata** ([Stacks, Tag 032W]). The statement `Singularity.Algebra.CompleteLocalNagataOf 0` holds: every Noetherian local ring complete for its maximal ideal is a Nagata ring. -/
theorem completeLocalNagataOf_zero : CompleteLocalNagataOf.{u} 0 :=
  fun _ _ _ _ _ _ => isNagataRing_of_isAdicComplete

/-- **A quasi-excellent ring is a Nagata ring** (Appendix A.1.19, and the first clause of Volume 10, Theorem 6.2.4 for an affine scheme). Let `A` be a quasi-excellent ring. For each quotient domain `D` of `A` and each maximal ideal `m` of `D`, the completion of `D_m` is a complete Noetherian local ring, hence a Nagata ring. So `A` is a Nagata ring by `Singularity.Algebra.IsQuasiExcellent.isNagataRing`. -/
theorem isNagataRing_of_isQuasiExcellent {A : Type u} [CommRing A] (hA : IsQuasiExcellent A) :
    IsNagataRing A := by
  have := hA.isNoetherianRing
  refine hA.isNagataRing fun D _ _ _ hsurj m _ => ?_
  have : IsNoetherianRing D := isNoetherianRing_of_surjective A D (algebraMap A D) hsurj
  exact isNagataRing_of_isAdicComplete

/-- **An excellent ring is a Nagata ring** ([Mat89, Section 32], [EGA4-7, Scholie 7.8.3]). This proves the cited statement `Singularity.Algebra.excellent_isNagataRing`. -/
theorem excellentIsNagataRing : excellent_isNagataRing.{u} :=
  fun _ _ hA => isNagataRing_of_isQuasiExcellent hA.isQuasiExcellent

end Singularity.Algebra

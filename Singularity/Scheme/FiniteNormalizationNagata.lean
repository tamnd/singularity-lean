/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.CompleteNagata
import Singularity.Algebra.NagataBirational
import Singularity.Algebra.NagataMonogenic
import Singularity.Algebra.NagataQuasiExcellent
import Singularity.Scheme.FiniteNormalization

/-!
# Finiteness of normalization from the theorem of Nagata

Handbook: Volume 10, Theorem 6.2.4, and Appendix A.1.19.

This file proves the first clause of Theorem 6.2.4 of Volume 10 in all characteristics from the one remaining input of the theorem of Nagata ([Stacks, Tag 0334], [Mat, Theorem 78]), which it takes as a hypothesis: `Singularity.Algebra.CompleteLocalNagataOf 0`, every complete Noetherian local ring is a Nagata ring ([Stacks, Tag 0335]). Given it, a quasi-excellent ring is a Nagata ring (`Singularity.Algebra.IsQuasiExcellent.isNagataRing_of_completeLocalNagata`), the birational case of the theorem of Nagata holds (`Singularity.Algebra.NagataBirationalN1.of_completeLocalNagata`, Step 5 of [Stacks, Tag 0334]), and so every domain of finite type over a quasi-excellent ring is a Nagata ring, hence has a finite normalization. This is the named statement `FiniteNormalizationOverQuasiExcellent` (`Singularity.finiteNormalizationOverQuasiExcellent_of_completeLocalNagata`), which the results on normalized blowups over quasi-excellent schemes take as a hypothesis.

## Main results

* `Singularity.Algebra.IsQuasiExcellent.isNagataRing_of_completeLocalNagata`: a quasi-excellent ring is a Nagata ring, given that complete local rings are Nagata.
* `Singularity.finiteNormalizationOverQuasiExcellent_of_completeLocalNagata`: Theorem 6.2.4 for rings, given `CompleteLocalNagataOf 0`.
* `Singularity.finiteNormalizationOverQuasiExcellent`: Theorem 6.2.4 for rings, the named statement `FiniteNormalizationOverQuasiExcellent`, with `Singularity.Algebra.completeLocalNagataOf_zero`.

## References

* [Mat] H. Matsumura, *Commutative ring theory*, 1989.
* [Stacks] The Stacks project authors, *The Stacks project*.
-/

open IsLocalRing

universe u

namespace Singularity

/-- **A quasi-excellent ring is a Nagata ring, given that complete local rings are Nagata** (Appendix A.1.19, [Mat, Theorem 78]). Let `A` be a quasi-excellent ring, and suppose that every complete Noetherian local ring is a Nagata ring (`CompleteLocalNagataOf 0`). Then `A` is a Nagata ring: for each quotient domain `D` of `A` and maximal ideal `m` of `D`, the completion of `D_m` is a complete Noetherian local ring. -/
theorem Algebra.IsQuasiExcellent.isNagataRing_of_completeLocalNagata
    (h : Algebra.CompleteLocalNagataOf.{u} 0) {A : Type u} [CommRing A]
    (hA : Algebra.IsQuasiExcellent A) : Algebra.IsNagataRing A := by
  have := hA.isNoetherianRing
  refine hA.isNagataRing fun D _ _ _ hsurj m _ => ?_
  have : IsNoetherianRing D := isNoetherianRing_of_surjective A D (algebraMap A D) hsurj
  exact h _ Nat.cast_zero

/-- **Theorem 6.2.4 of Volume 10** for rings, given that complete local rings are Nagata. Suppose that every complete Noetherian local ring is a Nagata ring (`CompleteLocalNagataOf 0`). Then the birational case of the theorem of Nagata holds (`NagataBirationalN1 0`, Step 5 of [Stacks, Tag 0334]). Let `A` be a quasi-excellent ring and `B` a domain of finite type over `A`. Then `A` and `B` are Nagata rings, so the integral closure of `B` in its field of fractions is a finite `B`-module. -/
theorem finiteNormalizationOverQuasiExcellent_of_completeLocalNagata
    (h : Algebra.CompleteLocalNagataOf.{u} 0) :
    FiniteNormalizationOverQuasiExcellent.{u} := fun A B _ _ _ _ _ hA =>
  ((Algebra.NagataBirationalN1.of_completeLocalNagata h).nagataAdjoinJapaneseOf
    |>.isNagataRing_of_finiteType (R := A) (S := B) Nat.cast_zero
      (hA.isNagataRing_of_completeLocalNagata h)).2 B (fun b => ⟨b, rfl⟩) (FractionRing B)

/-- **Theorem 6.2.4 of Volume 10** for rings (finiteness of normalization, [EGA4, Scholie 7.8.3], [Mat, Section 32]). Let `A` be a quasi-excellent ring and `B` a domain of finite type over `A`. Then the integral closure of `B` in its field of fractions is a finite `B`-module. Complete Noetherian local rings are Nagata rings (`completeLocalNagataOf_zero`), so the birational case of the theorem of Nagata holds, and `A` and `B` are Nagata rings. -/
theorem finiteNormalizationOverQuasiExcellent : FiniteNormalizationOverQuasiExcellent.{u} :=
  finiteNormalizationOverQuasiExcellent_of_completeLocalNagata Algebra.completeLocalNagataOf_zero

end Singularity

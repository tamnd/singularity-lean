/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.JapaneseCompleteCharP
import Singularity.Algebra.NagataQuasiExcellent

/-!
# Quasi-excellent rings of characteristic `p` are Nagata rings

This file proves that a quasi-excellent ring of characteristic `p` is a Nagata ring. This is Appendix A.1.19 of the handbook in characteristic `p`, and the first clause of Volume 10, Theorem 6.2.4 for quasi-excellent rings of characteristic `p`.

A quotient of a complete Noetherian local ring is complete for its maximal ideal, since the adic completion preserves surjections. So each quotient domain of a complete Noetherian local ring `A` of characteristic `p` is a complete Noetherian local domain of characteristic `p`, which is Japanese (`Singularity.Algebra.isJapanese_of_isAdicComplete_of_charP`). Hence `A` is a Nagata ring.

For a quasi-excellent ring `A` of characteristic `p`, the completion of each local ring of each quotient domain of `A` is a complete Noetherian local ring of characteristic `p`, hence a Nagata ring. Then `Singularity.Algebra.IsQuasiExcellent.isNagataRing` shows that `A` is a Nagata ring.

## Main results

* `Singularity.Algebra.charP_of_ringHom_of_prime`: a nonzero ring receiving a ring map from a ring of prime characteristic `p` has characteristic `p`.
* `Singularity.Algebra.isAdicComplete_maximalIdeal_of_surjective`: a local quotient of a complete Noetherian local ring is complete for its maximal ideal.
* `Singularity.Algebra.isNagataRing_of_isAdicComplete_of_charP`: a complete Noetherian local ring of characteristic `p` is a Nagata ring.
* `Singularity.Algebra.IsQuasiExcellent.isNagataRing_of_charP`: a quasi-excellent ring of characteristic `p` is a Nagata ring.

## References

* [Mat80] H. Matsumura, Commutative Algebra, second edition, Theorem 78 in Section 34.
* [Stacks] The Stacks project, Proposition 10.162.16 (tag 0335) and Lemma 15.52.5 (tag 07QV).
-/

universe u

namespace Singularity.Algebra

open IsLocalRing

/-- Let `A` be a ring of prime characteristic `p` and `f : A → D` a ring map to a nonzero ring. Then `D` has characteristic `p`. -/
theorem charP_of_ringHom_of_prime {A D : Type*} [CommRing A] [CommRing D] [Nontrivial D]
    (f : A →+* D) (p : ℕ) [Fact p.Prime] [CharP A p] : CharP D p := by
  let _ : Algebra (ZMod p) D := (f.comp (ZMod.castHom dvd_rfl A)).toAlgebra
  exact (Algebra.charP_iff (ZMod p) D p).mp inferInstance

/-- Let `A` be a Noetherian local ring, complete for its maximal ideal, and let `B` be a local `A`-algebra with `A → B` surjective. Then `B` is complete for its maximal ideal. The maximal ideal of `B` is the image of that of `A`. The `A`-module `B` is finite, so it is separated, and the adic completion of `A → B` is surjective, so `B` is precomplete. -/
theorem isAdicComplete_maximalIdeal_of_surjective {A B : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [CommRing B] [IsLocalRing B]
    [Algebra A B] (hf : Function.Surjective (algebraMap A B)) :
    IsAdicComplete (maximalIdeal B) B := by
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) hf
  rw [← map_maximalIdeal_of_surjective (algebraMap A B) hf, IsAdicComplete.map_algebraMap_iff]
  have hpre : IsPrecomplete (maximalIdeal A) B := by
    refine (AdicCompletion.of_surjective_iff (I := maximalIdeal A) (M := B)).1 fun y => ?_
    obtain ⟨x', rfl⟩ :=
      AdicCompletion.map_surjective (maximalIdeal A) (f := Algebra.linearMap A B) hf y
    obtain ⟨x, rfl⟩ := AdicCompletion.of_surjective (maximalIdeal A) A x'
    exact ⟨algebraMap A B x, (AdicCompletion.map_of (maximalIdeal A) (Algebra.linearMap A B) x).symm⟩
  exact { toIsHausdorff := inferInstance, toIsPrecomplete := hpre }

/-- **A complete local ring of characteristic `p` is a Nagata ring** (Appendix A.1.19, the complete case in characteristic `p`). Let `A` be a Noetherian local ring of characteristic `p`, complete for its maximal ideal. Each quotient domain of `A` is a complete Noetherian local domain of characteristic `p`, hence Japanese. -/
theorem isNagataRing_of_isAdicComplete_of_charP {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] (p : ℕ) [Fact p.Prime]
    [CharP A p] : IsNagataRing A := by
  refine ⟨inferInstance, fun D _ _ _ hsurj => ?_⟩
  have : IsLocalRing D := IsLocalRing.of_surjective' (algebraMap A D) hsurj
  have : IsNoetherianRing D := isNoetherianRing_of_surjective A D (algebraMap A D) hsurj
  have : IsAdicComplete (maximalIdeal D) D := isAdicComplete_maximalIdeal_of_surjective hsurj
  have : CharP D p := charP_of_ringHom_of_prime (algebraMap A D) p
  exact isJapanese_of_isAdicComplete_of_charP D p

/-- **A quasi-excellent ring of characteristic `p` is a Nagata ring** (Appendix A.1.19 in characteristic `p`, and the first clause of Volume 10, Theorem 6.2.4 for quasi-excellent rings of characteristic `p`). Let `A` be a quasi-excellent ring of characteristic `p`. For each quotient domain `D` of `A` and each maximal ideal `m` of `D`, the completion of `D_m` is a complete Noetherian local ring of characteristic `p`, hence a Nagata ring. So `A` is a Nagata ring. -/
theorem IsQuasiExcellent.isNagataRing_of_charP {A : Type u} [CommRing A]
    (hA : IsQuasiExcellent A) (p : ℕ) [Fact p.Prime] [CharP A p] : IsNagataRing A := by
  have := hA.isNoetherianRing
  refine hA.isNagataRing fun D _ _ _ hsurj m _ => ?_
  have : IsNoetherianRing D := isNoetherianRing_of_surjective A D (algebraMap A D) hsurj
  have : CharP D p := charP_of_ringHom_of_prime (algebraMap A D) p
  have : CharP (Localization.AtPrime m) p :=
    charP_of_ringHom_of_prime (algebraMap D (Localization.AtPrime m)) p
  have : CharP (AdicCompletion (maximalIdeal (Localization.AtPrime m))
      (Localization.AtPrime m)) p :=
    charP_of_ringHom_of_prime (algebraMap (Localization.AtPrime m) _) p
  exact isNagataRing_of_isAdicComplete_of_charP p

end Singularity.Algebra

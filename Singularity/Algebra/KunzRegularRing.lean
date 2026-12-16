/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.FrobeniusLocalization
import Singularity.Algebra.KunzRegular

/-!
# The Frobenius of a regular ring is flat

This file proves the direction from regular to flat of Volume 1, Theorem 6.4.7 of the handbook, the theorem of Kunz, for a Noetherian ring that need not be local. Let `R` be a regular ring of prime characteristic `p`. Then the Frobenius `F : R → R` is flat.

The proof follows the handbook. By Lemma 6.4.2 (`Singularity.Algebra.flat_frobenius_iff_forall_localization`), it is sufficient to show that the Frobenius of each local ring `R_P` is flat. Each `R_P` is a regular local ring of characteristic `p`, so `Singularity.Algebra.flat_frobenius_of_isRegularLocalRing` applies.

## Main results

* `Singularity.Algebra.flat_frobenius_of_isRegularRing`: the Frobenius of a regular ring of characteristic `p` is flat.

## References

* [Kun69] E. Kunz, Characterizations of regular local rings of characteristic p, Amer. J. Math. 91 (1969).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Algebra

/-- Volume 1, Theorem 6.4.7 of the handbook, the direction from regular to flat. Let `R` be a regular ring of prime characteristic `p`. Then the Frobenius of `R` is flat. -/
theorem flat_frobenius_of_isRegularRing {R : Type u} [CommRing R] [IsRegularRing R] (p : ℕ)
    [Fact p.Prime] [CharP R p] : (frobenius R p).Flat :=
  (flat_frobenius_iff_forall_localization (R := R) (p := p)).2 fun P _ =>
    flat_frobenius_of_isRegularLocalRing (R := Localization.AtPrime P) p

end Singularity.Algebra

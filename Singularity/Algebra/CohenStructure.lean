/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Equicharacteristic
import Singularity.Algebra.CoefficientFieldCharZero
import Singularity.Algebra.CoefficientFieldSmooth

/-!
# The Cohen structure theorem

This file proves map node SG0000000P, the Cohen structure theorem for a complete regular local ring that contains a field. Let `(R, m, κ)` be a regular local ring that is complete and separated for the `m`-adic topology, and assume that `R` has a subring that is a field. Let `d = spanFinrank m`, which is the dimension of `R`. Then `R` is isomorphic to `κ[[X_1, ..., X_d]]`.

The proof has two cases. By Volume 1, Lemma 4.4.2 of the handbook (`Singularity.Algebra.exists_isField_subring_iff_ringChar_eq`), the characteristic of `R` is the characteristic of `κ`. If this characteristic is `0`, then `Singularity.Algebra.nonempty_ringEquiv_mvPowerSeries_of_charZero` gives the result. If it is a prime `p`, then `Singularity.Algebra.nonempty_ringEquiv_mvPowerSeries_of_charP` gives the result.

## Main results

* `Singularity.cohen_structure`: Volume 1, Theorem 4.4.7 of the handbook.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings, Trans. Amer. Math. Soc. 59 (1946).
-/

universe u

namespace Singularity

open IsLocalRing

/-- Volume 1, Theorem 4.4.7 of the handbook, the Cohen structure theorem. Let `(R, m, κ)` be a regular local ring that is complete and separated for the `m`-adic topology, and assume that `R` has a subring that is a field. Let `d = spanFinrank m`. Then `R` is isomorphic to the power series ring `κ[[X_1, ..., X_d]]`. -/
theorem cohen_structure {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (hR : ∃ K : Subring R, IsField K) :
    Nonempty (MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) ≃+* R) := by
  have h := Algebra.exists_isField_subring_iff_ringChar_eq.mp hR
  rcases CharP.char_is_prime_or_zero (ResidueField R) (ringChar (ResidueField R)) with hp | h0
  · haveI : Fact (ringChar (ResidueField R)).Prime := ⟨hp⟩
    haveI : CharP R (ringChar (ResidueField R)) := ringChar.of_eq h
    exact Algebra.nonempty_ringEquiv_mvPowerSeries_of_charP (ringChar (ResidueField R))
  · haveI : CharZero (ResidueField R) :=
      (CharP.ringChar_zero_iff_CharZero (R := ResidueField R)).mp h0
    exact Algebra.nonempty_ringEquiv_mvPowerSeries_of_charZero

end Singularity

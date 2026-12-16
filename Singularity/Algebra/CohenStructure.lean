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

The same split by characteristic gives Volume 1, Theorem 4.4.4 of the handbook for each complete local ring `R` that contains a field (`Singularity.exists_coefficientField`). In characteristic `p` the residue field is formally smooth over `𝔽_p` (`Singularity.Algebra.formallySmooth_zmod_of_field`), so the residue map has a section (`Singularity.Algebra.exists_algHom_residue_section_of_formallySmooth`). In characteristic `0` the coefficient field comes from `Singularity.Algebra.exists_field_algebra_of_charZero`. With this field, Volume 1, Corollary 4.4.8 of the handbook holds with no hypothesis on a coefficient field (`Singularity.cohen_quotient`).

## Main results

* `Singularity.exists_coefficientField`: Volume 1, Theorem 4.4.4 of the handbook, for each complete local ring that contains a field.
* `Singularity.cohen_structure`: Volume 1, Theorem 4.4.7 of the handbook.
* `Singularity.cohen_quotient`: Volume 1, Corollary 4.4.8 of the handbook.

## References

* [Coh46] I. S. Cohen, On the structure and ideal theory of complete local rings, Trans. Amer. Math. Soc. 59 (1946).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

open IsLocalRing

/-- Volume 1, Theorem 4.4.4 of the handbook, the existence of a coefficient field. Let `(R, m, κ)` be a local ring that is complete and separated for the `m`-adic topology, and assume that `R` has a subring that is a field. Then there is a field `K` with a ring map `K → R` such that the composite `K → R → κ` is surjective. The image of `K` is a coefficient field of `R`. In characteristic `p` the field `K` is `κ` itself, mapped into `R` by a section of the residue map. -/
theorem exists_coefficientField {R : Type u} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (hR : ∃ K : Subring R, IsField K) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra K R),
      Function.Surjective fun k : K => residue R (algebraMap K R k) := by
  have h := Algebra.exists_isField_subring_iff_ringChar_eq.mp hR
  rcases CharP.char_is_prime_or_zero (ResidueField R) (ringChar (ResidueField R)) with hp | h0
  · haveI : Fact (ringChar (ResidueField R)).Prime := ⟨hp⟩
    haveI : CharP R (ringChar (ResidueField R)) := ringChar.of_eq h
    let _ : Algebra (ZMod (ringChar (ResidueField R))) R := ZMod.algebra R _
    have := Algebra.formallySmooth_zmod_of_field (ringChar (ResidueField R)) (ResidueField R)
    obtain ⟨τ, hτ⟩ := Algebra.exists_algHom_residue_section_of_formallySmooth
      (k := ZMod (ringChar (ResidueField R))) (R := R)
    exact ⟨ResidueField R, inferInstance, τ.toRingHom.toAlgebra, fun a => ⟨a, hτ a⟩⟩
  · haveI : CharZero (ResidueField R) :=
      (CharP.ringChar_zero_iff_CharZero (R := ResidueField R)).mp h0
    exact Algebra.exists_field_algebra_of_charZero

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

/-- Volume 1, Corollary 4.4.8 of the handbook. Let `(R, m, κ)` be a Noetherian local ring that is complete and separated for the `m`-adic topology, and assume that `R` has a subring that is a field. Let `e = spanFinrank m` be the embedding dimension. Then `R` is a quotient of the power series ring `κ[[X_1, ..., X_e]]`. The coefficient field comes from `exists_coefficientField`. -/
theorem cohen_quotient {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (hR : ∃ K : Subring R, IsField K) :
    ∃ φ : MvPowerSeries (Fin (maximalIdeal R).spanFinrank) (ResidueField R) →+* R,
      Function.Surjective φ := by
  obtain ⟨K, _, _, hK⟩ := exists_coefficientField hR
  exact Algebra.exists_surjective_mvPowerSeries_residueField hK

end Singularity

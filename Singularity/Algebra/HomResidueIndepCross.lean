/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.HomResidueIndep

/-!
# Residue independence under cross multiplication

This file is part of item PC.10 of the route for Statement P on issue #1432, step W2 of the codimension drop for the closure of a stratum (Volume 10, Theorem 11.9). Let `R` be a local ring and let `A_i / B_i`, `i < ρ`, be residue independent quotients of power series over `R` (`Singularity.MvPowerSeries.HomResidueIndep`). If `F_i B_i = G_i A_i` for every `i` and every `G_i` has a unit coefficient, then the quotients `F_i / G_i` are residue independent (`Singularity.MvPowerSeries.HomResidueIndep.of_mul_eq_mul`). Over the residue field the two families have the same quotients. In particular a common factor `u_i` with a unit coefficient may be put on both `A_i` and `B_i`. The final step of the codimension drop uses this to pass from the Laurent products of a witness, mapped to the closure, to the new witness.

## The proof

Let `q` have a unit coefficient and degree at most `D` in each variable. Term by term, using `α_i ≤ D` and `F_i B_i = G_i A_i`,
`F_i ^ α_i G_i ^ (D - α_i) B_i ^ D = A_i ^ α_i B_i ^ (D - α_i) G_i ^ D`, so the form of `q` for `F, G` times `∏_i B_i ^ D` is the form of `q` for `A, B` times `∏_i G_i ^ D` (`Singularity.MvPowerSeries.residueForm_mul_prod_pow`). Over the residue field the power series ring is a domain, the form for `A, B` is not zero, and no `G_i` is zero. So the right side is not zero, and neither is the form for `F, G`. No condition on the `B_i` is needed.

## Main results

* `Singularity.MvPowerSeries.residueForm_mul_prod_pow`: the identity between the two forms.
* `Singularity.MvPowerSeries.HomResidueIndep.of_mul_eq_mul`: residue independence passes along cross multiplication.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

namespace Singularity

namespace MvPowerSeries

variable {σ R : Type*} [CommRing R] {ρ : ℕ}

/-- **The two forms.** If `F_i B_i = G_i A_i` for every `i` and `q` has degree at most `D` in each variable, then
the form of `q` for `F, G` times `∏_i B_i ^ D` is the form of `q` for `A, B` times `∏_i G_i ^ D`. -/
theorem residueForm_mul_prod_pow {A B F G : Fin ρ → _root_.MvPowerSeries σ R}
    (hFG : ∀ i, F i * B i = G i * A i) {D : ℕ} {q : MvPolynomial (Fin ρ) R} (hq : ∀ i, q.degreeOf i ≤ D) :
    residueForm F G D q * ∏ i, B i ^ D = residueForm A B D q * ∏ i, G i ^ D := by
  rw [residueForm, residueForm, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le (MvPolynomial.degreeOf_le_iff.1 (hq i) α hα)
  rw [hc, Nat.add_sub_cancel_left, pow_add, pow_add]
  calc F i ^ α i * G i ^ c * (B i ^ α i * B i ^ c) = (F i * B i) ^ α i * G i ^ c * B i ^ c := by ring
    _ = (G i * A i) ^ α i * G i ^ c * B i ^ c := by rw [hFG i]
    _ = A i ^ α i * B i ^ c * (G i ^ α i * G i ^ c) := by ring

/-- **Cross multiplication.** Let the quotients `A_i / B_i` be residue independent over a local ring. If
`F_i B_i = G_i A_i` for every `i` and every `G_i` has a unit coefficient, then the quotients `F_i / G_i` are residue
independent. -/
theorem HomResidueIndep.of_mul_eq_mul [IsLocalRing R] {A B F G : Fin ρ → _root_.MvPowerSeries σ R}
    (h : HomResidueIndep A B) (hG : ∀ i, ∃ d, IsUnit (_root_.MvPowerSeries.coeff d (G i)))
    (hFG : ∀ i, F i * B i = G i * A i) : HomResidueIndep F G := by
  intro D q hq hdeg
  have hA := (exists_isUnit_coeff_iff _).1 (h D q hq hdeg)
  have hGD : _root_.MvPowerSeries.map (residue R) (∏ i, G i ^ D) ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    rw [map_pow]
    exact pow_ne_zero _ ((exists_isUnit_coeff_iff _).1 (hG i))
  have key := congrArg (_root_.MvPowerSeries.map (residue R)) (residueForm_mul_prod_pow hFG hdeg)
  rw [map_mul, map_mul] at key
  have hne : _root_.MvPowerSeries.map (residue R) (residueForm F G D q) *
      _root_.MvPowerSeries.map (residue R) (∏ i, B i ^ D) ≠ 0 := by
    rw [key]
    exact mul_ne_zero hA hGD
  exact (exists_isUnit_coeff_iff _).2 (left_ne_zero_of_mul hne)

end MvPowerSeries

end Singularity

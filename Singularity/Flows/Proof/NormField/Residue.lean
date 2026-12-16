/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.SupValue
import Singularity.Flows.Proof.Polydisc.Reduction

/-!
# Integers and residues of an ultrametric normed field

For the proof of Statement F (issue #1434), the integers of an ultrametric normed field `K` are the
valuation subring of its norm valuation, the elements of norm at most `1`, and an integer has
residue `0` exactly when its norm is below `1`. When the residue field is infinite, as it is for a
large valued field, a polynomial with coefficients of norm at most `1`, one of them of norm `1`,
takes a value of norm `1` at some point with coordinates of norm at most `1`.

## Main definitions

* `Singularity.NormField.integers`: the elements of norm at most `1`, as a valuation subring.

## Main results

* `Singularity.NormField.mem_integers`: membership is `‖x‖ ≤ 1`.
* `Singularity.NormField.residue_eq_zero_iff_norm_lt_one`: an integer has residue `0` exactly
  when its norm is below `1`.
* `Singularity.NormField.infinite_residueField_integers`: a large valued field has an infinite
  residue field.
* `Singularity.NormField.exists_norm_eval_eq_one`: over an infinite residue field, a polynomial
  with integral coefficients, one of them of norm `1`, has a value of norm `1` at an integral point.

## Proof

The polynomial lifts to one over the integers, whose reduction is nonzero since one coefficient is
a unit. A nonzero polynomial over an infinite field has a point where it does not vanish; lifting
the coordinates of that point to integers gives a value whose residue is nonzero, so its norm is
`1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

noncomputable section

namespace Singularity.NormField

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

variable (K) in
/-- The integers of an ultrametric normed field, the valuation subring of the norm valuation. -/
abbrev integers : ValuationSubring K :=
  (NormedField.valuation (K := K)).valuationSubring

/-- An element is an integer exactly when its norm is at most `1`. -/
theorem mem_integers {x : K} : x ∈ integers K ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

/-- An integer has residue `0` exactly when its norm is below `1`. -/
theorem residue_eq_zero_iff_norm_lt_one (a : integers K) :
    residue (integers K) a = 0 ↔ ‖(a : K)‖ < 1 := by
  rw [Polydisc.residue_eq_zero_iff_valuation_lt_one, NormedField.valuation_apply,
    ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]

/-- The residue field of a large valued field, for its norm valuation, is infinite. -/
theorem infinite_residueField_integers {k : Type*} [Field k] [Algebra k K]
    (hK : IsLargeValuedField k (NormedField.valuation (K := K))) :
    Infinite (ResidueField (integers K)) :=
  hK.infinite_residueField

/-- **Unit values.** Over a field with infinite residue field, a polynomial `Q` with coefficients of
norm at most `1`, one of them of norm `1`, has `‖Q(x)‖ = 1` at some point `x` with coordinates of
norm at most `1`. -/
theorem exists_norm_eval_eq_one {σ : Type*} [Infinite (ResidueField (integers K))]
    (Q : MvPolynomial σ K) (hQ : ∀ u, ‖Q.coeff u‖ ≤ 1) {u₀ : σ →₀ ℕ} (hu₀ : ‖Q.coeff u₀‖ = 1) :
    ∃ x : σ → K, (∀ i, ‖x i‖ ≤ 1) ∧ ‖MvPolynomial.eval x Q‖ = 1 := by
  classical
  -- `Q` is a polynomial `Q'` over the integers
  obtain ⟨Q', hQ'⟩ : Q ∈ Set.range (MvPolynomial.map (integers K).subtype) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => by
      obtain ⟨u, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
      exact ⟨⟨_, mem_integers.2 (hQ u)⟩, rfl⟩
  have hcoeff : ∀ u, ((Q'.coeff u : integers K) : K) = Q.coeff u := fun u => by
    rw [← hQ', MvPolynomial.coeff_map]
    rfl
  -- the reduction of `Q'` is a nonzero polynomial over the infinite residue field
  have hne : MvPolynomial.map (residue (integers K)) Q' ≠ 0 := fun h0 => by
    have h : (MvPolynomial.map (residue (integers K)) Q').coeff u₀ = 0 := by
      simp [h0]
    rw [MvPolynomial.coeff_map, residue_eq_zero_iff_norm_lt_one, hcoeff, hu₀] at h
    exact lt_irrefl _ h
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y (MvPolynomial.map (residue (integers K)) Q') ≠ 0 := by
    by_contra! h
    exact hne (MvPolynomial.funext fun y => by rw [h y, map_zero])
  choose x hx using fun i => residue_surjective (y i)
  refine ⟨fun i => x i, fun i => mem_integers.1 (x i).2, ?_⟩
  -- the value of `Q` at the lift is an integer whose residue is the value of the reduction at `y`
  have hval : ((MvPolynomial.eval x Q' : integers K) : K) =
      MvPolynomial.eval (fun i => (x i : K)) Q := by
    rw [← hQ', MvPolynomial.eval_map]
    exact MvPolynomial.eval₂_comp_left (integers K).subtype (RingHom.id _) x Q'
  have hres : residue (integers K) (MvPolynomial.eval x Q') =
      MvPolynomial.eval y (MvPolynomial.map (residue (integers K)) Q') := by
    rw [MvPolynomial.eval_map, ← funext hx]
    exact MvPolynomial.eval₂_comp_left _ (RingHom.id _) x Q'
  rw [← hval]
  rw [← hres] at hy
  exact le_antisymm (mem_integers.1 (MvPolynomial.eval x Q').2)
    (not_lt.1 fun h => hy ((residue_eq_zero_iff_norm_lt_one _).2 h))

end Singularity.NormField

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3DistanceBound

/-!
# The group of weighted elements

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B3 of the proof tree. It proves Lemma 3.52.8 (weights), parts 2 and 3, of Volume 9 of the handbook in the form of the handbook. Part 1 and a form of part 2 are `T3DistanceBound.IsWeighted.mul` and `T3DistanceBound.IsWeighted.inv` (#889).

## Main results

* `Singularity.T3WeightGroup.valuation_coeff_inv_mul_le`: Lemma 3.52.8, part 2. Let `S` be a power series over a valued field `K` with `s_0 ≠ 0` and `μ (s_α) * Π_i ε_i ^ α_i ≤ μ (s_0)` for each `α`. Then `μ (t_α) * Π_i ε_i ^ α_i ≤ μ (s_0)⁻¹` for the coefficients `t_α` of `S⁻¹`. In additive notation this is `‖S⁻¹‖ ≥ -μ(s_0)`.
* `Singularity.T3WeightGroup.weightedSubgroup`: Lemma 3.52.8, part 3. Let `T_K : K → K[[Z]]` be a ring homomorphism with `T_K(g) ≡ g` modulo `(Z)`. The elements `g ∈ Kˣ` with `μ (T_K(g)_α) * Π_i ε_i ^ α_i ≤ μ (g)` for each `α` form a subgroup of `Kˣ`.
* `Singularity.T3WeightGroup.mem_weightedSubgroup_iff`: the condition for the subgroup, coefficient by coefficient.

## The proof

The weights are written in multiplicative notation: `ε_i = e ^ (-c_i)`, and the valuation `μ` has values in `ℝ≥0`. Part 2 is `IsWeighted.inv`, read with `(S⁻¹)_0 = s_0⁻¹`. For part 3, `T_K(1) = 1` is weighted. The product `T_K(g g') = T_K(g) T_K(g')` is weighted by part 1. The series `T_K(g⁻¹)` is the inverse of `T_K(g)`, because their product is `T_K(1) = 1`, so it is weighted by part 2. The constant term of `T_K(g)` is `g`, so the condition is the inequality `μ (T_K(g)_α) * Π_i ε_i ^ α_i ≤ μ (g)` of the handbook.

## The scope

* The lemma is elementary. The handbook uses part 3 in the proofs of Lemmas 3.52.9 and 3.52.11. In Lean the proof of Lemma 3.52.10 (`T3DistanceBound.isAnalyticBound_of_distance`) uses parts 1 and 2 on quotients of polynomials directly.
* The norm `‖S‖` of the handbook can be `-∞`. Here only the inequalities `‖S‖ ≥ μ(s_0)` are used, so the norm itself is not defined.
* Theorem 3.52.6 (the perturbation of generators) is not proved here. It stays the named hypothesis `T3QuotedInputs.PerturbationOfGenerators`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 3.52: Lemma 3.52.8 and its use in Lemmas 3.52.9, 3.52.10 and 3.52.11.
-/

open scoped NNReal

namespace Singularity

namespace T3WeightGroup

open T3DistanceBound

variable {σ K : Type*} [Fintype σ] [Field K] (μ : Valuation K ℝ≥0) (ε : σ → ℝ≥0)

/-- **The constant series `1` is weighted.** -/
theorem isWeighted_one : IsWeighted μ ε (1 : MvPowerSeries σ K) := by
  classical
  intro α
  rw [MvPowerSeries.coeff_one, map_one]
  split_ifs with h
  · subst h
    simp
  · simp

variable {μ ε}

/-- **The inverse of a weighted series** (Volume 9, Lemma 3.52.8, part 2, of the handbook). Let `S` have the constant term `s_0 ≠ 0`, and let `μ (s_α) * Π_i ε_i ^ α_i ≤ μ (s_0)` for each `α`. Then each coefficient `t_α` of `S⁻¹` satisfies `μ (t_α) * Π_i ε_i ^ α_i ≤ μ (s_0)⁻¹`. In the additive notation of the handbook, `‖S‖ ≥ μ(s_0)` gives `‖S⁻¹‖ ≥ -μ(s_0)`. -/
theorem valuation_coeff_inv_mul_le {S : MvPowerSeries σ K}
    (h0 : MvPowerSeries.constantCoeff S ≠ 0)
    (h : ∀ α : σ →₀ ℕ, μ (MvPowerSeries.coeff α S) * ∏ i, ε i ^ α i ≤
      μ (MvPowerSeries.constantCoeff S)) (α : σ →₀ ℕ) :
    μ (MvPowerSeries.coeff α S⁻¹) * ∏ i, ε i ^ α i ≤ (μ (MvPowerSeries.constantCoeff S))⁻¹ := by
  have h1 := IsWeighted.inv (μ := μ) (ε := ε) h h0 α
  rwa [MvPowerSeries.constantCoeff_inv, map_inv₀] at h1

variable (T : K →+* MvPowerSeries σ K) (hT : ∀ g, MvPowerSeries.constantCoeff (T g) = g)

omit [Fintype σ] in
include hT in
/-- The series `T_K(g⁻¹)` is the inverse of `T_K(g)`. -/
theorem apply_inv_eq (g : K) : T g⁻¹ = (T g)⁻¹ := by
  rcases eq_or_ne g 0 with hg | hg
  · rw [hg, inv_zero, map_zero, MvPowerSeries.inv_eq_zero.2 (by rw [map_zero])]
  have hc : MvPowerSeries.constantCoeff (T g) ≠ 0 := by rwa [hT]
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one hc, ← map_mul, inv_mul_cancel₀ hg, map_one]

variable (μ ε)

/-- **The group of weighted elements** (Volume 9, Lemma 3.52.8, part 3, of the handbook). Let `T_K : K → K[[Z]]` be a ring homomorphism with `T_K(g) ≡ g` modulo `(Z)`. The units `g` of `K` such that `T_K(g)` is weighted form a subgroup of `Kˣ`. By `mem_weightedSubgroup_iff`, the condition is `μ (T_K(g)_α) * Π_i ε_i ^ α_i ≤ μ (g)` for each `α`, that is, `‖T_K(g)‖ ≥ μ(g)` in the additive notation of the handbook. -/
def weightedSubgroup : Subgroup Kˣ where
  carrier := {g | IsWeighted μ ε (T g)}
  one_mem' := by
    show IsWeighted μ ε (T ((1 : Kˣ) : K))
    rw [Units.val_one, map_one]
    exact isWeighted_one μ ε
  mul_mem' := by
    intro a b ha hb
    show IsWeighted μ ε (T ((a * b : Kˣ) : K))
    rw [Units.val_mul, map_mul]
    exact IsWeighted.mul ha hb
  inv_mem' := by
    intro a ha
    show IsWeighted μ ε (T ((a⁻¹ : Kˣ) : K))
    have hc : MvPowerSeries.constantCoeff (T a) ≠ 0 := by rw [hT]; exact a.ne_zero
    rw [Units.val_inv_eq_inv_val, apply_inv_eq T hT]
    exact IsWeighted.inv ha hc

/-- **The condition of the group of weighted elements**, coefficient by coefficient. A unit `g` lies in `weightedSubgroup` if and only if `μ (T_K(g)_α) * Π_i ε_i ^ α_i ≤ μ (g)` for each `α`. -/
theorem mem_weightedSubgroup_iff (g : Kˣ) :
    g ∈ weightedSubgroup μ ε T hT ↔
      ∀ α : σ →₀ ℕ, μ (MvPowerSeries.coeff α (T g)) * ∏ i, ε i ^ α i ≤ μ (g : K) := by
  show IsWeighted μ ε (T g) ↔ _
  unfold IsWeighted
  rw [hT]

include hT in
/-- **The bound from above** (Volume 9, the proof of Lemma 3.52.8, part 3, of the handbook). The coefficient of `Z ^ 0` in `T_K(g)` is `g`, so `‖T_K(g)‖ ≤ μ(g)` in the additive notation. Here: some coefficient of `T_K(g)` has the value `μ (g)` with the weight `1`. -/
theorem valuation_coeff_zero (g : K) :
    μ (MvPowerSeries.coeff 0 (T g)) * ∏ i, ε i ^ (0 : σ →₀ ℕ) i = μ g := by
  simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hT]

end T3WeightGroup

end Singularity

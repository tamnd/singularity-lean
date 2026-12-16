/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Monomials of a `p`-basis

For the proof of Statement F (issue #1434). A `p`-basis `τ_1, …, τ_n` of a field `K` of
characteristic `p` spans `K` over `K^p` by the monomials `τ^I = ∏_i τ_i ^ I_i` with exponents
`0 ≤ I_i < p`. This file names these monomials for an arbitrary bound `N` on the exponents and
records how they behave under multiplicative maps and norms.

## Main definitions

* `Singularity.PBasis.basisMonomial τ I`: the product `∏_i τ_i ^ I_i`, for `I : σ → Fin N`.

## Main results

* `Singularity.PBasis.map_basisMonomial`: a multiplicative map sends `τ^I` to the monomial of
  the images.
* `Singularity.PBasis.norm_basisMonomial`: in a normed field, `‖τ^I‖ = ∏_i ‖τ_i‖ ^ I_i`.
* `Singularity.PBasis.norm_basisMonomial_le_one`: if every `‖τ_i‖ ≤ 1`, then `‖τ^I‖ ≤ 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.PBasis

variable {σ R S K : Type*} [Fintype σ] {N : ℕ}

/-- The monomial `τ^I = ∏_i τ_i ^ I_i` of a family `τ`, with exponents `I_i < N`. -/
def basisMonomial [CommMonoid R] (τ : σ → R) (I : σ → Fin N) : R :=
  ∏ i, τ i ^ (I i : ℕ)

/-- A multiplicative map sends `τ^I` to the monomial of the images of the `τ_i`. -/
theorem map_basisMonomial [CommMonoid R] [CommMonoid S] {F : Type*} [FunLike F R S]
    [MonoidHomClass F R S] (f : F) (τ : σ → R) (I : σ → Fin N) :
    f (basisMonomial τ I) = basisMonomial (fun i => f (τ i)) I := by
  simp only [basisMonomial, map_prod, map_pow]

/-- In a normed field the norm of `τ^I` is `∏_i ‖τ_i‖ ^ I_i`. -/
theorem norm_basisMonomial [NormedField K] (τ : σ → K) (I : σ → Fin N) :
    ‖basisMonomial τ I‖ = ∏ i, ‖τ i‖ ^ (I i : ℕ) := by
  simp only [basisMonomial, norm_prod, norm_pow]

/-- If every `τ_i` has norm at most `1`, so has `τ^I`. -/
theorem norm_basisMonomial_le_one [NormedField K] {τ : σ → K} (hτ : ∀ i, ‖τ i‖ ≤ 1)
    (I : σ → Fin N) : ‖basisMonomial τ I‖ ≤ 1 := by
  rw [norm_basisMonomial]
  exact Finset.prod_le_one₀ (fun i _ => by positivity) fun i _ =>
    pow_le_one₀ (norm_nonneg _) (hτ i)

end Singularity.PBasis

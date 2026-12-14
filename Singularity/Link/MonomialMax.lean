/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Singularity.Link.Monomial

/-!
# Maximality of monomial points: Proposition 7.2.5

Proposition 7.2.5 of Volume 10. Let `z_1, ..., z_d` be elements of a commutative ring `R`, let
`α ∈ ℝ^d`, and let `|·|_w` be a bounded ultrametric multiplicative seminorm on `R` with
`|z_i|_w ≤ e^{-α_i}` for every `i`. Then `|f|_w ≤ |f|_α` for every `f ∈ R`, where `|·|_α` is the
monomial seminorm of Definition 7.2.1 (`Singularity.monomialNorm`) computed with the ideals
`I_t^R ⊆ R`.

The proof is that of the book. A monomial `z^β` has `|z^β|_w ≤ e^{-⟨α, β⟩}`, and the coefficients
have value at most `1`, so the ultrametric inequality gives `|f|_w ≤ e^{-t}` for every `f ∈ I_t^R`
(`Singularity.apply_le_exp_of_mem_monomialIdeal`). Taking the infimum over `t` gives
`|f|_w ≤ |f|_α` (`Singularity.apply_le_monomialNorm`).

When every `α_i` is positive, the ring `S = R_{𝔭_α}` of the book is `R` itself, and this is the
statement of the book. When some `α_i` vanish, the book computes `|f|_α` with the ideals `I_t` of
`S` and uses `I_t ∩ R = I_t^R` from Theorem 7.2.3(1); that form is
`Singularity.apply_le_monomialNorm_algebraMap` in `Singularity.Link.MonomialUnique`.
-/

open scoped NNReal

namespace Singularity

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- A monomial `z^β` has value at most `e^{-⟨α, β⟩}` at a multiplicative seminorm with
`|z_i| ≤ e^{-α_i}` for every `i`. -/
theorem apply_prod_pow_le (v : MulRingSeminorm R) {z : ι → R} {α : ι → ℝ}
    (hz : ∀ i, v (z i) ≤ Real.exp (-α i)) (β : ι → ℕ) :
    v (∏ i, z i ^ β i) ≤ Real.exp (-exponentWeight α β) := by
  calc v (∏ i, z i ^ β i) = ∏ i, v (z i) ^ β i := by simp only [map_prod, map_pow]
    _ ≤ ∏ i, Real.exp (-α i) ^ β i :=
      Finset.prod_le_prod₀ (fun i _ => pow_nonneg (apply_nonneg v _) _)
        fun i _ => pow_le_pow_left₀ (apply_nonneg v _) (hz i) _
    _ = Real.exp (-exponentWeight α β) := by
      rw [exponentWeight, ← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Real.exp_nat_mul]
      congr 1
      ring

/-- A bounded ultrametric multiplicative seminorm with `|z_i| ≤ e^{-α_i}` for every `i` has
`|f| ≤ e^{-t}` for every `f` in the ideal `I_t` of Definition 7.2.1 of Volume 10. -/
theorem apply_le_exp_of_mem_monomialIdeal (v : MulRingSeminorm R) (hna : IsNonarchimedean v)
    (hb : ∀ f, v f ≤ 1) {z : ι → R} {α : ι → ℝ} (hz : ∀ i, v (z i) ≤ Real.exp (-α i)) {t : ℝ}
    {f : R} (hf : f ∈ monomialIdeal z α t) : v f ≤ Real.exp (-t) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, hβ, rfl⟩ := hx
    exact (apply_prod_pow_le v hz β).trans (Real.exp_le_exp.2 (neg_le_neg hβ))
  | zero =>
    rw [map_zero]
    exact (Real.exp_pos _).le
  | add x y _ _ hx hy => exact (hna x y).trans (max_le hx hy)
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg v x) (hb a)).trans hx

/-- Every element lies in the ideal `I_0` of Definition 7.2.1 of Volume 10. -/
theorem mem_monomialIdeal_zero (z : ι → R) (α : ι → ℝ) (f : R) : f ∈ monomialIdeal z α 0 := by
  have h1 : (1 : R) ∈ monomialIdeal z α 0 :=
    Ideal.subset_span ⟨0, by simp [exponentWeight], by simp⟩
  simpa using Ideal.mul_mem_left _ f h1

/-- **Proposition 7.2.5** of Volume 10 (maximality of monomial points): a bounded ultrametric
multiplicative seminorm `|·|_w` with `|z_i|_w ≤ e^{-α_i}` for every `i` has `|f|_w ≤ |f|_α` for
every `f`. Here `|f|_α` is computed with the ideals `I_t^R` of the ring itself. -/
theorem apply_le_monomialNorm (v : MulRingSeminorm R) (hna : IsNonarchimedean v)
    (hb : ∀ f, v f ≤ 1) {z : ι → R} {α : ι → ℝ} (hz : ∀ i, v (z i) ≤ Real.exp (-α i)) (f : R) :
    v f ≤ monomialNorm z α f := by
  have : Nonempty {t : ℝ≥0 // f ∈ monomialIdeal z α t} :=
    ⟨⟨0, by simpa using mem_monomialIdeal_zero z α f⟩⟩
  exact le_ciInf fun t => apply_le_exp_of_mem_monomialIdeal v hna hb hz t.2

end Singularity

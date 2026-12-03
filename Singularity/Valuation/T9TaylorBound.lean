/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Kaplansky

/-!
# The Taylor bound of transcendental type

This file is Level 2 of the Lean work on Target T9 (milestone S13, issue #677). It proves the Taylor bound of transcendental type (Volume 9, Lemma 3.58.6 of the handbook). These are the boxes C1 to C3 of the proof tree of #677.

Let `E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `t ∈ F` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type (`Singularity.IsTranscendentalPseudoLimit W c t`). Let `Z` be a finite set of nonzero polynomials over `E`. The lemma gives an index `ρ₀` such that for `ρ₀ ≤ ρ < σ`, with the center `c σ`, the scale `μ = c σ - c ρ` and the new parameter `t' = (t - c σ) / μ`, the constant term of the Taylor expansion of each `g ∈ Z` in `t'` has the strictly smallest additive value.

The valuations are multiplicative, as in the other files of the repository. Write `v = W.valuation` and `g_i` for the `i`-th Hasse derivative `hasseDeriv i g`. The values are taken in `F`, through `algebraMap E F`. The value `v(t') < 1` is `ν(t') > 0` in additive notation.

## Main definitions

* `Singularity.T9TaylorBound.IsTaylorCenter W t Z c μ`: the center `c` and the scale `μ` satisfy the conclusions of Lemma 3.58.6 for the set `Z`, with `t' = (t - c) / μ`.

## Main results

* `Singularity.T9TaylorBound.aeval_eq_sum_mul_pow`: the Taylor formula in `t'`, `g(t) = ∑ i, (g_i(c) μ^i) t'^i` (Lemma 3.58.6, part 2).
* `Singularity.T9TaylorBound.transcendental_div` and `Singularity.T9TaylorBound.adjoin_div_eq`: if `t` is transcendental over `E`, then `t'` is transcendental over `E`, and `E(t') = E(t)` (C3).
* `Singularity.T9TaylorBound.exists_taylorBound` (C1 and C2): for a finite set `Z` of nonzero polynomials there is `ρ₀` such that `IsTaylorCenter W t Z (c σ) (c σ - c ρ)` holds for all `ρ₀ ≤ ρ < σ`.
* `Singularity.T9TaylorBound.exists_isTaylorCenter`: the same with the indices hidden. There are `c₀, μ ∈ E` with `IsTaylorCenter W t Z c₀ μ`.
* `Singularity.T9TaylorBound.IsTaylorCenter.valuation_comap_term_lt`: part 3 for the restriction `W.comap (algebraMap E F)` of the valuation to `E`.

## The proof

The proof is the proof of the handbook. For each `g ∈ Z`, Kaplansky's lemma (`Singularity.T9Kaplansky.exists_valuation_aeval_hasseDeriv_mul_lt`) gives an index `N_g` such that for `n ≥ N_g` the values `v(g_j(c n))` are the values `v(g_j(t))`, and `v(g_i(t)) * v(t - c n) ^ i < v(g(t))` for each `i ≥ 1`. The index `ρ₀` is a common bound for the finitely many `N_g`. Let `ρ₀ ≤ ρ < σ`.

1. `v(t - c σ) < v(t - c ρ) = v(μ)`, so `v(t') < 1`.
2. This is the Taylor formula at `c σ`, with `t - c σ = μ t'`.
3. `v(g(c σ)) = v(g(t)) ≠ 0`, so `g(c σ) ≠ 0`. For `i ≥ 1`, `v(g_i(c σ) μ^i) = v(g_i(t)) * v(t - c ρ) ^ i < v(g(t)) = v(g(c σ))`.

The last claims hold because `t ↦ t'` is an affine change of the variable over `E`.

## References

* The handbook, Volume 9, Section 3.58 (the step of transcendental type), Lemma 3.58.6, and Lemma 3.58.3 for the input.
-/

open Finset Polynomial

namespace Singularity

namespace T9TaylorBound

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- **The Taylor formula in the new parameter** (Lemma 3.58.6, part 2). Let `c, μ ∈ E` with `μ ≠ 0`, and put `t' = (t - c) / μ`. Then `g(t) = ∑_{0 ≤ i ≤ deg g} (g_i(c) μ^i) t'^i`. -/
theorem aeval_eq_sum_mul_pow (g : E[X]) (t : F) (c : E) {μ : E} (hμ : μ ≠ 0) :
    aeval t g = ∑ i ∈ range (g.natDegree + 1),
      algebraMap E F ((hasseDeriv i g).eval c * μ ^ i) *
        ((t - algebraMap E F c) / algebraMap E F μ) ^ i := by
  have hμ' : algebraMap E F μ ≠ 0 := (_root_.map_ne_zero (algebraMap E F)).mpr hμ
  rw [T9Kaplansky.aeval_eq_sum_hasseDeriv g (algebraMap E F c) t]
  refine sum_congr rfl fun i _ => ?_
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, map_mul, map_pow, div_pow, mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero i hμ')]

/-- **The new parameter is transcendental** (C3). If `t` is transcendental over `E` and `μ ≠ 0`, then `(t - c) / μ` is transcendental over `E`. -/
theorem transcendental_div {t : F} (ht : Transcendental E t) (c : E) {μ : E} (hμ : μ ≠ 0) :
    Transcendental E ((t - algebraMap E F c) / algebraMap E F μ) := by
  have hμ' : μ⁻¹ ≠ 0 := inv_ne_zero hμ
  have h := ht.aeval (C μ⁻¹ * X + C (-(μ⁻¹ * c))) (by rw [natDegree_linear hμ']; omega)
    (by rw [leadingCoeff_linear hμ']; exact mem_nonZeroDivisors_of_ne_zero hμ')
  convert h using 1
  simp only [map_add, map_mul, aeval_C, aeval_X, map_neg, map_inv₀]
  ring

/-- **The new parameter generates the same field** (C3). If `μ ≠ 0`, then `E((t - c) / μ) = E(t)`. -/
theorem adjoin_div_eq (t : F) (c : E) {μ : E} (hμ : μ ≠ 0) :
    IntermediateField.adjoin E {(t - algebraMap E F c) / algebraMap E F μ} =
      IntermediateField.adjoin E {t} := by
  have hμ' : algebraMap E F μ ≠ 0 := (_root_.map_ne_zero (algebraMap E F)).mpr hμ
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact div_mem (sub_mem (IntermediateField.mem_adjoin_simple_self E t)
      (IntermediateField.algebraMap_mem _ c)) (IntermediateField.algebraMap_mem _ μ)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have ht : t = algebraMap E F μ * ((t - algebraMap E F c) / algebraMap E F μ) +
        algebraMap E F c := by
      rw [mul_div_cancel₀ _ hμ', sub_add_cancel]
    have hmem : algebraMap E F μ * ((t - algebraMap E F c) / algebraMap E F μ) +
        algebraMap E F c ∈ IntermediateField.adjoin E {(t - algebraMap E F c) / algebraMap E F μ} :=
      add_mem (mul_mem (IntermediateField.algebraMap_mem _ μ)
        (IntermediateField.mem_adjoin_simple_self E _)) (IntermediateField.algebraMap_mem _ c)
    rwa [← ht] at hmem

/-- **A center and a scale for the Taylor bound** (Lemma 3.58.6). The elements `c, μ ∈ E` satisfy the conclusions of Lemma 3.58.6 for the finite set `Z` of polynomials over `E`. Put `t' = (t - c) / μ`. Then:
* `μ ≠ 0`;
* `v(t') < 1`, that is, `ν(t') > 0` in additive notation (part 1);
* `g(t) = ∑_i (g_i(c) μ^i) t'^i` for each polynomial `g` (part 2);
* for each `g ∈ Z`: `g(c) ≠ 0`, `v(g(c)) = v(g(t))`, and `v(g_i(c) μ^i) < v(g(c))` for each `i ≥ 1`, that is, `ν(g_i(c) μ^i) > ν(g(c))` in additive notation (part 3). For `g_i = 0` the last inequality is clear;
* `t'` is transcendental over `E`, and `E(t') = E(t)`. -/
structure IsTaylorCenter (W : ValuationSubring F) (t : F) (Z : Finset E[X]) (c μ : E) : Prop where
  /-- The scale is not `0`. -/
  ne_zero : μ ≠ 0
  /-- Part 1: `v(t') < 1`. -/
  valuation_lt_one : W.valuation ((t - algebraMap E F c) / algebraMap E F μ) < 1
  /-- Part 2: the Taylor formula in `t'`. -/
  aeval_eq_sum : ∀ g : E[X], aeval t g = ∑ i ∈ range (g.natDegree + 1),
    algebraMap E F ((hasseDeriv i g).eval c * μ ^ i) *
      ((t - algebraMap E F c) / algebraMap E F μ) ^ i
  /-- Part 3: the constant term is not `0`. -/
  eval_ne_zero : ∀ g ∈ Z, g.eval c ≠ 0
  /-- Part 3: the constant term has the value of `g(t)`. -/
  valuation_eval_eq : ∀ g ∈ Z, W.valuation (algebraMap E F (g.eval c)) = W.valuation (aeval t g)
  /-- Part 3: the constant term has the strictly smallest additive value. -/
  valuation_term_lt : ∀ g ∈ Z, ∀ i, 1 ≤ i →
    W.valuation (algebraMap E F ((hasseDeriv i g).eval c * μ ^ i)) <
      W.valuation (algebraMap E F (g.eval c))
  /-- The new parameter is transcendental over `E`. -/
  transcendental : Transcendental E ((t - algebraMap E F c) / algebraMap E F μ)
  /-- The new parameter generates `E(t)`. -/
  adjoin_eq : IntermediateField.adjoin E {(t - algebraMap E F c) / algebraMap E F μ} =
    IntermediateField.adjoin E {t}

namespace IsTaylorCenter

variable {W : ValuationSubring F} {t : F} {Z Z' : Finset E[X]} {c μ : E}

/-- A center for `Z` is a center for each subset of `Z`. -/
theorem mono (h : IsTaylorCenter W t Z c μ) (hZ : Z' ⊆ Z) : IsTaylorCenter W t Z' c μ where
  ne_zero := h.ne_zero
  valuation_lt_one := h.valuation_lt_one
  aeval_eq_sum := h.aeval_eq_sum
  eval_ne_zero g hg := h.eval_ne_zero g (hZ hg)
  valuation_eval_eq g hg := h.valuation_eval_eq g (hZ hg)
  valuation_term_lt g hg := h.valuation_term_lt g (hZ hg)
  transcendental := h.transcendental
  adjoin_eq := h.adjoin_eq

/-- For `g ∈ Z`, the value `v(g(t))` is not `0`. -/
theorem valuation_aeval_ne_zero (h : IsTaylorCenter W t Z c μ) {g : E[X]} (hg : g ∈ Z) :
    W.valuation (aeval t g) ≠ 0 := by
  rw [← h.valuation_eval_eq g hg, Ne, Valuation.zero_iff,
    map_eq_zero_iff _ (algebraMap E F).injective]
  exact h.eval_ne_zero g hg

/-- **Part 3 for the restriction of the valuation to `E`.** For `g ∈ Z` and `i ≥ 1`, the value of `g_i(c) μ^i` is less than the value of `g(c)` for the valuation subring `W.comap (algebraMap E F)` of `E`. -/
theorem valuation_comap_term_lt (h : IsTaylorCenter W t Z c μ) {g : E[X]} (hg : g ∈ Z) {i : ℕ}
    (hi : 1 ≤ i) :
    (W.comap (algebraMap E F)).valuation ((hasseDeriv i g).eval c * μ ^ i) <
      (W.comap (algebraMap E F)).valuation (g.eval c) := by
  have hequiv : ((W.comap (algebraMap E F)).valuation).IsEquiv
      (W.valuation.comap (algebraMap E F)) :=
    Valuation.isEquiv_of_val_le_one fun x => by
      rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]
  rw [hequiv.lt_iff_lt, Valuation.comap_apply, Valuation.comap_apply]
  exact h.valuation_term_lt g hg i hi

end IsTaylorCenter

variable {W : ValuationSubring F} {c : ℕ → E} {t : F}

/-- **The Taylor bound of transcendental type** (Lemma 3.58.6, boxes C1 and C2). Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, and let `Z` be a finite set of nonzero polynomials over `E`. There is `ρ₀` such that for all `ρ₀ ≤ ρ < σ` the center `c σ` and the scale `c σ - c ρ` satisfy the conclusions of Lemma 3.58.6 for `Z` (`IsTaylorCenter`). -/
theorem exists_taylorBound (h : IsTranscendentalPseudoLimit W c t) (Z : Finset E[X])
    (hZ : ∀ g ∈ Z, g ≠ 0) :
    ∃ ρ₀, ∀ ρ σ, ρ₀ ≤ ρ → ρ < σ → IsTaylorCenter W t Z (c σ) (c σ - c ρ) := by
  have hev : ∀ᶠ n in Filter.atTop, ∀ g ∈ Z,
      (∀ j, W.valuation (algebraMap E F ((hasseDeriv j g).eval (c n))) =
        W.valuation (aeval t (hasseDeriv j g))) ∧
      ∀ i, 1 ≤ i → W.valuation (aeval t (hasseDeriv i g)) *
        W.valuation (t - algebraMap E F (c n)) ^ i < W.valuation (aeval t g) := by
    rw [Filter.eventually_all_finset]
    exact fun g hg => Filter.eventually_atTop.mpr
      (T9Kaplansky.exists_valuation_aeval_hasseDeriv_mul_lt h (hZ g hg))
  obtain ⟨ρ₀, hρ₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨ρ₀, fun ρ σ hρ hρσ => ?_⟩
  have hμv : W.valuation (algebraMap E F (c σ - c ρ)) = W.valuation (t - algebraMap E F (c ρ)) :=
    T9Kaplansky.valuation_sub_eq h hρσ
  have hμ : c σ - c ρ ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hμv
    exact h.valuation_sub_ne_zero (c ρ) hμv.symm
  -- The value of `g(c σ)` for `g ∈ Z`.
  have heval : ∀ g ∈ Z, W.valuation (algebraMap E F (g.eval (c σ))) = W.valuation (aeval t g) :=
    fun g hg => by
      have h0 := (hρ₀ σ (by omega) g hg).1 0
      rwa [hasseDeriv_zero'] at h0
  refine ⟨hμ, ?_, fun g => aeval_eq_sum_mul_pow g t (c σ) hμ, fun g hg h0 => ?_, heval,
    fun g hg i hi => ?_, transcendental_div h.transcendental (c σ) hμ, adjoin_div_eq t (c σ) hμ⟩
  · -- Part 1.
    have hpos : 0 < W.valuation (algebraMap E F (c σ - c ρ)) := by
      rw [hμv]; exact zero_lt_iff.mpr (h.valuation_sub_ne_zero (c ρ))
    rw [map_div₀, div_lt_one₀ hpos, hμv]
    exact h.strictAnti hρσ
  · -- Part 3: `g(c σ) ≠ 0`.
    have := heval g hg
    rw [h0, map_zero, map_zero] at this
    exact h.valuation_aeval_ne_zero (hZ g hg) this.symm
  · -- Part 3: the strict inequality.
    rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow, hμv,
      (hρ₀ σ (by omega) g hg).1 i, heval g hg]
    exact (hρ₀ ρ hρ g hg).2 i hi

/-- **The Taylor bound with the indices hidden.** Let `t` be a limit of a pseudo Cauchy sequence `c` in `E` of transcendental type, and let `Z` be a finite set of nonzero polynomials over `E`. There are a center `c₀ ∈ E` and a scale `μ ∈ E` with `IsTaylorCenter W t Z c₀ μ`. -/
theorem exists_isTaylorCenter (h : IsTranscendentalPseudoLimit W c t) (Z : Finset E[X])
    (hZ : ∀ g ∈ Z, g ≠ 0) : ∃ c₀ μ : E, IsTaylorCenter W t Z c₀ μ := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_taylorBound h Z hZ
  exact ⟨_, _, hρ₀ ρ₀ (ρ₀ + 1) le_rfl (Nat.lt_succ_self ρ₀)⟩

end T9TaylorBound

end Singularity

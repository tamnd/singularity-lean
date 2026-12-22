/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.IntegralPoly

/-!
# Newton approximation of a simple root by a power span

For the distance reduction for additive systems (item F33 of the plan for the proof of Statement F,
track T-D, step D2), let `θ` be a simple root of an integral monic polynomial `g` over a subfield
`E` of a valued field `P`: `g(θ) = 0` and `|g'(θ)| = 1`. Let `|θ| ≤ 1`, and let `r > 0` be such that
the powers `1, θ, ..., θ^(r - 1)` are orthonormal over `E`, while some integral monic `g₀` of degree
`r` over `E` has `|g₀(θ)| < 1`. Then for every polynomial `f` over `E` and every `ε > 0` there is a
polynomial `ρ` over `E` of degree less than `r` with `|f(θ) - ρ(θ)| < ε`.

The proof is a Newton iteration on integral monic polynomials of degree `r`. First, `y = g'(θ)` is
integral over the integral elements of `E`, so it satisfies an integral monic relation, and one of
least degree gives an integral `U` with `|y U(y) - 1| < 1`; put `W = U ∘ g'`. Given `g₁` integral
monic of degree `r` with `|g₁(θ)| = δ ≤ 1`, divide: `g = g₁ q + ρ`. Then `ρ(θ) = -g₁(θ) q(θ)`, so by
orthonormality the coefficients of `ρ` are at most `δ`, and `ρ = a ρ'` with `|a| ≤ δ` and `ρ'`
integral. Divide `ρ' g₁' W = g₁ q₂ + ρ₂` and put `g₂ = g₁ + a ρ₂`. A direct computation gives
`g₂(θ) = g₁(θ) (1 - g'(θ) W(θ) + (a ρ'' + g₁(θ) q') W - a q₂)(θ)`, so
`|g₂(θ)| ≤ max(|g'(θ) W(θ) - 1|, δ) δ`. Iterating makes `|g₁(θ)|` as small as we like. Finally
`f = a f'` with `f'` integral, and the remainder of `f'` modulo `g₁` gives `ρ`.

The integral polynomials and the approximate inverse are in `Large/IntegralPoly.lean`.

## Main results

* `Singularity.LargeField.exists_monic_valuation_eval_le_newton`: the Newton step.
* `Singularity.LargeField.exists_monic_valuation_eval_lt`: integral monic polynomials of degree `r`
  with arbitrarily small values at `θ`.
* `Singularity.LargeField.exists_natDegree_lt_valuation_eval_sub_lt`: approximation of `f(θ)` by
  the `E`-span of `1, θ, ..., θ^(r - 1)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

variable {E : Subfield P} {θ : P} {r : ℕ}

/-- **The Newton step.** With `θ^0, ..., θ^(r - 1)` orthonormal over `E` and `g(θ) = 0`, an
integral monic `g₁` of degree `r` with `|g₁(θ)| = δ ≤ 1` gives an integral monic `g₂` of degree `r`
with `|g₂(θ)| ≤ max(|g'(θ) W(θ) - 1|, δ) δ`. -/
theorem exists_monic_valuation_eval_le_newton (hθ : w θ ≤ 1) (hr : 0 < r)
    (hon : ∀ f : P[X], f.natDegree < r → (∀ i, f.coeff i ∈ E) → ∀ i, w (f.coeff i) ≤ w (f.eval θ))
    {g W : P[X]} (hgE : ∀ i, g.coeff i ∈ integerSubring w E) (hgθ : g.eval θ = 0)
    (hWE : ∀ i, W.coeff i ∈ integerSubring w E) {g₁ : P[X]} (hg₁ : g₁.Monic) (hg₁r : g₁.natDegree = r)
    (hg₁E : ∀ i, g₁.coeff i ∈ integerSubring w E) (hδ : w (g₁.eval θ) ≤ 1) :
    ∃ g₂ : P[X], g₂.Monic ∧ g₂.natDegree = r ∧ (∀ i, g₂.coeff i ∈ integerSubring w E) ∧
      w (g₂.eval θ) ≤ max (w ((derivative g).eval θ * W.eval θ - 1)) (w (g₁.eval θ)) *
        w (g₁.eval θ) := by
  have hOE : ∀ {x}, x ∈ integerSubring w E → x ∈ E := fun hx => (mem_integerSubring.1 hx).1
  have hev : ∀ {h : P[X]}, (∀ i, h.coeff i ∈ integerSubring w E) → w (h.eval θ) ≤ 1 :=
    fun hh => valuation_eval_le_of_coeff_le hθ fun i => (mem_integerSubring.1 (hh i)).2
  have hg₁1 : g₁ ≠ 1 := fun h => by rw [h, natDegree_one] at hg₁r; omega
  obtain ⟨hq, hρ⟩ := coeff_divByMonic_modByMonic_mem hg₁ hg₁E hgE
  have hdec : g %ₘ g₁ + g₁ * (g /ₘ g₁) = g := modByMonic_add_div g g₁
  have e0 : (g %ₘ g₁).eval θ = -(g₁.eval θ * (g /ₘ g₁).eval θ) := by
    have h := congrArg (eval θ) hdec
    rw [eval_add, eval_mul, hgθ] at h
    linear_combination h
  have hρδ : ∀ i, w ((g %ₘ g₁).coeff i) ≤ w (g₁.eval θ) := fun i =>
    (hon _ (hg₁r ▸ natDegree_modByMonic_lt _ hg₁ hg₁1) (fun j => hOE (hρ j)) i).trans (by
      rw [e0, Valuation.map_neg, map_mul]; exact mul_le_of_le_one_right' (hev hq))
  obtain ⟨a, haE, haδ, ρ', hρ', hρa⟩ := exists_eq_C_mul_of_coeff_mem (w := w) fun i => hOE (hρ i)
  have haδ' : w a ≤ w (g₁.eval θ) := haδ _ hρδ
  have hQ : ∀ i, (ρ' * derivative g₁ * W).coeff i ∈ integerSubring w E :=
    coeff_mul_mem_of_coeff_mem (coeff_mul_mem_of_coeff_mem hρ'
      (coeff_derivative_mem_of_coeff_mem hg₁E)) hWE
  obtain ⟨hq₂, hρ₂⟩ := coeff_divByMonic_modByMonic_mem hg₁ hg₁E hQ
  set Q := ρ' * derivative g₁ * W with hQd
  have hdeg₂ : (C a * (Q %ₘ g₁)).degree < g₁.degree := by
    rw [← smul_eq_C_mul]
    exact (degree_smul_le a _).trans_lt (degree_modByMonic_lt _ hg₁)
  refine ⟨g₁ + C a * (Q %ₘ g₁), hg₁.add_of_left hdeg₂,
    by rw [natDegree_add_eq_left_of_degree_lt hdeg₂, hg₁r], fun i => ?_, ?_⟩
  · rw [coeff_add, coeff_C_mul]
    exact Subring.add_mem _ (hg₁E i) (Subring.mul_mem _
      (mem_integerSubring.2 ⟨haE, haδ'.trans hδ⟩) (hρ₂ i))
  have e1 : a * ρ'.eval θ = -(g₁.eval θ * (g /ₘ g₁).eval θ) := by
    rw [← e0, hρa, eval_mul, eval_C]
  have e2 : Q.eval θ = ρ'.eval θ * (derivative g₁).eval θ * W.eval θ := by
    rw [hQd, eval_mul, eval_mul]
  have e3 : Q.eval θ = (Q %ₘ g₁).eval θ + g₁.eval θ * (Q /ₘ g₁).eval θ := by
    rw [← eval_mul, ← eval_add, modByMonic_add_div]
  have e4 : (derivative g).eval θ = a * (derivative ρ').eval θ +
      (derivative g₁).eval θ * (g /ₘ g₁).eval θ + g₁.eval θ * (derivative (g /ₘ g₁)).eval θ := by
    conv_lhs => rw [← hdec, hρa]
    rw [derivative_add, derivative_C_mul, derivative_mul]
    simp only [eval_add, eval_mul, eval_C]
    ring
  have hid : (g₁ + C a * (Q %ₘ g₁)).eval θ = g₁.eval θ * (-((derivative g).eval θ * W.eval θ - 1) +
      (a * (derivative ρ').eval θ + g₁.eval θ * (derivative (g /ₘ g₁)).eval θ) * W.eval θ -
        a * (Q /ₘ g₁).eval θ) := by
    rw [eval_add, eval_mul, eval_C]
    linear_combination (-a) * e3 + a * e2 + g₁.eval θ * W.eval θ * e4 +
      (derivative g₁).eval θ * W.eval θ * e1
  rw [hid, map_mul, mul_comm (max _ _)]
  refine mul_le_mul_of_nonneg_left ((w.map_sub _ _).trans (max_le ((w.map_add _ _).trans
    (max_le ?_ ?_)) ?_)) zero_le
  · rw [Valuation.map_neg]
    exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    rw [map_mul]
    refine (mul_le_of_le_one_right' (hev hWE)).trans ((w.map_add _ _).trans (max_le ?_ ?_))
    · rw [map_mul]
      exact (mul_le_of_le_one_right' (hev (coeff_derivative_mem_of_coeff_mem hρ'))).trans haδ'
    · rw [map_mul]
      exact mul_le_of_le_one_right' (hev (coeff_derivative_mem_of_coeff_mem hq))
  · refine le_trans ?_ (le_max_right _ _)
    rw [map_mul]
    exact (mul_le_of_le_one_right' (hev hq₂)).trans haδ'

/-- **Newton iteration.** Under the hypotheses of the Newton step, with `|g'(θ) W(θ) - 1| < 1` and
`|g₀(θ)| < 1`, there are integral monic polynomials of degree `r` with arbitrarily small values
at `θ`. -/
theorem exists_monic_valuation_eval_lt (hθ : w θ ≤ 1) (hr : 0 < r)
    (hon : ∀ f : P[X], f.natDegree < r → (∀ i, f.coeff i ∈ E) → ∀ i, w (f.coeff i) ≤ w (f.eval θ))
    {g W : P[X]} (hgE : ∀ i, g.coeff i ∈ integerSubring w E) (hgθ : g.eval θ = 0)
    (hWE : ∀ i, W.coeff i ∈ integerSubring w E) (hl : w ((derivative g).eval θ * W.eval θ - 1) < 1)
    {g₀ : P[X]} (hg₀ : g₀.Monic) (hg₀r : g₀.natDegree = r) (hg₀E : ∀ i, g₀.coeff i ∈ integerSubring w E)
    (hg₀θ : w (g₀.eval θ) < 1) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ g₁ : P[X], g₁.Monic ∧ g₁.natDegree = r ∧ (∀ i, g₁.coeff i ∈ integerSubring w E) ∧
      w (g₁.eval θ) < ε := by
  set μ := max (w ((derivative g).eval θ * W.eval θ - 1)) (w (g₀.eval θ)) with hμd
  have hμ : μ < 1 := max_lt hl hg₀θ
  have hk : ∀ k : ℕ, ∃ g₁ : P[X], g₁.Monic ∧ g₁.natDegree = r ∧
      (∀ i, g₁.coeff i ∈ integerSubring w E) ∧ w (g₁.eval θ) ≤ μ ^ k * w (g₀.eval θ) := by
    intro k
    induction k with
    | zero => exact ⟨g₀, hg₀, hg₀r, hg₀E, by rw [pow_zero, one_mul]⟩
    | succ k ih =>
      obtain ⟨g₁, h1, h2, h3, h4⟩ := ih
      have hδk : w (g₁.eval θ) ≤ w (g₀.eval θ) :=
        h4.trans (mul_le_of_le_one_left' (pow_le_one' hμ.le k))
      obtain ⟨g₂, h5, h6, h7, h8⟩ := exists_monic_valuation_eval_le_newton hθ hr hon hgE hgθ hWE
        h1 h2 h3 (hδk.trans hg₀θ.le)
      refine ⟨g₂, h5, h6, h7, h8.trans ?_⟩
      calc max (w ((derivative g).eval θ * W.eval θ - 1)) (w (g₁.eval θ)) * w (g₁.eval θ)
          ≤ μ * (μ ^ k * w (g₀.eval θ)) := mul_le_mul' (max_le_max le_rfl hδk) h4
        _ = μ ^ (k + 1) * w (g₀.eval θ) := by ring
  rcases eq_or_ne (w (g₀.eval θ)) 0 with h0 | h0
  · exact ⟨g₀, hg₀, hg₀r, hg₀E, h0 ▸ hε⟩
  have h0' : 0 < w (g₀.eval θ) := pos_iff_ne_zero.2 h0
  obtain ⟨k, hk'⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hε h0') hμ
  obtain ⟨g₁, h1, h2, h3, h4⟩ := hk k
  exact ⟨g₁, h1, h2, h3, h4.trans_lt ((lt_div_iff₀ h0').1 hk')⟩

/-- **Approximation by the power span.** Let `θ` be a simple root, `g(θ) = 0` and `|g'(θ)| = 1`,
of an integral monic `g` over `E`, with `|θ| ≤ 1`, `θ^0, ..., θ^(r - 1)` orthonormal over `E`, and
`g₀` integral monic of degree `r > 0` over `E` with `|g₀(θ)| < 1`. Then every `f(θ)`, `f` over `E`,
is within any `ε > 0` of `ρ(θ)` for some `ρ` over `E` of degree less than `r`. -/
theorem exists_natDegree_lt_valuation_eval_sub_lt (hθ : w θ ≤ 1) (hr : 0 < r)
    (hon : ∀ f : P[X], f.natDegree < r → (∀ i, f.coeff i ∈ E) → ∀ i, w (f.coeff i) ≤ w (f.eval θ))
    {g : P[X]} (hg : g.Monic) (hgE : ∀ i, g.coeff i ∈ E ∧ w (g.coeff i) ≤ 1) (hgθ : g.eval θ = 0)
    (hg' : w ((derivative g).eval θ) = 1) {g₀ : P[X]} (hg₀ : g₀.Monic) (hg₀r : g₀.natDegree = r)
    (hg₀E : ∀ i, g₀.coeff i ∈ E ∧ w (g₀.coeff i) ≤ 1) (hg₀θ : w (g₀.eval θ) < 1)
    {f : P[X]} (hf : ∀ i, f.coeff i ∈ E) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ ρ : P[X], ρ.natDegree < r ∧ (∀ i, ρ.coeff i ∈ E) ∧ w (f.eval θ - ρ.eval θ) < ε := by
  have hgO : ∀ i, g.coeff i ∈ integerSubring w E := fun i => mem_integerSubring.2 (hgE i)
  -- an integral approximate inverse `W` of `g'(θ)`
  obtain ⟨F, hFm, hFO, hFy⟩ :=
    exists_monic_eval_eval_eq_zero hg hgO hgθ (coeff_derivative_mem_of_coeff_mem hgO)
  obtain ⟨U, hUO, hU⟩ := exists_valuation_mul_eval_sub_one_lt hg' hFm hFO
    (by rw [hFy, map_zero]; exact zero_lt_one)
  obtain ⟨U₀, rfl⟩ := exists_polynomial_map_subtype_eq hUO
  obtain ⟨D₀, hD₀⟩ := exists_polynomial_map_subtype_eq (coeff_derivative_mem_of_coeff_mem hgO)
  have hWO : ∀ i, ((U₀.comp D₀).map (integerSubring w E).subtype).coeff i ∈ integerSubring w E :=
    fun i => by rw [coeff_map]; exact Subtype.prop _
  have hl : w ((derivative g).eval θ *
      ((U₀.comp D₀).map (integerSubring w E).subtype).eval θ - 1) < 1 := by
    rwa [map_comp, hD₀, eval_comp]
  -- write `f = a f'` and divide `f'` by a monic `g₁` with a small value at `θ`
  obtain ⟨a, haE, -, f', hf', rfl⟩ := exists_eq_C_mul_of_coeff_mem (w := w) hf
  rcases eq_or_ne a 0 with ha | ha
  · refine ⟨0, by rw [natDegree_zero]; exact hr, fun i => by rw [coeff_zero]; exact E.zero_mem, ?_⟩
    rw [ha, C_0, zero_mul, eval_zero, sub_zero, map_zero]
    exact hε
  have hwa : 0 < w a := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha)
  obtain ⟨g₁, h1, h2, h3, h4⟩ := exists_monic_valuation_eval_lt hθ hr hon hgO hgθ hWO hl hg₀ hg₀r
    (fun i => mem_integerSubring.2 (hg₀E i)) hg₀θ (div_pos hε hwa)
  have hg₁1 : g₁ ≠ 1 := fun h => by rw [h, natDegree_one] at h2; omega
  obtain ⟨hq, hρ⟩ := coeff_divByMonic_modByMonic_mem h1 h3 hf'
  refine ⟨C a * (f' %ₘ g₁), (natDegree_C_mul_le _ _).trans_lt
    (h2 ▸ natDegree_modByMonic_lt _ h1 hg₁1), fun i => ?_, ?_⟩
  · rw [coeff_C_mul]
    exact E.mul_mem haE (mem_integerSubring.1 (hρ i)).1
  have e := congrArg (eval θ) (modByMonic_add_div f' g₁)
  rw [eval_add, eval_mul] at e
  have h : (C a * f').eval θ - (C a * (f' %ₘ g₁)).eval θ =
      a * (g₁.eval θ * (f' /ₘ g₁).eval θ) := by
    rw [eval_mul, eval_mul, eval_C]
    linear_combination (-a) * e
  rw [h, map_mul, map_mul]
  calc w a * (w (g₁.eval θ) * w ((f' /ₘ g₁).eval θ)) ≤ w a * w (g₁.eval θ) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right' (valuation_eval_le_of_coeff_le hθ
          fun i => (mem_integerSubring.1 (hq i)).2)) zero_le
    _ < w a * (ε / w a) := mul_lt_mul_of_pos_left h4 hwa
    _ = ε := by rw [mul_div_cancel₀ _ hwa.ne']

end Singularity.LargeField

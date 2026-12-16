/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.NNReal.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Polynomial.Subring
import Mathlib.RingTheory.Valuation.Integers

/-!
# Integral polynomials over a subfield of a valued field

For the distance reduction for additive systems (item F33 of the plan for the proof of Statement F,
track T-D, step D2), the Newton approximation of a simple root works with integral polynomials over
a subfield `E` of a valued field `P`: polynomials whose coefficients lie in `E` and have absolute
value at most `1`. These coefficients form a subring, and polynomials with coefficients in a
subring are closed under products, derivatives and division by monic polynomials. A polynomial over
`E` is a constant times an integral one, the constant no larger than the coefficients.

If `|y| = 1` and some integral monic polynomial over `E` is small at `y`, take one of least degree,
`F = X T + c`. Then `|c| = 1`: otherwise `|T(y)| < 1` for the monic `T` of lower degree. So
`U = -T / c` is integral and `y U(y) - 1 = -F(y) / c` is small.

## Main definitions

* `Singularity.LargeField.integerSubring`: the elements of `E` of absolute value at most `1`.

## Main results

* `Singularity.LargeField.coeff_divByMonic_modByMonic_mem`: division by a monic polynomial keeps
  coefficients in a subring.
* `Singularity.LargeField.exists_monic_eval_eval_eq_zero`: values of polynomials at a root of a
  monic polynomial satisfy monic relations.
* `Singularity.LargeField.exists_eq_C_mul_of_coeff_mem`: a polynomial over `E` is a constant times
  an integral polynomial.
* `Singularity.LargeField.exists_valuation_mul_eval_sub_one_lt`: integral approximate inverses
  from monic relations.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

namespace Singularity.LargeField

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- The elements of a subfield `E` of absolute value at most `1`. -/
noncomputable def integerSubring (E : Subfield P) : Subring P := E.toSubring ⊓ w.integer

variable {w}

theorem mem_integerSubring {E : Subfield P} {x : P} :
    x ∈ integerSubring w E ↔ x ∈ E ∧ w x ≤ 1 := Iff.rfl

section Coeff

variable {A : Subring P}

theorem coeff_mul_mem_of_coeff_mem {f g : P[X]} (hf : ∀ i, f.coeff i ∈ A) (hg : ∀ i, g.coeff i ∈ A)
    (n : ℕ) : (f * g).coeff n ∈ A := by
  rw [coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hf _) (hg _)

theorem coeff_derivative_mem_of_coeff_mem {f : P[X]} (hf : ∀ i, f.coeff i ∈ A) (n : ℕ) :
    (derivative f).coeff n ∈ A := by
  rw [coeff_derivative]
  exact A.mul_mem (hf _) (A.add_mem (natCast_mem A n) A.one_mem)

/-- A polynomial with coefficients in a subring `A` comes from `A[X]`. -/
theorem exists_polynomial_map_subtype_eq {f : P[X]} (hf : ∀ i, f.coeff i ∈ A) :
    ∃ f₀ : A[X], f₀.map A.subtype = f :=
  ⟨f.toSubring A fun x hx => by obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hx; exact hf n,
    map_toSubring _ _ _⟩

theorem monic_of_map_subtype {f₀ : A[X]} (hf : (f₀.map A.subtype).Monic) : f₀.Monic := by
  rw [Monic, leadingCoeff, natDegree_map_eq_of_injective A.subtype_injective, coeff_map] at hf
  exact A.subtype_injective (hf.trans (map_one A.subtype).symm)

/-- Division by a monic polynomial with coefficients in `A` keeps coefficients in `A`. -/
theorem coeff_divByMonic_modByMonic_mem {f q : P[X]} (hq : q.Monic) (hqA : ∀ i, q.coeff i ∈ A)
    (hf : ∀ i, f.coeff i ∈ A) : (∀ i, (f /ₘ q).coeff i ∈ A) ∧ ∀ i, (f %ₘ q).coeff i ∈ A := by
  obtain ⟨f₀, rfl⟩ := exists_polynomial_map_subtype_eq hf
  obtain ⟨q₀, rfl⟩ := exists_polynomial_map_subtype_eq hqA
  have hq₀ := monic_of_map_subtype hq
  rw [← map_divByMonic _ hq₀, ← map_modByMonic _ hq₀]
  exact ⟨fun i => by rw [coeff_map]; exact Subtype.prop _, fun i => by rw [coeff_map]; exact Subtype.prop _⟩

/-- If `θ` is a root of a monic polynomial over `A`, then `f(θ)` satisfies a monic relation over
`A` for every polynomial `f` over `A`. -/
theorem exists_monic_eval_eval_eq_zero {θ : P} {g f : P[X]} (hg : g.Monic) (hgA : ∀ i, g.coeff i ∈ A)
    (hgθ : g.eval θ = 0) (hfA : ∀ i, f.coeff i ∈ A) :
    ∃ F : P[X], F.Monic ∧ (∀ i, F.coeff i ∈ A) ∧ F.eval (f.eval θ) = 0 := by
  obtain ⟨g₀, rfl⟩ := exists_polynomial_map_subtype_eq hgA
  obtain ⟨f₀, rfl⟩ := exists_polynomial_map_subtype_eq hfA
  have hθ : IsIntegral A θ := ⟨g₀, monic_of_map_subtype hg, by rw [eval₂_eq_eval_map]; exact hgθ⟩
  have hmem : (f₀.map A.subtype).eval θ ∈ Algebra.adjoin A {θ} := by
    have h : (f₀.map A.subtype).eval θ = aeval θ f₀ := by rw [aeval_def, eval₂_eq_eval_map]; rfl
    rw [h]
    exact aeval_mem_adjoin_singleton A θ
  obtain ⟨F₀, hF₀, hF₀θ⟩ := adjoin_le_integralClosure hθ hmem
  refine ⟨F₀.map A.subtype, hF₀.map _, fun i => by rw [coeff_map]; exact Subtype.prop _, ?_⟩
  rw [← eval₂_eq_eval_map]
  exact hF₀θ

end Coeff

/-- If the coefficients of `f` have absolute value at most `δ` and `|θ| ≤ 1`, so has `f(θ)`. -/
theorem valuation_eval_le_of_coeff_le {θ : P} (hθ : w θ ≤ 1) {f : P[X]} {δ : ℝ≥0}
    (hf : ∀ i, w (f.coeff i) ≤ δ) : w (f.eval θ) ≤ δ := by
  rw [eval_eq_sum_range]
  refine w.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact (mul_le_of_le_one_right' (pow_le_one' hθ i)).trans (hf i)

/-- A polynomial over `E` is `a f'` with `a` in `E` no larger than every bound for its coefficients,
and `f'` integral over `E`. -/
theorem exists_eq_C_mul_of_coeff_mem {E : Subfield P} {f : P[X]} (hf : ∀ i, f.coeff i ∈ E) :
    ∃ a ∈ E, (∀ δ : ℝ≥0, (∀ i, w (f.coeff i) ≤ δ) → w a ≤ δ) ∧
      ∃ f' : P[X], (∀ i, f'.coeff i ∈ integerSubring w E) ∧ f = C a * f' := by
  classical
  by_cases hf0 : f = 0
  · exact ⟨0, E.zero_mem, fun δ _ => by rw [map_zero]; exact zero_le, 0,
      fun i => by rw [coeff_zero]; exact Subring.zero_mem _, by rw [hf0, map_zero, zero_mul]⟩
  obtain ⟨i, hi, hmax⟩ :=
    f.support.exists_max_image (fun i => w (f.coeff i)) (nonempty_support_iff.2 hf0)
  have ha : f.coeff i ≠ 0 := mem_support_iff.1 hi
  have hwa : 0 < w (f.coeff i) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha)
  refine ⟨f.coeff i, hf i, fun δ hδ => hδ i, C (f.coeff i)⁻¹ * f, fun n => ?_, ?_⟩
  · rw [coeff_C_mul, mem_integerSubring, map_mul, map_inv₀, inv_mul_le_iff₀ hwa, mul_one]
    refine ⟨E.mul_mem (E.inv_mem (hf i)) (hf n), ?_⟩
    by_cases hn : n ∈ f.support
    · exact hmax n hn
    · rw [notMem_support_iff.1 hn, map_zero]
      exact zero_le
  · rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]

/-- **Monic-relation inverses.** If `|y| = 1` and some integral monic polynomial over `E` is small
at `y`, there is an integral `U` over `E` with `|y U(y) - 1| < 1`. -/
theorem exists_valuation_mul_eval_sub_one_lt {E : Subfield P} {y : P} (hy : w y = 1) {F : P[X]}
    (hF : F.Monic) (hFE : ∀ i, F.coeff i ∈ integerSubring w E) (hFy : w (F.eval y) < 1) :
    ∃ U : P[X], (∀ i, U.coeff i ∈ integerSubring w E) ∧ w (y * U.eval y - 1) < 1 := by
  classical
  have hex : ∃ n, ∃ F : P[X], F.Monic ∧ F.natDegree = n ∧ (∀ i, F.coeff i ∈ integerSubring w E) ∧
      w (F.eval y) < 1 := ⟨_, F, hF, rfl, hFE, hFy⟩
  obtain ⟨F, hFm, hFn, hFE, hFy⟩ := Nat.find_spec hex
  have hsplit : F.eval y = y * (divX F).eval y + F.coeff 0 := by
    conv_lhs => rw [← divX_mul_X_add F]
    rw [eval_add, eval_mul, eval_X, eval_C, mul_comm]
  have hn0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hFn
    rw [eq_one_of_monic_natDegree_zero hFm hFn, eval_one, map_one] at hFy
    exact lt_irrefl _ hFy
  have hc0 : w (F.coeff 0) = 1 := by
    refine le_antisymm (mem_integerSubring.1 (hFE 0)).2 (not_lt.1 fun hlt => ?_)
    have hT : w ((divX F).eval y) < 1 := by
      have h2 : w (y * (divX F).eval y) < 1 := by
        rw [show y * (divX F).eval y = F.eval y - F.coeff 0 by rw [hsplit]; ring]
        exact (w.map_sub _ _).trans_lt (max_lt hFy hlt)
      rwa [map_mul, hy, one_mul] at h2
    have hd : (divX F).natDegree = Nat.find hex - 1 := by
      rw [natDegree_divX_eq_natDegree_tsub_one, hFn]
    refine Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      ⟨divX F, ?_, hd, fun i => by rw [coeff_divX]; exact hFE _, hT⟩
    rw [Monic, leadingCoeff, hd, coeff_divX, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0), ← hFn]
    exact hFm
  have hc0' : F.coeff 0 ≠ 0 := fun h => by rw [h, map_zero] at hc0; exact zero_ne_one hc0
  refine ⟨C (-(F.coeff 0)⁻¹) * divX F, fun i => ?_, ?_⟩
  · rw [coeff_C_mul, coeff_divX]
    refine Subring.mul_mem _ (mem_integerSubring.2 ⟨E.neg_mem (E.inv_mem (mem_integerSubring.1
      (hFE 0)).1), by rw [Valuation.map_neg, map_inv₀, hc0, inv_one]⟩) (hFE _)
  · have hinv : (F.coeff 0)⁻¹ * F.coeff 0 = 1 := inv_mul_cancel₀ hc0'
    have h : y * (C (-(F.coeff 0)⁻¹) * divX F).eval y - 1 = -(F.coeff 0)⁻¹ * F.eval y := by
      rw [hsplit, eval_mul, eval_C]
      linear_combination hinv
    rw [h, map_mul, Valuation.map_neg, map_inv₀, hc0, inv_one, one_mul]
    exact hFy

end Singularity.LargeField

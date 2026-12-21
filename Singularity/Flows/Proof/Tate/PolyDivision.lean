/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Topology.Algebra.Valued.NormedValued
import Singularity.Flows.Proof.Large.IntegralPoly

/-!
# Polynomial division with coefficient bounds over an ultrametric field

For the leaf route of Statement F (issue #1434, item R-W), the overconvergence of arcs is proved
by writing a function on a disc in terms of one function `H` of degree `D` on that disc. This file
holds the polynomial step. Let `E` be an ultrametric normed field and `g` a monic polynomial over
`E` whose coefficients have norm at most `1`. Dividing `f` by `g` gives a quotient and a remainder
whose coefficients are no larger in norm than those of `f`. Repeating the division expands `f` as
`∑_{i < D} c_i(g) X^i` with `D` the degree of `g`, and the coefficients of every `c_i` again have
norm at most a bound for those of `f`.

## Main results

* `Singularity.Tate.mem_integer_valuation_iff`: the integers of the norm valuation are the
  elements of norm at most `1`.
* `Singularity.Tate.coeff_divByMonic_modByMonic_norm_le`: division by `g` keeps coefficient
  bounds.
* `Singularity.Tate.natDegree_divByMonic_lt_of_ne_zero`: a nonzero quotient has smaller degree
  than `f` when `g` has positive degree.
* `Singularity.Tate.exists_sum_comp_mul_X_pow_norm_le`: the expansion
  `f = ∑_{i < D} c_i(g) X^i` with coefficient bounds.

## Proof

If `f ≠ 0`, pick a coefficient `a` of `f` of largest norm and put `f = a f₀`. The coefficients of
`f₀` and `g` are integers of the norm valuation, so division by the monic `g` keeps the quotient
and the remainder of `f₀` integral (`Singularity.LargeField.coeff_divByMonic_modByMonic_mem`).
Division commutes with the scalar `a`, so the quotient and remainder of `f` have coefficients of
norm at most `|a|`. For the expansion, write `f = r + g q` with `deg r < D`. The quotient `q` has
smaller degree, so by induction `q = ∑_{i < D} c'_i(g) X^i`, and then `c_i = c'_i X + r_i` works,
with `r_i` the coefficients of `r`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open Polynomial

namespace Singularity.Tate

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

/-- The integers of the norm valuation of an ultrametric normed field are the elements of norm at
most `1`. -/
theorem mem_integer_valuation_iff {x : E} :
    x ∈ (NormedField.valuation (K := E)).integer ↔ ‖x‖ ≤ 1 := by
  change NormedField.valuation x ≤ 1 ↔ _
  rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

/-- Division by a monic polynomial whose coefficients have norm at most `1` keeps every bound on
the norms of the coefficients, for the quotient and for the remainder. -/
theorem coeff_divByMonic_modByMonic_norm_le {f g : E[X]} (hg : g.Monic)
    (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1) {M : ℝ} (hf : ∀ i, ‖f.coeff i‖ ≤ M) :
    (∀ i, ‖(f /ₘ g).coeff i‖ ≤ M) ∧ ∀ i, ‖(f %ₘ g).coeff i‖ ≤ M := by
  rcases eq_or_ne f 0 with rfl | hf0
  · have hM : 0 ≤ M := (norm_nonneg _).trans (hf 0)
    simp [zero_divByMonic, zero_modByMonic, hM]
  obtain ⟨n, hn, hmax⟩ := f.support.exists_max_image (fun i => ‖f.coeff i‖)
    (Finset.nonempty_of_ne_empty (mt support_eq_empty.1 hf0))
  have ha : f.coeff n ≠ 0 := mem_support_iff.1 hn
  have hna : 0 < ‖f.coeff n‖ := norm_pos_iff.2 ha
  set f₀ := (f.coeff n)⁻¹ • f with hf₀
  have hf₀1 : ∀ i, f₀.coeff i ∈ (NormedField.valuation (K := E)).integer := fun i => by
    rw [mem_integer_valuation_iff, hf₀, coeff_smul, smul_eq_mul, norm_mul, norm_inv,
      inv_mul_le_iff₀ hna, mul_one]
    by_cases hi : i ∈ f.support
    · exact hmax i hi
    · rw [notMem_support_iff.1 hi, norm_zero]; exact hna.le
  have hgA : ∀ i, g.coeff i ∈ (NormedField.valuation (K := E)).integer := fun i =>
    mem_integer_valuation_iff.2 (hg1 i)
  obtain ⟨hq, hr⟩ := LargeField.coeff_divByMonic_modByMonic_mem hg hgA hf₀1
  have hff₀ : f.coeff n • f₀ = f := by rw [hf₀, smul_smul, mul_inv_cancel₀ ha, one_smul]
  have key : ∀ p : E[X], (∀ i, p.coeff i ∈ (NormedField.valuation (K := E)).integer) →
      ∀ i, ‖(f.coeff n • p).coeff i‖ ≤ M := fun p hp i => by
    rw [coeff_smul, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_integer_valuation_iff.1 (hp i))).trans
      (hf n)
  have hdiv : f /ₘ g = f.coeff n • (f₀ /ₘ g) := by rw [← smul_divByMonic, hff₀]
  have hmod : f %ₘ g = f.coeff n • (f₀ %ₘ g) := by rw [← smul_modByMonic, hff₀]
  rw [hdiv, hmod]
  exact ⟨key _ hq, key _ hr⟩

omit [IsUltrametricDist E] in
/-- Dividing a polynomial by a polynomial of positive degree gives a quotient that is zero or of
smaller degree. -/
theorem natDegree_divByMonic_lt_of_ne_zero {f g : E[X]} (hD : 0 < g.natDegree)
    (hq : f /ₘ g ≠ 0) : (f /ₘ g).natDegree < f.natDegree := by
  have hf0 : f ≠ 0 := by rintro rfl; exact hq (zero_divByMonic g)
  exact natDegree_lt_natDegree hq
    (degree_divByMonic_lt f g hf0 (natDegree_pos_iff_degree_pos.1 hD))

/-- A polynomial `f` is a sum `∑_{i < D} c_i(g) X^i`, for a monic `g` of degree `D > 0` whose
coefficients have norm at most `1`. A bound on the norms of the coefficients of `f` bounds the
coefficients of every `c_i`. -/
theorem exists_sum_comp_mul_X_pow_norm_le {g : E[X]} (hg : g.Monic) (hg1 : ∀ i, ‖g.coeff i‖ ≤ 1)
    (hD : 0 < g.natDegree) {M : ℝ} (hM : 0 ≤ M) (f : E[X]) (hf : ∀ i, ‖f.coeff i‖ ≤ M) :
    ∃ c : ℕ → E[X], f = ∑ i ∈ Finset.range g.natDegree, (c i).comp g * X ^ i ∧
      ∀ i n, ‖(c i).coeff n‖ ≤ M := by
  suffices H : ∀ d : ℕ, ∀ f : E[X], f.natDegree < d → (∀ i, ‖f.coeff i‖ ≤ M) →
      ∃ c : ℕ → E[X], f = ∑ i ∈ Finset.range g.natDegree, (c i).comp g * X ^ i ∧
        ∀ i n, ‖(c i).coeff n‖ ≤ M from H _ f (Nat.lt_add_one _) hf
  intro d
  induction d with
  | zero => intro f h; exact absurd h (Nat.not_lt_zero _)
  | succ d ih =>
  intro f hfd hf
  obtain ⟨hq, hr⟩ := coeff_divByMonic_modByMonic_norm_le hg hg1 hf
  obtain ⟨c', hc', hc'M⟩ : ∃ c' : ℕ → E[X],
      f /ₘ g = ∑ i ∈ Finset.range g.natDegree, (c' i).comp g * X ^ i ∧
        ∀ i n, ‖(c' i).coeff n‖ ≤ M := by
    rcases eq_or_ne (f /ₘ g) 0 with h0 | h0
    · exact ⟨0, by simp [h0], by simp [hM]⟩
    exact ih _ ((natDegree_divByMonic_lt_of_ne_zero hD h0).trans_le (Nat.lt_add_one_iff.1 hfd)) hq
  have hrD : (f %ₘ g).natDegree < g.natDegree :=
    natDegree_modByMonic_lt f hg (by rintro rfl; simp at hD)
  refine ⟨fun i => c' i * X + C ((f %ₘ g).coeff i), ?_, fun i n => ?_⟩
  · conv_lhs => rw [← modByMonic_add_div f g, hc', as_sum_range_C_mul_X_pow' _ hrD]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_comp, mul_comp, X_comp, C_comp]
    ring
  · cases n with
    | zero => simpa using hr i
    | succ m => simpa [coeff_C, coeff_mul_X] using hc'M i m

end Singularity.Tate

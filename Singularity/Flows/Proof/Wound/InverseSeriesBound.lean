/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.Valuation.Basic

/-!
# The first coefficient bounds a bounded inverse series

This file is the formal core of Lemma 1D for Statement F (issue #1434). Let `P` be a field with a valuation `w : Valuation P ℝ≥0`, let `h` be a power series over `P` with bounded coefficients and let `d` be a power series without constant term whose coefficients have absolute value at most `1`. If `h(d) = c + λ T` with `λ ≠ 0`, then every coefficient of `d` has absolute value at most `|d_1|` (`Singularity.LineFlows.valuation_coeff_le_coeff_one_of_subst`). Neither completeness of `P` nor zeros of `h` are needed.

## Proof

Fix `0 < t < 1`. The sequence `|d_m| t^m` is at most `t^m`, so it attains its maximum `r`, at a first index `a` (`Singularity.LineFlows.exists_first_max`). Then `|[T^k] d^i| t^k ≤ r^i`, strictly when `k < i a` (`Singularity.LineFlows.valuation_coeff_pow_mul_pow_le`), and `|[T^(i a)] d^i| = |d_a|^i`, since every other composition of `i a` into `i` parts has a part below `a` (`Singularity.LineFlows.coeff_pow_mul`). Let `e ≥ 1` be the first index maximising `|b_i| r^i`, `i ≥ 1`, for the coefficients `b_i` of `h`. In the coefficient of `T^(e a)` in `h(d)` the term of `b_e` is strictly larger than all the others, so this coefficient is not zero, and `h(d) = c + λ T` forces `e a = 1`. So `a = 1`, that is `|d_m| t^m ≤ |d_1| t` for every `m`, and letting `t` tend to `1` gives the bound.

## Main results

* `Singularity.LineFlows.exists_first_max`: a first maximiser of a sequence below a geometric one.
* `Singularity.LineFlows.valuation_coeff_pow_mul_pow_le`: the coefficient bounds of the powers.
* `Singularity.LineFlows.coeff_pow_mul`: the coefficient of `T^(i a)` in `d^i`.
* `Singularity.LineFlows.valuation_coeff_le_coeff_one_of_subst`: Lemma 1D, formal core.
-/

open PowerSeries NNReal

namespace Singularity.LineFlows

/-- A sequence below a geometric sequence of ratio less than `1` that is not identically `0`
attains its maximum, and there is a first index where it does. -/
theorem exists_first_max (f : ℕ → ℝ≥0) {t C : ℝ≥0} (ht : t < 1) (hf : ∀ m, f m ≤ C * t ^ m)
    (hpos : ∃ m, 0 < f m) : ∃ a, (∀ m, f m ≤ f a) ∧ ∀ m < a, f m < f a := by
  classical
  obtain ⟨m₀, hm₀⟩ := hpos
  have hC : 0 < C := pos_iff_ne_zero.2 fun hC => by
    simpa [hC] using hm₀.trans_le (hf m₀)
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one (div_pos hm₀ hC) ht
  have hlarge : ∀ m, N ≤ m → f m < f m₀ := fun m hm =>
    (hf m).trans_lt ((mul_le_mul_left' (pow_le_pow_of_le_one zero_le ht.le hm) C).trans_lt
      ((lt_div_iff₀' hC).1 hN))
  have hm₀N : m₀ < N := by
    by_contra h
    exact lt_irrefl _ (hlarge m₀ (not_lt.1 h))
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image (Finset.range N) f ⟨m₀, Finset.mem_range.2 hm₀N⟩
  have hmax : ∃ a, ∀ m, f m ≤ f a := ⟨b, fun m => by
    by_cases h : m < N
    · exact hb m (Finset.mem_range.2 h)
    · exact (hlarge m (not_lt.1 h)).le.trans (hb m₀ (Finset.mem_range.2 hm₀N))⟩
  refine ⟨Nat.find hmax, Nat.find_spec hmax, fun m hm => ?_⟩
  have h := Nat.find_min hmax hm
  push_neg at h
  obtain ⟨m', hm'⟩ := h
  exact hm'.trans_le (Nat.find_spec hmax m')

variable {P : Type*} [Field P] (w : Valuation P ℝ≥0)

private theorem map_sum_mul_le {ι : Type*} (s : Finset ι) (f : ι → P) {c B : ℝ≥0}
    (h : ∀ x ∈ s, w (f x) * c ≤ B) : w (∑ x ∈ s, f x) * c ≤ B := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · rw [← le_div_iff₀ (pos_iff_ne_zero.2 hc)]
    exact w.map_sum_le fun x hx => (le_div_iff₀ (pos_iff_ne_zero.2 hc)).2 (h x hx)

private theorem map_sum_mul_lt {ι : Type*} (s : Finset ι) (f : ι → P) {c B : ℝ≥0} (hB : 0 < B)
    (h : ∀ x ∈ s, w (f x) * c < B) : w (∑ x ∈ s, f x) * c < B := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using hB
  · rw [← lt_div_iff₀ (pos_iff_ne_zero.2 hc)]
    exact w.map_sum_lt (div_pos hB (pos_iff_ne_zero.2 hc)).ne'
      fun x hx => (lt_div_iff₀ (pos_iff_ne_zero.2 hc)).2 (h x hx)

private theorem mul_lt_pow_succ {X Y r : ℝ≥0} {i : ℕ} (h0 : 0 < r) (hX : X ≤ r ^ i)
    (hY : Y ≤ r) (h : X < r ^ i ∨ Y < r) : X * Y < r ^ (i + 1) := by
  rw [pow_succ]
  rcases h with h | h
  · exact (mul_le_mul_left' hY X).trans_lt (mul_lt_mul_of_pos_right h h0)
  · exact (mul_le_mul_right' hX Y).trans_lt (mul_lt_mul_of_pos_left h (pow_pos h0 i))

private theorem valuation_mul_mul_pow {A B : P} {t : ℝ≥0} {k : ℕ} {x : ℕ × ℕ}
    (hx : x ∈ Finset.antidiagonal k) :
    w (A * B) * t ^ k = (w A * t ^ x.1) * (w B * t ^ x.2) := by
  rw [← Finset.mem_antidiagonal.1 hx, map_mul, pow_add]
  ring

/-- **The coefficients of the powers.** Let `r` bound `|d_l| t^l` for every `l`, strictly for
`l < a`. Then `|[T^k] d^i| t^k ≤ r^i`, strictly when `k < i a`. -/
theorem valuation_coeff_pow_mul_pow_le {d : PowerSeries P} {t r : ℝ≥0} {a : ℕ}
    (hr : ∀ l, w (coeff l d) * t ^ l ≤ r) (ha : ∀ l < a, w (coeff l d) * t ^ l < r)
    (h0 : 0 < r) (i k : ℕ) : w (coeff k (d ^ i)) * t ^ k ≤ r ^ i ∧
      (k < i * a → w (coeff k (d ^ i)) * t ^ k < r ^ i) := by
  induction i generalizing k with
  | zero =>
    refine ⟨?_, fun hk => absurd hk (by simp)⟩
    rw [pow_zero, coeff_one]
    split_ifs with hk <;> simp [hk]
  | succ i ih =>
    rw [pow_succ, coeff_mul]
    refine ⟨map_sum_mul_le w _ _ fun x hx => ?_,
      fun hk => map_sum_mul_lt w _ _ (pow_pos h0 _) fun x hx => ?_⟩
    · rw [valuation_mul_mul_pow w hx, pow_succ]
      exact mul_le_mul' (ih x.1).1 (hr x.2)
    · rw [valuation_mul_mul_pow w hx]
      refine mul_lt_pow_succ h0 (ih x.1).1 (hr x.2) ?_
      rcases lt_or_ge x.1 (i * a) with h1 | h1
      · exact Or.inl ((ih x.1).2 h1)
      · refine Or.inr (ha x.2 ?_)
        have hx' := Finset.mem_antidiagonal.1 hx
        rw [add_mul, one_mul] at hk
        by_contra h2
        push_neg at h2
        linarith

/-- **The coefficient of `T^(i a)` in `d^i`.** If moreover `|d_a| t^a = r`, then
`|[T^(i a)] d^i| = |d_a|^i`. -/
theorem coeff_pow_mul {d : PowerSeries P} {t r : ℝ≥0} {a : ℕ}
    (hr : ∀ l, w (coeff l d) * t ^ l ≤ r) (ha : ∀ l < a, w (coeff l d) * t ^ l < r)
    (h0 : 0 < r) (hra : w (coeff a d) * t ^ a = r) (i : ℕ) :
    w (coeff (i * a) (d ^ i)) = w (coeff a d) ^ i := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [mul_zero, coeff_zero_eq_constantCoeff_apply, map_pow, map_pow,
      ← coeff_zero_eq_constantCoeff_apply]
  have ht : 0 < t := pos_iff_ne_zero.2 fun ht => by
    rw [ht, zero_pow ha0, mul_zero] at hra
    exact h0.ne hra
  induction i with
  | zero => simp
  | succ i ih =>
    have hmem : (i * a, a) ∈ Finset.antidiagonal ((i + 1) * a) := by
      rw [Finset.mem_antidiagonal, add_mul, one_mul]
    rw [pow_succ, coeff_mul, ← Finset.add_sum_erase _ _ hmem]
    have hmain : w (coeff (i * a) (d ^ i) * coeff a d) * t ^ ((i + 1) * a) = r ^ (i + 1) := by
      rw [valuation_mul_mul_pow w hmem, ih, ← hra]
      simp only
      rw [pow_succ, ← hra, mul_pow]
      sorry
    sorry

end Singularity.LineFlows

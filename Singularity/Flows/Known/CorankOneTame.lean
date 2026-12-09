/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.CorankOne
import Singularity.Flows.Known.Tame

/-!
# The corank one point as a tame coordinate

This file proves Example 19.2.7 of Volume 10: the corank one point of Example 18.3.9 satisfies the hypotheses of Theorem 19.2.6, and Step 5 of the proof of Theorem 19.2.6 at the partial sums `c_N` is the computation of Example 18.3.9, Step 4.

Let `κ` be algebraically closed, `k ⊆ κ`, `Ω = κ((x^ℝ))`, `ℓ_0 < ℓ_1 < ⋯` primes that are nonzero in `k`, `q_m = 1 - 1/ℓ_m` and `y = ∑_m x^{q_m}` (`Singularity.CorankOne.tail`). The field `Ω` is algebraically closed (`Singularity.instIsAlgClosedHahnSeries`), so it can play the role of `Ω̂` in the abstract form of Theorem 19.2.6 in `Known/Tame.lean`, with `M = k(x)` and `ρ = |x| = e^{-1}`. Hypothesis (b) of the theorem, every root `α` of every nonzero `P^φ` at distance `> ρ` from `y`, is `Singularity.CorankOne.absVal_x_lt`, and the density of the roots, `dist(y, C) = ρ`, comes from the partial sums `c_N` with `|y - c_N| = e^{-q_N}` (`Singularity.CorankOne.tameCoordinate_hypotheses`). So Theorem 19.2.6, `Singularity.RatFuncTranslation.tameCoordinate_isApproximateAdditiveFlow`, applies. For `k` F-finite, its conclusion, that the translation `θ(y) = y + t` fixing `k(x)` is an approximate additive flow of radius `e^{-1}`, is `Singularity.CorankOne.translation_isApproximateAdditiveFlow`, proved there through Example 18.3.9.

In Step 5 take `α = c_N` and its minimal polynomial `G_N` over `k(x)`. Every other root of `G_N` is farther from `y` than `c_N` (`Singularity.CorankOne.exists_sharp_witness`), so the set `S` of nearest roots is `{c_N}`, `m = 1`, and `|g_N| = |y - c_N| |θ_1 g_N|` for `g_N = G_N(y)` (`Singularity.CorankOne.exists_valuation_eq_mul_coeff_one`). The explicit product form of `G_N` over the roots of unity is not proved here.

## Main results

* `Singularity.CorankOne.tameCoordinate_hypotheses`: the hypotheses of Theorem 19.2.6 for the corank one point.
* `Singularity.CorankOne.exists_valuation_eq_mul_coeff_one`: Step 5 at `α = c_N` with `m = 1`.
-/

open Polynomial HahnSeries NNReal

namespace Singularity

namespace CorankOne

open Charts

variable {κ : Type*} [Field κ] [IsAlgClosed κ] {k : Type*} [Field k] [Algebra k κ]
  {ℓ : ℕ → ℕ} (hℓ : StrictMono ℓ) (hprime : ∀ m, (ℓ m).Prime) (hchar : ∀ m, (ℓ m : k) ≠ 0)

include hchar in
/-- **Example 19.2.7**, the hypotheses of Theorem 19.2.6 with `M = k(x)` and `ρ = |x| = e^{-1}`: every root `α` of every nonzero `P^φ` has `|y - α| > |x|`, and for every `Λ₁ > |x|` some root has `|y - α| ≤ Λ₁`. -/
theorem tameCoordinate_hypotheses :
    (∀ P : (RatFunc k)[X], P ≠ 0 → ∀ α ∈ (P.map (embed κ)).roots,
      absVal (single (1 : ℝ) (1 : κ)) < absVal (tail κ (expo_strictMono hℓ hprime) 0 - α)) ∧
    ∀ Λ₁, absVal (single (1 : ℝ) (1 : κ)) < Λ₁ → ∃ P : (RatFunc k)[X], P ≠ 0 ∧
      ∃ α ∈ (P.map (embed κ)).roots, absVal (tail κ (expo_strictMono hℓ hprime) 0 - α) ≤ Λ₁ := by
  classical
  refine ⟨fun _ hP _ hα => absVal_x_lt hℓ hprime hP hα, fun Λ₁ hΛ => ?_⟩
  obtain ⟨P, hP, α, hα, hle, -⟩ := exists_sharp hℓ hprime hchar hΛ
  exact ⟨P, hP, α, hα, hle⟩

include hchar in
/-- **Example 19.2.7**, Step 5 of Theorem 19.2.6 at `α = c_N`. The minimal polynomial `G_N` of `c_N` has `c_N` as its only root nearest to `y`, so `m = 1` and `|g_N| = |y - c_N| |θ_1 g_N|` for `g_N = G_N(y)`, with `|y - c_N| = e^{-q_N}`. This is the computation of Example 18.3.9, Step 4. -/
theorem exists_valuation_eq_mul_coeff_one (N : ℕ) : ∃ P : (RatFunc k)[X], P ≠ 0 ∧
    partialSum κ (expo ℓ) N ∈ (P.map (embed κ)).roots ∧
    absVal (RatFuncTranslation.ev (embed κ) (tail κ (expo_strictMono hℓ hprime) 0)
        (fun _ hP => eval₂_ne_zero hℓ hprime hP) (algebraMap _ (RatFunc (RatFunc k)) P)) =
      absVal (tail κ (expo_strictMono hℓ hprime) N) *
        absVal (RatFuncTranslation.ev (embed κ) (tail κ (expo_strictMono hℓ hprime) 0)
          (fun _ hP => eval₂_ne_zero hℓ hprime hP)
          (RatFuncTranslation.translation.coeff 1 (algebraMap _ (RatFunc (RatFunc k)) P))) := by
  classical
  obtain ⟨P, hP, hc, hfar⟩ := exists_sharp_witness (κ := κ) hℓ hprime hchar N
  refine ⟨P, hP, hc, ?_⟩
  have h := RatFuncTranslation.valuation_eval_eq_mul_derivative (v := absVal)
    (y := tail κ (expo_strictMono hℓ hprime) 0) (P.map (embed κ)) hc fun α hα => by
      obtain ⟨m, hm, hme⟩ := hfar α hα
      rw [tail_zero_sub_partialSum, ← not_le, absVal_le_iff, not_le, hme,
        ← order_eq_orderTop_of_ne_zero (tail_ne_zero _ N), order_tail, WithTop.coe_lt_coe]
      exact expo_strictMono hℓ hprime hm
  rw [RatFuncTranslation.translation_coeff_algebraMap, hasseDeriv_one',
    RatFuncTranslation.ev_algebraMap, RatFuncTranslation.ev_algebraMap, ← eval_map, ← eval_map,
    ← derivative_map, h, tail_zero_sub_partialSum]

end CorankOne

end Singularity

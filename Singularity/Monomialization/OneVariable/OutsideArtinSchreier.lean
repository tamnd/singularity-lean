/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.OutsideRoot

/-!
# The ramified Artin-Schreier example of the outside case

Example 16.5.5 of Volume 10 of the handbook, case W-out. Let `K` have characteristic `p`, `x ≠ 0` and `τ` with `τ^p - τ = x^{-1}`, `f ∈ K`, `U = xτ + xf` and `ψ = Y^p - x^{p-1} Y - x^{p-1}`. The book computes by hand:

* step 2, the zeros of `ψ` are `x(τ + i)` for `i ∈ 𝔽_p`, and `U - x(τ + i) = x(f - i)`;
* step 3, `U^p = x^{p-1} + x^p τ + x^p f^p`;
* step 5, the unit monomial `ζ = U^p / x^{p-1} = 1 + xτ + x f^p`;
* step 6, for `x' = x / U`, `x = x'^p ζ` and `U = x'^{p-1} ζ`;
* step 7, `ψ(U) = x'^{p(p-1)} ζ^{p-1} (ζ (1 - x'^{p-1}) - 1)`, so `ψ(U) = x'^{p(p-1)} ζ^{p-1} (1 - x'^{p-1}) (ζ - Z_0)` with `Z_0 = (1 - x'^{p-1})^{-1}`;
* step 8, `ψ(U) = x^p (f^p - f)`, and in `Ω`, `|ψ(U)| = |x|^p |f|` and `|ζ - Z_0| = |x| |f|`;
* step 9, for `ζ_2 = (ζ - Z_0) / x'^N` with `N ≥ p - 1`, `ψ(U) = x'^{p(p-1) + N} ζ^{p-1} (1 - x'^{p-1}) ζ_2`, `Z_0 - 1 = x'^{p-1} Z_0`, `ζ - 1 = x'^{p-1} (Z_0 + x'^{N - (p-1)} ζ_2)` and `U^p - x^{p-1} = x^{p-1} (ζ - 1)`.

The book takes `N = p(1 + m)` with `m = ord_x f`.

## Main results

* `eval_root_artinSchreierExample` and `sub_mul_add_eq_mul_sub`: step 2.
* `pow_artinSchreierExample`: step 3.
* `div_artinSchreierExample`: step 5.
* `pow_mul_div_eq` and `pow_sub_one_mul_div_eq`: step 6.
* `eval_eq_exchanged` and `eval_eq_mul_sub_inv`: step 7.
* `eval_artinSchreierExample`, `absVal_eval_artinSchreierExample` and `absVal_sub_inv_artinSchreierExample`: step 8.
* `eval_eq_mul_secondCoord`, `inv_sub_one_eq` and `sub_one_eq_mul_secondCoord`: step 9.

## Choices

The book takes `k` algebraically closed, `l = k(x)` with `|x| = e^{-1}`, `τ = ∑_{n ≥ 1} x^{-1/p^n}` and `f ∈ x k[[x]]` transcendental over `k(x)`. The identities hold in any field of characteristic `p` with `τ^p - τ = x^{-1}`, and the values in `Ω` need only `|x| < 1`, `|xτ| < 1` and `|f| < 1`. The elements `i ∈ 𝔽_p` are the `c ∈ K` with `c^p = c`.

## What is not proved

Steps 1 to 3, that `(l, U)` is a state with `δ = |x|^{1 - 1/p}`, the potential `p` and the Krasner pair `(x^{p-1}, 1)` in case W-out, are in `OneVariable/OutsideArtinSchreierState.lean`, the residual polynomial `1 - Z` and the residual count of step 7 in `OneVariable/OutsideArtinSchreierCount.lean`, and the reduced polynomial over `l'` with `pot' = 0` of step 7 and the new state of step 10 with its measure `(0, 1)` in `OneVariable/OutsideArtinSchreierReduced.lean`, the residue `-f_m` of `ζ_2` and the monomial chart `R` of step 9 in `OneVariable/OutsideArtinSchreierChart.lean`, and the resolving chart of step 9, with condition (iv), the monomial denominators and `U^p - x^{p-1} = x'^{p^2 - 1} r`, in `OneVariable/OutsideArtinSchreierResolving.lean`. In step 2 the degree `p` extensions and `μ = (2p, p^2)`, in step 3 the Frobenius barycentre and step 4, the count from Corollary 16.3.3(b), are not formalized.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

section Field

variable {K : Type*} [Field K] {p : ℕ} {x τ f U c : K}

/-- `x^p = x^{p-1} x` for a prime `p`. -/
theorem pow_eq_pow_sub_one_mul_of_prime [hp : Fact p.Prime] (x : K) : x ^ p = x ^ (p - 1) * x :=
  (pow_sub_one_mul hp.out.ne_zero x).symm

/-- Example 16.5.5 of Volume 10, step 2: if `τ^p - τ = x^{-1}` and `c^p = c`, then `x(τ + c)` is a zero of `ψ = Y^p - x^{p-1} Y - x^{p-1}`. -/
theorem eval_root_artinSchreierExample [hp : Fact p.Prime] [CharP K p]
    (hx : x ≠ 0) (hτ : τ ^ p - τ = x⁻¹) (hc : c ^ p = c) :
    (x * (τ + c)) ^ p - x ^ (p - 1) * (x * (τ + c)) - x ^ (p - 1) = 0 := by
  have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hp1 : x ^ p = x ^ (p - 1) * x := pow_eq_pow_sub_one_mul_of_prime x
  rw [mul_pow, add_pow_char, hc]
  linear_combination (τ ^ p + c) * hp1 + (x ^ (p - 1) * x) * hτ + x ^ (p - 1) * hinv

/-- Example 16.5.5 of Volume 10, step 2: `U - x(τ + c) = x(f - c)` for `U = xτ + xf`. -/
theorem sub_mul_add_eq_mul_sub (hU : U = x * τ + x * f) : U - x * (τ + c) = x * (f - c) := by
  rw [hU]
  ring

/-- Example 16.5.5 of Volume 10, step 3: `U^p = x^{p-1} + x^p τ + x^p f^p` for `U = xτ + xf`. -/
theorem pow_artinSchreierExample [hp : Fact p.Prime] [CharP K p]
    (hx : x ≠ 0) (hτ : τ ^ p - τ = x⁻¹) (hU : U = x * τ + x * f) :
    U ^ p = x ^ (p - 1) + x ^ p * τ + x ^ p * f ^ p := by
  have hinv : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hp1 : x ^ p = x ^ (p - 1) * x := pow_eq_pow_sub_one_mul_of_prime x
  rw [hU, ← mul_add, mul_pow, add_pow_char]
  linear_combination x ^ p * hτ + x⁻¹ * hp1 + x ^ (p - 1) * hinv

/-- Example 16.5.5 of Volume 10, step 5: the unit monomial `ζ = U^p / x^{p-1}` is `1 + xτ + x f^p`. -/
theorem div_artinSchreierExample [hp : Fact p.Prime] [CharP K p]
    (hx : x ≠ 0) (hτ : τ ^ p - τ = x⁻¹) (hU : U = x * τ + x * f) :
    U ^ p / x ^ (p - 1) = 1 + x * τ + x * f ^ p := by
  have hp1 : x ^ p = x ^ (p - 1) * x := pow_eq_pow_sub_one_mul_of_prime x
  rw [div_eq_iff (pow_ne_zero _ hx), pow_artinSchreierExample hx hτ hU]
  linear_combination (τ + f ^ p) * hp1

/-- Example 16.5.5 of Volume 10, step 8: `ψ(U) = x^p (f^p - f)`. -/
theorem eval_artinSchreierExample [hp : Fact p.Prime] [CharP K p]
    (hx : x ≠ 0) (hτ : τ ^ p - τ = x⁻¹) (hU : U = x * τ + x * f) :
    U ^ p - x ^ (p - 1) * U - x ^ (p - 1) = x ^ p * (f ^ p - f) := by
  have hp1 : x ^ p = x ^ (p - 1) * x := pow_eq_pow_sub_one_mul_of_prime x
  rw [pow_artinSchreierExample hx hτ hU, hU]
  linear_combination (τ + f) * hp1

/-- Example 16.5.5 of Volume 10, step 6: for `x' = x / U` and `ζ = U^p / x^{p-1}`, `x = x'^p ζ`. -/
theorem pow_mul_div_eq [hp : Fact p.Prime] (hx : x ≠ 0) (hU : U ≠ 0) :
    (x / U) ^ p * (U ^ p / x ^ (p - 1)) = x := by
  have hp1 : x ^ p = x ^ (p - 1) * x := pow_eq_pow_sub_one_mul_of_prime x
  rw [div_pow, div_mul_div_comm, div_eq_iff (mul_ne_zero (pow_ne_zero _ hU) (pow_ne_zero _ hx))]
  linear_combination U ^ p * hp1

/-- Example 16.5.5 of Volume 10, step 6: for `x' = x / U` and `ζ = U^p / x^{p-1}`, `U = x'^{p-1} ζ`. -/
theorem pow_sub_one_mul_div_eq [hp : Fact p.Prime] (hx : x ≠ 0) (hU : U ≠ 0) :
    (x / U) ^ (p - 1) * (U ^ p / x ^ (p - 1)) = U := by
  have hU1 : U ^ p = U ^ (p - 1) * U := pow_eq_pow_sub_one_mul_of_prime U
  rw [div_pow, div_mul_div_comm, div_eq_iff (mul_ne_zero (pow_ne_zero _ hU) (pow_ne_zero _ hx))]
  linear_combination x ^ (p - 1) * hU1

variable {x' ζ : K}

/-- Example 16.5.5 of Volume 10, step 7: if `x = x'^p ζ` and `U = x'^{p-1} ζ`, then `ψ(U) = x'^{p(p-1)} ζ^{p-1} (ζ (1 - x'^{p-1}) - 1)`. -/
theorem eval_eq_exchanged [hp : Fact p.Prime] (hx : x = x' ^ p * ζ) (hU : U = x' ^ (p - 1) * ζ) :
    U ^ p - x ^ (p - 1) * U - x ^ (p - 1) =
      x' ^ (p * (p - 1)) * ζ ^ (p - 1) * (ζ * (1 - x' ^ (p - 1)) - 1) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hp.out.ne_zero
  rw [hx, hU, hn, Nat.add_sub_cancel]
  ring

/-- Example 16.5.5 of Volume 10, step 7: with `Z_0 = (1 - x'^{p-1})^{-1}`, `ψ(U) = x'^{p(p-1)} ζ^{p-1} (1 - x'^{p-1}) (ζ - Z_0)`. -/
theorem eval_eq_mul_sub_inv [hp : Fact p.Prime] (hx : x = x' ^ p * ζ) (hU : U = x' ^ (p - 1) * ζ)
    (h1 : 1 - x' ^ (p - 1) ≠ 0) :
    U ^ p - x ^ (p - 1) * U - x ^ (p - 1) =
      x' ^ (p * (p - 1)) * ζ ^ (p - 1) * (1 - x' ^ (p - 1)) * (ζ - (1 - x' ^ (p - 1))⁻¹) := by
  have h : (1 - x' ^ (p - 1)) * (ζ - (1 - x' ^ (p - 1))⁻¹) = ζ * (1 - x' ^ (p - 1)) - 1 := by
    rw [mul_sub, mul_inv_cancel₀ h1]
    ring
  rw [eval_eq_exchanged hx hU, ← h]
  ring

/-- Example 16.5.5 of Volume 10, step 9: `Z_0 - 1 = x'^{p-1} Z_0` for `Z_0 = (1 - x'^{p-1})^{-1}`. -/
theorem inv_sub_one_eq (h1 : 1 - x' ^ (p - 1) ≠ 0) :
    (1 - x' ^ (p - 1))⁻¹ - 1 = x' ^ (p - 1) * (1 - x' ^ (p - 1))⁻¹ := by
  linear_combination mul_inv_cancel₀ h1

/-- Example 16.5.5 of Volume 10, step 9: for `ζ_2 = (ζ - Z_0) / x'^N`, `ψ(U) = x'^{p(p-1) + N} ζ^{p-1} (1 - x'^{p-1}) ζ_2`. -/
theorem eval_eq_mul_secondCoord [hp : Fact p.Prime]
    (hx : x = x' ^ p * ζ) (hU : U = x' ^ (p - 1) * ζ)
    (h1 : 1 - x' ^ (p - 1) ≠ 0) (hx' : x' ≠ 0) (N : ℕ) :
    U ^ p - x ^ (p - 1) * U - x ^ (p - 1) =
      x' ^ (p * (p - 1) + N) * ζ ^ (p - 1) * (1 - x' ^ (p - 1)) *
        ((ζ - (1 - x' ^ (p - 1))⁻¹) / x' ^ N) := by
  rw [eval_eq_mul_sub_inv hx hU h1, pow_add, mul_div_assoc', eq_div_iff (pow_ne_zero _ hx')]
  ring

/-- Example 16.5.5 of Volume 10, step 9: for `ζ_2 = (ζ - Z_0) / x'^N` with `N ≥ p - 1`, `ζ - 1 = x'^{p-1} (Z_0 + x'^{N - (p-1)} ζ_2)`. -/
theorem sub_one_eq_mul_secondCoord (h1 : 1 - x' ^ (p - 1) ≠ 0) (hx' : x' ≠ 0) {N : ℕ}
    (hN : p - 1 ≤ N) :
    ζ - 1 = x' ^ (p - 1) * ((1 - x' ^ (p - 1))⁻¹ +
      x' ^ (N - (p - 1)) * ((ζ - (1 - x' ^ (p - 1))⁻¹) / x' ^ N)) := by
  have hsplit : x' ^ N = x' ^ (p - 1) * x' ^ (N - (p - 1)) := by
    rw [← pow_add, Nat.add_sub_cancel' hN]
  have hZ := inv_sub_one_eq (p := p) h1
  have hQ : x' ^ N * ((ζ - (1 - x' ^ (p - 1))⁻¹) / x' ^ N) = ζ - (1 - x' ^ (p - 1))⁻¹ :=
    mul_div_cancel₀ _ (pow_ne_zero _ hx')
  linear_combination (-1 : K) * hQ + ((ζ - (1 - x' ^ (p - 1))⁻¹) / x' ^ N) * hsplit + hZ

/-- Example 16.5.5 of Volume 10, step 9: `U^p - x^{p-1} = x^{p-1} (ζ - 1)` for `ζ = U^p / x^{p-1}`. -/
theorem pow_sub_eq_mul_div_sub_one (hx : x ≠ 0) :
    U ^ p - x ^ (p - 1) = x ^ (p - 1) * (U ^ p / x ^ (p - 1) - 1) := by
  rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ hx), mul_one]

end Field

variable {κ : Type u} [Field κ] {p : ℕ} {x τ f U : HahnSeries ℝ κ}

/-- `|f^p - f| = |f|` when `|f| < 1` and `p ≥ 2`. -/
theorem absVal_pow_sub_self [hp : Fact p.Prime]
    (hf : absVal f < 1) : absVal (f ^ p - f) = absVal f := by
  by_cases hf0 : f = 0
  · rw [hf0, zero_pow hp.out.ne_zero, sub_zero]
  have hlt : absVal (f ^ p) < absVal f := by
    rw [map_pow]
    exact pow_lt_self_of_lt_one₀ ((Valuation.pos_iff _).2 hf0) hf hp.out.one_lt
  rw [sub_eq_add_neg, (absVal (κ := κ)).map_add_eq_of_lt_right (x := f ^ p) (y := -f)
    (by rwa [Valuation.map_neg]), Valuation.map_neg]

/-- Example 16.5.5 of Volume 10, step 8: `|ψ(U)| = |x|^p |f|` when `|f| < 1`. -/
theorem absVal_eval_artinSchreierExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x ≠ 0) (hτ : τ ^ p - τ = x⁻¹)
    (hU : U = x * τ + x * f) (hf : absVal f < 1) :
    absVal (U ^ p - x ^ (p - 1) * U - x ^ (p - 1)) = absVal x ^ p * absVal f := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  rw [eval_artinSchreierExample hx hτ hU, map_mul, map_pow, absVal_pow_sub_self hf]

/-- Example 16.5.5 of Volume 10, step 8: `|ζ - Z_0| = |x| |f|`, for `ζ = U^p / x^{p-1}`, `x' = x / U` and `Z_0 = (1 - x'^{p-1})^{-1}`, when `|x| < 1`, `|xτ| < 1` and `|f| < 1`. -/
theorem absVal_sub_inv_artinSchreierExample [hp : Fact p.Prime] [CharP κ p]
    (hx : x ≠ 0) (hτ : τ ^ p - τ = x⁻¹)
    (hU : U = x * τ + x * f) (hx1 : absVal x < 1) (hxτ : absVal (x * τ) < 1)
    (hf : absVal f < 1) :
    absVal (U ^ p / x ^ (p - 1) - (1 - (x / U) ^ (p - 1))⁻¹) = absVal x * absVal f := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hp0 := hp.out.ne_zero
  -- `|ζ| = 1`
  have hζ : absVal (U ^ p / x ^ (p - 1)) = 1 := by
    rw [div_artinSchreierExample hx hτ hU, add_assoc]
    refine absVal_one_add_of_absVal_lt_one
      (lt_of_le_of_lt ((absVal (κ := κ)).map_add _ _) (max_lt hxτ ?_))
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hf.le)) hx1
  have hU0 : U ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp0, zero_div, map_zero] at hζ
    exact zero_ne_one hζ
  -- `|x'|^p = |x|`, so `|x'| < 1` and `|1 - x'^{p-1}| = 1`
  have hx'p : absVal (x / U) ^ p = absVal x := by
    rw [← map_pow, ← mul_one (absVal ((x / U) ^ p)), ← hζ, ← map_mul, pow_mul_div_eq hx hU0]
  have hx'1 : absVal (x / U) < 1 := by
    by_contra h
    have h' := one_le_pow₀ (n := p) (not_lt.1 h)
    rw [hx'p] at h'
    exact absurd hx1 (not_lt.2 h')
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpow : absVal ((x / U) ^ (p - 1)) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hx'1 (by omega)
  have h1 : absVal (1 - (x / U) ^ (p - 1)) = 1 := by
    rw [sub_eq_add_neg]
    exact absVal_one_add_of_absVal_lt_one (by rwa [Valuation.map_neg])
  have h10 : 1 - (x / U) ^ (p - 1) ≠ 0 := ne_zero_of_absVal_eq_one h1
  have hx'0 : x / U ≠ 0 := div_ne_zero hx hU0
  have hval := congrArg absVal (eval_eq_mul_sub_inv (pow_mul_div_eq hx hU0).symm
    (pow_sub_one_mul_div_eq hx hU0).symm h10)
  rw [absVal_eval_artinSchreierExample hx hτ hU hf, map_mul, map_mul, map_mul, map_pow, map_pow,
    hζ, h1, one_pow, mul_one, mul_one, pow_mul, hx'p] at hval
  have hxp : absVal x ^ p = absVal x ^ (p - 1) * absVal x := (pow_sub_one_mul hp0 _).symm
  have hxne : absVal x ^ (p - 1) ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hx)
  rw [hxp, mul_assoc] at hval
  exact (mul_left_cancel₀ hxne hval).symm

end Singularity.Monomialization

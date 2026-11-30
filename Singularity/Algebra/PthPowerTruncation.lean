/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The `p`-th power truncation of a power series

Let `k` be a perfect field of characteristic `p` and let `g` be a power series in one variable over `k`. This file proves that `g` is a `p`-th power, or that there is a polynomial `h` such that the order of `g - h ^ p` is not divisible by `p`. This is the one-variable step that Volume 9, Section 6.18 of the handbook uses after Corollary 6.18.25.

## Main definitions

None.

## Main results

* `Singularity.exists_polynomial_pow_eq_of_coeff_eq_zero`: if each nonzero coefficient of a polynomial `G` over `k` has an index divisible by `p`, then `G = h ^ p` for a polynomial `h`, and `h.coeff 0 = 0` when `G.coeff 0 = 0`.
* `Singularity.exists_polynomial_order_sub_pow_eq`: if `g` has a nonzero coefficient at `e₀` and each nonzero coefficient of `g` below `e₀` has an index divisible by `p`, then there is a polynomial `h` with `(g - h ^ p).order = e₀`, and `h.coeff 0 = 0` when the constant coefficient of `g` is zero.
* `Singularity.exists_polynomial_not_dvd_order_sub_pow`: for each `g`, all the coefficients of `g` at indices not divisible by `p` are zero, or there are a polynomial `h` and a number `n` not divisible by `p` with `(g - h ^ p).order = n`.
* `Singularity.exists_pow_eq_of_coeff_eq_zero`: if all the coefficients of `g` at indices not divisible by `p` are zero, then `g = h ^ p` for a power series `h`.

## The proof

Let `G` be a polynomial whose nonzero coefficients have indices divisible by `p`. Let `h` be the polynomial with `h.coeff i` equal to the `p`-th root of `G.coeff (i * p)`. This is `Polynomial.contract p` applied to the image of `G` by the inverse of the Frobenius map. In characteristic `p`, `h ^ p` is the image of `Polynomial.expand k p h` by the Frobenius map (`Polynomial.map_frobenius_expand`). The coefficients of the two sides agree (`Polynomial.coeff_expand`), so `h ^ p = G`.

For a power series `g`, let `G` be the truncation of `g` below `e₀` (`PowerSeries.trunc e₀ g`). By the hypothesis, each nonzero coefficient of `G` has an index divisible by `p`, so `G = h ^ p`. The coefficients of `g - G` are zero below `e₀`, and the coefficient at `e₀` is the coefficient of `g` at `e₀`, which is not zero (`PowerSeries.coeff_trunc`). So the order of `g - h ^ p` is `e₀` (`PowerSeries.order_eq_nat`).

For the dichotomy, if some coefficient of `g` at an index not divisible by `p` is not zero, let `e₀` be the least such index (`Nat.find`). Below `e₀`, each nonzero coefficient has an index divisible by `p`, and the first result applies.

For a power series whose nonzero coefficients have indices divisible by `p`, the same argument works with `PowerSeries.expand` and `PowerSeries.map_frobenius_expand` in place of the polynomial forms.

## The choices

The characteristic is given by `CharP k p` with `Fact p.Prime`, and `PerfectField k` gives the inverse of the Frobenius map (`frobeniusEquiv`). The first result does not ask that `p` does not divide `e₀`, because the proof does not use it. The order of a power series is a value in `ℕ∞`, and the results state it as the image of a natural number.

## What is not proved

* This file proves only the algebra in one variable. It does not prove any statement on rational complete fields or on the valuations of Section 6.18 of the handbook.
* Problem 6.11.13 of the handbook stays open.

## References

* Volume 9, Section 6.18 of the singularity handbook (the step after Corollary 6.18.25).
* Mathlib, `Mathlib.Algebra.Polynomial.Expand` (`Polynomial.expand`, `Polynomial.contract` and `Polynomial.map_frobenius_expand`) and `Mathlib.RingTheory.PowerSeries.Expand` (`PowerSeries.expand` and `PowerSeries.map_frobenius_expand`).
-/

namespace Singularity

open Polynomial

open scoped PowerSeries

variable {k : Type*} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k]

/-- **A polynomial with coefficients only at multiples of `p` is a `p`-th power.** Let `k` be a perfect field of characteristic `p` and let `G` be a polynomial over `k` with `G.coeff n = 0` for each `n` not divisible by `p`. Then there is a polynomial `h` with `h ^ p = G`, and `h.coeff 0 = 0` when `G.coeff 0 = 0`. The coefficient `h.coeff i` is the `p`-th root of `G.coeff (i * p)`. -/
theorem exists_polynomial_pow_eq_of_coeff_eq_zero {G : k[X]}
    (hG : ∀ n, ¬ p ∣ n → G.coeff n = 0) :
    ∃ h : k[X], h ^ p = G ∧ (G.coeff 0 = 0 → h.coeff 0 = 0) := by
  have hp : p.Prime := Fact.out
  obtain ⟨h, hh⟩ : ∃ h : k[X], ∀ i, frobenius k p (h.coeff i) = G.coeff (i * p) := by
    refine ⟨Polynomial.contract p (G.map ((frobeniusEquiv k p).symm : k →+* k)), fun i => ?_⟩
    rw [Polynomial.coeff_contract hp.ne_zero, Polynomial.coeff_map]
    first
      | exact frobenius_apply_frobeniusEquiv_symm k p _
      | simp
  refine ⟨h, ?_, fun h0 => ?_⟩
  · rw [← Polynomial.map_frobenius_expand p h]
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_expand hp.pos]
    split_ifs with hn
    · rw [hh, Nat.div_mul_cancel hn]
    · rw [map_zero, hG n hn]
  · have h1 := hh 0
    rw [zero_mul, h0] at h1
    exact injective_frobenius k p (h1.trans (map_zero (frobenius k p)).symm)

/-- **A power series minus a `p`-th power of a polynomial, with a given order.** Let `k` be a perfect field of characteristic `p` and let `g` be a power series over `k`. Let `e₀` be a number with `PowerSeries.coeff e₀ g ≠ 0`, such that each `e < e₀` with `PowerSeries.coeff e g ≠ 0` is divisible by `p`. Then there is a polynomial `h` with `(g - h ^ p).order = e₀`, and `h.coeff 0 = 0` when the constant coefficient of `g` is zero. The polynomial `h ^ p` is the truncation of `g` below `e₀`. -/
theorem exists_polynomial_order_sub_pow_eq {g : k⟦X⟧} {e₀ : ℕ}
    (hne : PowerSeries.coeff e₀ g ≠ 0)
    (hlt : ∀ e < e₀, PowerSeries.coeff e g ≠ 0 → p ∣ e) :
    ∃ h : k[X], (g - (h : k⟦X⟧) ^ p).order = e₀ ∧
      (PowerSeries.constantCoeff g = 0 → h.coeff 0 = 0) := by
  have hG : ∀ n, ¬ p ∣ n → (PowerSeries.trunc e₀ g).coeff n = 0 := by
    intro n hn
    rw [PowerSeries.coeff_trunc]
    split_ifs with h1
    · by_contra h2
      exact hn (hlt n h1 h2)
    · rfl
  obtain ⟨h, hpow, h0⟩ := exists_polynomial_pow_eq_of_coeff_eq_zero p hG
  refine ⟨h, ?_, fun hc => h0 ?_⟩
  · rw [← Polynomial.coe_pow, hpow, PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_neg (lt_irrefl e₀),
        sub_zero]
      exact hne
    · rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hi, sub_self]
  · rw [PowerSeries.coeff_trunc]
    split_ifs
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hc]
    · rfl

/-- **A power series is a `p`-th power at the coefficients prime to `p`, or a `p`-th power of a polynomial can be taken away to get an order prime to `p`.** Let `k` be a perfect field of characteristic `p` and let `g` be a power series over `k`. Then `PowerSeries.coeff e g = 0` for each `e` not divisible by `p`, or there are a polynomial `h` and a number `n` not divisible by `p` with `(g - h ^ p).order = n`. The number `n` is the least index not divisible by `p` with a nonzero coefficient. -/
theorem exists_polynomial_not_dvd_order_sub_pow (g : k⟦X⟧) :
    (∀ e, ¬ p ∣ e → PowerSeries.coeff e g = 0) ∨
      ∃ (h : k[X]) (n : ℕ), (g - (h : k⟦X⟧) ^ p).order = n ∧ ¬ p ∣ n := by
  classical
  by_cases H : ∀ e, ¬ p ∣ e → PowerSeries.coeff e g = 0
  · exact Or.inl H
  · right
    have hex : ∃ e, ¬ p ∣ e ∧ PowerSeries.coeff e g ≠ 0 := by
      by_contra hcon
      exact H fun e he => by
        by_contra hce
        exact hcon ⟨e, he, hce⟩
    obtain ⟨hdvd, hne⟩ := Nat.find_spec hex
    have hlt : ∀ e < Nat.find hex, PowerSeries.coeff e g ≠ 0 → p ∣ e := by
      intro e he hce
      by_contra hpe
      exact Nat.find_min hex he ⟨hpe, hce⟩
    obtain ⟨h, hord, -⟩ := exists_polynomial_order_sub_pow_eq p hne hlt
    exact ⟨h, Nat.find hex, hord, hdvd⟩

/-- **A power series with coefficients only at multiples of `p` is a `p`-th power.** Let `k` be a perfect field of characteristic `p` and let `g` be a power series over `k` with `PowerSeries.coeff e g = 0` for each `e` not divisible by `p`. Then there is a power series `h` with `h ^ p = g`. The coefficient of `h` at `i` is the `p`-th root of the coefficient of `g` at `i * p`. -/
theorem exists_pow_eq_of_coeff_eq_zero {g : k⟦X⟧}
    (hg : ∀ e, ¬ p ∣ e → PowerSeries.coeff e g = 0) : ∃ h : k⟦X⟧, h ^ p = g := by
  have hp : p.Prime := Fact.out
  obtain ⟨h, hh⟩ : ∃ h : k⟦X⟧,
      ∀ i, frobenius k p (PowerSeries.coeff i h) = PowerSeries.coeff (i * p) g := by
    refine ⟨PowerSeries.mk fun i => (frobeniusEquiv k p).symm (PowerSeries.coeff (i * p) g),
      fun i => ?_⟩
    rw [PowerSeries.coeff_mk]
    exact frobenius_apply_frobeniusEquiv_symm k p _
  refine ⟨h, ?_⟩
  rw [← PowerSeries.map_frobenius_expand p hp.ne_zero (f := h)]
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_expand]
  split_ifs with hn
  · rw [hh, Nat.div_mul_cancel hn]
  · rw [map_zero, hg n hn]

end Singularity

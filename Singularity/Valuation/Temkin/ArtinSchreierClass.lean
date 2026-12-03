/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Singularity.Valuation.Temkin.ArtinSchreierRamified

/-!
# The normal form of an Artin-Schreier class

Let `p` be a prime and write `℘(x) = x^p - x`. Two elements `a` and `b` are in the same Artin-Schreier class if `a - b = ℘(d)` for some `d`. This file proves the algebra steps of the normal form of a class. In characteristic `p` the map `℘` is additive, and `b - c` is in the image of `℘` if `c^(p^n) = b`. A reduced element `ρ` has `v(ρ) > 1`, and `v(ρ)` is not the `p`-th power of a value. Such an element has the largest multiplicative value in its class, and two reduced elements of the same class have the same value. If `θ^p - θ = ρ + ℘(c)` in an extension, then `w(θ - c)^p = v(ρ)`. The file also proves two identities for the tie case of the normal form.

The valuations are multiplicative, as in the other files of the repository: `v : Valuation K Γ₀` with `Γ₀` a `LinearOrderedCommGroupWithZero`. So `v(ρ) > 1` here is a negative additive value, and the largest multiplicative value is the least additive value. The statement "the value of `ρ` is not in `p Γ`" is the hypothesis `∀ c : K, v ρ ≠ v c ^ p`. This hypothesis is weaker than the hypothesis `∀ γ : Γ₀, γ ^ p ≠ v ρ`, so the statements are also true under the second hypothesis.

Some statements of this kind are already in the repository, and this file reuses them.

* `Singularity.sub_pow_sub_self_eq` (in `Singularity.Valuation.Temkin.ArtinSchreierRamified`): in characteristic `p`, `℘(a - b) = ℘(a) - ℘(b)`.
* `Singularity.valuation_pow_sub_self_of_one_lt` and `Singularity.valuation_pow_sub_self_le_one` (in `Singularity.Valuation.ArtinSchreierValue`): if `v(d) > 1` and `p ≥ 2`, then `v(℘(d)) = v(d)^p`, and if `v(d) ≤ 1`, then `v(℘(d)) ≤ 1`.
* `Singularity.valuation_sub_pow_sub_self_eq_max` and `Singularity.valuation_le_valuation_sub_pow_sub_self` (in `Singularity.Valuation.Temkin.ArtinSchreierRamified`): the best representative in the form `ρ - ℘(c)`.
* `Singularity.valuation_pow_eq_of_one_lt_valuation_pow_sub_self` (in `Singularity.Valuation.ArtinSchreierValue`): if `v(℘(η)) > 1` and `p ≥ 2`, then `v(η)^p = v(℘(η))`.
* `Singularity.valuation_sub_pow_sub_self_eq_pow` (in `Singularity.Valuation.ArtinSchreierDistance`): if `℘(θ) = a`, `w` extends `v` and `w(θ - c) > 1`, then `v(a - ℘(c)) = w(θ - c)^p`. Here the hypothesis is on `v(ρ)` and not on `w(θ - c)`.

## Main results

* `Singularity.sum_range_pow_pow_sub_eq`: the telescoping sum `∑_{i < n} ((c^(p^i))^p - c^(p^i)) = c^(p^n) - c`.
* `Singularity.exists_pow_sub_self_eq_sub_of_pow_pow_eq`: in characteristic `p`, if `c^(p^n) = b`, then `b - c = h^p - h` for some `h`.
* `Singularity.add_pow_sub_self_eq`: in characteristic `p`, `℘(a + b) = ℘(a) + ℘(b)`.
* `Singularity.valuation_add_pow_sub_self_eq_max` and `Singularity.valuation_le_valuation_add_pow_sub_self`: the rigidity of a reduced element. If `v(ρ) > 1` and `v(ρ)` is not the `p`-th power of a value, then `v(ρ + ℘(d)) = max(v(ρ), v(℘(d)))`, so `v(ρ) ≤ v(ρ + ℘(d))` for each `d`.
* `Singularity.valuation_eq_of_sub_eq_pow_sub_self`: two reduced elements `ρ₁` and `ρ₂` with `ρ₁ - ρ₂ = ℘(d)` have the same value.
* `Singularity.valuation_sub_algebraMap_pow_eq_of_eq_add` and `Singularity.valuation_sub_algebraMap_ne_of_eq_add`: let `w` extend `v`, let `θ^p - θ = g` and `g = ρ + ℘(c)` with `v(ρ) > 1`. Then `w(θ - c)^p = v(ρ)`. If also `v(ρ)` is not the `p`-th power of a value of `K`, then `w(θ - c)` is not a value of `K`, so the value group grows.
* `Singularity.mul_add_mul_pow_eq_mul_pow_sub_self`: the identity of the tie. If `p ≠ 0`, `t = ε z` and `C = -(B ε^(p-1))`, then `C t + B t^p = B ε^p (z^p - z)`.
* `Singularity.pow_sub_self_eq_of_eq_add_mul`: the inverse presentation. In a field, if `θ^p - θ = A + D (z^p - z)` and `D ≠ 0`, then `z^p - z = -A/D - (1/D) θ + (1/D) θ^p`.

## The proof

The telescoping sum is `Finset.sum_range_sub` with `(c^(p^i))^p = c^(p^(i+1))`. This step does not use the characteristic. In characteristic `p` the map `x ↦ x^p` is additive (`add_pow_char`, `sum_pow_char`), so `℘` is additive, and `h = ∑_{i < n} c^(p^i)` has `℘(h) = c^(p^n) - c`. For the rigidity, `v(ρ) ≠ v(℘(d))`: if `v(d) ≤ 1`, then `v(℘(d)) ≤ 1 < v(ρ)`, and if `v(d) > 1`, then `v(℘(d)) = v(d)^p` (`Singularity.valuation_ne_valuation_pow_sub_self`). The value of a sum of two terms with different values is the maximum (`Valuation.map_add_of_distinct_val`). For the uniqueness, `ρ₂ = ρ₁ - ℘(d)` and `ρ₁ = ρ₂ + ℘(d)`, so each value is at most the other value. For the ramification, `℘(θ - c) = g - ℘(c) = ρ` (`Singularity.sub_pow_sub_self_eq`), so `w(℘(θ - c)) = v(ρ) > 1`, and this gives `w(θ - c)^p = v(ρ)`. The two identities of the tie are computations in the ring or in the field. The identity of the tie does not use the characteristic, but it needs `p ≠ 0`, because `ε^(p-1) ε = ε^p` is false for `p = 0` and `ε = 0`.

## What is not proved

* The module has no statement on generalized power series or on supports. It does not construct the normal form of a class, and it does not prove that a reduced element exists in a class.
* The hypothesis that `v(ρ)` is not the `p`-th power of a value is a named hypothesis. The module does not prove it for a given element.
* The valuation `w` of the extension is a hypothesis (`hw`). The module does not prove that `w` exists, and it does not prove that the extension has degree `p`.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This module does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Chapter 3, Section 3.50 (the Artin-Schreier step).
* The handbook, Volume 5, Chapter 4, Section 4.7 (the Artin-Schreier step).
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
-/

open Finset

namespace Singularity

section Telescope

variable {R : Type*} [Ring R]

/-- **The telescoping sum.** For each `c` and each `n`, `∑_{i < n} ((c^(p^i))^p - c^(p^i)) = c^(p^n) - c`. This identity does not use the characteristic. -/
theorem sum_range_pow_pow_sub_eq (p : ℕ) (c : R) (n : ℕ) :
    ∑ i ∈ range n, ((c ^ p ^ i) ^ p - c ^ p ^ i) = c ^ p ^ n - c := by
  have h : ∀ i, (c ^ p ^ i) ^ p = c ^ p ^ (i + 1) := fun i => by rw [← pow_mul, pow_succ]
  simp_rw [h]
  rw [sum_range_sub (fun i => c ^ p ^ i), pow_zero, pow_one]

end Telescope

section Additive

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

/-- In characteristic `p`, if `c^(p^n) = b`, then `b - c` is in the image of the Artin-Schreier operator: `h^p - h = b - c` with `h = ∑_{i < n} c^(p^i)`. -/
theorem exists_pow_sub_self_eq_sub_of_pow_pow_eq {b c : R} {n : ℕ} (hb : c ^ p ^ n = b) :
    ∃ h : R, h ^ p - h = b - c := by
  refine ⟨∑ i ∈ range n, c ^ p ^ i, ?_⟩
  rw [sum_pow_char, ← sum_sub_distrib, sum_range_pow_pow_sub_eq, hb]

/-- In characteristic `p`, the Artin-Schreier operator is additive: `(a + b)^p - (a + b) = (a^p - a) + (b^p - b)`. -/
theorem add_pow_sub_self_eq (a b : R) :
    (a + b) ^ p - (a + b) = (a ^ p - a) + (b ^ p - b) := by
  rw [add_pow_char]
  ring

end Additive

section Rigidity

variable {K Γ₀ : Type*} [Ring K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {p : ℕ}

/-- **The rigidity of a reduced element.** Let `p ≥ 2`, let `v(ρ) > 1` and let `v(ρ)` be no `p`-th power of a value. Then `v(ρ + (d^p - d))` is the maximum of `v(ρ)` and `v(d^p - d)` for each `d`. -/
theorem valuation_add_pow_sub_self_eq_max (hp : 2 ≤ p) {ρ : K} (hρ : 1 < v ρ)
    (hρc : ∀ c : K, v ρ ≠ v c ^ p) (d : K) :
    v (ρ + (d ^ p - d)) = max (v ρ) (v (d ^ p - d)) :=
  v.map_add_of_distinct_val (valuation_ne_valuation_pow_sub_self v hp hρ hρc d)

/-- Let `p ≥ 2`, let `v(ρ) > 1` and let `v(ρ)` be no `p`-th power of a value. Then `v(ρ) ≤ v(ρ + (d^p - d))` for each `d`. So a reduced element has the largest multiplicative value in its class, that is the least additive value. -/
theorem valuation_le_valuation_add_pow_sub_self (hp : 2 ≤ p) {ρ : K} (hρ : 1 < v ρ)
    (hρc : ∀ c : K, v ρ ≠ v c ^ p) (d : K) : v ρ ≤ v (ρ + (d ^ p - d)) := by
  rw [valuation_add_pow_sub_self_eq_max v hp hρ hρc d]
  exact le_max_left _ _

/-- **The uniqueness of the value.** Let `p ≥ 2` and let `ρ₁ - ρ₂ = d^p - d`. If `v(ρ₁) > 1`, `v(ρ₂) > 1`, and neither value is the `p`-th power of a value, then `v(ρ₁) = v(ρ₂)`. -/
theorem valuation_eq_of_sub_eq_pow_sub_self (hp : 2 ≤ p) {ρ₁ ρ₂ d : K}
    (hd : ρ₁ - ρ₂ = d ^ p - d) (h₁ : 1 < v ρ₁) (h₂ : 1 < v ρ₂)
    (hc₁ : ∀ c : K, v ρ₁ ≠ v c ^ p) (hc₂ : ∀ c : K, v ρ₂ ≠ v c ^ p) : v ρ₁ = v ρ₂ := by
  have e₂ : ρ₂ = ρ₁ - (d ^ p - d) := by rw [← hd, sub_sub_cancel]
  have e₁ : ρ₁ = ρ₂ + (d ^ p - d) := by rw [← hd, add_sub_cancel]
  refine le_antisymm ?_ ?_
  · calc v ρ₁ ≤ v (ρ₁ - (d ^ p - d)) := valuation_le_valuation_sub_pow_sub_self v hp h₁ hc₁ d
      _ = v ρ₂ := by rw [← e₂]
  · calc v ρ₂ ≤ v (ρ₂ + (d ^ p - d)) := valuation_le_valuation_add_pow_sub_self v hp h₂ hc₂ d
      _ = v ρ₁ := by rw [← e₁]

end Rigidity

section Ramification

variable {K L Γ₀ : Type*} [CommRing K] [CommRing L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] {p : ℕ} [Fact p.Prime] [CharP L p]
  {v : Valuation K Γ₀} {w : Valuation L Γ₀}

/-- **The value of the translated root.** Let `w` extend `v`, let `θ^p - θ = g` with `g ∈ K`, and let `g = ρ + (c^p - c)` with `v(ρ) > 1`. Then `w(θ - c)^p = v(ρ)`. -/
theorem valuation_sub_algebraMap_pow_eq_of_eq_add (hw : ∀ x : K, w (algebraMap K L x) = v x)
    {θ : L} {g ρ c : K} (hθ : θ ^ p - θ = algebraMap K L g) (hg : g = ρ + (c ^ p - c))
    (hρ : 1 < v ρ) : w (θ - algebraMap K L c) ^ p = v ρ := by
  have h : (θ - algebraMap K L c) ^ p - (θ - algebraMap K L c) = algebraMap K L ρ := by
    rw [sub_pow_sub_self_eq, hθ, hg, ← map_pow, ← map_sub, ← map_sub, add_sub_cancel_right]
  have h1 : 1 < w ((θ - algebraMap K L c) ^ p - (θ - algebraMap K L c)) := by rw [h, hw]; exact hρ
  rw [valuation_pow_eq_of_one_lt_valuation_pow_sub_self w (Fact.out : p.Prime).two_le h1, h, hw]

/-- **The ramification.** Under the hypotheses of `valuation_sub_algebraMap_pow_eq_of_eq_add`, if also `v(ρ)` is no `p`-th power of a value of `K`, then `w(θ - c)` is no value of an element of `K`. So the value group of `w` is larger than the value group of `v`. -/
theorem valuation_sub_algebraMap_ne_of_eq_add (hw : ∀ x : K, w (algebraMap K L x) = v x)
    {θ : L} {g ρ c : K} (hθ : θ ^ p - θ = algebraMap K L g) (hg : g = ρ + (c ^ p - c))
    (hρ : 1 < v ρ) (hρc : ∀ x : K, v ρ ≠ v x ^ p) (x : K) :
    w (θ - algebraMap K L c) ≠ v x := by
  intro h
  apply hρc x
  rw [← valuation_sub_algebraMap_pow_eq_of_eq_add hw hθ hg hρ, h]

end Ramification

section Tie

/-- **The identity of the tie.** In a commutative ring, let `p ≠ 0`, `t = ε z` and `C = -(B ε^(p-1))`. Then `C t + B t^p = B ε^p (z^p - z)`. The identity does not use the characteristic. -/
theorem mul_add_mul_pow_eq_mul_pow_sub_self {R : Type*} [CommRing R] {p : ℕ} (hp : p ≠ 0)
    {B C ε t z : R} (ht : t = ε * z) (hC : C = -(B * ε ^ (p - 1))) :
    C * t + B * t ^ p = B * ε ^ p * (z ^ p - z) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp
  rw [ht, hC, Nat.succ_sub_one, mul_pow, pow_succ]
  ring

/-- **The inverse presentation.** In a field, if `θ^p - θ = A + D (z^p - z)` and `D ≠ 0`, then `z^p - z = -A/D - (1/D) θ + (1/D) θ^p`. -/
theorem pow_sub_self_eq_of_eq_add_mul {F : Type*} [Field F] {p : ℕ} {A D θ z : F}
    (hD : D ≠ 0) (h : θ ^ p - θ = A + D * (z ^ p - z)) :
    z ^ p - z = -A / D - (1 / D) * θ + (1 / D) * θ ^ p := by
  have e : z ^ p - z = (θ ^ p - θ - A) / D := by
    rw [h, add_sub_cancel_left, mul_div_cancel_left₀ _ hD]
  rw [e]
  ring

end Tie

end Singularity

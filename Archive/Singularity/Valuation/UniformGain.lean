/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The uniform gain and the distance to the `p`-th powers

Let `N` be a field of characteristic `p` with a valuation `v`, and let `φ : N →+* N` be a ring homomorphism. Let `E` be a value with `v (φ g - g) ≤ E * v g` for each `g`. This is the multiplicative form of the additive bound `ν(φ(g) - g) ≥ ν(g) + ε`, and the condition `E < 1` is the form of `ε > 0`. We say that `φ` has the uniform gain `E`.

This file proves the abstract part of Proposition 6.16.20, parts 1 and 2, of Volume 9 of the handbook. The change `φ s - s` is near the `p`-th power `(φ b - b) ^ p`, and the distance is at most `E` times the distance of `s` from `b ^ p`. If `E < 1`, then `φ` keeps the value of each element, and `φ` keeps the distance of `s` from `b ^ p`. A lower bound for the distance of `φ s` from the `p`-th powers is a lower bound for `s`. The converse is the main statement: a lower bound `γ` for the distance of `s` from the `p`-th powers is a lower bound for `φ s`, if `E * v (s - b₀ ^ p) < γ` for one `b₀`.

The valuations are multiplicative, as in the other files of the repository: `v : Valuation N Γ₀` with `Γ₀` a `LinearOrderedCommGroupWithZero`. A small multiplicative value is a large additive value. So a lower bound for the distance in the handbook is an upper bound for `v` here, and a hypothesis `γ ≤ v (s - b ^ p)` says that `s` is not nearer than `γ` to `b ^ p`.

## Main results

* `Singularity.map_sub_self_eq_add_pow`: in a commutative ring of characteristic `p`, `φ s - s = (φ (s - b ^ p) - (s - b ^ p)) + (φ b - b) ^ p`.
* `Singularity.valuation_map_sub_self_sub_pow_le`: if `v (φ g - g) ≤ E * v g` for each `g`, then `v (φ s - s - (φ b - b) ^ p) ≤ E * v (s - b ^ p)`.
* `Singularity.valuation_map_eq_of_gain`: if also `E < 1`, then `v (φ g) = v g` for each `g`.
* `Singularity.valuation_map_sub_map_pow`: if `E < 1`, then `v (φ s - φ b ^ p) = v (s - b ^ p)`.
* `Singularity.le_valuation_sub_pow_of_map`: if `E < 1` and `γ ≤ v (φ s - b ^ p)` for each `b`, then `γ ≤ v (s - b ^ p)` for each `b`.
* `Singularity.le_valuation_map_sub_pow`: if `γ ≤ v (s - b ^ p)` for each `b` and `E * v (s - b₀ ^ p) < γ` for one `b₀`, then `γ ≤ v (φ s - b' ^ p)` for each `b'`.
* `Singularity.valuation_pow_mul_sub_mul_pow` and `Singularity.valuation_add_pow_sub_add_pow`: Lemma 6.16.17, part 2, of the handbook in pointwise form. `v (c ^ p * h - (c * b) ^ p) = v c ^ p * v (h - b ^ p)`, and in characteristic `p`, `v (h + c ^ p - (b + c) ^ p) = v (h - b ^ p)`.

## The proof

In characteristic `p` the Frobenius map is additive, so `(φ b - b) ^ p = φ b ^ p - b ^ p` (`sub_pow_char`). With `φ (s - b ^ p) = φ s - φ b ^ p` the identity is a ring identity. The identity gives `φ s - s - (φ b - b) ^ p = φ (s - b ^ p) - (s - b ^ p)`, and the bound for this element is the hypothesis on `φ`.

Let `E < 1` and `g ≠ 0`. Then `v (φ g - g) ≤ E * v g < v g`, so `v (φ g) = v ((φ g - g) + g) = v g` (`Valuation.map_add_eq_of_lt_right`). Since `φ s - φ b ^ p = φ (s - b ^ p)`, the map `φ` keeps the distance of `s` from `b ^ p`. Then a lower bound for `φ s` applied to `φ b` is a lower bound for `s` at `b`.

For the converse, let `v (φ s - b' ^ p) < γ`. Put `u = s - b₀ ^ p` and `c = φ b₀ - b₀`. The identity for `s` and `b₀` and the additivity of the Frobenius map give `s - (b' - c) ^ p = (φ s - b' ^ p) - (φ u - u)`. The first term has a value less than `γ`. The second term has a value at most `E * v u`, which is less than `γ`. So `v (s - (b' - c) ^ p) < γ` (`Valuation.map_sub_lt`). This is false by the hypothesis on `s` at `b = b' - c`.

For Lemma 6.16.17, `c ^ p * h - (c * b) ^ p = c ^ p * (h - b ^ p)`, and in characteristic `p`, `(b + c) ^ p = b ^ p + c ^ p`, so `h + c ^ p - (b + c) ^ p = h - b ^ p`.

## The choices

* The gain is a value `E` of `Γ₀` and the hypothesis is `∀ g, v (φ g - g) ≤ E * v g`. The condition `E < 1` is a separate hypothesis. It is used only where the proof needs it. The identity, the bound of `valuation_map_sub_self_sub_pow_le` and the converse `le_valuation_map_sub_pow` do not use it.
* The identity, its bound and the two statements of Lemma 6.16.17 are stated for a commutative ring. The other statements are stated for a field, so that `g ≠ 0` gives `v g ≠ 0`.
* The distance to the `p`-th powers is not a real number here. A bound for it is a statement `∀ b, γ ≤ v (s - b ^ p)` for a value `γ`.

## What is not proved

* The module has no statement on the series description, on the set of the tie, or on the supremum (the distance as a real number).
* The hypothesis `v (φ g - g) ≤ E * v g` on `φ` is a hypothesis. The module does not prove it for a given homomorphism.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 6.16 (Proposition 6.16.20 and Lemma 6.16.17).
-/

namespace Singularity

section Identity

variable {R Γ₀ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀)

/-- **map_sub_self_eq_add_pow.** Let `R` be a commutative ring of characteristic `p` and let `φ : R →+* R`. Then `φ s - s = (φ (s - b ^ p) - (s - b ^ p)) + (φ b - b) ^ p` for each `s` and `b`. -/
theorem map_sub_self_eq_add_pow (p : ℕ) [Fact p.Prime] [CharP R p] (φ : R →+* R) (s b : R) :
    φ s - s = (φ (s - b ^ p) - (s - b ^ p)) + (φ b - b) ^ p := by
  rw [sub_pow_char, map_sub, map_pow]
  ring

/-- **valuation_map_sub_self_sub_pow_le.** Let `R` have characteristic `p` and let `v (φ g - g) ≤ E * v g` for each `g`. Then `v (φ s - s - (φ b - b) ^ p) ≤ E * v (s - b ^ p)` for each `s` and `b`. The change `φ s - s` is near the `p`-th power `(φ b - b) ^ p`, and the distance is at most `E` times the distance of `s` from `b ^ p`. -/
theorem valuation_map_sub_self_sub_pow_le (p : ℕ) [Fact p.Prime] [CharP R p] (φ : R →+* R)
    {E : Γ₀} (hE : ∀ g, v (φ g - g) ≤ E * v g) (s b : R) :
    v (φ s - s - (φ b - b) ^ p) ≤ E * v (s - b ^ p) := by
  rw [map_sub_self_eq_add_pow p φ s b, add_sub_cancel_right]
  exact hE (s - b ^ p)

/-- **valuation_pow_mul_sub_mul_pow.** Lemma 6.16.17, part 2, of Volume 9 of the handbook, the multiplication. For each `c`, `h` and `b`, `v (c ^ p * h - (c * b) ^ p) = v c ^ p * v (h - b ^ p)`. -/
theorem valuation_pow_mul_sub_mul_pow (p : ℕ) (c h b : R) :
    v (c ^ p * h - (c * b) ^ p) = v c ^ p * v (h - b ^ p) := by
  rw [mul_pow, ← mul_sub, Valuation.map_mul, Valuation.map_pow]

/-- **valuation_add_pow_sub_add_pow.** Lemma 6.16.17, part 2, of Volume 9 of the handbook, the translation. Let `R` have characteristic `p`. For each `h`, `b` and `c`, `v (h + c ^ p - (b + c) ^ p) = v (h - b ^ p)`. -/
theorem valuation_add_pow_sub_add_pow (p : ℕ) [Fact p.Prime] [CharP R p] (h b c : R) :
    v (h + c ^ p - (b + c) ^ p) = v (h - b ^ p) := by
  rw [add_pow_char, add_sub_add_right_eq_sub]

end Identity

section Gain

variable {N Γ₀ : Type*} [Field N] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation N Γ₀)
  (φ : N →+* N)

/-- **valuation_map_eq_of_gain.** Let `v (φ g - g) ≤ E * v g` for each `g` and let `E < 1`. Then `v (φ g) = v g` for each `g`. -/
theorem valuation_map_eq_of_gain {E : Γ₀} (hE : ∀ g, v (φ g - g) ≤ E * v g) (hE1 : E < 1)
    (g : N) : v (φ g) = v g := by
  rcases eq_or_ne g 0 with rfl | hg
  · rw [map_zero φ]
  have hpos : 0 < v g := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hg)
  have hlt : v (φ g - g) < v g := by
    have h1 : v g * E < v g * 1 := mul_lt_mul_of_pos_left hE1 hpos
    rw [mul_one, mul_comm (v g) E] at h1
    exact lt_of_le_of_lt (hE g) h1
  have key := Valuation.map_add_eq_of_lt_right v hlt
  rwa [sub_add_cancel] at key

/-- **valuation_map_sub_map_pow.** Let `v (φ g - g) ≤ E * v g` for each `g` and let `E < 1`. Then `v (φ s - φ b ^ p) = v (s - b ^ p)` for each `s` and `b`. -/
theorem valuation_map_sub_map_pow (p : ℕ) {E : Γ₀} (hE : ∀ g, v (φ g - g) ≤ E * v g)
    (hE1 : E < 1) (s b : N) : v (φ s - φ b ^ p) = v (s - b ^ p) := by
  have h : φ s - φ b ^ p = φ (s - b ^ p) := by
    rw [map_sub, map_pow]
  rw [h]
  exact valuation_map_eq_of_gain v φ hE hE1 (s - b ^ p)

/-- **le_valuation_sub_pow_of_map.** Let `v (φ g - g) ≤ E * v g` for each `g` and let `E < 1`. If `γ ≤ v (φ s - b ^ p)` for each `b`, then `γ ≤ v (s - b ^ p)` for each `b`. A lower bound for the distance of `φ s` from the `p`-th powers is a lower bound for the distance of `s`. -/
theorem le_valuation_sub_pow_of_map (p : ℕ) {E : Γ₀} (hE : ∀ g, v (φ g - g) ≤ E * v g)
    (hE1 : E < 1) {s : N} {γ : Γ₀} (hs : ∀ b, γ ≤ v (φ s - b ^ p)) :
    ∀ b, γ ≤ v (s - b ^ p) := by
  intro b
  rw [← valuation_map_sub_map_pow v φ p hE hE1 s b]
  exact hs (φ b)

/-- **le_valuation_map_sub_pow.** Proposition 6.16.20 of Volume 9 of the handbook, the converse. Let `N` have characteristic `p` and let `v (φ g - g) ≤ E * v g` for each `g`. If `γ ≤ v (s - b ^ p)` for each `b` and `E * v (s - b₀ ^ p) < γ` for one `b₀`, then `γ ≤ v (φ s - b' ^ p)` for each `b'`. A lower bound for the distance of `s` from the `p`-th powers is a lower bound for the distance of `φ s`. The proof does not use `E < 1`. -/
theorem le_valuation_map_sub_pow (p : ℕ) [Fact p.Prime] [CharP N p] {E : Γ₀}
    (hE : ∀ g, v (φ g - g) ≤ E * v g) {s : N} {γ : Γ₀} (hs : ∀ b, γ ≤ v (s - b ^ p))
    {b₀ : N} (hb₀ : E * v (s - b₀ ^ p) < γ) : ∀ b', γ ≤ v (φ s - b' ^ p) := by
  intro b'
  refine not_lt.mp fun hlt => ?_
  have h1 := map_sub_self_eq_add_pow p φ s b₀
  have key : s - (b' - (φ b₀ - b₀)) ^ p =
      φ s - b' ^ p - (φ (s - b₀ ^ p) - (s - b₀ ^ p)) := by
    rw [sub_pow_char]
    linear_combination (-1 : N) * h1
  have h2 : v (s - (b' - (φ b₀ - b₀)) ^ p) < γ := by
    rw [key]
    exact Valuation.map_sub_lt v hlt (lt_of_le_of_lt (hE (s - b₀ ^ p)) hb₀)
  exact not_le.mpr h2 (hs (b' - (φ b₀ - b₀)))

end Gain

end Singularity

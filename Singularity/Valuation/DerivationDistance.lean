/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Derivation.Basic
import Singularity.Valuation.DenseSubfield

/-!
# The distance bound of a bounded derivation

Let `v` be a valuation on a field `N` and let `D : N → N` be an additive map with a bound `v (D g) ≤ C * v g` for each `g`. This is the multiplicative form of the additive bound `ν(D g) ≥ ν(g) - c`. If `D a = 0`, then `D h = D (h - a)`, so `v (D h) ≤ C * v (h - a)`. Thus an element `h` with `D h ≠ 0` has a distance at least `C⁻¹ * v (D h)` from each element of the kernel of `D`. In characteristic `p` each `p`-th power is in the kernel of a derivation, so an element `t` with `D t = 1` has a bounded distance from the `p`-th powers.

The statements are the algebra steps of three arguments of the handbook on the immediate extensions of the henselization of a rational function field. The first argument: a field of smaller transcendence degree is not dense, because a derivation is zero on it and is not zero on the generator. The second argument: the distance of the generator from the `p`-th powers is bounded by its distance from the base. The third argument: a purely inseparable step with no derivative in the immediate direction is ramified. For the third argument the file gives the value of `y - c ^ p` for `y = g ^ p + r`, and the value `w (η - g) ^ p = w r` for a root `η` of `η ^ p = g ^ p + r`.

The valuations are multiplicative, as in the other files of the repository: `v : Valuation N Γ₀` with `Γ₀` a `LinearOrderedCommGroupWithZero`. A small multiplicative value is a large additive value. So "`h` is far from `a`" is a lower bound for `v (h - a)`.

## Main results

* `Singularity.valuation_apply_le_mul_valuation_sub`: if `v (D g) ≤ C * v g` for each `g` and `D a = 0`, then `v (D h) ≤ C * v (h - a)`.
* `Singularity.inv_mul_valuation_apply_le_valuation_sub`: if also `C ≠ 0`, then `C⁻¹ * v (D h) ≤ v (h - a)`.
* `Singularity.valuation_sub_ne_zero_of_apply_ne_zero`: if `D h ≠ 0` and `D a = 0`, then `v (h - a) ≠ 0`.
* `Singularity.inv_mul_valuation_apply_le_of_forall_mem`: if `D` is zero on a set `L`, then `C⁻¹ * v (D h) ≤ v (h - a)` for each `a ∈ L`.
* `Singularity.not_forall_exists_valuation_sub_lt`: if `D` is zero on `L` and `D h ≠ 0`, then `h` is not in the closure of `L`: there is a nonzero value `γ` with `γ ≤ v (h - a)` for each `a ∈ L`.
* `Singularity.not_denseSubfield_of_bound`: if the bound is `v c₀` for a nonzero `c₀ ∈ N`, `D` is zero on a subfield `E` and `D h ≠ 0`, then `E` is not dense (`DenseSubfield`).
* `Singularity.derivation_apply_pow_char_eq_zero`: in characteristic `p`, `D (c ^ p) = 0` for each derivation `D` and each `c`.
* `Singularity.valuation_derivation_le_mul_valuation_sub_pow`: for a bounded derivation, `v (D t) ≤ C * v (t - c ^ p)` for each `c`.
* `Singularity.one_le_mul_valuation_sub_pow` and `Singularity.inv_le_valuation_sub_pow`: if `D t = 1`, then `1 ≤ C * v (t - c ^ p)` and `C⁻¹ ≤ v (t - c ^ p)`.
* `Singularity.valuation_sum_mul_apply_le`: if `v (D i g) ≤ C i * v g` and `v (c i) * C i ≤ B` for each `i`, then `v (∑ i, c i * D i g) ≤ B * v g`.
* `Singularity.valuation_sum_mul_apply_le_mul_valuation_sub`: if also `∑ i, c i * D i a = 0`, then `v (∑ i, c i * D i h) ≤ B * v (h - a)`.
* `Singularity.sub_pow_char_of_eq_add`: in characteristic `p`, if `y = g ^ p + r`, then `y - c ^ p = (g - c) ^ p + r`.
* `Singularity.valuation_sub_pow_char_eq_max`: if also `v r ≠ v (g - c) ^ p`, then `v (y - c ^ p) = max (v (g - c) ^ p) (v r)`.
* `Singularity.valuation_sub_pow_eq_of_pow_eq_add`: in characteristic `p`, if `η ^ p = g ^ p + r`, then `w (η - g) ^ p = w r`.

## The proof

The map `D` is additive, so `D (h - a) = D h - D a = D h`, and the bound for `h - a` is the first statement. Multiplication by `C⁻¹` gives the lower bound for `v (h - a)`. If `v (h - a) = 0`, then the bound gives `v (D h) = 0`, so `D h = 0`. The statement on the closure takes `γ = C⁻¹ * v (D h)`. For a subfield `E`, density with `y = D h / c₀` gives `a ∈ E` with `v (h - a) < v c₀⁻¹ * v (D h)`, against the lower bound. The Leibniz rule gives `D (c ^ p) = p • c ^ (p - 1) • D c`, and `p = 0` in `N`. The bound for the combined map is the ultrametric inequality `Valuation.map_sum_le`, and the combined map is additive. In characteristic `p` the Frobenius map is additive: `(g - c) ^ p = g ^ p - c ^ p` (`sub_pow_char`). This gives `y - c ^ p = (g - c) ^ p + r` and `(η - g) ^ p = r`. The value of a sum of two terms with different values is the larger value (`Valuation.map_add_of_distinct_val`).

## What is not proved

* The module has no statement on henselizations. It does not prove that a field of smaller transcendence degree is not dense in the henselization, and it does not prove that a step is immediate or ramified.
* The bound `v (D g) ≤ C * v g` of the derivation is a hypothesis. The module does not prove that a given derivation is bounded.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 5, Chapter 4 (the immediate extensions of the henselization of a rational function field).
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
* S. D. Cutkosky, F.-V. Kuhlmann and A. Rzepka, On the computation of Kähler differentials and characterizations of Galois extensions with independent defect, Math. Nachr. 298 (2025).
-/

namespace Singularity

section Additive

variable {N Γ₀ : Type*} [Field N] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation N Γ₀)

/-- **The distance from the kernel.** Let `D : N →+ N` be additive with `v (D g) ≤ C * v g` for each `g`. If `D a = 0`, then `v (D h) ≤ C * v (h - a)`. -/
theorem valuation_apply_le_mul_valuation_sub (D : N →+ N) {C : Γ₀}
    (hD : ∀ g, v (D g) ≤ C * v g) (h : N) {a : N} (ha : D a = 0) :
    v (D h) ≤ C * v (h - a) := by
  have key := hD (h - a)
  rwa [map_sub, ha, sub_zero] at key

/-- **The lower bound for the distance.** Let `D : N →+ N` be additive with `v (D g) ≤ C * v g` for each `g` and `C ≠ 0`. If `D a = 0`, then `C⁻¹ * v (D h) ≤ v (h - a)`. -/
theorem inv_mul_valuation_apply_le_valuation_sub (D : N →+ N) {C : Γ₀} (hC : C ≠ 0)
    (hD : ∀ g, v (D g) ≤ C * v g) (h : N) {a : N} (ha : D a = 0) :
    C⁻¹ * v (D h) ≤ v (h - a) := by
  have key := mul_le_mul' (le_refl C⁻¹) (valuation_apply_le_mul_valuation_sub v D hD h ha)
  rwa [inv_mul_cancel_left₀ hC] at key

/-- **The distance is not zero.** Let `D : N →+ N` be additive with `v (D g) ≤ C * v g` for each `g`. If `D h ≠ 0` and `D a = 0`, then `v (h - a) ≠ 0`. -/
theorem valuation_sub_ne_zero_of_apply_ne_zero (D : N →+ N) {C : Γ₀}
    (hD : ∀ g, v (D g) ≤ C * v g) {h : N} (hh : D h ≠ 0) {a : N} (ha : D a = 0) :
    v (h - a) ≠ 0 := by
  intro h0
  have key := valuation_apply_le_mul_valuation_sub v D hD h ha
  rw [h0, mul_zero] at key
  exact (Valuation.ne_zero_iff v).mpr hh (le_zero_iff.mp key)

/-- **The distance from a set in the kernel.** Let `D : N →+ N` be additive with `v (D g) ≤ C * v g` for each `g` and `C ≠ 0`. If `D` is zero on the set `L`, then `C⁻¹ * v (D h) ≤ v (h - a)` for each `a ∈ L`. -/
theorem inv_mul_valuation_apply_le_of_forall_mem (D : N →+ N) {C : Γ₀} (hC : C ≠ 0)
    (hD : ∀ g, v (D g) ≤ C * v g) {L : Set N} (hL : ∀ a ∈ L, D a = 0) (h : N) :
    ∀ a ∈ L, C⁻¹ * v (D h) ≤ v (h - a) :=
  fun a ha => inv_mul_valuation_apply_le_valuation_sub v D hC hD h (hL a ha)

/-- **A set in the kernel is not dense at `h`.** Let `D : N →+ N` be additive with `v (D g) ≤ C * v g` for each `g` and `C ≠ 0`. If `D` is zero on the set `L` and `D h ≠ 0`, then `h` is not in the closure of `L`: it is false that for each nonzero `γ` there is `a ∈ L` with `v (h - a) < γ`. -/
theorem not_forall_exists_valuation_sub_lt (D : N →+ N) {C : Γ₀} (hC : C ≠ 0)
    (hD : ∀ g, v (D g) ≤ C * v g) {L : Set N} (hL : ∀ a ∈ L, D a = 0) {h : N}
    (hh : D h ≠ 0) : ¬ ∀ γ : Γ₀, γ ≠ 0 → ∃ a ∈ L, v (h - a) < γ := by
  intro H
  obtain ⟨a, ha, hlt⟩ :=
    H (C⁻¹ * v (D h)) (mul_ne_zero (inv_ne_zero hC) ((Valuation.ne_zero_iff v).mpr hh))
  exact not_lt.mpr (inv_mul_valuation_apply_le_of_forall_mem v D hC hD hL h a ha) hlt

/-- **A subfield in the kernel is not dense.** Let `c₀ ∈ N` be nonzero and let `D : N →+ N` be additive with `v (D g) ≤ v c₀ * v g` for each `g`. If `D` is zero on the subfield `E` and `D h ≠ 0` for some `h`, then `E` is not dense in `N` (`DenseSubfield`). The bound is the value of an element, because the definition of `DenseSubfield` uses the values of elements as distances. -/
theorem not_denseSubfield_of_bound (D : N →+ N) {c₀ : N} (hc₀ : c₀ ≠ 0)
    (hD : ∀ g, v (D g) ≤ v c₀ * v g) {E : Subfield N} (hE : ∀ a ∈ E, D a = 0) {h : N}
    (hh : D h ≠ 0) : ¬ DenseSubfield v E := by
  intro H
  obtain ⟨a, ha, hlt⟩ := H h (D h / c₀) (div_ne_zero hh hc₀)
  rw [map_div₀, div_eq_inv_mul] at hlt
  exact not_lt.mpr (inv_mul_valuation_apply_le_valuation_sub v D
    ((Valuation.ne_zero_iff v).mpr hc₀) hD h (hE a ha)) hlt

end Additive

section Derivation

/-- **A derivation kills the `p`-th powers.** Let `A` be a commutative ring of characteristic `p` and let `D` be a derivation of `A` over `R`. Then `D (c ^ p) = 0` for each `c ∈ A`. The case of a derivation over `ℤ` of a field is `Singularity.Algebra.derivation_pow_char_eq_zero` in `Singularity/Algebra/SamuelExamples.lean`. -/
theorem derivation_apply_pow_char_eq_zero {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [CharP A p] (D : Derivation R A A) (c : A) : D (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

variable {R N Γ₀ : Type*} [CommRing R] [Field N] [Algebra R N]
  [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation N Γ₀)

/-- **The distance from the `p`-th powers.** Let `N` have characteristic `p` and let `D` be a derivation of `N` over `R` with `v (D g) ≤ C * v g` for each `g`. Then `v (D t) ≤ C * v (t - c ^ p)` for each `c`. -/
theorem valuation_derivation_le_mul_valuation_sub_pow (p : ℕ) [CharP N p]
    (D : Derivation R N N) {C : Γ₀} (hD : ∀ g, v (D g) ≤ C * v g) (t c : N) :
    v (D t) ≤ C * v (t - c ^ p) := by
  have key := hD (t - c ^ p)
  rwa [map_sub, derivation_apply_pow_char_eq_zero p D c, sub_zero] at key

/-- **An element with derivative 1 is far from the `p`-th powers.** Let `N` have characteristic `p` and let `D` be a derivation of `N` over `R` with `v (D g) ≤ C * v g` for each `g`. If `D t = 1`, then `1 ≤ C * v (t - c ^ p)` for each `c`. -/
theorem one_le_mul_valuation_sub_pow (p : ℕ) [CharP N p] (D : Derivation R N N) {C : Γ₀}
    (hD : ∀ g, v (D g) ≤ C * v g) {t : N} (ht : D t = 1) (c : N) :
    1 ≤ C * v (t - c ^ p) := by
  have key := valuation_derivation_le_mul_valuation_sub_pow v p D hD t c
  rwa [ht, map_one] at key

/-- **The lower bound for the distance from the `p`-th powers.** Let `N` have characteristic `p` and let `D` be a derivation of `N` over `R` with `v (D g) ≤ C * v g` for each `g` and `C ≠ 0`. If `D t = 1`, then `C⁻¹ ≤ v (t - c ^ p)` for each `c`. -/
theorem inv_le_valuation_sub_pow (p : ℕ) [CharP N p] (D : Derivation R N N) {C : Γ₀}
    (hC : C ≠ 0) (hD : ∀ g, v (D g) ≤ C * v g) {t : N} (ht : D t = 1) (c : N) :
    C⁻¹ ≤ v (t - c ^ p) := by
  have key := mul_le_mul' (le_refl C⁻¹) (one_le_mul_valuation_sub_pow v p D hD ht c)
  rwa [mul_one, inv_mul_cancel_left₀ hC] at key

end Derivation

section Combined

variable {N Γ₀ : Type*} [Field N] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation N Γ₀)

/-- **The bound of a combined map.** Let `D i : N →+ N` have the bounds `v (D i g) ≤ C i * v g`, let `c i ∈ N`, and let `v (c i) * C i ≤ B` for each `i`. Then `v (∑ i, c i * D i g) ≤ B * v g` for each `g`. -/
theorem valuation_sum_mul_apply_le {n : ℕ} (D : Fin n → N →+ N) (C : Fin n → Γ₀)
    (c : Fin n → N) (hD : ∀ i g, v (D i g) ≤ C i * v g) {B : Γ₀}
    (hB : ∀ i, v (c i) * C i ≤ B) (g : N) :
    v (∑ i, c i * D i g) ≤ B * v g := by
  refine Valuation.map_sum_le v fun i _ => ?_
  rw [map_mul]
  calc v (c i) * v (D i g) ≤ v (c i) * (C i * v g) := mul_le_mul' le_rfl (hD i g)
    _ = v (c i) * C i * v g := (mul_assoc _ _ _).symm
    _ ≤ B * v g := mul_le_mul' (hB i) le_rfl

/-- **The distance bound of a combined map.** Let `D i : N →+ N` have the bounds `v (D i g) ≤ C i * v g`, let `c i ∈ N`, and let `v (c i) * C i ≤ B` for each `i`. If `∑ i, c i * D i a = 0`, then `v (∑ i, c i * D i h) ≤ B * v (h - a)`. -/
theorem valuation_sum_mul_apply_le_mul_valuation_sub {n : ℕ} (D : Fin n → N →+ N)
    (C : Fin n → Γ₀) (c : Fin n → N) (hD : ∀ i g, v (D i g) ≤ C i * v g) {B : Γ₀}
    (hB : ∀ i, v (c i) * C i ≤ B) (h : N) {a : N} (ha : ∑ i, c i * D i a = 0) :
    v (∑ i, c i * D i h) ≤ B * v (h - a) := by
  have key : ∑ i, c i * D i (h - a) = ∑ i, c i * D i h := by
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ha, sub_zero]
  rw [← key]
  exact valuation_sum_mul_apply_le v D C c hD hB (h - a)

end Combined

section CharP

variable {N Γ₀ : Type*} [Field N] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation N Γ₀)
  (p : ℕ) [Fact p.Prime]

/-- **The radical step: the difference.** Let `N` have characteristic `p`. If `y = g ^ p + r`, then `y - c ^ p = (g - c) ^ p + r` for each `c`. -/
theorem sub_pow_char_of_eq_add [CharP N p] {y g r : N} (hy : y = g ^ p + r) (c : N) :
    y - c ^ p = (g - c) ^ p + r := by
  rw [hy, sub_pow_char, add_sub_right_comm]

/-- **The radical step: the value.** Let `N` have characteristic `p`. If `y = g ^ p + r` and `v r ≠ v (g - c) ^ p`, then `v (y - c ^ p) = max (v (g - c) ^ p) (v r)`. -/
theorem valuation_sub_pow_char_eq_max [CharP N p] {y g r : N} (hy : y = g ^ p + r) (c : N)
    (hr : v r ≠ v (g - c) ^ p) : v (y - c ^ p) = max (v (g - c) ^ p) (v r) := by
  have hne : v ((g - c) ^ p) ≠ v r := by
    rw [map_pow]
    exact hr.symm
  rw [sub_pow_char_of_eq_add p hy c, Valuation.map_add_of_distinct_val v hne, map_pow]

/-- **The radical step: the value of the root.** Let `w` be a valuation on a field `M` of characteristic `p`. If `η ^ p = g ^ p + r`, then `w (η - g) ^ p = w r`. -/
theorem valuation_sub_pow_eq_of_pow_eq_add {M Γ₁ : Type*} [Field M]
    [LinearOrderedCommGroupWithZero Γ₁] (w : Valuation M Γ₁) [CharP M p] {η g r : M}
    (hη : η ^ p = g ^ p + r) : w (η - g) ^ p = w r := by
  rw [← map_pow, sub_pow_char, hη, add_sub_cancel_left]

end CharP

end Singularity

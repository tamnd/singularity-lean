/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.RingTheory.MvPowerSeries.Expand

/-!
# Roots of `p^e`-th powers along a ring map

Two facts in exponential characteristic `p` for the arcs in several variables of step T of item
F36 of the plan for Statement F (issue #1434). The first reads off the coefficients of a power
series raised to the power `p^e`: the coefficient at `p^e u` is the `p^e`-th power of the
coefficient at `u`. The second is a subfield attached to a subfield `D` of a field `P` and a ring
map `φ` from `D`: the `y ∈ P` whose power `y^(p^e)` lies in `D` and is sent by `φ` to a `p^e`-th
power. It is closed under inverses because a ring map sends the inverse of `x` to an inverse of
`φ(x)`, and a `p^e`-th power is a unit only if its root is one.

## Main results

* `Singularity.coeff_pow_expChar_pow_smul`: the coefficient of `f^(p^e)` at `p^e u` is the
  `p^e`-th power of the coefficient of `f` at `u`.
* `Singularity.powRootField`: the members `y` of a field with `y^(p^e)` in a subfield `D` on
  which a ring map `φ` takes a `p^e`-th power.
* `Singularity.mem_powRootField`: membership in this subfield, with the powers written out.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity

/-- In exponential characteristic `p`, the coefficient of `f^(p^e)` at the exponent `p^e u` is
the `p^e`-th power of the coefficient of `f` at `u`. -/
theorem coeff_pow_expChar_pow_smul {σ R : Type*} [CommRing R] (p : ℕ) [ExpChar R p]
    (f : MvPowerSeries σ R) (e : ℕ) (u : σ →₀ ℕ) :
    coeff (p ^ e • u) (f ^ p ^ e) = coeff u f ^ p ^ e := by
  rw [← map_iterateFrobenius_expand p (expChar_pos R p).ne' f e, coeff_map, coeff_expand_smul,
    iterateFrobenius_def]

section PowRoot

variable {P R : Type*} [Field P] [CommRing R] (p : ℕ) [ExpChar P p] [ExpChar R p]

/-- For a subfield `D` of `P` and a ring map `φ : D → R`, the subfield of the `y ∈ P` such that
`y^(p^e)` lies in `D` and `φ(y^(p^e))` is a `p^e`-th power in `R`. -/
def powRootField (D : Subfield P) (φ : D →+* R) (e : ℕ) : Subfield P where
  carrier := {y | ∃ x : D, (x : P) = iterateFrobenius P p e y ∧
    ∃ g : R, φ x = iterateFrobenius R p e g}
  zero_mem' := ⟨0, by rw [Subfield.coe_zero, map_zero], 0, by rw [map_zero φ, map_zero]⟩
  one_mem' := ⟨1, by rw [Subfield.coe_one, map_one], 1, by rw [map_one φ, map_one]⟩
  add_mem' := by
    rintro y₁ y₂ ⟨x₁, hx₁, g₁, hg₁⟩ ⟨x₂, hx₂, g₂, hg₂⟩
    exact ⟨x₁ + x₂, by rw [Subfield.coe_add, hx₁, hx₂, map_add], g₁ + g₂,
      by rw [map_add φ, hg₁, hg₂, map_add]⟩
  mul_mem' := by
    rintro y₁ y₂ ⟨x₁, hx₁, g₁, hg₁⟩ ⟨x₂, hx₂, g₂, hg₂⟩
    exact ⟨x₁ * x₂, by rw [Subfield.coe_mul, hx₁, hx₂, map_mul], g₁ * g₂,
      by rw [map_mul φ, hg₁, hg₂, map_mul]⟩
  neg_mem' := by
    rintro y ⟨x, hx, g, hg⟩
    exact ⟨-x, by rw [Subfield.coe_neg, hx, map_neg], -g, by rw [map_neg φ, hg, map_neg]⟩
  inv_mem' := by
    rintro y ⟨x, hx, g, hg⟩
    refine ⟨x⁻¹, by rw [Subfield.coe_inv, hx, map_inv₀], ?_⟩
    by_cases hx0 : x = 0
    · exact ⟨0, by rw [hx0, inv_zero, map_zero φ, map_zero]⟩
    have h1 : φ x * φ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have hu : IsUnit g := by
      have h2 : IsUnit (φ x) := isUnit_iff_exists_inv.2 ⟨_, h1⟩
      rw [hg, iterateFrobenius_def] at h2
      exact (isUnit_pow_iff (expChar_pow_pos R p e).ne').1 h2
    refine ⟨↑hu.unit⁻¹, ?_⟩
    calc φ x⁻¹ = φ x⁻¹ * iterateFrobenius R p e (g * ↑hu.unit⁻¹) := by
          rw [hu.mul_val_inv, map_one, mul_one]
      _ = (φ x * φ x⁻¹) * iterateFrobenius R p e ↑hu.unit⁻¹ := by
          rw [map_mul, ← hg]
          ring
      _ = iterateFrobenius R p e ↑hu.unit⁻¹ := by rw [h1, one_mul]

/-- Membership in `Singularity.powRootField`, with the powers written out. -/
theorem mem_powRootField {D : Subfield P} {φ : D →+* R} {e : ℕ} {y : P} :
    y ∈ powRootField p D φ e ↔
      ∃ x : D, (x : P) = y ^ p ^ e ∧ ∃ g : R, φ x = g ^ p ^ e :=
  Iff.rfl

end PowRoot

end Singularity

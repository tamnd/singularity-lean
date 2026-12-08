/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Spectrum.Prime.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# One blowup resolves the surface `z^2 + x^3 + y^3 = 0` in characteristic 2

Handbook: Volume 10, Example 2.5.1 and Proposition 2.5.2.

Let `X = V(f)` with `f = z^2 + x^3 + y^3` over a perfect field `k` of characteristic 2 that contains
a primitive cube root of unity `ω`, let `𝔪 = (x, y, z)` and `J = (z^2) + z 𝔪^2 + 𝔪^4`. Proposition
2.5.2 says that the blowup `W` of `X` along `𝔪 J` is a strong resolution of `X`. This file proves
the algebraic steps of Example 2.5.1 and of the proof of Proposition 2.5.2. The identities hold in
every commutative ring, with the hypotheses written out. In characteristic 2 a sign does not
matter, and the statements below keep the signs of a general ring.

## Main results

* `Singularity.DFourOneIdeal.zeroLocus_mul_idealJ`: Proposition 2.5.2, first claim. Since
  `𝔪^4 ⊆ J ⊆ 𝔪`, `V(𝔪 J) = V(𝔪)`.
* `Singularity.DFourOneIdeal.eq_zero_of_singular`: Step 1. In a domain, a zero of `f` where the
  partial derivatives `x^2` and `y^2` of characteristic 2 vanish is the origin.
* `Singularity.DFourOneIdeal.maxIdeal_chart` and `Singularity.DFourOneIdeal.idealJ_chart`: Step 8.
  On chart 1 of `Bl_𝔪 X`, with `y = x y_1`, `z = x z_1` and `g = z_1^2 + x (1 + y_1^3) = 0`, the
  ideal `𝔪` becomes `(x)`, and `J` becomes `(𝔪 𝒪)^3 I_Q` with `I_Q = (x, z_1, 1 + y_1^3)`
  (`Singularity.DFourOneIdeal.mul_idealJ_chart` for `𝔪 J`). Chart 2 is the same with `x` and `y`
  exchanged (`Singularity.DFourOneIdeal.idealJ_swap`). On chart 3, `J` is the unit ideal
  (`Singularity.DFourOneIdeal.idealJ_chart_three`).
* `Singularity.DFourOneIdeal.chart_singular` and `Singularity.DFourOneIdeal.chart_singular_roots`:
  Step 2. In a domain, the singular points of chart 1 in characteristic 2 have `x = z_1 = 0` and
  `y_1` a root of `1 + y_1^3 = (y_1 + 1)(y_1 + ω)(y_1 + ω^2)`
  (`Singularity.DFourOneIdeal.one_add_cube_eq`).
* `Singularity.DFourOneIdeal.chart_three_regular`: Step 2, chart 3 is regular, since the
  derivative `x_2^3 + y_2^3` does not vanish on it.
* `Singularity.DFourOneIdeal.local_form` and `Singularity.DFourOneIdeal.isUnit_eps_zero` (with
  `_one` and `_two`): Step 6. Near `q_j`, with `u = y_1 + ω^j` and the unit `ε_j`, the surface is
  `z_1^2 = x' u` for `x' = x ε_j`.
* `Singularity.DFourOneIdeal.blowup_chart_one`, `blowup_chart_two`, `blowup_chart_three` and
  `boundary_crossing`: Step 6. These are the three charts of the blowup of `q_j` with their strict
  transforms `z'^2 = u'`, `z''^2 = x''` and `ab = 1`, and the boundary `(x') = (u z''^2)` at the
  crossing point.

## What is not proved

The claims of Proposition 2.5.2 about schemes are not formalized here. These are that
`Bl_{𝔪 J} X = Bl_{I_Q} X_1`, which needs the blowup of a product of ideals [Stacks, Tag 080A], that
`W` is regular, that `ρ⁻¹(0)` is a divisor with simple normal crossings and dual graph `D_4`, and
that `𝔪 𝒪_W` is the ideal of `2 Ẽ + F_0 + F_1 + F_2`. The library does not have the blowup of a
product of ideals as an iterated blowup.
-/

namespace Singularity.DFourOneIdeal

open Ideal

variable {R : Type*} [CommRing R]

section Ideals

/-- The ideal `𝔪 = (x, y, z)` of Example 2.5.1. -/
def maxIdeal (x y z : R) : Ideal R :=
  span {x, y, z}

/-- The ideal `J = (z^2) + z 𝔪^2 + 𝔪^4` of Step 8 of Example 2.5.1. -/
def idealJ (x y z : R) : Ideal R :=
  span {z ^ 2} ⊔ span {z} * maxIdeal x y z ^ 2 ⊔ maxIdeal x y z ^ 4

variable (x y z : R)

theorem pow_four_le_idealJ : maxIdeal x y z ^ 4 ≤ idealJ x y z :=
  le_sup_right

theorem idealJ_le : idealJ x y z ≤ maxIdeal x y z := by
  have hz : z ∈ maxIdeal x y z := subset_span (by simp)
  refine sup_le (sup_le ?_ (mul_le_right.trans (pow_le_self two_ne_zero)))
    (pow_le_self four_ne_zero)
  rw [span_le, Set.singleton_subset_iff, pow_two]
  exact (maxIdeal x y z).mul_mem_left z hz

/-- `𝔪 J` and `𝔪` have the same radical, since `𝔪^5 ⊆ 𝔪 J ⊆ 𝔪`. -/
theorem radical_mul_idealJ :
    (maxIdeal x y z * idealJ x y z).radical = (maxIdeal x y z).radical := by
  refine le_antisymm (radical_mono mul_le_left) ?_
  have h5 : maxIdeal x y z ^ (4 + 1) ≤ maxIdeal x y z * idealJ x y z := by
    rw [pow_succ']
    exact mul_mono_right (pow_four_le_idealJ x y z)
  calc (maxIdeal x y z).radical = (maxIdeal x y z ^ (4 + 1)).radical := by
        rw [radical_pow]
        norm_num
    _ ≤ _ := radical_mono h5

/-- **`V(𝔪 J) = V(𝔪)`** (Proposition 2.5.2 of Volume 10, first claim). -/
theorem zeroLocus_mul_idealJ :
    PrimeSpectrum.zeroLocus ((maxIdeal x y z * idealJ x y z : Ideal R) : Set R) =
      PrimeSpectrum.zeroLocus (maxIdeal x y z : Set R) := by
  rw [← PrimeSpectrum.zeroLocus_radical (maxIdeal x y z * idealJ x y z), radical_mul_idealJ,
    PrimeSpectrum.zeroLocus_radical]

theorem maxIdeal_swap : maxIdeal x y z = maxIdeal y x z := by
  rw [maxIdeal, maxIdeal, Set.insert_comm]

/-- `J` is symmetric in `x` and `y`, so chart 2 is chart 1 with `x` and `y` exchanged. -/
theorem idealJ_swap : idealJ x y z = idealJ y x z := by
  rw [idealJ, idealJ, maxIdeal_swap]

end Ideals

section Singular

/-- **The singular locus is the origin** (Example 2.5.1, Step 1). In a domain, let `x, y, z`
satisfy `z^2 + x^3 + y^3 = 0`, and let the partial derivatives `3 x^2 = x^2` and `3 y^2 = y^2` of
characteristic 2 vanish. Then `x = y = z = 0`. -/
theorem eq_zero_of_singular [IsDomain R] {x y z : R} (hf : z ^ 2 + x ^ 3 + y ^ 3 = 0)
    (hx : x ^ 2 = 0) (hy : y ^ 2 = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx0 : x = 0 := (pow_eq_zero_iff two_ne_zero).1 hx
  have hy0 : y = 0 := (pow_eq_zero_iff two_ne_zero).1 hy
  subst hx0 hy0
  refine ⟨rfl, rfl, (pow_eq_zero_iff two_ne_zero).1 ?_⟩
  linear_combination hf

/-- The cubic splits: if `ω^2 + ω + 1 = 0`, then `1 + y^3 = (y + 1)(y + ω)(y + ω^2)`. -/
theorem one_add_cube_eq {ω : R} (hω : ω ^ 2 + ω + 1 = 0) (y : R) :
    1 + y ^ 3 = (y + 1) * (y + ω) * (y + ω ^ 2) := by
  linear_combination (-(y + 1) * (y + ω - 1)) * hω

/-- **The singular points of chart 1** (Example 2.5.1, Step 2). In a domain, let
`g = z_1^2 + x (1 + y_1^3) = 0`, and let the partial derivatives `1 + y_1^3` and `3 x y_1^2 = x y_1^2`
of characteristic 2 vanish. Then `x = z_1 = 0` and `y_1^3 = -1`. -/
theorem chart_singular [IsDomain R] {x y₁ z₁ : R} (hg : z₁ ^ 2 + x * (1 + y₁ ^ 3) = 0)
    (h1 : 1 + y₁ ^ 3 = 0) (h2 : x * y₁ ^ 2 = 0) : x = 0 ∧ z₁ = 0 ∧ y₁ ^ 3 = -1 := by
  have hy : y₁ ≠ 0 := fun h => by
    rw [h] at h1
    simp at h1
  have hx : x = 0 := (mul_eq_zero.1 h2).resolve_right (pow_ne_zero 2 hy)
  subst hx
  refine ⟨rfl, (pow_eq_zero_iff two_ne_zero).1 (by linear_combination hg), ?_⟩
  linear_combination h1

/-- The singular points of chart 1 are the three points `q_j` (Example 2.5.1, Step 2): `y_1` is a
root of one of the factors `y_1 + 1`, `y_1 + ω`, `y_1 + ω^2`. In characteristic 2 this says
`y_1 = ω^j`. -/
theorem chart_singular_roots [IsDomain R] {ω y₁ : R} (hω : ω ^ 2 + ω + 1 = 0)
    (h1 : 1 + y₁ ^ 3 = 0) : y₁ + 1 = 0 ∨ y₁ + ω = 0 ∨ y₁ + ω ^ 2 = 0 := by
  rw [one_add_cube_eq hω, mul_eq_zero, mul_eq_zero] at h1
  tauto

/-- **Chart 3 is regular** (Example 2.5.1, Step 2). On `1 + z (x_2^3 + y_2^3) = 0` the partial
derivative `x_2^3 + y_2^3` with respect to `z` does not vanish. -/
theorem chart_three_regular [Nontrivial R] {z x₂ y₂ : R} (h : 1 + z * (x₂ ^ 3 + y₂ ^ 3) = 0) :
    x₂ ^ 3 + y₂ ^ 3 ≠ 0 := fun h0 => by
  rw [h0, mul_zero, add_zero] at h
  exact one_ne_zero h

end Singular

section Charts

variable {x y₁ z₁ : R}

/-- **`𝔪` on chart 1** (Example 2.5.1, Step 8). With `y = x y_1` and `z = x z_1`, `𝔪 = (x)`. -/
theorem maxIdeal_chart : maxIdeal x (x * y₁) (x * z₁) = span {x} := by
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ (rfl | rfl | rfl)
    · exact mem_span_singleton_self _
    · exact mem_span_singleton.2 (dvd_mul_right _ _)
    · exact mem_span_singleton.2 (dvd_mul_right _ _)
  · rintro _ rfl
    exact subset_span (by simp)

/-- **`J` on chart 1** (Example 2.5.1, Step 8). With `y = x y_1`, `z = x z_1` and
`g = z_1^2 + x (1 + y_1^3) = 0`, `J 𝒪 = (𝔪 𝒪)^3 I_Q` with `I_Q = (x, z_1, 1 + y_1^3)`. -/
theorem idealJ_chart (hg : z₁ ^ 2 + x * (1 + y₁ ^ 3) = 0) :
    idealJ x (x * y₁) (x * z₁) = maxIdeal x (x * y₁) (x * z₁) ^ 3 * span {x, z₁, 1 + y₁ ^ 3} := by
  rw [idealJ, maxIdeal_chart, span_singleton_pow, span_singleton_pow, span_singleton_pow,
    span_singleton_mul_span_singleton]
  have hT : ∀ w ∈ ({x, z₁, 1 + y₁ ^ 3} : Set R), w ∈ span {x, z₁, 1 + y₁ ^ 3} :=
    fun w hw => subset_span hw
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) ?_
  · rw [span_le, Set.singleton_subset_iff]
    have : (x * z₁) ^ 2 = -(x ^ 3 * (1 + y₁ ^ 3)) := by linear_combination x ^ 2 * hg
    rw [this]
    exact neg_mem (mul_mem_mul (mem_span_singleton_self _) (hT _ (by simp)))
  · rw [span_le, Set.singleton_subset_iff]
    have : x * z₁ * x ^ 2 = x ^ 3 * z₁ := by ring
    rw [this]
    exact mul_mem_mul (mem_span_singleton_self _) (hT _ (by simp))
  · rw [span_le, Set.singleton_subset_iff]
    have : x ^ 4 = x ^ 3 * x := by ring
    rw [this]
    exact mul_mem_mul (mem_span_singleton_self _) (hT _ (by simp))
  · rw [span_singleton_mul_le_iff]
    intro w hw
    obtain ⟨a, w', hw', rfl⟩ := mem_span_insert.1 hw
    obtain ⟨b, w'', hw'', rfl⟩ := mem_span_insert.1 hw'
    obtain ⟨c, rfl⟩ := mem_span_singleton'.1 hw''
    have : x ^ 3 * (a * x + (b * z₁ + c * (1 + y₁ ^ 3))) =
        a * x ^ 4 + b * (x * z₁ * x ^ 2) + (-c) * (x * z₁) ^ 2 := by
      linear_combination (c * x ^ 2) * hg
    rw [this]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact mul_mem_left _ a (mem_sup_right (mem_span_singleton_self _))
    · exact mul_mem_left _ b (mem_sup_left (mem_sup_right (mem_span_singleton_self _)))
    · exact mul_mem_left _ (-c) (mem_sup_left (mem_sup_left (mem_span_singleton_self _)))

/-- **`𝔪 J` on chart 1** (Example 2.5.1, Step 8): `𝔪 J 𝒪 = (𝔪 𝒪)^4 I_Q`. -/
theorem mul_idealJ_chart (hg : z₁ ^ 2 + x * (1 + y₁ ^ 3) = 0) :
    maxIdeal x (x * y₁) (x * z₁) * idealJ x (x * y₁) (x * z₁) =
      maxIdeal x (x * y₁) (x * z₁) ^ 4 * span {x, z₁, 1 + y₁ ^ 3} := by
  rw [idealJ_chart hg]
  ring

/-- **`J` on chart 3** (Example 2.5.1, Step 8). With `x = z x_2`, `y = z y_2` and
`1 + z (x_2^3 + y_2^3) = 0`, the element `z` is a unit and `J 𝒪` is the unit ideal. -/
theorem idealJ_chart_three {z x₂ y₂ : R} (h : 1 + z * (x₂ ^ 3 + y₂ ^ 3) = 0) :
    idealJ (z * x₂) (z * y₂) z = ⊤ := by
  rw [eq_top_iff_one]
  have : (1 : R) = z ^ 2 * (x₂ ^ 3 + y₂ ^ 3) ^ 2 := by
    linear_combination (1 - z * (x₂ ^ 3 + y₂ ^ 3)) * h
  rw [this]
  exact mul_mem_right _ _ (mem_sup_left (mem_sup_left (mem_span_singleton_self _)))

end Charts

section LocalForm

variable {x y₁ z₁ : R}

/-- **The local form at `q_j`** (Example 2.5.1, Step 6). Let `1 + y_1^3 = (y_1 + ρ)(y_1 + σ)(y_1 + τ)`
and `g = z_1^2 + x (1 + y_1^3) = 0`. With `u = y_1 + ρ` and `x' = x ε` for
`ε = (y_1 + σ)(y_1 + τ)`, the surface is `z_1^2 + x' u = 0`, that is `z_1^2 = x' u` in
characteristic 2. -/
theorem local_form {ρ σ τ : R} (h : 1 + y₁ ^ 3 = (y₁ + ρ) * (y₁ + σ) * (y₁ + τ))
    (hg : z₁ ^ 2 + x * (1 + y₁ ^ 3) = 0) :
    z₁ ^ 2 + (x * ((y₁ + σ) * (y₁ + τ))) * (y₁ + ρ) = 0 := by
  linear_combination hg - x * h

/-- `ω` is a unit, since `ω^3 = 1`. -/
theorem isUnit_omega {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : IsUnit ω :=
  IsUnit.of_mul_eq_one (ω ^ 2) (by linear_combination (ω - 1) * hω)

/-- The unit `ε_0` at `q_0` (Example 2.5.1, Step 6): in characteristic 2, `ε_0(q_0)` is
`(1 + ω)(1 + ω^2) = 1`. -/
theorem isUnit_eps_zero {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : IsUnit ((1 + ω) * (1 + ω ^ 2)) := by
  rw [show (1 + ω) * (1 + ω ^ 2) = 1 by linear_combination ω * hω]
  exact isUnit_one

/-- The unit `ε_1` at `q_1` (Example 2.5.1, Step 6): in characteristic 2, `ε_1(q_1)` is
`(ω + ω^2)(ω + 1) = ω^2`. -/
theorem isUnit_eps_one {ω : R} (hω : ω ^ 2 + ω + 1 = 0) : IsUnit ((ω + ω ^ 2) * (ω + 1)) := by
  rw [show (ω + ω ^ 2) * (ω + 1) = ω ^ 2 by linear_combination ω * hω]
  exact (isUnit_omega hω).pow 2

/-- The unit `ε_2` at `q_2` (Example 2.5.1, Step 6): in characteristic 2, `ε_2(q_2)` is
`(ω^2 + 1)(ω^2 + ω) = ω`. -/
theorem isUnit_eps_two {ω : R} (hω : ω ^ 2 + ω + 1 = 0) :
    IsUnit ((ω ^ 2 + 1) * (ω ^ 2 + ω)) := by
  rw [show (ω ^ 2 + 1) * (ω ^ 2 + ω) = ω by linear_combination ω ^ 2 * hω]
  exact isUnit_omega hω

/-- **The blowup of `q_j`, first chart** (Example 2.5.1, Step 6). With `u = x' u'` and
`z_1 = x' z'`, `z_1^2 + x' u = x'^2 (z'^2 + u')`. The strict transform `z'^2 + u' = 0` is the graph
of `u' = -z'^2`, which is regular with coordinates `x', z'`. -/
theorem blowup_chart_one (x' u' z' : R) :
    (x' * z') ^ 2 + x' * (x' * u') = x' ^ 2 * (z' ^ 2 + u') := by
  ring

/-- **The blowup of `q_j`, second chart** (Example 2.5.1, Step 6). With `x' = u x''` and
`z_1 = u z''`, `z_1^2 + x' u = u^2 (z''^2 + x'')`. The strict transform is regular with
coordinates `u, z''`. -/
theorem blowup_chart_two (u x'' z'' : R) :
    (u * z'') ^ 2 + (u * x'') * u = u ^ 2 * (z'' ^ 2 + x'') := by
  ring

/-- **The blowup of `q_j`, third chart** (Example 2.5.1, Step 6). With `x' = z_1 a` and
`u = z_1 b`, `z_1^2 + x' u = z_1^2 (1 + a b)`. -/
theorem blowup_chart_three (z₁ a b : R) :
    z₁ ^ 2 + (z₁ * a) * (z₁ * b) = z₁ ^ 2 * (1 + a * b) := by
  ring

/-- **The boundary at the crossing point** (Example 2.5.1, Step 6). On the strict transform
`z''^2 + x'' = 0` of the second chart, `x' = u x'' = -u z''^2`, so `𝔪 𝒪 = (x') = (u z''^2)`. -/
theorem boundary_crossing {u x'' z'' : R} (h : z'' ^ 2 + x'' = 0) : u * x'' = -(u * z'' ^ 2) := by
  linear_combination u * h

end LocalForm

end Singularity.DFourOneIdeal

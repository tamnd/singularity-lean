/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.PushBase

/-!
# A ring identity on the fraction field of a chart subring

Let `C` be a regular local chart of `K`, `σ` a ring map from `K` to `Ω`, `g` and `g₁` ring
automorphisms of `Ω`, and `E` a ring map from a subring `S` of `Ω`. If `g` maps the chart subring
of `C` into `S` and `g₁ ∘ σ = E ∘ g` on it, then `g₁ (σ z) = E (g z)` for every `z ∈ K` with
`g z ∈ S`. For the push point of the pushed families this carries the identity from the ring of
`C₁` to every element of `K` that the family maps into `H(C₂, a)`.

## Main statements

* `Charts.Tower.eq_of_frac_chartSub`: the identity at every `z ∈ K` with `g z ∈ S`.

## The proof

`K` is the fraction field of the chart subring. Write `z = x / s` with `x`, `s` in it. Then
`g z · g s = g x` in `S`, so `E (g z) · E (g s) = E (g x)`, and `E (g s) = g₁ (σ s) ≠ 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- **The identity on the fraction field.** For a regular local chart `C` of `K`, ring
automorphisms `g`, `g₁` of `Ω`, a ring map `σ` of `K` and a ring map `E` of a subring `S` of `Ω`,
if `g` maps the chart subring of `C` into `S` and `g₁ (σ f) = E (g f)` there, then
`g₁ (σ z) = E (g z)` for every `z ∈ K` with `g z ∈ S`. -/
theorem eq_of_frac_chartSub {K : IntermediateField k Ω} {C : Chart k κ}
    (hC : IsRegularLocalChart K C) {S : Subring Ω} (E : S →+* Ω) (σ : K →+* Ω)
    (g g₁ : Ω ≃+* Ω) (hS : ∀ f : chartSub K C, g ((f : K) : Ω) ∈ S)
    (h : ∀ (f : chartSub K C) (f' : S), (f' : Ω) = g ((f : K) : Ω) → g₁ (σ (f : K)) = E f')
    {z : K} {z' : S} (hz : (z' : Ω) = g (z : Ω)) : g₁ (σ z) = E z' := by
  have := isFractionRing_chartSub hC
  obtain ⟨x, s, hs, rfl⟩ := IsFractionRing.div_surjective (chartSub K C) z
  have hs0 : (s : K) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) hs
  have hx := h x ⟨_, hS x⟩ rfl
  have hs' := h s ⟨_, hS s⟩ rfl
  have hmul : z' * ⟨_, hS s⟩ = ⟨_, hS x⟩ := by
    apply Subtype.ext
    change (z' : Ω) * g ((s : K) : Ω) = g ((x : K) : Ω)
    rw [hz, ← map_mul]
    congr 1
    change (((x : K) / s : K) : Ω) * ((s : K) : Ω) = ((x : K) : Ω)
    rw [← IntermediateField.coe_mul, div_mul_cancel₀ _ hs0]
  have hE0 : E ⟨_, hS s⟩ ≠ 0 := by
    rw [← hs']
    exact (map_ne_zero g₁).2 ((map_ne_zero σ).2 hs0)
  change g₁ (σ ((x : K) / s)) = E z'
  rw [map_div₀, map_div₀, hx, hs', ← hmul, map_mul, mul_div_cancel_right₀ _ hE0]

end Singularity.Charts.Tower

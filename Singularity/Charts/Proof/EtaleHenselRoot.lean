/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Unramified.LocalStructure
import Singularity.Charts.Proof.HenselRoots

/-!
# Values of an étale algebra through one Hensel root

Let `E` be an étale algebra over a ring `R`, let `ι : R → Ω` be a ring hom into the Hahn field
`Ω = κ((t^ℝ))`, and let `χ : E → Ω` extend `ι` with `|χ e| ≤ 1` for all `e`. This file shows that
all the values of `χ` are rational functions of ONE Hensel root over `ι(R)`. As a consequence,
the values of `χ` lie in every Hensel closed subring `S` of `Ω` that contains `ι(R)`, provided
each value of `χ` is congruent to an element of `S` modulo the open unit ball.

This is the common core of item Θ5-1 of the ball-map descent (issue #1435, Statement C, route Θ):
the values of Henselian functions lie in the Hensel closure (unit ball equality), and finitely many
Hensel roots over a chart ring are polynomials in one primitive root (the bridge to stable toric
refinements).

## Main results

* `Charts.exists_henselRoot_of_etale`: there are a monic `P ∈ R[X]`, a `g ∈ R[X]` and `θ ∈ Ω`
  with `P(θ) = 0` over `ι`, `|P'(θ)| = 1` and `|g(θ)| = 1`, such that every value `χ e` satisfies
  `χ e · g(θ)^n = p(θ)` for some `p ∈ R[X]` and some `n`. Moreover `θ = χ e₀ / χ u` with
  `|χ u| = 1`.
* `Charts.IsHenselClosed.map_mem_of_etale`: if `S` is Hensel closed, `ι(R) ⊆ S` and each `χ e` is
  within distance `< 1` of `S`, then `χ e ∈ S`.

## The proof

The ideal `Q = {e : |χ e| < 1}` is prime, because `χ` takes values in the valuation ring of `Ω`.
Since `E` is étale over `R` at `Q`, some `f ∉ Q` makes `E_f` standard étale over `R`
(`Algebra.IsEtaleAt.exists_isStandardEtale`, Stacks 00UE): `E_f = R[X]_g / (P)` with `P` monic and
`P'` invertible. Since `|χ f| = 1`, the map `χ` extends to `E_f` with values of absolute value at
most `1`. Units of `E_f` then go to elements of absolute value `1`, and `θ` is the image of `X`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial NNReal

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

local notation "Ω" => HahnSeries ℝ κ

/-- Two elements of absolute value at most `1` with product `1` have absolute value `1`. -/
private theorem absVal_eq_one_of_mul_eq_one {a b : Ω} (ha : absVal a ≤ 1) (hb : absVal b ≤ 1)
    (hab : a * b = 1) : absVal a = 1 := by
  refine le_antisymm ha ?_
  calc (1 : ℝ≥0) = absVal a * absVal b := by rw [← map_mul, hab, map_one]
    _ ≤ absVal a := mul_le_of_le_one_right' hb

/-- The open unit ball pulled back along a ring hom with values of absolute value at most `1`. -/
private def ballIdeal {E : Type u} [CommRing E] (χ : E →+* Ω) (hχ1 : ∀ e, absVal (χ e) ≤ 1) :
    Ideal E where
  carrier := {e | absVal (χ e) < 1}
  add_mem' {a b} ha hb := by
    show absVal (χ (a + b)) < 1
    rw [map_add]
    exact absVal.map_add_lt ha hb
  zero_mem' := by simp
  smul_mem' c x hx := by
    show absVal (χ (c * x)) < 1
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_left' (hχ1 c)).trans_lt hx

private theorem ballIdeal_isPrime {E : Type u} [CommRing E] (χ : E →+* Ω)
    (hχ1 : ∀ e, absVal (χ e) ≤ 1) : (ballIdeal χ hχ1).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have : absVal (χ 1) < 1 := (Ideal.eq_top_iff_one _).1 h
    simp at this
  · by_contra hn
    push Not at hn
    have ha : absVal (χ a) = 1 := le_antisymm (hχ1 a) (not_lt.1 hn.1)
    have hb : absVal (χ b) = 1 := le_antisymm (hχ1 b) (not_lt.1 hn.2)
    have : absVal (χ (a * b)) < 1 := hab
    rw [map_mul, map_mul, ha, hb, mul_one] at this
    exact lt_irrefl _ this

/-- **One Hensel root for an étale algebra.** Let `E` be étale over `R` and let `χ : E → Ω` extend
`ι : R → Ω`, with `|χ e| ≤ 1` for all `e`. Then there are a monic `P`, a `g` and `θ = χ e₀ / χ u`
with `|χ u| = 1`, such that `P(θ) = 0`, `|P'(θ)| = 1`, `|g(θ)| = 1`, and every `χ e` times a power
of `g(θ)` is a polynomial in `θ` over `ι(R)`. -/
theorem exists_henselRoot_of_etale {R E : Type u} [CommRing R] [CommRing E] [Algebra R E]
    [Algebra.Etale R E] (ι : R →+* Ω) (χ : E →+* Ω) (hχ : ∀ r, χ (algebraMap R E r) = ι r)
    (hχ1 : ∀ e, absVal (χ e) ≤ 1) :
    ∃ (P g : R[X]) (θ : Ω), P.Monic ∧ (P.map ι).eval θ = 0 ∧
      absVal ((P.map ι).derivative.eval θ) = 1 ∧ absVal ((g.map ι).eval θ) = 1 ∧
      (∃ e₀ u : E, absVal (χ u) = 1 ∧ θ * χ u = χ e₀) ∧
      ∀ e, ∃ (p : R[X]) (n : ℕ), χ e * (g.map ι).eval θ ^ n = (p.map ι).eval θ := by
  classical
  let Q := ballIdeal χ hχ1
  have : Q.IsPrime := ballIdeal_isPrime χ hχ1
  have : Algebra.IsEtaleAt R Q := inferInstanceAs (Algebra.FormallyEtale R (Localization.AtPrime Q))
  obtain ⟨f, hfQ, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  have hf1 : absVal (χ f) = 1 := le_antisymm (hχ1 f) (not_lt.1 hfQ)
  have hfu : IsUnit (χ f) := isUnit_iff_ne_zero.2 fun h => by simp [h] at hf1
  let Ef := Localization.Away f
  let χf : Ef →+* Ω := IsLocalization.Away.lift f hfu
  have hχf : ∀ e, χf (algebraMap E Ef e) = χ e := fun e => IsLocalization.Away.lift_eq f hfu e
  -- `χf` takes values of absolute value at most `1`.
  have hχf1 : ∀ z, absVal (χf z) ≤ 1 := by
    intro z
    obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj f z
    have h := congrArg (fun y => absVal (χf y)) hz
    simp only [map_mul, map_pow, hχf, hf1, one_pow, mul_one] at h
    rw [h]
    exact hχ1 a
  have hunit : ∀ z : Ef, IsUnit z → absVal (χf z) = 1 := by
    intro z hz
    obtain ⟨w, hw⟩ := hz.exists_right_inv
    exact absVal_eq_one_of_mul_eq_one (hχf1 z) (hχf1 w) (by rw [← map_mul, hw, map_one])
  have hι : χf.comp (algebraMap R Ef) = ι := by
    ext r
    simp only [RingHom.comp_apply, IsScalarTower.algebraMap_apply R E Ef, hχf, hχ]
  have hev : ∀ (p : R[X]) (z : Ef), χf (aeval z p) = (p.map ι).eval (χf z) := by
    intro p z
    rw [aeval_def, hom_eval₂, hι, ← eval_map]
  let Pr := hst.nonempty_standardEtalePresentation.some
  refine ⟨Pr.f, Pr.g, χf Pr.x, Pr.monic_f, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hev, Pr.hasMap.1, map_zero]
  · rw [derivative_map, ← hev]
    exact hunit _ Pr.hasMap.isUnit_derivative_f
  · rw [← hev]
    exact hunit _ Pr.hasMap.2
  · obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj f Pr.x
    refine ⟨a, f ^ n, by rw [map_pow, map_pow, hf1, one_pow], ?_⟩
    have h := congrArg χf hx
    rw [map_mul, map_pow, hχf, hχf] at h
    rw [map_pow]
    exact h
  · intro e
    obtain ⟨p, n, hp⟩ := Pr.exists_mul_aeval_x_g_pow_eq_aeval_x (algebraMap E Ef e)
    refine ⟨p, n, ?_⟩
    have h := congrArg χf hp
    rwa [map_mul, map_pow, hχf, hev, hev] at h

/-- **Values of an étale algebra in a Hensel closed ring.** Let `S` be Hensel closed with
`ι(R) ⊆ S`, let `E` be étale over `R` and `χ : E → Ω` extend `ι` with `|χ e| ≤ 1`. If every value
`χ e` lies within distance `< 1` of `S`, then every value `χ e` lies in `S`. -/
theorem IsHenselClosed.map_mem_of_etale {S : Subring Ω} (hS : IsHenselClosed S)
    {R E : Type u} [CommRing R] [CommRing E] [Algebra R E] [Algebra.Etale R E]
    (ι : R →+* Ω) (hιS : ∀ r, ι r ∈ S) (χ : E →+* Ω) (hχ : ∀ r, χ (algebraMap R E r) = ι r)
    (hχ1 : ∀ e, absVal (χ e) ≤ 1) (hres : ∀ e, ∃ c ∈ S, absVal (χ e - c) < 1) (e : E) :
    χ e ∈ S := by
  obtain ⟨P, g, θ, hPm, hP0, hP', hg1, ⟨e₀, u, hu1, hθu⟩, hval⟩ :=
    exists_henselRoot_of_etale ι χ hχ hχ1
  have hcoeff : ∀ q : R[X], ∀ i, (q.map ι).coeff i ∈ S := fun q i => by
    rw [coeff_map]; exact hιS _
  -- `θ` is close to an element of `S`.
  obtain ⟨c₀, hc₀S, hc₀⟩ := hres e₀
  obtain ⟨c₁, hc₁S, hc₁⟩ := hres u
  have hc₁1 : absVal c₁ = 1 := by
    rw [← hu1]
    refine (absVal.map_eq_of_sub_lt ?_)
    rw [Valuation.map_sub_swap, hu1]; exact hc₁
  have hc₁0 : c₁ ≠ 0 := fun h => by simp [h] at hc₁1
  have hu0 : χ u ≠ 0 := fun h => by simp [h] at hu1
  have hc₀1 : absVal c₀ ≤ 1 := by
    have : c₀ = χ e₀ - (χ e₀ - c₀) := by ring
    rw [this]
    exact (absVal.map_sub _ _).trans (max_le (hχ1 e₀) hc₀.le)
  have hθS : θ ∈ S := by
    refine hS.2 (P.map ι) (hPm.map ι) (hcoeff P) θ hP0 hP' ⟨c₀ * c₁⁻¹,
      S.mul_mem hc₀S (hS.1 c₁ hc₁S hc₁1), ?_⟩
    have hθ : θ = χ e₀ / χ u := by rw [← hθu, mul_div_cancel_right₀ _ hu0]
    have hkey : θ - c₀ * c₁⁻¹ = ((χ e₀ - c₀) * c₁ + c₀ * (c₁ - χ u)) / (χ u * c₁) := by
      rw [hθ]; field_simp; ring
    rw [hkey, map_div₀, map_mul, hu1, hc₁1, mul_one, div_one]
    refine absVal.map_add_lt ?_ ?_
    · rw [map_mul, hc₁1, mul_one]; exact hc₀
    · rw [map_mul, Valuation.map_sub_swap]
      exact (mul_le_of_le_one_left' hc₀1).trans_lt hc₁
  -- Now `χ e = p(θ) / g(θ)^n`.
  obtain ⟨p, n, hp⟩ := hval e
  have hgS : (g.map ι).eval θ ∈ S := eval_mem_of_coeff_mem S (hcoeff g) hθS
  have hgn1 : absVal ((g.map ι).eval θ ^ n) = 1 := by rw [map_pow, hg1, one_pow]
  have hgn0 : (g.map ι).eval θ ^ n ≠ 0 := fun h => by simp [h] at hgn1
  have he : χ e = (p.map ι).eval θ * ((g.map ι).eval θ ^ n)⁻¹ := by
    rw [← hp, mul_inv_cancel_right₀ hgn0]
  rw [he]
  exact S.mul_mem (eval_mem_of_coeff_mem S (hcoeff p) hθS)
    (hS.1 _ (S.pow_mem hgS n) hgn1)

/-- A check of the instances: the ring `S` is étale over itself, so every element of a Hensel
closed ring `S` inside the closed unit ball is recovered from the corollary with `E = R = S`. -/
example {S : Subring Ω} (hS : IsHenselClosed S) (hS1 : ∀ s ∈ S, absVal s ≤ 1) (s : S) :
    (s : Ω) ∈ S :=
  IsHenselClosed.map_mem_of_etale hS S.subtype (fun r => r.2) S.subtype (fun _ => rfl)
    (fun e => hS1 _ e.2) (fun e => ⟨e, e.2, by simp⟩) s

end Singularity.Charts

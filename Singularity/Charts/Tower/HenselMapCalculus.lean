/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Tower.HenselMapInverse
import Singularity.Monomialization.Abhyankar.Inequality

/-!
# Henselian maps on product charts

The lifts of point actions to charts are Henselian in the point. Three facts about them are read
by the tower levels: two Henselian functions that agree at the test points of a chart agree at
every admissible point, two lifts along monomials with a ratio in the chart subring agree after
scaling, and inverse lifts compose to the identity.

## Main definitions and results

* `Tower.HenselMapCalculus`: the three facts, under the standing hypotheses with the cardinality
  bound.
* `Tower.henselMapCalculus`: its proof.

## The proof

The three clauses are `Tower.eq_of_forall_isPt`, `Tower.IsActionLift.apply_chartScale` and
`Tower.IsActionLift.apply_inverse`. Each needs a Gauss tuple of radius `1` over `K`. The field `K`
has a regular local chart, so it is finitely generated over `k` and has finite transcendence
degree, and the standing hypotheses give the Gauss tuple (`Charts.exists_isGaussTuple`).

Composition of Henselian families and the Henselian dependence of Hensel solutions over
`chartHensel` on the point are `Charts.HenselFun.IsHenselFamily` and its lemmas, outside this
statement.

This is item B4.5a of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

universe u

namespace Singularity.Charts.Tower

open HenselFun

/-- A field with a regular local chart has a Gauss tuple of radius `1` of every length, under the
standing hypotheses with the cardinality bound. -/
private theorem exists_isGaussTuple_one {k : Type u} [Field k] {κ : Type u} [Field κ]
    [Algebra k κ] (h0 : Cardinal.aleph0 < Algebra.trdeg k κ)
    (h1 : Cardinal.mk k < Algebra.trdeg k κ) {K : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsRegularLocalChart K C) (e : ℕ) :
    ∃ s₀ : Fin e → HahnSeries ℝ κ, IsGaussTuple K s₀ 1 := by
  obtain ⟨ω, hω⟩ := exists_isGaussTuple h0 h1
    (Monomialization.trdeg_lt_aleph0_of_fg hC.model.fg).le (fun _ : Fin e => 1)
    fun _ => one_pos
  exact ⟨_, hω⟩

/-- **Henselian maps on product charts** (route R1, item B4.5a). Under the standing hypotheses
with the cardinality bound, for a subfield `K` of `Ω` and `e : ℕ`:
* (U) two Henselian functions of the small constants of `chartSub K C'[X₁, …, X_e]`, for a
  regular local chart `C'` and `ν ≠ 0` in `chartSub K C'`, that agree at every test point
  `extendPt (restrictPt P C') (P ν · s)`, with `P` a point of `K` and `s` in the closed unit
  polydisc, agree at every admissible point;
* (L) if `T₁` lifts `ℓ` from `C` to `C₁` along `ν₁` and `T₂` lifts `ℓ` from `C` to a regular local
  chart `C₂` along `ν₂`, with the ring of `C₁` in the ring of `C₂` and `ν₁ = r ν₂` for `r` in
  `chartSub K C₂`, then `T₁ (π ∘ chartScale K _ r) = T₂ π` at every admissible point `π`;
* (I) if `T` lifts `ℓ` from `C` to a regular local chart `C'` along `ν`, `Ti` lifts an inverse
  `ℓi` of `ℓ` from `C₀` to `C` along `ν₀`, and `ν₀ = r ν` for `r` in `chartSub K C'`, then at an
  admissible point `Q` with `Q X_i = Q ν · s_i`, `Ti` at the point that is `T Q` on `chartSub K C`
  and sends `X_i` to `T Q ν₀ · s_i` is `Q` on `chartSub K C₀`.

Composition of lifts and Hensel solutions over `chartHensel` are `Charts.HenselFun.IsHenselFamily`
and its lemmas. -/
def HenselMapCalculus : Prop := Bridge.StandingHypotheses₁.{u} fun k κ _ =>
  ∀ (K : IntermediateField k (HahnSeries ℝ κ)) (e : ℕ),
    (∀ C' : Chart k κ, IsRegularLocalChart K C' → ∀ ν : chartSub K C', (ν : K) ≠ 0 →
      ∀ (f g : (MvPolynomial (Fin e) (chartSub K C') →+* HahnSeries ℝ κ) → HahnSeries ℝ κ)
        (a b : MvPolynomial (Fin e) (chartSub K C')),
        IsHenselFun (ballCIdeal (chartSub K C') e) f a →
        IsHenselFun (ballCIdeal (chartSub K C') e) g b →
        (∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin e → HahnSeries ℝ κ), Letter.IsPt P →
          (∀ i, absVal (s i) ≤ 1) →
            f (extendPt (restrictPt P C') fun i => P (ν : K) * s i) =
              g (extendPt (restrictPt P C') fun i => P (ν : K) * s i)) →
        ∀ π, IsAdmissiblePoint (ballCIdeal (chartSub K C') e) π → f π = g π) ∧
    (∀ (ℓ : Letter.HenselianPointAction K e) (C C₁ C₂ : Chart k κ), IsRegularLocalChart K C₂ →
      ∀ (ν₁ : chartSub K C₁) (ν₂ : chartSub K C₂) T₁ T₂, IsActionLift K ℓ C C₁ ν₁ T₁ →
        IsActionLift K ℓ C C₂ ν₂ T₂ → ∀ (h₁₂ : C₁.ring ≤ C₂.ring) (r : chartSub K C₂),
        (ν₁ : K) = (r : K) * (ν₂ : K) → ∀ (f : chartSub K C) π,
          IsAdmissiblePoint (ballCIdeal (chartSub K C₂) e) π →
            T₁ (π.comp (chartScale K h₁₂ r)) f = T₂ π f) ∧
    (∀ (ℓ ℓi : Letter.HenselianPointAction K e) (C₀ C C' : Chart k κ), IsRegularLocalChart K C' →
      ∀ (ν₀ : chartSub K C) (ν : chartSub K C') T Ti (h : IsActionLift K ℓ C C' ν T)
        (hi : IsActionLift K ℓi C₀ C ν₀ Ti), Letter.IsInverseAction ℓ ℓi →
        ∀ r : chartSub K C', (ν₀ : K) = (r : K) * (ν : K) → ∀ (f : chartSub K C₀) Q,
          IsAdmissiblePoint (ballCIdeal (chartSub K C') e) Q → ∀ s : Fin e → HahnSeries ℝ κ,
            (∀ i, Q (X i) = Q (MvPolynomial.C ν) * s i) →
              Ti (extendPt (T Q) fun i => T Q ν₀ * s i) f =
                Q (MvPolynomial.C (chartSubIncl K (hi.ring_le.trans h.ring_le) f)))

/-- Henselian maps on product charts: `Tower.eq_of_forall_isPt`,
`Tower.IsActionLift.apply_chartScale` and `Tower.IsActionLift.apply_inverse`, with a Gauss tuple
of radius `1` over `K` from the standing hypotheses. -/
theorem henselMapCalculus : HenselMapCalculus.{u} := by
  intro k κ p _ _ _ _ _ _ _ h0 h1 K e
  refine ⟨fun C' hC' ν hν f g a b hf hg hfg π hπ => ?_, fun ℓ C C₁ C₂ hC₂ ν₁ ν₂ T₁ T₂ h₁ h₂ h₁₂
    r hr f π hπ => ?_, fun ℓ ℓi C₀ C C' hC' ν₀ ν T Ti h hi hinv r hr f Q hQ s hs => ?_⟩
  · obtain ⟨s₀, hs₀⟩ := exists_isGaussTuple_one h0 h1 hC' e
    exact eq_of_forall_isPt hC' hν hs₀ hf hg hfg hπ
  · obtain ⟨s₀, hs₀⟩ := exists_isGaussTuple_one h0 h1 hC₂ e
    exact h₁.apply_chartScale hC₂ hs₀ h₂ h₁₂ hr f hπ
  · obtain ⟨s₀, hs₀⟩ := exists_isGaussTuple_one h0 h1 hC' e
    exact IsActionLift.apply_inverse hC' hs₀ h hi hinv hr f hQ hs

end Singularity.Charts.Tower

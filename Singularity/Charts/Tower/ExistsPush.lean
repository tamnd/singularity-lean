/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.FlowLetter
import Singularity.Charts.Tower.PushAxioms

/-!
# Pushed-action axioms from the equivariant flow letter

The tower takes its pushed action as a `Tower.PushAxioms` record. This file states that such a
record exists for the data of the equivariant flow letter, together with the fixing clause, and
derives it from `Letter.ExistsEquivariantFlowLetter` by unpacking.

## Main definitions

* `Tower.ExistsPushAxioms`: for the data of the equivariant flow letter there is a pushed-action
  record for the families whose action and inverse fix every element that every family
  multiplies by a parameter and the distinguished family fixes.

## Main results

* `Tower.existsPushAxioms_of`: the equivariant flow letter gives `Tower.ExistsPushAxioms`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Tower

open Letter

/-- For a function field `K`, a Gauss tuple `a` of radius `1` over `K`, group-law isometric
families `FF t` with additive action data at `(t₀, j₀)`, and `ω ∈ K` transcendental of norm `1`
over `k`, multiplied by a parameter by every `FF t` and fixed by `FF t₀`, there is a pushed-action
record for `FF` whose action and inverse fix every `f ∈ K` that every `FF t` multiplies by a
parameter and `FF t₀` fixes. -/
def ExistsPushAxioms : Prop := Bridge.StandingHypotheses₁.{u} fun k κ p =>
  ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K →
  ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), IsGaussTuple K a 1 →
  ∀ (n : ℕ) (FF : Fin n → Bridge.IsometricFamily K a), (∀ t, (FF t).IsGroupLaw) →
  ∀ (t₀ : Fin n) (j₀ : Fin N) (_ : AdditiveActionData (FF t₀) j₀) (ω : K),
    (∀ g : Polynomial k, g ≠ 0 → absVal ((Polynomial.aeval ω g : K) : HahnSeries ℝ κ) = 1) →
    (∀ t, (FF t).MulByParameterField ω) → (FF t₀).g ω = ω →
  ∃ P : PushAxioms p K a FF,
    ∀ f : K, (∀ t, (FF t).MulByParameterField f) → (FF t₀).g f = f →
      ∀ Q s, IsPt Q → (∀ i, absVal (s i) ≤ 1) → P.Θ.act Q s f = Q f ∧ P.Θi.act Q s f = Q f

/-- The equivariant flow letter gives the pushed-action record: its clauses other than
equivariance are the fields of `PushAxioms`, the twist coefficients are chosen family by family,
and the fixing clause is returned alongside. -/
theorem existsPushAxioms_of (h : ExistsEquivariantFlowLetter.{u}) : ExistsPushAxioms.{u} := by
  intro k κ p _ _ _ _ _ _ _ h₀ h₁ K hK N a ha n FF hFF t₀ j₀ hA ω hω hmul hfix
  obtain ⟨e, Θ, Θi, he, hgr, hgri, hinv, -, -, hcont, hconti, hadd, hnot, hcomm, hf, D, hc⟩ :=
    h k κ p h₀ h₁ K hK N a ha n FF hFF t₀ j₀ hA ω hω hmul hfix
  choose c hc using hc
  exact ⟨{ e, Θ, Θi, e_pos := he, gr := ⟨hgr, hgri⟩, inv := hinv, cont := ⟨hcont, hconti⟩,
           add := hadd, notNull := hnot, comm := hcomm, D, c,
           ψ_bound := fun t => (hc t).1, ψ_conj := fun t => (hc t).2 }, hf⟩

end Singularity.Charts.Tower

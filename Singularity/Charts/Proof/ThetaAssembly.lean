/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaDescent
import Singularity.Charts.Proof.TinyRadius
import Singularity.Charts.GaussFlow

/-!
# The assembly of route Θ

This file chains the pieces of route Θ into Statement C♭ over perfect fields (item Θ0-ii of Statement C, part e). The route runs an induction on the corank of `K`. For a datum `D` with no translations and corank `c + 1`, Θ1 gives start data and the start datum `D₁`, Θ2 the normal action, Θ3 the chart tower, Θ4 the push and the later datum `X′`, the induction hypothesis a flat solution of `X′` (since `corank X′ < corank D₁ ≤ c + 1`), Θ5 a flat solution of `D₁`, and the Θ1 reduction a flat solution of `D`. Lemma TR (`stableChartFlatWith_of_noTranslations`) then adds the translations.

The assembly is pure logic: the pieces are hypotheses, bundled in `ThetaPieces`, and are proved in their own files.

## Main definitions

* `Charts.FlatFlowsUpToCorank`: Statement C♭ with no translations, for data of corank at most `c`.
* `Charts.FlatFlowPushStep`: the induction step on the corank.
* `Charts.ThetaPieces`: the pieces of route Θ, with the base case at corank `0`.

## Main results

* `Charts.flatFlowsUpToCorank_of_pushStep`, `Charts.stableChartFlatNoTranslationsWith_of_flatFlowsUpToCorank`: the corank induction.
* `Charts.flatFlowPushStep_of_pieces`: the pieces give the induction step, when the allowed flows are isometric.
* `Charts.stableChartFlatPerfectInDim_of_pieces`: the pieces at every perfect field give `StableChartFlatPerfectInDim`, Statement C♭ over perfect fields.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k]

variable (k) in
/-- Statement C♭ with no translations, for data with `corank K ≤ c`. -/
def FlatFlowsUpToCorank (n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) (c : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
      ∀ D : Datum k κ, D.IsFlatDatum (G κ) n → D.m = 0 →
        Monomialization.corank D.field ≤ c → ∃ S : D.Solution, S.IsFlatSolution (G κ)

variable (k) in
/-- The induction step on the corank. -/
def FlatFlowPushStep (n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop :=
  ∀ c, FlatFlowsUpToCorank k n G c → FlatFlowsUpToCorank k n G (c + 1)

/-- The corank induction. -/
theorem flatFlowsUpToCorank_of_pushStep {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (h0 : FlatFlowsUpToCorank k n G 0) (hstep : FlatFlowPushStep k n G) :
    ∀ c, FlatFlowsUpToCorank k n G c
  | 0 => h0
  | c + 1 => hstep c (flatFlowsUpToCorank_of_pushStep h0 hstep c)

/-- Every corank gives Statement C♭ with no translations. -/
theorem stableChartFlatNoTranslationsWith_of_flatFlowsUpToCorank {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (h : ∀ c, FlatFlowsUpToCorank k n G c) : StableChartFlatNoTranslationsWith k n G :=
  fun κ _ _ _ h₀ h₁ D hD hm => h _ κ h₀ h₁ D hD hm le_rfl

/-- The pieces of route Θ at `(k, n, G)`, with the base case at corank `0`. -/
structure ThetaPieces (p n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop where
  /-- The base case, corank `0`. -/
  base : FlatFlowsUpToCorank k n G 0
  /-- Θ1. -/
  start : StartFamilyStep k n G
  /-- The Θ1 reduction. -/
  startReduction : StartReductionStep k n G
  /-- Θ2. -/
  normal : NormalActionStep k p n G
  /-- Θ3. -/
  tower : ChartTowerStep k p n G
  /-- Θ4. -/
  push : ThetaPushStep k p n G
  /-- Θ5. -/
  descent : DescentStep k n G

/-- **The step.** For a datum of corank `c + 1`: Θ1 gives the start data and `D₁`, Θ2 the normal action, Θ3 the tower, Θ4 the push and `X′`, the induction hypothesis a solution of `X′` since `corank X′ < corank D₁ ≤ c + 1`, Θ5 a solution of `D₁`, and the Θ1 reduction a solution of `D`. -/
theorem flatFlowPushStep_of_pieces {p n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hG : ∀ (κ : Type u) [Field κ] [Algebra k κ] g, G κ g → IsIsometric g)
    (h : ThetaPieces (k := k) p n G) : FlatFlowPushStep k n G := by
  intro c ih κ _ _ _ h₀ h₁ D hD hm hc
  by_cases hle : Monomialization.corank D.field ≤ c
  · exact ih κ h₀ h₁ D hD hm hle
  have hGκ := hG κ
  obtain ⟨u, q₁, g₁, C, F, φ, κ₀, hS⟩ := h.start κ h₀ h₁ D hD hm (by omega)
  obtain ⟨e, Dg, ϑ, Θ, Θi, -, -, -, hΘ⟩ := h.normal κ h₀ h₁ D hD.N_pos u q₁ g₁ C F φ κ₀ hS
  obtain ⟨T, hT⟩ := h.tower κ h₀ h₁ hGκ D hD.N_pos u q₁ g₁ C F φ κ₀ hS e Dg ϑ Θ Θi _ hΘ
  obtain ⟨P, hP⟩ := h.push κ h₀ h₁ hGκ D hD.N_pos u q₁ g₁ C F φ κ₀ hS e Dg ϑ Θ Θi _ hΘ T hT
  have hlt := hP.corank_lt
  have hle₁ := hS.corank_le
  obtain ⟨S', hS'⟩ := ih κ h₀ h₁ P.later hP.datum rfl (by omega)
  obtain ⟨S₁, hS₁⟩ := h.descent κ h₀ h₁ hGκ (D.withStart u g₁) hS.datum rfl e ϑ Θ T P hP S' hS'
  exact h.startReduction κ h₀ h₁ D hD.N_pos u q₁ g₁ C F φ κ₀ hD hS S₁ hS₁

/-- **Route Θ gives Statement C♭ over perfect fields.** The pieces at every perfect field of characteristic `p`, with the flows that fix `k`, give C♭ with no translations by the corank induction, and Lemma TR adds the translations. -/
theorem stableChartFlatPerfectInDim_of_pieces (p n : ℕ) [Fact p.Prime]
    (h : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      ThetaPieces (k := k) p n (groundFixingFlows k)) :
    StableChartFlatPerfectInDim.{u} p n := by
  intro k _ _ _
  have hk := h k
  have hiso : ∀ (κ : Type u) [Field κ] [Algebra k κ] g, groundFixingFlows k κ g → IsIsometric g :=
    fun _ _ _ _ hg => hg.1
  exact stableChartFlatWith_of_noTranslations (p := p) hiso
    (by intro κ _ _ g τ hg hτ hτk; exact groundFixingFlows_trans hg hτ hτk)
    (by intro κ _ _; exact groundFixingFlows_refl)
    (stableChartFlatNoTranslationsWith_of_flatFlowsUpToCorank
      (flatFlowsUpToCorank_of_pushStep hk.base (flatFlowPushStep_of_pieces hiso hk)))

end Singularity.Charts

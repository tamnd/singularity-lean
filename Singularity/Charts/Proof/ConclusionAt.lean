/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Configuration

/-!
# Conclusions with a chosen rescaling

Item SC14 of the proof of Statement C (Volume 10, Section 21.3). A conclusion of a configuration
(`Charts.Configuration.Conclusion.IsConclusion`) rescales the formal flow `α_l` by the new variable
`u_{ℓ(l)}`, of radius `c_{ℓ(l)}`. In the induction step, a formal flow that is tight at its axis is
rescaled by its axis variable instead, which is an old variable of the enriched configuration.

This file reads the clauses for `α_l` (its cap, its radius, the integrality of its rescaled
coefficients and a coefficient of norm `1`) at a chosen element `w_l` of radius `r_l`
(`Charts.Configuration.Conclusion.IsConclusionAt`). The other clauses are those of a conclusion.

## Main definitions and results

* `Charts.Configuration.Conclusion.IsConclusionAt`: the conclusions with a chosen rescaling.
* `Charts.Configuration.Conclusion.isConclusionAt_iff`: a conclusion is the case of the rescaling
  by the variables `u_{ℓ(l)}`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

namespace Configuration

/-- The conclusions (1) to (3) of Statement C for a candidate conclusion `S`, with the formal flow
`α_l` rescaled by `w_l` of radius `r_l` in place of `u_{ℓ(l)}` of radius `c_{ℓ(l)}`. -/
structure Conclusion.IsConclusionAt (G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop)
    {X : Configuration k κ} (S : X.Conclusion) (w : Fin X.m → HahnSeries ℝ κ)
    (r : Fin X.m → ℝ≥0) : Prop where
  radius_pos : ∀ b, 0 < S.c b
  radius_lt_one : ∀ b, S.c b < 1
  gauss : IsGaussTuple (adjoinTuple X.field X.a) S.u S.c
  chart : IsMonomialChart S.field S.C
  denominators : HasMonomialDenominators S.C
    (Algebra.adjoin k ((X.A : Set (HahnSeries ℝ κ)) ∪ Set.range S.u))
  adapted_Ψ : ∀ ψ ∈ X.Ψ, IsAdapted S.C ψ
  adapted_u : ∀ b, IsAdapted S.C (S.u b)
  flow : ∀ t, IsGenericFlow G S.field X.a (S.g' t)
  flow_eq : ∀ t, ∀ f ∈ X.field, S.g' t f = X.g t f
  flow_fix : ∀ t b, S.g' t (S.u b) = S.u b
  flow_stable : ∀ t, IsStableAt S.C X.a (S.g' t)
  torus : ∀ b, IsGenericFlow G S.field X.a (S.θ b)
  torus_isTorusFlow : ∀ b, IsTorusFlow X.field S.u b X.a (S.θ b)
  torus_stable : ∀ b, IsStableAt S.C X.a (S.θ b)
  extension : ∀ l, ∀ f ∈ X.field, ∀ e,
    seriesCoeff S.field (S.α' l) e f = seriesCoeff X.field (X.α l).toAlgHom e f
  extension_fix : ∀ l b,
    S.α' l (ofAmbient S.field (S.u b)) = PowerSeries.C (ofAmbient S.field (S.u b))
  cap : ∀ l, r l ≤ (X.α l).cap
  radius : ∀ l (s : ℝ≥0), 0 < s → ¬ IsNormNonincreasingAt X.field (X.α l).toAlgHom s →
    r l < X.γ * s
  integral : ∀ l, ∀ f ∈ S.C.ring, ∀ e, w l ^ e * seriesCoeff S.field (S.α' l) e f ∈ S.C.ring
  integral_z : ∀ l i e, w l ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i ∈ S.C.ring
  visible : ∀ l, r l < (X.α l).cap → ∃ e, 1 ≤ e ∧
    ((∃ f ∈ S.C.ring, absVal (w l ^ e * seriesCoeff S.field (S.α' l) e f) = 1) ∨
      ∃ i, absVal (w l ^ e * seriesCoeff S.field (S.α' l) e (S.C.z i) / S.C.z i) = 1)

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {X : Configuration k κ}
  {S : X.Conclusion}

/-- A conclusion is a conclusion with the rescaling by the variables `u_{ℓ(l)}`. -/
theorem Conclusion.IsConclusion.isConclusionAt (hS : S.IsConclusion G) :
    S.IsConclusionAt G (fun l => S.u (S.ℓ l)) (fun l => S.c (S.ℓ l)) :=
  { hS with }

/-- **A conclusion is the special case** of a conclusion with a chosen rescaling where `α_l` is
rescaled by `u_{ℓ(l)}` of radius `c_{ℓ(l)}`. -/
theorem Conclusion.isConclusionAt_iff :
    S.IsConclusionAt G (fun l => S.u (S.ℓ l)) (fun l => S.c (S.ℓ l)) ↔ S.IsConclusion G :=
  ⟨fun hS => { hS with }, Conclusion.IsConclusion.isConclusionAt⟩

end Configuration

end

end Singularity.Charts

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DatumPolynomialModel
import Singularity.Charts.Proof.PolynomialPush
import Singularity.Charts.Proof.RadiusPositive

/-!
# The reduction of Statement C to the corank step with polynomial models

Item SC21 of the proof of Statement C (Section 21.3 of Volume 10). The configuration of a datum of Statement C (`Charts.Datum.toConfiguration`) is a configuration when the translations of the datum have positive radius, and it has polynomial models (`Charts.Datum.hasPolynomialModels_toConfiguration`, item SC7c). So conclusions for configurations with polynomial models in every corank give solutions of every datum (`Charts.stableChartWith_of_polynomialConclusions`). For near-identity and ground-fixing flows the translations have positive radius (`Charts.translationsHavePositiveRadius_nearIdentityFlows`, `Charts.translationsHavePositiveRadius_groundFixingFlows`), so for near-identity flows the conclusions alone give Statement C (`Charts.stableChartWith_of_polynomialConclusions_nearIdentity`). Over a perfect field, with ground-fixing flows, the corank step with polynomial models gives those conclusions (`Charts.polynomialConclusions_of_pushStep`, item SC7d), so the perfect form of Statement C follows from that step alone (`Charts.stableChartPerfectInDim_of_polynomialPushStep`).

## Main results

* `Charts.stableChartWith_of_polynomialConclusions`: over an F-finite field, positive radii and conclusions for configurations with polynomial models in every corank give Statement C.
* `Charts.stableChartWith_of_polynomialConclusions_nearIdentity`: over an F-finite field, conclusions for configurations with polynomial models in every corank give Statement C for near-identity flows.
* `Charts.stableChartPerfectInDim_of_polynomialPushStep`: **SC21**, `Charts.PolynomialPushStepK₀` over every perfect field gives `StableChartPerfectInDim p n`.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k]

/-- **The reduction with polynomial models.** Over an F-finite field `k`, if the translations of data have positive radius and configurations with polynomial models have conclusions in every corank, then Statement C holds over `k` for the class `G`. The configuration of a datum (`Charts.Datum.toConfiguration`) has polynomial models (`Charts.Datum.hasPolynomialModels_toConfiguration`), and a conclusion of it is a solution (`Charts.Configuration.Conclusion.IsConclusion.toSolution`). -/
theorem stableChartWith_of_polynomialConclusions {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hpos : TranslationsHavePositiveRadius k n G)
    (h : ∀ c, PolynomialConclusionsUpToCorank k n G c) : StableChartWith k n G := by
  intro κ _ _ _ h₀ hcard D hD
  obtain ⟨S, hS⟩ := h (D.toConfiguration hk hD).corank κ h₀ hcard (D.toConfiguration hk hD)
    (Datum.isConfiguration_toConfiguration hk hD (hpos κ h₀ hcard D hD))
    (Datum.hasPolynomialModels_toConfiguration hk hD) le_rfl
  exact ⟨S.toSolution, hS.toSolution⟩

/-- **The reduction with polynomial models, near-identity flows.** Over an F-finite field `k`, if configurations with polynomial models have conclusions in every corank for near-identity flows, then Statement C holds over `k` for near-identity flows. The translations of data have positive radius here (`Charts.translationsHavePositiveRadius_nearIdentityFlows`). -/
theorem stableChartWith_of_polynomialConclusions_nearIdentity {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) {n : ℕ}
    (h : ∀ c, PolynomialConclusionsUpToCorank k n (nearIdentityFlows k) c) :
    StableChartWith k n (nearIdentityFlows k) :=
  stableChartWith_of_polynomialConclusions hk translationsHavePositiveRadius_nearIdentityFlows h

/-- **SC21, the perfect form from the corank step** (Section 21.3). If over every perfect field of characteristic `p` the corank step with polynomial models (`Charts.PolynomialPushStepK₀`) holds for ground-fixing flows, then `StableChartPerfectInDim p n` holds. The translations of data have positive radius for ground-fixing flows (`Charts.translationsHavePositiveRadius_groundFixingFlows`), and the corank `0` case needs no hypothesis (`Charts.polynomialConclusionsUpToCorank_zero`). -/
theorem stableChartPerfectInDim_of_polynomialPushStep {p n : ℕ} [Fact p.Prime]
    (hstep : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      PolynomialPushStepK₀ k n (groundFixingFlows k)) :
    StableChartPerfectInDim.{u} p n := by
  intro k _ _ _
  exact stableChartWith_of_polynomialConclusions (isFFiniteField_of_perfectRing k p)
    translationsHavePositiveRadius_groundFixingFlows
    (polynomialConclusions_of_pushStep (p := p) n (hstep k))

end Singularity.Charts

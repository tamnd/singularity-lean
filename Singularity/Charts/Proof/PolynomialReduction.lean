/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DatumPolynomialModel
import Singularity.Charts.Proof.PolynomialPush

/-!
# The reduction of Statement C to the corank step with polynomial models

Item SC21 of the proof of Statement C (Section 21.3 of Volume 10). The configuration of a datum of Statement C (`Charts.Datum.toConfiguration`) is a configuration when the translations of the datum have positive radius, and it has polynomial models (`Charts.Datum.hasPolynomialModels_toConfiguration`, item SC7c). So conclusions for configurations with polynomial models in every corank give solutions of every datum (`Charts.stableChartWith_of_polynomialConclusions`). Over a perfect field, with ground-fixing flows, the corank step with polynomial models gives those conclusions (`Charts.polynomialConclusions_of_pushStep`, item SC7d), so the perfect form of Statement C follows from positive radii and that step (`Charts.stableChartPerfectInDim_of_polynomialPushStep`).

## Main results

* `Charts.stableChartWith_of_polynomialConclusions`: over an F-finite field, positive radii and conclusions for configurations with polynomial models in every corank give Statement C.
* `Charts.stableChartPerfectInDim_of_polynomialPushStep`: **SC21**, positive radii and `Charts.PolynomialPushStepK₀` over every perfect field give `StableChartPerfectInDim p n`.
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

/-- **SC21, the perfect form from the corank step** (Section 21.3). If over every perfect field of characteristic `p` the translations of data have positive radius and the corank step with polynomial models (`Charts.PolynomialPushStepK₀`) holds for ground-fixing flows, then `StableChartPerfectInDim p n` holds. The corank `0` case needs no hypothesis (`Charts.polynomialConclusionsUpToCorank_zero`). -/
theorem stableChartPerfectInDim_of_polynomialPushStep {p n : ℕ} [Fact p.Prime]
    (hpos : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      TranslationsHavePositiveRadius k n (groundFixingFlows k))
    (hstep : ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
      PolynomialPushStepK₀ k n (groundFixingFlows k)) :
    StableChartPerfectInDim.{u} p n := by
  intro k _ _ _
  exact stableChartWith_of_polynomialConclusions (isFFiniteField_of_perfectRing k p) (hpos k)
    (polynomialConclusions_of_pushStep (p := p) n (hstep k))

end Singularity.Charts

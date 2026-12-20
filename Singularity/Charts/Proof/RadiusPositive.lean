/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.GaussRadius
import Singularity.Charts.Proof.LMField
import Singularity.Charts.Proof.NearLift
import Singularity.Charts.Proof.TranslationPoint
import Singularity.Charts.Questions

/-!
# The translations of a datum have positive radius

Question 21.3.1 of Volume 10 for the fields of Statement C, and part 3 of plan item SC-pos of #1435: every coordinate translation `α` of a regular local chart `σ` of a full field `L` with local monomialization is norm-nonincreasing at some radius `s > 0`. So the hypothesis `Charts.TranslationsHavePositiveRadius` of the reduction of Statement C to configurations holds for every class of isometric flows, in particular for the flows that fix `k` and for the flows near the identity on `k`.

**The proof** (Section 21.3, Steps 3 to 5). Let `R` be the ring of `σ`.
1. The uniform bound on the logarithmic Jacobians (`Charts.IsRegularLocalChart.exists_logJac_bound`) gives `ε ∈ (0, 1]`. Put `s = ε^2 / 2`, so `0 < s < ε^2 ≤ ε ≤ 1`.
2. Take a Gauss element `b` of radius `s` over `L` (`Charts.HasGaussElements`, given by Theorem 5.2.6 in `Charts.hasGaussElements_of_trdeg`), and the point `Q_b : R → Ω`, `Q_b(f) = Σ_e coeff_e α(f) b^e` (`Charts.IsCoordinateTranslation.point`). It moves each `f ∈ R` by less than `1` and each coordinate `ξ_m` by at most `s |n_m|`.
3. The lifting of near points (`Charts.exists_lift_of_near`) extends `Q_b` to `L` with `|Q_b f - f| ε ≤ s |f|`, so `|Q_b f - f| ≤ |f|` and `|Q_b f| ≤ |f|` on `R`.
4. Since `b` is a Gauss element, `|coeff_e α(f)| s^e ≤ |Q_b f| ≤ |f|` on `R`, and `L` is the fraction field of `R`, so `α` is norm-nonincreasing at `s` (Lemma 20.1.9(b)).

For a datum, the field `K = K₀(T)` is full by (H2), has local monomialization when the flows are isometric (`Charts.Datum.IsDatum.hasLM_field`), and its translations are coordinate translations of regular local charts by (H5).

## Main results

* `Charts.IsCoordinateTranslation.isNormNonincreasingAt_of_ring`: it is enough to test norm-nonincreasing on the ring of the chart.
* `Charts.IsCoordinateTranslation.exists_isNormNonincreasingAt`: a coordinate translation of a regular local chart of a full field with local monomialization has positive radius.
* `Charts.translationsHavePositiveRadius`: the translations of data have positive radius for every class of isometric flows.
* `Charts.translationsHavePositiveRadius_groundFixingFlows`, `Charts.translationsHavePositiveRadius_nearIdentityFlows`: the two classes of Statement C.
* `questionRadiusPos`: Question 21.3.1 has a positive answer, `QuestionRadiusPos p`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)} {σ : Chart k κ} {l : σ.Idx}
  {α : L →ₐ[k] PowerSeries L}

namespace IsRegularLocalChart

/-- **Lemma 20.1.9(b) on the ring of a chart**, for a map `α` with constant coefficient the
identity: the bound `|coeff_e α(f)| ρ^e ≤ |f|` on the ring `R` of a regular local chart of `L` gives
it on `L`. -/
theorem isNormNonincreasingAt_of_ring_of_constantCoeff (hσ : IsRegularLocalChart L σ)
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f) {ρ : ℝ≥0}
    (hR : ∀ (f : σ.ring) (e : ℕ),
      absVal (seriesCoeff L α e f) * ρ ^ e ≤ absVal (f : HahnSeries ℝ κ)) :
    IsNormNonincreasingAt L α ρ := by
  set D : Subalgebra k L := σ.ring.comap L.val
  have hD : ∀ g : D, ((g : L) : HahnSeries ℝ κ) ∈ σ.ring := fun g => g.2
  have : FaithfulSMul D L := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b hab =>
    Subtype.ext hab
  have : IsFractionRing D L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hσ.model.2.2.1 z z.2
    refine ⟨⟨⟨a, hσ.model.localRing_subset (mem_localRing_of_mem ha)⟩, mem_localRing_of_mem ha⟩,
      ⟨⟨b, hσ.model.localRing_subset (mem_localRing_of_mem hb)⟩, mem_localRing_of_mem hb⟩,
      Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact hz
  exact isNormNonincreasingAt_of_isFractionRing_of_constantCoeff hα0 D fun g e => hR ⟨_, hD g⟩ e

/-- **Question 21.3.1 for a map whose coefficients keep the ring of a chart.** If `α` has constant
coefficient the identity and its coefficients keep the ring of a regular local chart of a full field
`L` with local monomialization, then `α` is norm-nonincreasing at some `s > 0`, when `Ω` has Gauss
elements of all radii. -/
theorem exists_isNormNonincreasingAt_of_coeff_mem_ring (hgauss : HasGaussElements k κ)
    (hLM : HasLM L) (hfull : IsFull L) (hσ : IsRegularLocalChart L σ)
    (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hR : ∀ f ∈ σ.ring, ∀ e : ℕ, seriesCoeff L α e f ∈ σ.ring) :
    ∃ s : ℝ≥0, 0 < s ∧ IsNormNonincreasingAt L α s := by
  obtain ⟨ε, hε0, hε1, hε⟩ := hσ.exists_logJac_bound hLM hfull
  set s : ℝ≥0 := ε ^ 2 / 2 with hs
  have hs0 : 0 < s := by positivity
  have hsε2 : s < ε ^ 2 := NNReal.half_lt_self (pow_pos hε0 2).ne'
  have hε2 : ε ^ 2 ≤ ε := by
    rw [sq]
    exact mul_le_of_le_one_right' hε1
  have hsε : s ≤ ε := hsε2.le.trans hε2
  have hs1 : s < 1 := hsε2.trans_le (hε2.trans hε1)
  -- the Gauss radius `c = s N` with `N = ∏ |n_m|`, so that `|b| ≤ s |n_m|` for every `m`
  set N : ℝ≥0 := ∏ m, absVal (σ.normalizer m) with hN
  have hN1 : ∀ t : Finset σ.Idx, ∏ m ∈ t, absVal (σ.normalizer m) ≤ 1 := fun t =>
    Finset.prod_le_one fun m _ => hσ.absVal_normalizer_le_one m
  have hNm : ∀ m, N ≤ absVal (σ.normalizer m) := fun m => by
    rw [hN, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m)]
    exact mul_le_of_le_one_right' (hN1 _)
  set c : ℝ≥0 := s * N
  have hc0 : 0 < c := mul_pos hs0 (Finset.prod_pos fun m _ => hσ.absVal_normalizer_pos m)
  obtain ⟨b, hu⟩ := hgauss L hσ.model.fg c hc0
  have hbc : absVal b = c := hu.absVal_eq 0
  have hb : absVal b < 1 := hbc ▸ (mul_le_of_le_one_right' (hN1 _)).trans_lt hs1
  obtain ⟨Q', hQ'R, hQ'⟩ := exists_lift_of_near hσ hε0 hε1 hε hsε2 (hσ.chartPoint hb hR)
    (fun f => (hσ.absVal_chartPoint_sub_le hb hα0 hR f).trans_lt hb) fun m hm =>
      (hσ.absVal_chartPoint_sub_le hb hα0 hR ⟨_, hm⟩).trans
        (hbc.le.trans (mul_le_mul_right (hNm m) s))
  have hRL : ∀ f ∈ σ.ring, f ∈ L := fun f hf => hσ.model.localRing_subset hf
  refine ⟨c, hc0, hσ.isNormNonincreasingAt_of_ring_of_constantCoeff hα0 fun f e => ?_⟩
  -- `|Q_b f - f| ≤ |f|`
  have hsub : absVal (hσ.chartPoint hb hR f - (f : HahnSeries ℝ κ)) ≤
      absVal (f : HahnSeries ℝ κ) := by
    have h2 := hQ' ⟨f, hRL f f.2⟩
    rw [hQ'R f f.2 (hRL f f.2)] at h2
    refine le_of_mul_le_mul_right ?_ hε0
    calc absVal (hσ.chartPoint hb hR f - (f : HahnSeries ℝ κ)) * ε
        ≤ s * absVal (f : HahnSeries ℝ κ) := h2
      _ ≤ ε * absVal (f : HahnSeries ℝ κ) := mul_le_mul_of_nonneg_right hsε zero_le
      _ = absVal (f : HahnSeries ℝ κ) * ε := mul_comm _ _
  have hle : absVal (hσ.chartPoint hb hR f) ≤ absVal (f : HahnSeries ℝ κ) := by
    rw [← sub_add_cancel (hσ.chartPoint hb hR f) (f : HahnSeries ℝ κ)]
    exact (Valuation.map_add _ _ _).trans (max_le hsub le_rfl)
  exact (hσ.absVal_seriesCoeff_mul_le_chartPoint hb hR hu f e).trans hle

end IsRegularLocalChart

namespace IsCoordinateTranslation

/-- **Lemma 20.1.9(b) on the ring of a chart.** If `|coeff_e α(f)| ρ^e ≤ |f|` for all `f` in the
ring `R` of a regular local chart of `L`, then `α` is norm-nonincreasing at `ρ`, since `L` is the
fraction field of `R`. -/
theorem isNormNonincreasingAt_of_ring (hσ : IsRegularLocalChart L σ)
    (h : IsCoordinateTranslation L σ l α) {ρ : ℝ≥0}
    (hR : ∀ (f : σ.ring) (e : ℕ),
      absVal (seriesCoeff L α e f) * ρ ^ e ≤ absVal (f : HahnSeries ℝ κ)) :
    IsNormNonincreasingAt L α ρ := by
  exact hσ.isNormNonincreasingAt_of_ring_of_constantCoeff h.constantCoeff_eq hR

/-- **Question 21.3.1 for full fields with local monomialization** (Section 21.3, Steps 3 to 5). A
coordinate translation `α` of a regular local chart of a full field `L` with local monomialization
is norm-nonincreasing at some radius `s > 0`, when `Ω` has Gauss elements of all radii over its
finitely generated subfields. -/
theorem exists_isNormNonincreasingAt_of_hasGaussElements (hgauss : HasGaussElements k κ)
    (hLM : HasLM L) (hfull : IsFull L)
    (hσ : IsRegularLocalChart L σ) (h : IsCoordinateTranslation L σ l α) :
    ∃ s : ℝ≥0, 0 < s ∧ IsNormNonincreasingAt L α s := by
  exact hσ.exists_isNormNonincreasingAt_of_coeff_mem_ring hgauss hLM hfull h.constantCoeff_eq
    fun _ => seriesCoeff_mem_ring hσ h

/-- **Question 21.3.1 for full fields with local monomialization**, when `trdeg_k κ` exceeds `ℵ₀` and `#k`: the case of `Charts.IsCoordinateTranslation.exists_isNormNonincreasingAt_of_hasGaussElements` with the Gauss elements of Theorem 5.2.6. -/
theorem exists_isNormNonincreasingAt (h0 : ℵ₀ < Algebra.trdeg k κ)
    (h1 : #k < Algebra.trdeg k κ) (hLM : HasLM L) (hfull : IsFull L)
    (hσ : IsRegularLocalChart L σ) (h : IsCoordinateTranslation L σ l α) :
    ∃ s : ℝ≥0, 0 < s ∧ IsNormNonincreasingAt L α s :=
  h.exists_isNormNonincreasingAt_of_hasGaussElements (hasGaussElements_of_trdeg h0 h1) hLM hfull
    hσ

end IsCoordinateTranslation

/-- **The translations of data have positive radius** (Question 21.3.1 for the fields of Statement C). For every class `G` of isometric automorphisms of `Ω`, each translation `α_l` of a datum is norm-nonincreasing at some `s > 0`. The field `K` of the datum is full by (H2), it has local monomialization (`Charts.Datum.IsDatum.hasLM_field`), and `α_l` is a coordinate translation of the regular local chart `σ_l` by (H5). -/
theorem translationsHavePositiveRadius {n : ℕ}
    {G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hG : ∀ (κ : Type u) [Field κ] [Algebra k κ] (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ),
      G κ g → IsIsometric g) :
    TranslationsHavePositiveRadius k n G := by
  intro κ _ _ _ h₀ hcard D hD l
  exact (hD.translation l).exists_isNormNonincreasingAt h₀ hcard (hD.hasLM_field (hG κ))
    hD.full (hD.chart l)

/-- The translations of data have positive radius for the generic flows that fix `k`, those of the perfect form of Statement C. -/
theorem translationsHavePositiveRadius_groundFixingFlows {n : ℕ} :
    TranslationsHavePositiveRadius k n (groundFixingFlows k) :=
  translationsHavePositiveRadius fun _ _ _ _ hg => hg.1

/-- The translations of data have positive radius for the generic flows near the identity on `k`, those of the F-finite form of Statement C. -/
theorem translationsHavePositiveRadius_nearIdentityFlows {n : ℕ} :
    TranslationsHavePositiveRadius k n (nearIdentityFlows k) :=
  translationsHavePositiveRadius fun _ _ _ _ hg => hg.1

end Singularity.Charts

namespace Singularity

open Charts

/-- **Question 21.3.1** of Volume 10 has a positive answer (Section 21.3, Steps 3 to 5), with no hypothesis beyond those of the question: every coordinate translation of a regular local chart of a full subfield `K ⊆ Ω` with local monomialization at all embeddings is norm-nonincreasing at some `s > 0`, so has positive radius (`Charts.IsCoordinateTranslation.exists_isNormNonincreasingAt`). The F-finiteness of `k` and the finite generation of `K` are not used, and local monomialization at all embeddings is used only at the identity embedding (`Charts.HasLMAtAllEmbeddings.hasLM`). -/
theorem questionRadiusPos {p : ℕ} [Fact p.Prime] : QuestionRadiusPos.{u} p := by
  intro k _ _ _ κ _ _ _ h0 h1 K _ hfull hlm C hσ l α hα
  exact hα.exists_isNormNonincreasingAt h0 h1 hlm.hasLM hfull hσ

end Singularity

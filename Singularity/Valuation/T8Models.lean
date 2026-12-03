/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T8Statements

/-!
# The center of a valuation on a model of Zariski

This file is part of Level 1 of the Lean work on Target T8 (milestone S16, issue #686, box B5). Target T8 is Conjecture 2.9.7 of Volume 9 of the handbook (`Singularity.T8Statements.PatchFour`). The models are the models of Zariski of `Singularity/Valuation/T8Statements.lean`: finite sets of affine charts of the function field `K`.

The center of a valuation `V` on a model `M` is the local ring `B_q` of a chart `B ⊆ V` at the prime `q = m_V ∩ B`. As a subset of `K` it is `centerLocalRing V B`. This file proves that it does not depend on the chart, and that a domination of models maps the center to the center. These are the facts of the setup of Section 2.9 and of the second paragraph of the proof of Proposition 2.9.10 of Volume 9.

## Main results

* `centerLocalRing_subset_of_subset`: if a chart `A` is contained in the local ring `B_q` of a chart `B`, then the local ring of `A` at the center of `V` is contained in `B_q`.
* `centerLocalRing_subset_valuationSubring`: the local ring at the center is contained in `V`.
* `centerLocalRing_eq_of_isModel`: the center of a valuation on a model is unique (Volume 3, Proposition 1.4.3).
* `exists_center_of_modelDominates`: a domination `W → M` maps the center of `V` on `W` to a center of `V` on `M`.
* `centerLocalRing_subset_of_modelDominates`: the local ring of `M` at the center of `V` is contained in the local ring of `W` at the center of `V`.
* `hasCenterOn_of_modelDominates`: a valuation with a center on `W` has a center on `M`.
* `modelDominates_trans`, `isProperBirational_trans`: the composition of morphisms of models.
* `twoModelsFour_conclusion_of_isRegularModel`: the conclusion of `TwoModelsFour` holds when `X₁` is regular and dominates `X₂`, with `Y = X₁`.

## What is not proved

The join of two models (box B4) and the openness of the regular locus (box B6) are not proved here.
-/

open IsLocalRing

namespace Singularity.T8Models

open T8Statements

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Let `A` and `B` be charts. If `A` is contained in the local ring of `B` at the center of `V`, then the local ring of `A` at the center of `V` is also contained in it. Write `a / s` with `a = b / t` and `s = c / t'`. Then `a / s = b t' / (t c)`, and `c = s t'` is a unit of `V`. -/
theorem centerLocalRing_subset_of_subset {V : ValuationSubring K} {A B : Subalgebra k K}
    (h : (A : Set K) ⊆ centerLocalRing V B) : centerLocalRing V A ⊆ centerLocalRing V B := by
  rintro x ⟨a, ha, s, hs, hs0, hsV, rfl⟩
  obtain ⟨b, hb, t, ht, ht0, htV, hab⟩ := h ha
  obtain ⟨c, hc, t', ht', ht'0, ht'V, hsc⟩ := h hs
  have hc_eq : c = s * t' := by
    rw [hsc]
    field_simp
  have hc0 : c ≠ 0 := by
    rw [hc_eq]
    exact mul_ne_zero hs0 ht'0
  refine ⟨b * t', B.mul_mem hb ht', t * c, B.mul_mem ht hc, mul_ne_zero ht0 hc0, ?_, ?_⟩
  · rw [mul_inv, hc_eq, mul_inv]
    exact mul_mem htV (mul_mem hsV ht'V)
  · rw [hab, hsc]
    field_simp

/-- If the chart `B` is contained in `V`, then the local ring of `B` at the center of `V` is contained in `V`. -/
theorem centerLocalRing_subset_valuationSubring {V : ValuationSubring K} {B : Subalgebra k K}
    (hB : ∀ b : B, (b : K) ∈ V) : centerLocalRing V B ⊆ V := by
  rintro x ⟨a, ha, s, -, -, hsV, rfl⟩
  rw [div_eq_mul_inv]
  exact mul_mem (hB ⟨a, ha⟩) hsV

/-- The center of a valuation on a model is unique (Volume 3, Proposition 1.4.3). If `V` contains two charts `A` and `A'` of a model, then the local rings of `A` and `A'` at the center of `V` are the same. -/
theorem centerLocalRing_eq_of_isModel {M : Set (Subalgebra k K)} (hM : IsModel k M)
    {V : ValuationSubring K} {A A' : Subalgebra k K} (hA : A ∈ M) (hA' : A' ∈ M)
    (hAV : ∀ a : A, (a : K) ∈ V) (hA'V : ∀ a : A', (a : K) ∈ V) :
    centerLocalRing V A = centerLocalRing V A' :=
  (centerLocalRing_subset_of_subset (hM.2.2.2 A hA A' hA' V hAV hA'V)).antisymm
    (centerLocalRing_subset_of_subset (hM.2.2.2 A' hA' A hA V hA'V hAV))

/-- A domination `W → M` maps the center of `V` on `W` to a center of `V` on `M`. If `V` contains a chart `B` of `W`, then `V` contains a chart `A` of `M`, and the local ring of `A` at the center of `V` is contained in the local ring of `B` at the center of `V`. -/
theorem exists_center_of_modelDominates {W M : Set (Subalgebra k K)} (h : ModelDominates W M)
    {V : ValuationSubring K} {B : Subalgebra k K} (hB : B ∈ W) (hBV : ∀ b : B, (b : K) ∈ V) :
    ∃ A ∈ M, (∀ a : A, (a : K) ∈ V) ∧ centerLocalRing V A ⊆ centerLocalRing V B := by
  obtain ⟨A, hA, hAB⟩ := h B hB V hBV
  exact ⟨A, hA, fun a => centerLocalRing_subset_valuationSubring hBV (hAB a.2),
    centerLocalRing_subset_of_subset hAB⟩

/-- A domination `W → M` maps the center to the center: if `V` contains a chart `B` of `W` and a chart `A` of the model `M`, then the local ring of `A` at the center of `V` is contained in the local ring of `B` at the center of `V`. So the image of the center of `V` on `W` is the center of `V` on `M`. -/
theorem centerLocalRing_subset_of_modelDominates {W M : Set (Subalgebra k K)} (hM : IsModel k M)
    (h : ModelDominates W M) {V : ValuationSubring K} {A B : Subalgebra k K} (hA : A ∈ M)
    (hB : B ∈ W) (hAV : ∀ a : A, (a : K) ∈ V) (hBV : ∀ b : B, (b : K) ∈ V) :
    centerLocalRing V A ⊆ centerLocalRing V B := by
  obtain ⟨A', hA', hA'V, hsub⟩ := exists_center_of_modelDominates h hB hBV
  rw [centerLocalRing_eq_of_isModel hM hA hA' hAV hA'V]
  exact hsub

/-- A valuation with a center on `W` has a center on each model `M` that `W` dominates. -/
theorem hasCenterOn_of_modelDominates {W M : Set (Subalgebra k K)} (h : ModelDominates W M)
    {V : ValuationSubring K} (hV : HasCenterOn V W) : HasCenterOn V M := by
  obtain ⟨B, hB, hBV⟩ := hV
  obtain ⟨A, hA, hAV, -⟩ := exists_center_of_modelDominates h hB hBV
  exact ⟨A, hA, hAV⟩

/-- The composition of two dominations is a domination. -/
theorem modelDominates_trans {W M N : Set (Subalgebra k K)} (hWM : ModelDominates W M)
    (hMN : ModelDominates M N) : ModelDominates W N := by
  intro B hB V hBV
  obtain ⟨A, hA, hAV, hAB⟩ := exists_center_of_modelDominates hWM hB hBV
  obtain ⟨C, hC, hCA⟩ := hMN A hA V hAV
  exact ⟨C, hC, hCA.trans hAB⟩

/-- The composition of two proper birational morphisms of models is proper and birational. -/
theorem isProperBirational_trans {W M N : Set (Subalgebra k K)} (hWM : IsProperBirational W M)
    (hMN : IsProperBirational M N) : IsProperBirational W N :=
  ⟨modelDominates_trans hWM.1 hMN.1, fun V hV => hWM.2 V (hMN.2 V hV)⟩

/-- The conclusion of `TwoModelsFour` holds if `X₁` is regular and dominates `X₂`: take `Y = X₁`. A valuation with a regular center on `X₂` has a center on `S`, so it has a center on `X₁`, and this center is regular. -/
theorem twoModelsFour_conclusion_of_isRegularModel {S X₁ X₂ : Set (Subalgebra k K)}
    (hX₁ : IsModel k X₁) (hX₁S : IsProperBirational X₁ S) (hX₂S : IsProperBirational X₂ S)
    (hreg : IsRegularModel X₁) (h₁₂ : ModelDominates X₁ X₂) :
    ∃ Y : Set (Subalgebra k K), IsModel k Y ∧ IsProperBirational Y S ∧ ModelDominates Y X₁ ∧
      ModelDominates Y X₂ ∧ ∀ V : ValuationSubring K,
        HasRegularCenterOn V X₁ ∨ HasRegularCenterOn V X₂ → HasRegularCenterOn V Y := by
  refine ⟨X₁, hX₁, hX₁S, Fidelity.modelDominates_refl X₁, h₁₂, fun V hV => ?_⟩
  have hc : HasCenterOn V X₁ := by
    rcases hV with ⟨B, hB, hBV, -⟩ | ⟨B, hB, hBV, -⟩
    · exact ⟨B, hB, hBV⟩
    · exact hX₁S.2 V (hasCenterOn_of_modelDominates hX₂S.1 ⟨B, hB, hBV⟩)
  exact hasRegularCenterOn_of_isRegularModel hreg hc

end Singularity.T8Models

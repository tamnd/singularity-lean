/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.HahnComplete

/-!
# The Hahn field over a subgroup of the reals is complete

Theorem 5.1.5(b) of Volume 10 of the handbook for `κ((t^Γ))` and any subgroup `Γ` of `ℝ`, with the absolute value `|a| = exp(-v(a))`: every Cauchy sequence has a limit. The case `Γ = ℝ` is `Singularity.Charts.exists_limit_absVal` in `Charts/HahnComplete.lean`.

The field `κ((t^Γ))` sits in `κ((t^ℝ))` as the series with support in `Γ`, and its absolute value is the restriction of `|·|`. A Cauchy sequence in `κ((t^Γ))` has a limit in `κ((t^ℝ))`. The limit has the coefficients of the terms of the sequence, so it vanishes outside `Γ`. Its support is well ordered in `Γ`, as the preimage of a well ordered set under the inclusion, so it lies in `κ((t^Γ))`.

## Main results

* `Singularity.HahnField.isPWO_preimage`: the preimage of a partially well ordered set under a strictly monotone map of linear orders is partially well ordered.
* `Singularity.Charts.ofSubgroup` and `Singularity.Charts.absValSubgroup`: for a subgroup `Γ` of `ℝ`, the inclusion `κ((t^Γ)) → κ((t^ℝ))` and the absolute value of `κ((t^Γ))`.
* `Singularity.Charts.exists_limit_absValSubgroup`: Theorem 5.1.5(b) for a subgroup `Γ` of `ℝ`.
-/

open HahnSeries NNReal

namespace Singularity

namespace HahnField

/-- The preimage of a partially well ordered subset of a linear order under a strictly monotone map is partially well ordered. -/
theorem isPWO_preimage {α β : Type*} [LinearOrder α] [LinearOrder β] {e : α → β}
    (he : StrictMono e) {s : Set β} (hs : s.IsPWO) : (e ⁻¹' s).IsPWO := by
  refine (Set.isWF_iff_no_descending_seq.2 fun f hf hmem => ?_).isPWO
  exact Set.isWF_iff_no_descending_seq.1 hs.isWF (e ∘ f) (he.comp_strictAnti hf) hmem

end HahnField

namespace Charts

variable {κ : Type*} [Field κ] (Γ : AddSubgroup ℝ)

variable (κ) in
/-- The inclusion `κ((t^Γ)) → κ((t^ℝ))` for a subgroup `Γ` of `ℝ`. -/
noncomputable def ofSubgroup : HahnSeries Γ κ →+* HahnSeries ℝ κ :=
  embDomainRingHom Γ.subtype Subtype.val_injective fun _ _ => Iff.rfl

variable (κ) in
/-- The absolute value `|a| = exp(-v(a))` of the Hahn field `κ((t^Γ))` for a subgroup `Γ` of `ℝ`, the restriction of the absolute value of `κ((t^ℝ))`. -/
noncomputable def absValSubgroup : Valuation (HahnSeries Γ κ) ℝ≥0 :=
  absVal.comap (ofSubgroup κ Γ)

/-- The absolute value of `κ((t^Γ))` is that of the image in `κ((t^ℝ))`. -/
theorem absValSubgroup_apply (f : HahnSeries Γ κ) :
    absValSubgroup κ Γ f = absVal (ofSubgroup κ Γ f) :=
  rfl

/-- The inclusion `κ((t^Γ)) → κ((t^ℝ))` keeps the coefficients at the exponents in `Γ`. -/
theorem coeff_ofSubgroup (f : HahnSeries Γ κ) (g : Γ) :
    (ofSubgroup κ Γ f).coeff g = f.coeff g :=
  embDomain_coeff (x := f) (a := g)

/-- The image of `κ((t^Γ))` in `κ((t^ℝ))` has no coefficient outside `Γ`. -/
theorem coeff_ofSubgroup_of_notMem (f : HahnSeries Γ κ) {r : ℝ} (hr : r ∉ Γ) :
    (ofSubgroup κ Γ f).coeff r = 0 :=
  embDomain_of_notMem_range fun ⟨g, hg⟩ => hr (by rw [← hg]; exact g.2)

/-- **Theorem 5.1.5(b)** for a subgroup `Γ` of `ℝ`: every Cauchy sequence in `κ((t^Γ))` for the absolute value `|a| = exp(-v(a))` has a limit. -/
theorem exists_limit_absValSubgroup (a : ℕ → HahnSeries Γ κ)
    (ha : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      absValSubgroup κ Γ (a i - a j) < ε) :
    ∃ x : HahnSeries Γ κ, ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
      absValSubgroup κ Γ (a i - x) < ε := by
  obtain ⟨y, hy⟩ := exists_limit_absVal (fun i => ofSubgroup κ Γ (a i)) fun ε hε => by
    obtain ⟨N, hN⟩ := ha ε hε
    refine ⟨N, fun i j hi hj => ?_⟩
    rw [← map_sub, ← absValSubgroup_apply]
    exact hN i j hi hj
  have hzero : ∀ r : ℝ, r ∉ Γ → y.coeff r = 0 := fun r hr => by
    obtain ⟨N, hN⟩ := hy _ (absVal_single_pos (κ := κ) r)
    rw [← coeff_eq_of_absVal_sub_lt (hN N le_rfl) le_rfl]
    exact coeff_ofSubgroup_of_notMem Γ (a N) hr
  let x : HahnSeries Γ κ := ⟨fun g => y.coeff g,
    (HahnField.isPWO_preimage (e := ((↑) : Γ → ℝ)) (fun _ _ h => h) y.isPWO_support).mono
      fun _ hg => hg⟩
  have hxy : ofSubgroup κ Γ x = y := by
    ext r
    by_cases hr : r ∈ Γ
    · exact coeff_ofSubgroup Γ x ⟨r, hr⟩
    · rw [coeff_ofSubgroup_of_notMem Γ x hr, hzero r hr]
  refine ⟨x, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hy ε hε
  exact ⟨N, fun i hi => by rw [absValSubgroup_apply, map_sub, hxy]; exact hN i hi⟩

end Charts

end Singularity

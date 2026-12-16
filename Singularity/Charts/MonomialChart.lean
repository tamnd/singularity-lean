/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting

/-!
# Monomial charts and the corank

This file proves the first facts about the charts of Section 20.1 of Volume 10. The ring `R_A` of an affine model `A` of `L` lies in `L` and has elements of absolute value at most `1` (Definition 20.1.1). The number `c` of non-monomial coordinates of a monomial chart of `L` is the corank `cork(L) = trdeg_k L - rr(L) - s(L)` (Lemma 20.1.3(a)), which is `Monomialization.corank` of Definition 13.1.1.

## Main results

* `Charts.IsAffineModelIn.localRing_subset`, `Charts.IsAffineModelIn.absVal_le_one`: the ring `R_A` lies in `L`, and `|f| ≤ 1` on it.
* `Charts.IsMonomialChart.card_y_eq_cork`: Lemma 20.1.3(a).

Part (b) of Lemma 20.1.3 is in `Singularity/Charts/Regularity.lean`, which imports the Chapter 13 files that import this one. Part (c) is not proved.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The ring `R_A` of an affine model `A` of `L` lies in `L`. -/
theorem IsAffineModelIn.localRing_subset {L : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (h : IsAffineModelIn L A) : (localRing A : Set (HahnSeries ℝ κ)) ⊆ L := by
  rintro f ⟨a, ha, s, hs, -, rfl⟩
  exact div_mem (h.2.1 ha) (h.2.1 hs)

/-- The elements of the ring `R_A` of an affine model `A` have absolute value at most `1`. -/
theorem IsAffineModelIn.absVal_le_one {L : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (h : IsAffineModelIn L A) {f : HahnSeries ℝ κ}
    (hf : f ∈ localRing A) : absVal f ≤ 1 := by
  obtain ⟨a, ha, s, -, hs, rfl⟩ := hf
  rw [map_div₀, hs, div_one]
  exact h.2.2.2 a ha

/-- The non-monomial coordinates of a monomial chart count the corank (Lemma 20.1.3(a) of Volume 10): `c = cork(L)`. By (C2) and (C3), `r = rr(L)` and `s = s(L)`, and (C4) gives `r + c + s = trdeg_k L`. -/
theorem IsMonomialChart.card_y_eq_cork {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsMonomialChart L C) : C.c = Monomialization.corank L := by
  have h₁ := congrArg Cardinal.toNat hC.card_eq_trdeg
  have h₂ := congrArg Cardinal.toNat hC.r_eq
  have h₃ := congrArg Cardinal.toNat hC.s_eq
  simp only [Cardinal.toNat_natCast] at h₁ h₂ h₃
  rw [Monomialization.corank, ← h₁, ← h₂, ← h₃]
  omega

end Charts

end Singularity

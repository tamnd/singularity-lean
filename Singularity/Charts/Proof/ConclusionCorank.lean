/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Configuration

/-!
# The chart of a conclusion has corank many non-monomial coordinates

Item SC-B0 of the proof of Statement C (Section 21.3 of Volume 10, the descent of moves 4 and 5). The number `c` of non-monomial coordinates of a monomial chart of `L` is `cork(L)` (`Charts.IsMonomialChart.c_eq_corank`, condition (C4)). The chart of a conclusion of a configuration `X` is a monomial chart of `K(u)`, and `u` is a Gauss tuple with positive radii over `K(a)`, hence over `K`, so `cork(K(u)) = cork(K)` (Lemma 20.2.9(a)). So the chart of every conclusion of `X` has exactly `cork(K)` non-monomial coordinates (`Charts.Configuration.Conclusion.IsConclusion.c_eq_corank`).

Consequence for the descent: a conclusion of a push `X'` has `cork(K₀') < cork(K₀)` non-monomial coordinates, and transport and toric refinement keep `c`, so the descended chart of `X` must add `cork(K₀) - cork(K₀')` new non-monomial coordinates.

## Main results

* `Charts.IsMonomialChart.c_eq_corank`: a monomial chart of `L` has `c = cork(L)`.
* `Charts.Configuration.Conclusion.IsConclusion.c_eq_corank`: **SC-B0**, the chart of a conclusion of a configuration has `c = cork(K)`.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Condition (C4) of a monomial chart: the number `c` of non-monomial coordinates of a monomial chart of `L` is `cork(L)`. This is `Monomialization.c_eq_corank_of_isMonomialChart`, without the imports of the monomialization theorem. -/
theorem IsMonomialChart.c_eq_corank {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsMonomialChart L C) : C.c = Monomialization.corank L := by
  rw [Monomialization.corank, ← hC.card_eq_trdeg, ← hC.r_eq, ← hC.s_eq]
  simp only [Cardinal.toNat_natCast]
  omega

/-- **SC-B0** (Section 21.3). The chart of a conclusion of a configuration `X` has `cork(K)` non-monomial coordinates: it is a monomial chart of `K(u)`, and `cork(K(u)) = cork(K)` since `u` is a Gauss tuple with positive radii over `K(a)`, hence over `K` (Lemma 20.2.9(a)). -/
theorem Configuration.Conclusion.IsConclusion.c_eq_corank
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {X : Configuration k κ}
    {S : X.Conclusion} (hX : X.IsConfiguration G n) (hS : S.IsConclusion G) :
    S.C.c = Monomialization.corank X.field := by
  rw [hS.chart.c_eq_corank, Configuration.Conclusion.field,
    corank_adjoinTuple hX.fg_field (hS.gauss.mono (le_adjoinTuple X.field X.a)) hS.radius_pos]

/-- **SC-B0** in terms of the corank of the configuration: the chart of a conclusion of `X` has `X.corank` non-monomial coordinates. -/
theorem Configuration.Conclusion.IsConclusion.c_eq_corank_configuration
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {X : Configuration k κ}
    {S : X.Conclusion} (hX : X.IsConfiguration G n) (hS : S.IsConclusion G) :
    S.C.c = X.corank := by
  rw [hS.c_eq_corank hX, hX.corank_eq]

end Singularity.Charts

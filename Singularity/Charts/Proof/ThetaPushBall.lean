/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaPush

/-!
# Ball points and the chart rings of the push

This file collects small facts about ball points and the Henselian chart rings `H(C, a)` that the push of route Θ uses when it compares the chart tower with a second tower over a larger chart.

## Main results

* `Charts.IsBallPoint.nil`: a ball point with coordinates `z` is a ball point with no coordinates.
* `Charts.chartHenselSubring_mono`: `H(C, a) ⊆ H(C', a)` when the ring of `C` lies in the ring of `C'`.
* `Charts.IsRegularLocalChart.chartHenselSubring_le_integer`: `|H(C, a)| ≤ 1` for a regular local chart `C` and `|a| ≤ 1`.
* `Charts.IsRegularLocalChart.isLocalContraction_subtype`: then the inclusion of `H(C, a)` is a local contraction.
* `Charts.IsRegularLocalChart.chartHenselSubring_le_hensRing`: `H(C, a) ⊆ Hens(K(a))` for a regular local chart `C` of `K` and `|a| ≤ 1`.
* `Charts.ThetaPush.Q_eq_of_Q_eq₂`: if the push point is a second evaluation `E` at `s′ / u` on a larger ring `H(C₂, a)`, and the tower at `s′ / u` is the restriction of `E`, then the push point is the tower at `s′ / u`, which is the field `IsThetaPush.Q_eq`.

## The choices

* A ball point with no coordinates asks only the bounds on `S` and on `k`. Restrictions to smaller rings then need no coordinate in the smaller ring.
* `ThetaPush.Q_eq_of_Q_eq₂` takes the second evaluation `E` as a bare family of ring homs, so it applies to any tower over a larger chart.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A ball point with coordinates `z` is a ball point with no coordinates. -/
theorem IsBallPoint.nil {S : Subring (HahnSeries ℝ κ)} {r : ℕ} {z : Fin r → HahnSeries ℝ κ}
    {η : ℝ≥0} {π : S →+* HahnSeries ℝ κ} (h : IsBallPoint k S z η π) :
    IsBallPoint k S (![] : Fin 0 → HahnSeries ℝ κ) η π :=
  ⟨h.near, fun i => i.elim0, h.ground⟩

/-- `H(C, a) ⊆ H(C', a)` when the ring of `C` lies in the ring of `C'`. -/
theorem chartHenselSubring_mono {C C' : Chart k κ}
    (h : (C.ring : Set (HahnSeries ℝ κ)) ⊆ C'.ring) {N : ℕ} (a : Fin N → HahnSeries ℝ κ) :
    chartHenselSubring C a ≤ chartHenselSubring C' a :=
  hensClosure_mono (Subring.closure_mono (Set.union_subset_union_left _ h))

namespace IsRegularLocalChart

variable {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ}

/-- `|H(C, a)| ≤ 1` for a regular local chart `C` and `|a| ≤ 1`: the ring of `C` and the tuple `a` lie in the closed unit ball, which is Hensel closed. -/
theorem chartHenselSubring_le_integer (hC : IsRegularLocalChart L C)
    (ha : ∀ i, absVal (a i) ≤ 1) :
    chartHenselSubring C a ≤ (absVal (κ := κ)).integer := by
  refine hensClosure_le_integer (Subring.closure_le.2 ?_)
  rintro f (hf | ⟨i, rfl⟩)
  · exact hC.absVal_le_one_of_mem_ring hf
  · exact ha i

/-- The inclusion of `H(C, a)` is a local contraction, for a regular local chart `C` and `|a| ≤ 1`. -/
theorem isLocalContraction_subtype (hC : IsRegularLocalChart L C)
    (ha : ∀ i, absVal (a i) ≤ 1) : IsLocalContraction (chartHenselSubring C a).subtype :=
  IsLocalContraction.of_isometric (hC.chartHenselSubring_le_integer ha) fun _ => rfl

/-- `H(C, a) ⊆ Hens(K(a))` for a regular local chart `C` of `K` and `|a| ≤ 1`: the ring of `C` and
the tuple `a` lie in `K(a) ∩ 𝒪`, so their Hensel closure lies in `K(a)^h ∩ 𝒪` (Lemma 20.2.6(e)). -/
theorem chartHenselSubring_le_hensRing {D : Datum k κ} (hC : IsRegularLocalChart D.field C)
    (ha : ∀ i, absVal (D.a i) ≤ 1) : chartHenselSubring C D.a ≤ hensRing D := by
  have hF : Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range D.a) ≤
      (adjoinTuple D.field D.a).toSubring := Subring.closure_le.2 <| by
    rintro f (hf | ⟨i, rfl⟩)
    · exact le_adjoinTuple _ _ (hC.model.localRing_subset hf)
    · exact mem_adjoinTuple _ _ i
  have hO : Subring.closure ((C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range D.a) ≤
      (absVal (κ := κ)).integer := Subring.closure_le.2 <| by
    rintro f (hf | ⟨i, rfl⟩)
    · exact hC.absVal_le_one_of_mem_ring hf
    · exact ha i
  exact fun x hx => Subring.subset_closure ((coe_henselizationField _).subset
    (Subring.mem_inf.1 (hensClosure_le_henselization (fun y hy => hF hy) hO hx)).1)

end IsRegularLocalChart

namespace ThetaPush

variable {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
  {Θ : (D.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) → (D.field →+* HahnSeries ℝ κ)}
  {T : ChartTowerθ D.field D.a ϑ Θ}

/-- **The push point from a second evaluation.** Let `E` evaluate a larger ring `H(C₂, a) ⊇ H(C, a)` at parameters. If the push point is `E` at `s′ / u` on `H(C₂, a)`, and the tower at `s′ / u` over the inclusion is the restriction of `E` at `s′ / u` to `H(C, a)`, then the push point is the tower at `s′ / u` on `H(C, a)`. This is the field `IsThetaPush.Q_eq`. -/
theorem Q_eq_of_Q_eq₂ (P : ThetaPush D T) {C₂ : Chart k κ}
    (hle : chartHenselSubring T.H.C D.a ≤ chartHenselSubring C₂ D.a)
    (E : (Fin e → HahnSeries ℝ κ) → (chartHenselSubring C₂ D.a →+* HahnSeries ℝ κ))
    (hQ₂ : ∀ f (hf : f ∈ hensRing D) (hR : f ∈ chartHenselSubring C₂ D.a),
      P.Q ⟨f, hf⟩ = E (fun i => P.s' i / P.u) ⟨f, hR⟩)
    (hAG : T.eval (chartHenselSubring T.H.C' D.a).subtype (fun i => P.s' i / P.u) =
      (E fun i => P.s' i / P.u).comp (Subring.inclusion hle)) :
    ∀ f (hf : f ∈ hensRing D) (hR : f ∈ chartHenselSubring T.H.C D.a),
      P.Q ⟨f, hf⟩ =
        T.eval (chartHenselSubring T.H.C' D.a).subtype (fun i => P.s' i / P.u) ⟨f, hR⟩ := by
  intro f hf hR
  rw [hAG]
  exact hQ₂ f hf (hle hR)

end ThetaPush

end Singularity.Charts

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ImmediateHull
import Singularity.Charts.Proof.TightStep

/-!
# The pair lemma R0 and item R1(b)

Part of item (c) of the discharge of the witness hypothesis (H0) in the tight block of Lemma AB,
in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Write `F = G^alg`, `F(x)`
for `F(x)^alg` and `N = F(x, w)^alg`. An element `x` is non-tight over `F` if its distance from
`F` is not attained, and tight if some `b ∈ F` is a closest point.

## Main results

* `Charts.trdeg_adjoinOne_lt_aleph0`: `L(y)` has finite transcendence degree when `L` does.
* `Charts.delta_algHull_adjoinOne_eq_zero_of_not_attained`: a non-tight step has `δ = 0`.
* `Charts.delta_algHull_adjoinOne_le_one`: every one-element step has `δ ≤ 1`.
* `Charts.forall_distance_lt_of_pair`: R0(a). If `x` is non-tight over `F(w)` and `w ∉ F(x)` is
  tight over `F(x)`, then `x` is non-tight over `F`.
* `Charts.exists_isClosest_algHull_of_pair`: R0, the pair lemma. Under the same hypotheses, `w`
  has a closest point of `F(x)` that lies in `F`.
* `Charts.forall_distance_lt_adjoinOne_of_witness_zero`: R1(b). If `x` is non-tight over `F`,
  `w ≠ 0` has witness `0` over `F` and `x ∉ F(w)`, then `x` is non-tight over `F(w)`.

## The proofs

All of them count `δ` along the two towers `F ≤ F(x) ≤ N` and `F ≤ F(w) ≤ N`, which have the
same sum (`delta_add`). A tight step adds `1`, a non-tight step adds `0` (the immediate hull of
the non-tight step), so a wrong tightness pattern gives `1 + 1 ≤ 1` or `1 ≤ 0`. In R0, if every
point of `F` is farther from the witness `b ∈ F(x)` than `w` is, then `|w - c| = |b - c|` for
`c ∈ F`, and the immediate hull of `x` over `F` moves `b - c` strictly closer to `F`, so `w` is
non-tight over `F`, which the count rules out.

The re-centred axis `w - b` lies in `E(z)^alg`, not in `E(z)`. If a consumer needs the axes in
`E[z]`, the re-centring can use a key polynomial `Π` with `Π(b) = 0` instead of `X - b`; only
the identification of the hulls in the assembly changes, by about 25 lines.
-/

open Cardinal

universe u

namespace Singularity.Charts

open Monomialization
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- `L(y)` has finite transcendence degree over `k` when `L` does. -/
theorem trdeg_adjoinOne_lt_aleph0 {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : Algebra.trdeg k L < ℵ₀) (y : HahnSeries ℝ κ) :
    Algebra.trdeg k (adjoinOne L y) < ℵ₀ := by
  by_cases hy : IsAlgebraic L y
  · rwa [trdeg_adjoinOne_of_isAlgebraic hy]
  · rw [trdeg_adjoinOne_of_transcendental hy]
    exact add_lt_aleph0 hL one_lt_aleph0

private theorem not_one_add_one_le_one : ¬ (1 + 1 : Cardinal) ≤ 1 := by
  rw [one_add_one_eq_two]
  exact not_le.2 Cardinal.one_lt_two

/-- The two towers from `F` to `F(x, w)^alg` have the same `δ`. -/
private theorem delta_add_eq_delta_add {G : IntermediateField k (HahnSeries ℝ κ)}
    (hG : Algebra.trdeg k G < ℵ₀) (x w : HahnSeries ℝ κ) :
    delta (algHull G) (algHull (adjoinOne (algHull G) x)) +
        delta (algHull (adjoinOne (algHull G) x))
          (algHull (adjoinOne (algHull (adjoinOne (algHull G) x)) w)) =
      delta (algHull G) (algHull (adjoinOne (algHull G) w)) +
        delta (algHull (adjoinOne (algHull G) w))
          (algHull (adjoinOne (algHull (adjoinOne (algHull G) w)) x)) := by
  have hN := trdeg_algHull_lt_aleph0
    (trdeg_adjoinOne_lt_aleph0 (trdeg_adjoinOne_lt_aleph0 (trdeg_algHull_lt_aleph0 hG) x) w)
  rw [algHull_adjoinOne_algHull (adjoinOne (algHull G) x) w,
    algHull_adjoinOne_algHull (adjoinOne (algHull G) w) x,
    adjoinOne_comm (l := algHull G) (U := w) (a := x),
    delta_add ((le_adjoinOne (algHull G) x).trans (le_algHull _))
      (algHull_mono (le_adjoinOne (adjoinOne (algHull G) x) w)) hN,
    delta_add ((le_adjoinOne (algHull G) w).trans (le_algHull _))
      (algHull_mono (adjoinOne_le_adjoinOne_adjoinOne (l := algHull G) (U := w) (a := x))) hN]

/-- **A non-tight step has `δ = 0`.** If the distance of `x` from `G^alg` is not attained,
then `δ(G^alg(x)^alg / G^alg) = 0`: the immediate hull of `x` brings every nonzero element of
`G^alg(x)^alg` strictly closer to `G^alg`. -/
theorem delta_algHull_adjoinOne_eq_zero_of_not_attained [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
    (hna : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c)) :
    delta (algHull G) (algHull (adjoinOne (algHull G) x)) = 0 :=
  delta_eq_zero_of_forall_exists_absVal_sub_lt fun _ hz hz0 =>
    exists_absVal_sub_lt_of_isAlgebraic_adjoinOne hna (mem_algHull.1 hz) hz0

/-- **Every one-element step has `δ ≤ 1`.** For `w ∈ G^alg` the step is trivial; otherwise `w`
is tight (`δ = 1`) or non-tight (`δ = 0`). -/
theorem delta_algHull_adjoinOne_le_one [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} (hG : Algebra.trdeg k G < ℵ₀)
    (w : HahnSeries ℝ κ) :
    delta (algHull G) (algHull (adjoinOne (algHull G) w)) ≤ 1 := by
  by_cases hw : w ∈ algHull G
  · rw [delta_algHull_adjoinOne_of_mem hw]
    exact zero_le_one
  by_cases hna : ∀ c ∈ algHull G, distance (algHull G) w < absVal (w - c)
  · rw [delta_algHull_adjoinOne_eq_zero_of_not_attained hna]
    exact zero_le_one
  obtain ⟨b, hb, hwb⟩ := exists_isClosest_of_not_forall_distance_lt hna
  exact (delta_algHull_adjoinOne_eq_one_of_isClosest hG hb hwb hw).le

/-- **R0(a).** If `x` is non-tight over `G(w)^alg` and `w ∉ G(x)^alg` has a closest point
`b ∈ G(x)^alg`, then `x` is non-tight over `G^alg`. Otherwise both steps of the tower through
`G^alg(x)` are tight, so `δ(N/F) = 1 + 1`, while the tower through `G^alg(w)` gives
`δ(N/F) ≤ 1 + 0`. -/
theorem forall_distance_lt_of_pair [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} (hG : Algebra.trdeg k G < ℵ₀)
    {x w b : HahnSeries ℝ κ}
    (hx : ∀ c ∈ algHull (adjoinOne G w),
      distance (algHull (adjoinOne G w)) x < absVal (x - c))
    (hb : b ∈ algHull (adjoinOne G x))
    (hwb : ∀ c ∈ algHull (adjoinOne G x), absVal (w - b) ≤ absVal (w - c))
    (hwx : w ∉ algHull (adjoinOne G x)) :
    ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c) := by
  rw [← algHull_adjoinOne_algHull G x] at hb hwb hwx
  rw [← algHull_adjoinOne_algHull G w] at hx
  by_contra hna
  obtain ⟨x₀, hx₀, hxx₀⟩ := exists_isClosest_of_not_forall_distance_lt hna
  have hxA : x ∉ algHull G := fun h =>
    not_mem_of_forall_distance_lt hx ((le_adjoinOne _ w).trans (le_algHull _) h)
  have h := delta_add_eq_delta_add hG x w
  rw [delta_algHull_adjoinOne_eq_one_of_isClosest hG hx₀ hxx₀ hxA,
    delta_algHull_adjoinOne_eq_one_of_isClosest
      (trdeg_adjoinOne_lt_aleph0 (trdeg_algHull_lt_aleph0 hG) x) hb hwb hwx,
    delta_algHull_adjoinOne_eq_zero_of_not_attained hx, add_zero] at h
  refine not_one_add_one_le_one ?_
  rw [h]
  exact delta_algHull_adjoinOne_le_one hG w

/-- **R0, the pair lemma.** If `x` is non-tight over `G(w)^alg` and `w ∉ G(x)^alg` has a
closest point `b ∈ G(x)^alg`, then `w` has a closest point of `G(x)^alg` that lies in `G^alg`,
free of `x`. -/
theorem exists_isClosest_algHull_of_pair [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} (hG : Algebra.trdeg k G < ℵ₀)
    {x w b : HahnSeries ℝ κ}
    (hx : ∀ c ∈ algHull (adjoinOne G w),
      distance (algHull (adjoinOne G w)) x < absVal (x - c))
    (hb : b ∈ algHull (adjoinOne G x))
    (hwb : ∀ c ∈ algHull (adjoinOne G x), absVal (w - b) ≤ absVal (w - c))
    (hwx : w ∉ algHull (adjoinOne G x)) :
    ∃ b' ∈ algHull G, ∀ c ∈ algHull (adjoinOne G x), absVal (w - b') ≤ absVal (w - c) := by
  have hxA := forall_distance_lt_of_pair hG hx hb hwb hwx
  rw [← algHull_adjoinOne_algHull G x] at hb hwb hwx ⊢
  rw [← algHull_adjoinOne_algHull G w] at hx
  by_cases hc : ∃ c ∈ algHull G, absVal (b - c) ≤ absVal (w - b)
  · obtain ⟨c, hc, hbc⟩ := hc
    refine ⟨c, hc, fun c' hc' => le_trans ?_ (hwb c' hc')⟩
    calc absVal (w - c) = absVal ((w - b) + (b - c)) := by rw [sub_add_sub_cancel]
      _ ≤ max (absVal (w - b)) (absVal (b - c)) := Valuation.map_add _ _ _
      _ = absVal (w - b) := max_eq_left hbc
  push Not at hc
  exfalso
  -- `w` is non-tight over `G^alg`.
  have hwna : ∀ c ∈ algHull G, distance (algHull G) w < absVal (w - c) := fun c hcA => by
    have hbc : b - c ≠ 0 := fun h => by
      have := hc c hcA
      rw [h, map_zero] at this
      exact not_lt_zero this
    obtain ⟨c', hc'A, hc'⟩ := exists_absVal_sub_lt_of_isAlgebraic_adjoinOne hxA
      (mem_algHull.1 (sub_mem hb (le_algHull _ (le_adjoinOne _ x hcA)))) hbc
    calc distance (algHull G) w ≤ absVal (w - (c + c')) := distance_le (add_mem hcA hc'A)
      _ = absVal ((w - b) + (b - c - c')) := by
        rw [show w - (c + c') = (w - b) + (b - c - c') by ring]
      _ ≤ max (absVal (w - b)) (absVal (b - c - c')) := Valuation.map_add _ _ _
      _ < absVal (b - c) := max_lt (hc c hcA) hc'
      _ = absVal (w - c) := by
        rw [← sub_add_sub_cancel w b c, Valuation.map_add_eq_of_lt_right absVal (hc c hcA)]
  have h := delta_add_eq_delta_add hG x w
  rw [delta_algHull_adjoinOne_eq_one_of_isClosest
      (trdeg_adjoinOne_lt_aleph0 (trdeg_algHull_lt_aleph0 hG) x) hb hwb hwx,
    delta_algHull_adjoinOne_eq_zero_of_not_attained hwna,
    delta_algHull_adjoinOne_eq_zero_of_not_attained hx, add_zero] at h
  refine absurd ?_ (not_le.2 (zero_lt_one : (0 : Cardinal) < 1))
  rw [← h]
  exact le_add_self

/-- **R1(b): a non-tight element stays non-tight.** If `x` is non-tight over `G^alg`, `w ≠ 0`
has witness `0` over `G^alg`, and `x ∉ G(w)^alg`, then `x` is non-tight over `G(w)^alg`.
Otherwise the tower through `G^alg(w)` has two tight steps, `δ(N/F) = 1 + 1`, while the tower
through `G^alg(x)` gives `δ(N/F) ≤ 0 + 1`. -/
theorem forall_distance_lt_adjoinOne_of_witness_zero [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} (hG : Algebra.trdeg k G < ℵ₀)
    {x w : HahnSeries ℝ κ} (hx : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c))
    (hw : ∀ c ∈ algHull G, absVal w ≤ absVal (w - c)) (hw0 : w ≠ 0)
    (hxw : x ∉ algHull (adjoinOne G w)) :
    ∀ c ∈ algHull (adjoinOne G w),
      distance (algHull (adjoinOne G w)) x < absVal (x - c) := by
  rw [← algHull_adjoinOne_algHull G w] at hxw ⊢
  by_contra hna
  obtain ⟨x₀, hx₀, hxx₀⟩ := exists_isClosest_of_not_forall_distance_lt hna
  have hwA : w ∉ algHull G := fun h => hw0 <| by
    have := hw w h
    rwa [sub_self, map_zero, nonpos_iff_eq_zero, map_eq_zero] at this
  have hA := trdeg_algHull_lt_aleph0 hG
  have h := delta_add_eq_delta_add hG w x
  rw [delta_algHull_adjoinOne_eq_one_of_isClosest hG (zero_mem _)
      (fun c hc => by rw [sub_zero]; exact hw c hc) hwA,
    delta_algHull_adjoinOne_eq_one_of_isClosest (trdeg_adjoinOne_lt_aleph0 hA w) hx₀ hxx₀ hxw,
    delta_algHull_adjoinOne_eq_zero_of_not_attained hx, zero_add] at h
  refine not_one_add_one_le_one ?_
  rw [h]
  exact delta_algHull_adjoinOne_le_one (trdeg_adjoinOne_lt_aleph0 hA x) w

end Singularity.Charts

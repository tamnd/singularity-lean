/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DeltaTower
import Singularity.Charts.Proof.PairSymmetry

/-!
# One tight step: `δ = 1`, and the exchange of two elements

Part of item (c) of the discharge of the witness hypothesis (H0) in the tight block of Lemma AB,
in the proof of Statement C (Volume 10, Section 21.3, issue #1435). Write `F = G^alg`. An element
`w ∉ F` is tight over `F` if some `b ∈ F` is a closest point of `F` to `w`, and non-tight if the
distance of `w` from `F` is not attained. This file collects the inputs of the pair lemma R0 and
of item R1(b) that do not need the immediate hull of a non-tight step.

## Main results

* `Charts.algHull_adjoinOne_algHull`: `G^alg(y)^alg = G(y)^alg`.
* `Charts.trdeg_algHull_lt_aleph0`: `G^alg` has finite transcendence degree when `G` does.
* `Charts.exists_isClosest_of_not_forall_distance_lt`: an element that is not non-tight has a
  closest point.
* `Charts.not_mem_of_forall_distance_lt`: a non-tight element is not in the field.
* `Charts.not_mem_algHull_adjoinOne_comm`: the exchange of two elements. If `x` is
  transcendental over `G` and `y` over `G(x)`, then `x` is transcendental over `G(y)`.
* `Charts.delta_algHull_adjoinOne_of_mem`: `δ(F(w)^alg/F) = 0` for `w ∈ F`.
* `Charts.delta_algHull_adjoinOne_eq_one_of_isClosest`: a tight step has `δ(F(w)^alg/F) = 1`.

## The proofs

The exchange compares transcendence degrees: `G(x)(y) = G(y)(x)` has transcendence degree
`trdeg G + 2`, while `x` algebraic over `G(y)` would bound it by `trdeg G + 1`. For a tight step
with closest point `b`, the element `w - b` has witness `0` over `F`, so it is a Gauss element of
radius `|w - b| > 0` over `F`, which has `δ = 1`, and `F(w - b) = F(w)`.
-/

open Cardinal

universe u

namespace Singularity.Charts

open Monomialization
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The algebraic hull of `L^alg(y)` is that of `L(y)`. -/
theorem algHull_adjoinOne_algHull (L : IntermediateField k (HahnSeries ℝ κ))
    (y : HahnSeries ℝ κ) : algHull (adjoinOne (algHull L) y) = algHull (adjoinOne L y) := by
  refine le_antisymm ((algHull_mono (adjoinOne_le (algHull_mono (le_adjoinOne L y))
    (le_algHull _ mem_adjoinOne_self))).trans (algHull_algHull _).le) (algHull_mono ?_)
  exact adjoinOne_le ((le_algHull L).trans (le_adjoinOne _ y)) mem_adjoinOne_self

/-- The algebraic hull of `L` has finite transcendence degree over `k` when `L` does. -/
theorem trdeg_algHull_lt_aleph0 {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : Algebra.trdeg k L < ℵ₀) : Algebra.trdeg k (algHull L) < ℵ₀ := by
  rwa [trdeg_eq_of_isAlgebraic (le_algHull L) fun _ hy => mem_algHull.1 hy]

/-- **Tight or non-tight.** If the distance of `x` from `L` is not strictly below `|x - c|` for
every `c ∈ L`, then some `b ∈ L` is a closest point of `L` to `x`. -/
theorem exists_isClosest_of_not_forall_distance_lt {L : IntermediateField k (HahnSeries ℝ κ)}
    {x : HahnSeries ℝ κ} (h : ¬ ∀ c ∈ L, distance L x < absVal (x - c)) :
    ∃ b ∈ L, ∀ c ∈ L, absVal (x - b) ≤ absVal (x - c) := by
  simp only [not_forall, not_lt] at h
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, fun c hc => h.trans (distance_le hc)⟩

/-- A non-tight element of `Ω` does not lie in the field. -/
theorem not_mem_of_forall_distance_lt {L : IntermediateField k (HahnSeries ℝ κ)}
    {x : HahnSeries ℝ κ} (h : ∀ c ∈ L, distance L x < absVal (x - c)) : x ∉ L := fun hx => by
  simpa using h x hx

/-- **The exchange of two elements.** If `x` is transcendental over `G` and `y` is
transcendental over `G(x)`, then `x` is transcendental over `G(y)`, when `G` has finite
transcendence degree over `k`. -/
theorem not_mem_algHull_adjoinOne_comm {G : IntermediateField k (HahnSeries ℝ κ)}
    (hG : Algebra.trdeg k G < ℵ₀) {x y : HahnSeries ℝ κ} (hx : x ∉ algHull G)
    (hy : y ∉ algHull (adjoinOne G x)) : x ∉ algHull (adjoinOne G y) := by
  intro hxy
  have h1 := trdeg_adjoinOne_of_transcendental
    (show Transcendental (adjoinOne G x) y from fun h => hy (mem_algHull.2 h))
  rw [trdeg_adjoinOne_of_transcendental
    (show Transcendental G x from fun h => hx (mem_algHull.2 h)), adjoinOne_comm,
    trdeg_adjoinOne_of_isAlgebraic (mem_algHull.1 hxy)] at h1
  have h2 : Algebra.trdeg k (adjoinOne G y) ≤ Algebra.trdeg k G + 1 := by
    by_cases hyG : IsAlgebraic G y
    · rw [trdeg_adjoinOne_of_isAlgebraic hyG]
      exact le_self_add
    · rw [trdeg_adjoinOne_of_transcendental hyG]
  obtain ⟨n, hn⟩ := lt_aleph0.1 hG
  rw [h1, hn] at h2
  norm_cast at h2
  omega

/-- Adjoining an element of `F = G^alg` changes nothing: `δ(F(w)^alg/F) = 0` for `w ∈ F`. -/
theorem delta_algHull_adjoinOne_of_mem {G : IntermediateField k (HahnSeries ℝ κ)}
    {w : HahnSeries ℝ κ} (hw : w ∈ algHull G) :
    delta (algHull G) (algHull (adjoinOne (algHull G) w)) = 0 := by
  rw [show adjoinOne (algHull G) w = algHull G from
    le_antisymm (adjoinOne_le le_rfl hw) (le_adjoinOne _ w)]
  exact delta_algHull _

/-- **A tight step has `δ = 1`.** If `b ∈ G^alg` is a closest point of `G^alg` to `w ∉ G^alg`,
then `δ(G^alg(w)^alg / G^alg) = 1`, when `G` has finite transcendence degree over `k`. -/
theorem delta_algHull_adjoinOne_eq_one_of_isClosest [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} (hG : Algebra.trdeg k G < ℵ₀)
    {w b : HahnSeries ℝ κ} (hb : b ∈ algHull G)
    (hwb : ∀ c ∈ algHull G, absVal (w - b) ≤ absVal (w - c)) (hw : w ∉ algHull G) :
    delta (algHull G) (algHull (adjoinOne (algHull G) w)) = 1 := by
  have hy : ∀ c ∈ algHull G, absVal (w - b) ≤ absVal (w - b - c) := fun c hc => by
    rw [sub_sub]
    exact hwb _ (add_mem hb hc)
  have hpos : 0 < absVal (w - b) := by
    refine pos_iff_ne_zero.2 fun h => hw ?_
    rw [map_eq_zero, sub_eq_zero] at h
    rw [h]
    exact hb
  rw [← adjoinOne_sub_eq (U := w) hb]
  exact delta_algHull_adjoinOne_of_isGaussTuple (isGaussTuple_algHull_of_witness_zero hy) hpos
    (trdeg_algHull_lt_aleph0 hG)

end Singularity.Charts

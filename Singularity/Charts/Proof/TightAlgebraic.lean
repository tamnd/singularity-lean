/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ImmediateHull
import Singularity.Charts.Proof.TightRecentre
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# The block lemma for an algebraic displacement

Item R2 of the discharge of the witness hypothesis (H0) in the tight block of Lemma AB, in the proof of Statement C (Volume 10, Section 21.3, issue #1435), for a displacement that is algebraic rather than polynomial in the non-tight axis. Let `x` be at a distance from `G^alg` that is not attained, and let `w ∈ G^alg` have a centre `b` whose image `W(b)` is closer to `G^alg` than `|w - b|`. If `W(w) - w` is algebraic over `G^alg(x)`, then `dist(W(w) - w, G^alg) < |w - b|`: the edge `x → w` is strict. No polynomial form of the displacement and no choice of witness is needed.

## Main results

* `Charts.distance_lt_of_tight_target_of_isAlgebraic`: the block lemma for an algebraic displacement.
* `Charts.distance_lt_of_witness_zero_of_isAlgebraic`: its form for a re-centred axis with witness `0`.
* `Charts.absVal_mul_aeval_sub_eq_max_of_isClosest`: clearing a denominator `D ∈ G^alg` keeps the witness `0` of a re-centred axis.

## The proofs

Pick `b' ∈ G^alg` with `|W(b) - b'| < |w - b|`. Then `z = W(w) - b' = W(w - b) + (W(b) - b')` has `|z| = |w - b|`, and `z = (W(w) - w) + (w - b')` is algebraic over `G^alg(x)`. Since `G^alg(x)^alg` is immediate over `G^alg` (`Charts.exists_absVal_sub_lt_of_isAlgebraic_adjoinOne`), some `c ∈ G^alg` has `|z - c| < |z|`, and `c - (w - b')` is then closer than `|w - b|` to `W(w) - w`. For the denominator, apply R1(a) to `C D * q`, which still vanishes at `b`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **The block lemma for an algebraic displacement.** Let `x` be at a distance from `G^alg` that is not attained, `w ∈ G^alg`, `b ≠ w`, and `W` an isometric automorphism of `Ω` with `W(b)` closer to `G^alg` than `|w - b|`. If `W(w) - w` is algebraic over `G^alg(x)`, then `dist(W(w) - w, G^alg) < |w - b|`. -/
theorem distance_lt_of_tight_target_of_isAlgebraic [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {x w b : HahnSeries ℝ κ}
    (hna : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c))
    (hw : w ∈ algHull G) (hwb : w ≠ b) {W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hW : IsIsometric W) (hWb : distance (algHull G) (W b) < absVal (w - b))
    (hy : IsAlgebraic (adjoinOne (algHull G) x) (W w - w)) :
    distance (algHull G) (W w - w) < absVal (w - b) := by
  obtain ⟨b', hb', hWb'⟩ := exists_lt_of_distance_lt hWb
  have habs : absVal (W w - b') = absVal (w - b) := by
    have e : W w - b' = W (w - b) + (W b - b') := by rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_left, hW]
    rw [hW]
    exact hWb'
  have hz0 : W w - b' ≠ 0 := fun h => hwb (sub_eq_zero.1 ((Valuation.zero_iff absVal).1
    (by rw [← habs, h, map_zero])))
  have hza : IsAlgebraic (adjoinOne (algHull G) x) (W w - b') := by
    rw [show W w - b' = (W w - w) + (w - b') by ring]
    exact hy.add (isAlgebraic_algebraMap
      (⟨w - b', le_adjoinOne _ x (sub_mem hw hb')⟩ : adjoinOne (algHull G) x))
  obtain ⟨c, hc, hlt⟩ := exists_absVal_sub_lt_of_isAlgebraic_adjoinOne hna hza hz0
  calc distance (algHull G) (W w - w) ≤ absVal (W w - w - (c - (w - b'))) :=
        distance_le (sub_mem hc (sub_mem hw hb'))
    _ = absVal (W w - b' - c) := by congr 1; ring
    _ < absVal (W w - b') := hlt
    _ = absVal (w - b) := habs

/-- **R2 for a re-centred axis.** The block lemma for `w ∈ G^alg` with witness `0`: if `x` is at a distance from `G^alg` that is not attained, `w ≠ 0`, `W` is isometric and `W(w) - w` is algebraic over `G^alg(x)`, then `dist(W(w) - w, G^alg) < |w|`. -/
theorem distance_lt_of_witness_zero_of_isAlgebraic [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {x w : HahnSeries ℝ κ}
    (hna : ∀ c ∈ algHull G, distance (algHull G) x < absVal (x - c))
    (hw : w ∈ algHull G) (hw0 : w ≠ 0) {W : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
    (hW : IsIsometric W) (hy : IsAlgebraic (adjoinOne (algHull G) x) (W w - w)) :
    distance (algHull G) (W w - w) < absVal w := by
  have hWb : distance (algHull G) (W 0) < absVal (w - 0) := by
    rw [map_zero, distance_eq_zero_of_mem (zero_mem _), sub_zero]
    exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hw0)
  simpa only [sub_zero] using
    distance_lt_of_tight_target_of_isAlgebraic hna hw (b := 0) hw0 hW hWb hy

/-- **Clearing a denominator keeps the witness `0`.** If `b ∈ G^alg` is a closest point of `G^alg` to `w` and `q(b) = 0`, then `|D q(w) - c| = max(|c|, |D q(w)|)` for every `D ∈ G^alg` and `c ∈ G^alg`. -/
theorem absVal_mul_aeval_sub_eq_max_of_isClosest [IsAlgClosed κ]
    {G : IntermediateField k (HahnSeries ℝ κ)} {w b : HahnSeries ℝ κ}
    (hwb : ∀ c ∈ algHull G, absVal (w - b) ≤ absVal (w - c))
    {q : Polynomial (algHull G)} (hq : aeval b q = 0) (D : algHull G)
    {c : HahnSeries ℝ κ} (hc : c ∈ algHull G) :
    absVal ((D : HahnSeries ℝ κ) * aeval w q - c) =
      max (absVal c) (absVal ((D : HahnSeries ℝ κ) * aeval w q)) := by
  have hDq : aeval b (C D * q) = 0 := by rw [map_mul, hq, mul_zero]
  have h := absVal_aeval_sub_eq_max_of_isClosest hwb hDq hc
  rwa [map_mul, aeval_C, IntermediateField.algebraMap_apply] at h

end Singularity.Charts

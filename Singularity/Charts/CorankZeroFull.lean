/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.CorankZero
import Singularity.Charts.CorankZeroJacobian

/-!
# Corank zero is full

Step 3 of the proof of Proposition 20.4.7(b) of Volume 10 of the handbook. A subfield `L` of `Ω` finitely generated over `k` with `cork(L) = 0` is full. It has an affine model (`Monomialization.exists_isAffineModelIn`), and LM gives a monomial chart `C` of `L`. Every monomial chart of `L` has `c = cork(L) = 0` (Lemma 20.1.3(a)), so by Step 2 (`Charts.Chart.Dominates.absVal_det_eq_one`) every logarithmic Jacobian of `C` with respect to a dominating monomial chart has absolute value `1`, and `ε = 1` is a bound in Definition 20.1.6(c).

LM holds by Proposition 20.4.2 (`Charts.hasLM_of_trivial`) if the absolute value of `L` is trivial and by Theorem 13.4.5 (`Monomialization.lm_of_corank_eq_zero`) otherwise. Theorem 13.4.5 has no named input: the case of Theorem 13.4.3 that it uses is proved (`Monomialization.mem_henselizationIn_gaussTower`).

## Main results

* `Charts.isFull_of_hasLM`: a finitely generated subfield with LM and `cork(L) = 0` is full.
* `Charts.isFull_of_corank_eq_zero`: **Proposition 20.4.7(b)**, a finitely generated subfield with `cork(L) = 0` is full.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **Proposition 20.4.7(b)**, Step 3, from LM. If `L` is finitely generated over `k`, has LM and `cork(L) = 0`, then `L` is full, with the bound `ε = 1`: a monomial chart `C` of `L` exists for an affine model of `L`, and every logarithmic Jacobian of `C` with respect to a dominating monomial chart has absolute value `1` (`Charts.Chart.Dominates.absVal_det_eq_one`), since both charts have `c = cork(L) = 0`. -/
theorem isFull_of_hasLM (hL : L.FG) (hLM : HasLM L) (h0 : corank L = 0) : IsFull L := by
  obtain ⟨A, hA⟩ := exists_isAffineModelIn hL
  obtain ⟨C, hC, -⟩ := hLM A hA ∅ (by simp)
  refine ⟨C, hC, 1, one_pos, fun C' hC' hd e M hM => ?_⟩
  rw [Chart.Dominates.absVal_det_eq_one hC hC' (by rw [hC.card_y_eq_cork, h0])
    (by rw [hC'.card_y_eq_cork, h0]) hd hM]

/-- **Proposition 20.4.7(b)**: corank zero is full. Let `k` be perfect and `Ω` algebraically closed. A subfield `L` of `Ω` finitely generated over `k` with `cork(L) = 0` is full. It has LM by Proposition 20.4.2 if its absolute value is trivial and by Theorem 13.4.5 otherwise. -/
theorem isFull_of_corank_eq_zero [PerfectField k] [IsAlgClosed (HahnSeries ℝ κ)]
    (hL : L.FG) (h0 : corank L = 0) : IsFull L := by
  refine isFull_of_hasLM hL ?_ h0
  by_cases htriv : ∀ f ∈ L, f ≠ 0 → absVal f = 1
  · exact hasLM_of_trivial hL htriv
  push Not at htriv
  obtain ⟨f, hf, hf0, hf1⟩ := htriv
  exact lm_of_corank_eq_zero ⟨hL, f, hf, (Valuation.ne_zero_iff _).2 hf0, hf1⟩ h0

end Singularity.Charts

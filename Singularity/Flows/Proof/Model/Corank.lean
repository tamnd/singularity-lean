/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.PBasis.GradedCount

/-!
# A state frame below the top level has positive corank

This file is the second half of Lemma CK, item F41 of the proof of Statement F (issue #1434). Over
a perfect field `k`, a state frame `t_0, ..., t_{n-1}` with `s < n` gives
`rr(v) + s(v) < trdeg_k K`, the hypothesis of the internal statement
(`Singularity.SeparatingFlowOver`).

## Main results

* `Singularity.Model.StateFrame.ratRank_add_residueTrdeg_lt`: over a perfect field, for a state
  frame with `s < n`, `rr(v) + s(v) < trdeg_k K`.

## Proof

The members `t_0, ..., t_{s-1}` form a graded `p`-basis, so `e'(v) + s'(v) ≤ s`
(`Singularity.Model.IsGradedPBasis.frobeniusValueNumber_add_pDegree_le`). The frame has
`n = trdeg_k K` members and `pdeg k = 0`, so the Frobenius defect
`δ(v) = n + pdeg k - e'(v) - s'(v)` is at least `n - s > 0`. A positive defect is a positive
corank (`Singularity.frobeniusDefect_pos_iff`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal IsLocalRing TensorProduct

universe u

namespace Singularity

namespace Model

namespace StateFrame

variable {p : ℕ} [Fact p.Prime] {k K : Type u} [Field k] [Field K] [Algebra k K] [CharP k p]
  [PerfectRing k p]

/-- **Lemma CK.** Over a perfect field `k`, a state frame `t_0, ..., t_{n-1}` whose graded part
`t_0, ..., t_{s-1}` has `s < n` members gives `rr(v) + s(v) < trdeg_k K`. -/
theorem ratRank_add_residueTrdeg_lt {v : Valuation K ℝ≥0} [Algebra k v.valuationSubring]
    [IsScalarTower k v.valuationSubring K] {n s : ℕ} {t : Fin n → K} (hS : StateFrame k p v t s)
    (hsn : s < n) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
      Algebra.trdeg k (IsLocalRing.ResidueField v.valuationSubring) < Algebra.trdeg k K := by
  have : CharP (ResidueField v.valuationSubring) p := (Algebra.charP_iff k _ p).mp inferInstance
  have hk := isFFiniteField_of_perfectRing k p
  have hle := hS.isGradedPBasis.frobeniusValueNumber_add_pDegree_le hk hS.isFunctionField
  refine (frobeniusDefect_pos_iff v.valuationSubring hk hS.isFunctionField).1 ?_
  rw [frobeniusDefect, ← hS.natCast_eq_trdeg, Cardinal.toNat_natCast,
    (pDegree_eq_zero_iff (K := k)).2 inferInstance, ENat.toNat_zero]
  omega

end StateFrame

end Model

end Singularity

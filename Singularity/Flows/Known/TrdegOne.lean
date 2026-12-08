/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.MainTheorem.SmallDim
import Singularity.Valuation.Abhyankar.Basic

/-!
# Transcendence degree one

This file proves Proposition 19.2.1 of Volume 10 in its precise form: if `trdeg_k K ≤ 1`, no nontrivial valuation of `K` trivial on `k` has positive corank. The first sentence of the proposition, Statement `F_1(k)`, is `approximateAdditiveFlowOver_one` of `Singularity/MainTheorem/SmallDim.lean`.

The proof is the book's. A nontrivial valuation has `rr(v) ≥ 1` (`rank_valueGroup_ne_zero_of_valuation`), so `trdeg_k K ≤ 1 ≤ rr(v) + s(v)`, and Abhyankar's inequality (Theorem 4.3.2) gives `rr(v) + s(v) = trdeg_k K`. The book treats `trdeg_k K = 0` separately; the same bound covers it, and shows that a nontrivial valuation trivial on `k` forces `trdeg_k K = 1`. The book takes `k` F-finite and `K / k` a function field; the proof uses neither.

## Main results

* `Singularity.rank_add_trdeg_eq_of_trdeg_le_one`: Proposition 19.2.1, `rr(v) + s(v) = trdeg_k K` for a valuation ring `V ≠ K` containing `k`, when `trdeg_k K ≤ 1`.
-/

open IsLocalRing TensorProduct

namespace Singularity

/-- **Proposition 19.2.1 (transcendence degree one)**, the precise form. Let `K / k` be a field extension with `trdeg_k K ≤ 1` and `V ≠ K` a valuation ring of `K` containing `k`. Then `v` has corank zero: `rr(v) + s(v) = trdeg_k K`. -/
theorem rank_add_trdeg_eq_of_trdeg_le_one {k K : Type*} [Field k] [Field K] [Algebra k K]
    (hK : Algebra.trdeg k K ≤ 1) {V : ValuationSubring K} [Algebra k V] [IsScalarTower k V K]
    (hV : V ≠ ⊤) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ) + Algebra.trdeg k (ResidueField V) =
      Algebra.trdeg k K := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ V := by
    by_contra! h
    exact hV (top_unique fun x _ => h x)
  have hx0 : V.valuation x ≠ 0 :=
    (Valuation.ne_zero_iff _).2 fun h => hx (h ▸ V.zero_mem)
  have hx1 : V.valuation x ≠ 1 := fun h => hx ((V.valuation_le_one_iff x).1 h.le)
  refine le_antisymm (abhyankar_inequality (k := k) V) (hK.trans ?_)
  exact (Cardinal.one_le_iff_ne_zero.2 (rank_valueGroup_ne_zero_of_valuation hx0 hx1)).trans
    le_self_add

end Singularity

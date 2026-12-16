/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.GaussTower
import Singularity.Charts.MonomialChart
import Singularity.Charts.Proof.GroupLawNear

/-!
# Gauss pairs over a monomial chart

Let `C` be a monomial chart of a subfield `K` of `Ω = HahnSeries ℝ κ`, and let `(a', a'')` be a
Gauss pair of radius `1` over `K`: the tuple `Fin.append a' a''` is a Gauss tuple of radius `1`.
For `c` with entries in the ring of `C`, the tuple `a' + a'' + c a' a''` of the group law is a
Gauss tuple of radius `1` over `K`, and `a''` is a Gauss tuple of radius `1` over `K(a')`.

## Main definitions and results

* `Charts.Tower.GaussTupleCalculus`: the statement used by the tower over monomial charts, under
  the standing hypotheses.
* `Charts.Tower.gaussTupleCalculus`: its proof.

## The proof

Both conclusions are on main for a Gauss pair written as `Sum.elim a' a''`: the group law tuple
is `Charts.IsGaussTuple.groupLaw`, and the second half over `K(a')` is
`Charts.IsGaussTuple.of_sumElim`. The pair `Fin.append a' a''` becomes `Sum.elim a' a''` along
`finSumFinEquiv`. An entry of the ring of `C` lies in `K` and has absolute value at most `1`,
since the model of `C` is an affine model of `K`.

This is block B4.S2 of route R1 for Statement C (issue #1435).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Tower

/-- **Gauss pairs over a monomial chart** (route R1, block B4.S2). Under the standing hypotheses,
let `C` be a monomial chart of `K` and `(a', a'')` a Gauss pair of radius `1` over `K`, written as
the Gauss tuple `Fin.append a' a''`. For `c` with entries in the ring of `C`, the tuple
`(a'_i + a''_i + c_i a'_i a''_i)_i` is a Gauss tuple of radius `1` over `K`, and `a''` is a Gauss
tuple of radius `1` over `K(a')`. -/
def GaussTupleCalculus : Prop := Bridge.StandingHypotheses.{u} fun k κ _ =>
  ∀ (K : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ), IsMonomialChart K C →
  ∀ (N : ℕ) (a' a'' : Fin N → HahnSeries ℝ κ), IsGaussTuple K (Fin.append a' a'') 1 →
  ∀ c : Fin N → HahnSeries ℝ κ, (∀ i, c i ∈ C.ring) →
    IsGaussTuple K (fun i => a' i + a'' i + c i * a' i * a'' i) 1 ∧
    IsGaussTuple (adjoinTuple K a') a'' 1

/-- Gauss pairs over a monomial chart: `Charts.IsGaussTuple.groupLaw` and
`Charts.IsGaussTuple.of_sumElim`, after reindexing `Fin.append a' a''` along `finSumFinEquiv`. -/
theorem gaussTupleCalculus : GaussTupleCalculus.{u} := by
  intro k κ p _ _ _ _ _ _ _ _ K C hC N a' a'' h c hc
  have h₂ : IsGaussTuple K (Sum.elim a' a'') fun _ => 1 := by
    have h' := h.comp (finSumFinEquiv (m := N) (n := N)).injective
    have he : Fin.append a' a'' ∘ finSumFinEquiv = Sum.elim a' a'' := by
      funext i
      cases i <;> simp only [Function.comp_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
    rw [he] at h'
    exact h'
  have hcK : ∀ i, c i ∈ K := fun i => hC.model.localRing_subset (hc i)
  have hc1 : ∀ i, absVal (c i) ≤ 1 := fun i => hC.model.absVal_le_one (hc i)
  exact ⟨h₂.groupLaw hcK hc1, h₂.sumElim_one.of_sumElim⟩

end Singularity.Charts.Tower

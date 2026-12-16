/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Monomialization.Chart.HenselizationInvariance

/-!
# The relative statement

Proposition 14.3.5 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))` with `Ω` algebraically closed, from Theorem 13.3.7 (`henselizationInvariance` of `Chart/HenselizationInvariance.lean`).

## Main results

* `IsState.isTerminalPair`: Lemma 14.3.4, a state `(l, U)` is a terminal pair for `l(U)`.
* `hasLM_iff_hasLM_adjoinOne`: Proposition 14.3.5(a). For a terminal pair `(l, T)` for `K` and `U` with `l(U) = l(T)`, `K` has LM if and only if `l(T)` has LM, if and only if `l(U)` has LM.
* `oneVariableProperty_iff_states`: Proposition 14.3.5(b). `OV_d` holds if and only if, under `LM_d(Ω)`, `l(U)` has LM for every state `(l, U)` with `trdeg_k l = d` and `|U| < 1`.
* `oneVariableProperty_of_states`: the direction "if" of Proposition 14.3.5(b), which Theorem 17.4.1 uses.

## The proof

The proof is the book's. Part (a) is Theorem 13.3.7 in both directions, since `K` and `l(T)` are function fields in `Ω` with the same henselization. The direction "if" of part (b) is Lemma 14.3.4 (`IsTerminalPair.exists_isState`) and part (a). For the direction "only if", a state `(l, U)` is a terminal pair for `l(U)`, since `U` is transcendental over `l` (`trdeg_adjoinOne_of_transcendental`).

The book assumes `d ≥ 1` throughout. The proofs do not use it.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {K l : IntermediateField k (HahnSeries ℝ κ)} {T U : HahnSeries ℝ κ}

/-- Lemma 14.3.4, the converse direction: a state `(l, U)` is a terminal pair for `l(U)`. -/
theorem IsState.isTerminalPair (hU : IsState l U) : IsTerminalPair (adjoinOne l U) l U where
  isFunctionFieldIn := hU.isFunctionFieldIn
  trdeg_add_one := (trdeg_adjoinOne_of_transcendental hU.transcendental).symm
  henselization_eq := rfl
  ratRank_eq := hU.ratRank_eq.symm
  residueTrdeg_eq := hU.residueTrdeg_eq.symm

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Proposition 14.3.5(a)** of Volume 10, for `Ω = κ((t^ℝ))` algebraically closed: let `K` be a function field in `Ω` with a terminal pair `(l, T)`, and let `U` have `l(U) = l(T)`, as in Lemma 14.3.4 (`IsTerminalPair.exists_isState`). Then `K` has LM if and only if `l(T)` has LM, if and only if `l(U)` has LM. -/
theorem hasLM_iff_hasLM_adjoinOne (hK : IsFunctionFieldIn K) (hlT : IsTerminalPair K l T)
    (hUT : adjoinOne l U = adjoinOne l T) :
    (HasLM K ↔ HasLM (adjoinOne l T)) ∧ (HasLM (adjoinOne l T) ↔ HasLM (adjoinOne l U)) := by
  have hlT' := isFunctionFieldIn_adjoinOne hlT.isFunctionFieldIn T
  refine ⟨⟨henselizationInvariance k κ K _ hK hlT' hlT.henselization_eq.symm,
    henselizationInvariance k κ _ K hlT' hK hlT.henselization_eq⟩, ?_⟩
  rw [hUT]

/-- The direction "if" of **Proposition 14.3.5(b)** of Volume 10, for `Ω = κ((t^ℝ))` algebraically closed: fix `d`. If, under `LM_d(Ω)`, the field `l(U)` has LM for every state `(l, U)` with `trdeg_k l = d` and `|U| < 1`, then `OV_d` holds. -/
theorem oneVariableProperty_of_states {d : ℕ}
    (hS : LMInDim k κ d → ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ),
      IsState l U → Algebra.trdeg k l = d → absVal U < 1 → HasLM (adjoinOne l U)) :
    OneVariableProperty k κ d := by
  rintro hLM K hK ⟨l, T, hlT, hd⟩
  obtain ⟨U, hU, hU1, heq⟩ := hlT.exists_isState
  have h := hasLM_iff_hasLM_adjoinOne hK hlT heq
  exact h.1.2 (h.2.2 (hS hLM l U hU hd hU1))

/-- **Proposition 14.3.5(b)** of Volume 10, for `Ω = κ((t^ℝ))` algebraically closed: fix `d`. Then `OV_d` holds if and only if, under `LM_d(Ω)`, the field `l(U)` has LM for every state `(l, U)` with `trdeg_k l = d` and `|U| < 1`. -/
theorem oneVariableProperty_iff_states {d : ℕ} :
    OneVariableProperty k κ d ↔
      (LMInDim k κ d → ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ),
        IsState l U → Algebra.trdeg k l = d → absVal U < 1 → HasLM (adjoinOne l U)) :=
  ⟨fun hOV hLM l U hU hd _ => hOV hLM _ (isFunctionFieldIn_adjoinOne hU.isFunctionFieldIn U)
    ⟨l, U, hU.isTerminalPair, hd⟩, oneVariableProperty_of_states⟩

end Singularity.Monomialization

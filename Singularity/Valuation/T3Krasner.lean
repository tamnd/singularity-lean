/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3HenselComplete
import Singularity.Valuation.KrasnerValuation

/-!
# Krasner's lemma over a henselian subfield

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It proves Krasner's lemma (Section 3.45, fact (c), of Volume 9 of the handbook, and (H3) of Section 7.5) in the form that Step 1 of the proof of Proposition 7.4.18 (Proposition 6.9.8, Step 1) uses: for a closed subfield `H = K̂_n` of `Ω`, an element `α = b` that is separable over `H`, and an element `β` closer to `α` than each other conjugate of `α`, we get `H(α) ⊆ H(β)`, and `H(α) = H(β)` if the degree of `β` is at most the degree of `α`.

## Main results

* `Singularity.T3Krasner.mem_adjoin_of_isHenselianIn`: Krasner's lemma. Let `Ω` be algebraically closed, and let `H` be a subfield of `Ω` such that conjugates over `H` have the same value (`T3AxSenTate.IsHenselianIn`). Let `α` be separable over `H`, let `β` be algebraic over `H`, and let `v (α - β) < v (α - α')` for each conjugate `α' ≠ α` of `α` over `H`. Then `α ∈ H(β)`.
* `Singularity.T3Krasner.adjoin_le_adjoin_of_isHenselianIn`: the same claim in the form `H(α) ⊆ H(β)`.
* `Singularity.T3Krasner.adjoin_eq_adjoin_of_isHenselianIn`: if, in addition, the degree of `β` over `H` is at most the degree of `α`, then `H(α) = H(β)`. This is the conclusion of Step 1 of Proposition 7.4.18.
* `Singularity.T3Krasner.mem_adjoin_of_isClosed` and `Singularity.T3Krasner.adjoin_eq_adjoin_of_isClosed`: the same for a closed subfield `H` of a complete algebraically closed field `Ω` with a valuation that is not trivial on `H`, by fact (F2) (`T3ClosurePDegree.isHenselianIn_of_isClosed`).

## The proof

Let `L` be the algebraic closure of `H` in `Ω`. It is normal over `H`. Each `H`-automorphism `σ` of `L` sends `z` to a conjugate of `z`, so `v (σ z) = v z`, because `H` is henselian. Krasner's lemma for a valuation that the automorphisms keep (`Singularity.krasner_of_valuation_invariant`) gives `α ∈ H(β)` inside `L`, and the inclusion of `L` in `Ω` carries this to `Ω`. For the equality, `H(α) ⊆ H(β)` and `[H(β) : H] ≤ [H(α) : H]`.

## The scope

* The field `Ω` is algebraically closed. In the handbook `Ω` is the completion of an algebraic closure of `F̂`, which is algebraically closed by fact (F6).
* The rest of Step 1 of Proposition 7.4.18, the choice of the polynomial `g_0` and of its root `β`, is not in this file.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 3.45: fact (c).
* The handbook, Volume 9, Section 7.4: Proposition 7.4.18, Step 1.
* The handbook, Volume 9, Section 7.5: (H3).
* The handbook, Volume 9, Section 6.9: Proposition 6.9.8, Step 1.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped NNReal

open IntermediateField

namespace Singularity

namespace T3Krasner

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] {H : Subfield Ω}

/-- **Krasner's lemma over a henselian subfield.** Section 3.45, fact (c), of Volume 9 of the handbook. Let `Ω` be algebraically closed, and let `H` be a subfield of `Ω` such that conjugates over `H` have the same value. Let `α` be separable over `H`, let `β` be algebraic over `H`, and let `v (α - β) < v (α - α')` for each conjugate `α' ≠ α` of `α` over `H`. Then `α ∈ H(β)`. -/
theorem mem_adjoin_of_isHenselianIn (hH : T3AxSenTate.IsHenselianIn H) {α β : Ω}
    (hα : IsSeparable H α) (hβ : IsIntegral H β)
    (hK : ∀ α' : Ω, IsConjRoot H α α' → α ≠ α' →
      Valued.v (α - β) < Valued.v (α - α')) :
    α ∈ H⟮β⟯ := by
  set L := algebraicClosure H Ω
  have hαL : α ∈ L := (mem_algebraicClosure_iff).2 hα.isIntegral.isAlgebraic
  have hβL : β ∈ L := (mem_algebraicClosure_iff).2 hβ.isAlgebraic
  set a : L := ⟨α, hαL⟩
  set b : L := ⟨β, hβL⟩
  let w : Valuation L ℝ≥0 := (Valued.v : Valuation Ω ℝ≥0).comap (algebraMap L Ω)
  have hconj : ∀ x y : L, IsConjRoot H x y → IsConjRoot H (x : Ω) (y : Ω) := fun x y h => by
    rw [IsConjRoot, ← minpoly_eq, ← minpoly_eq]
    exact h
  have hinv : ∀ (σ : L ≃ₐ[H] L) (z : L), w (σ z) = w z := fun σ z => by
    have hz : IsIntegral H (z : Ω) := (mem_algebraicClosure_iff.1 z.2).isIntegral
    exact hH _ _ hz (hconj _ _ (isConjRoot_of_algEquiv z σ))
  have haS : IsSeparable H a := by
    rw [IsSeparable, minpoly_eq]
    exact hα
  have hmem : a ∈ H⟮b⟯ := krasner_of_valuation_invariant w hinv haS
    fun x' hx' hne => hK x' (hconj _ _ hx') fun h => hne (Subtype.ext h)
  have hmap := adjoin_map H {b} L.val
  rw [Set.image_singleton] at hmap
  rw [show β = L.val b from rfl, ← hmap]
  exact ⟨a, hmem, rfl⟩

/-- **Krasner's lemma, the form `H(α) ⊆ H(β)`.** -/
theorem adjoin_le_adjoin_of_isHenselianIn (hH : T3AxSenTate.IsHenselianIn H) {α β : Ω}
    (hα : IsSeparable H α) (hβ : IsIntegral H β)
    (hK : ∀ α' : Ω, IsConjRoot H α α' → α ≠ α' →
      Valued.v (α - β) < Valued.v (α - α')) :
    H⟮α⟯ ≤ H⟮β⟯ :=
  adjoin_simple_le_iff.2 (mem_adjoin_of_isHenselianIn hH hα hβ hK)

/-- **Krasner's lemma with the degrees.** The conclusion of Step 1 of Proposition 7.4.18 of Volume 9 of the handbook. Under the hypotheses of Krasner's lemma, if the degree of `β` over `H` is at most the degree of `α`, then `H(α) = H(β)`. -/
theorem adjoin_eq_adjoin_of_isHenselianIn (hH : T3AxSenTate.IsHenselianIn H) {α β : Ω}
    (hα : IsSeparable H α) (hβ : IsIntegral H β)
    (hK : ∀ α' : Ω, IsConjRoot H α α' → α ≠ α' →
      Valued.v (α - β) < Valued.v (α - α'))
    (hdeg : (minpoly H β).natDegree ≤ (minpoly H α).natDegree) :
    H⟮α⟯ = H⟮β⟯ := by
  have : FiniteDimensional H H⟮β⟯ := adjoin.finiteDimensional hβ
  refine eq_of_le_of_finrank_le (adjoin_le_adjoin_of_isHenselianIn hH hα hβ hK) ?_
  rw [adjoin.finrank hβ, adjoin.finrank hα.isIntegral]
  exact hdeg

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [CompleteSpace Ω]

/-- **Krasner's lemma over a closed subfield.** Section 3.45, fact (c), of Volume 9 of the handbook, with fact (F2). Let `Ω` be algebraically closed and complete, and let `H` be a closed subfield of `Ω` with a valuation that is not trivial. Let `α` be separable over `H`, let `β` be algebraic over `H`, and let `β` be closer to `α` than each conjugate `α' ≠ α` of `α`. Then `α ∈ H(β)`. -/
theorem mem_adjoin_of_isClosed (hHc : IsClosed (H : Set Ω))
    (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) {α β : Ω}
    (hα : IsSeparable H α) (hβ : IsIntegral H β)
    (hK : ∀ α' : Ω, IsConjRoot H α α' → α ≠ α' →
      Valued.v (α - β) < Valued.v (α - α')) :
    α ∈ H⟮β⟯ :=
  mem_adjoin_of_isHenselianIn (T3ClosurePDegree.isHenselianIn_of_isClosed hHc hHv) hα hβ hK

/-- **Krasner's lemma with the degrees over a closed subfield.** Step 1 of Proposition 7.4.18 of Volume 9 of the handbook for `H = K̂_n`: if, in addition, the degree of `β` over `H` is at most the degree of `α`, then `H(α) = H(β)`. -/
theorem adjoin_eq_adjoin_of_isClosed (hHc : IsClosed (H : Set Ω))
    (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) {α β : Ω}
    (hα : IsSeparable H α) (hβ : IsIntegral H β)
    (hK : ∀ α' : Ω, IsConjRoot H α α' → α ≠ α' →
      Valued.v (α - β) < Valued.v (α - α'))
    (hdeg : (minpoly H β).natDegree ≤ (minpoly H α).natDegree) :
    H⟮α⟯ = H⟮β⟯ :=
  adjoin_eq_adjoin_of_isHenselianIn (T3ClosurePDegree.isHenselianIn_of_isClosed hHc hHv)
    hα hβ hK hdeg

end T3Krasner

end Singularity

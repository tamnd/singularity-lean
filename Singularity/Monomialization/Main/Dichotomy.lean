/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.SeparablyGenerated
import Singularity.Monomialization.Induction.TerminalPair
import Singularity.Monomialization.Thick.Basic

/-!
# The dichotomy

Section 17.2 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))`: Theorem 17.2.3, a function field in `Ω` that does not have bounded derivations has a terminal pair.

The proof is the book's. Over a perfect field `k`, a function field `L` in `Ω` has a separating transcendence basis `t_1, ..., t_n` (this is `exists_isTranscendenceBasis_and_isSeparable_of_perfectField` of Mathlib). If every coordinate distance `ϱ_i` is positive, then `L` has bounded derivations by Theorem 17.1.6 and Lemma 17.1.2. So some `ϱ_i` is `0`, and Proposition 17.2.2 gives a terminal pair.

## Main definitions

* `IsSeparatingBasisIn L s`: `s` is a separating transcendence basis of `L` over `k`.
* `coordinateDistance s x`: Definition 17.1.3, the coordinate distance `ϱ_i = dist(t_i, C_i)`.
* `BoundedOfPositiveDistances k κ`: Theorem 17.1.6 with Lemma 17.1.2, positive coordinate distances give bounded derivations.
* `TerminalPairOfZeroDistance k κ`: Proposition 17.2.2, a zero coordinate distance gives a terminal pair.

## Main results

* `exists_isSeparatingBasisIn`: a function field in `Ω` over a perfect field has a separating transcendence basis.
* `exists_isTerminalPair_of_not_hasBoundedDerivations`: Theorem 17.2.3.

## What is not proved

Theorem 17.1.6 with Lemma 17.1.2, and Proposition 17.2.2, are named inputs. The book proves each of them, in Sections 17.1 and 17.2.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A separating transcendence basis of the subfield `L` of `Ω`, as in Lemma 17.1.2: a finite transcendence basis `s` of `L` over `k` such that `L` is separable over `k(s)`. -/
def IsSeparatingBasisIn (L : IntermediateField k (HahnSeries ℝ κ)) (s : Finset L) : Prop :=
  IsTranscendenceBasis k ((↑) : s → L) ∧
    Algebra.IsSeparable (IntermediateField.adjoin k (s : Set L)) L

/-- Definition 17.1.3, the coordinate distance: for a finite subset `s` of `L` and `x ∈ s`, let `M = k(s ∖ {x})` and let `C` be the algebraic closure of `M` in `Ω`. The coordinate distance of `x` is `ϱ = dist(x, C)`. -/
noncomputable def coordinateDistance {L : IntermediateField k (HahnSeries ℝ κ)} (s : Finset L)
    (x : L) : ℝ≥0 :=
  distance ((algebraicClosure (IntermediateField.adjoin k
    (((↑) : L → HahnSeries ℝ κ) '' ((s : Set L) \ {x}))) (HahnSeries ℝ κ)).restrictScalars k) x

/-- A function field in `Ω` over a perfect field has a separating transcendence basis. -/
theorem exists_isSeparatingBasisIn [PerfectField k] {L : IntermediateField k (HahnSeries ℝ κ)}
    (hL : IsFunctionFieldIn L) : ∃ s : Finset L, IsSeparatingBasisIn L s := by
  have : Algebra.EssFiniteType k L := IntermediateField.essFiniteType_iff.2 hL.1
  exact exists_isTranscendenceBasis_and_isSeparable_of_perfectField k L

variable (k κ)

/-- Theorem 17.1.6 with Lemma 17.1.2, positive distances give bounded derivations, in the big field `Ω = κ((t^ℝ))`: if a function field `L` in `Ω` has a separating transcendence basis whose coordinate distances are all positive, then `L` has bounded derivations. The book proves this from Lemmas 17.1.4 and 17.1.5, and the main line does not prove it yet. -/
def BoundedOfPositiveDistances : Prop :=
  ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L → ∀ s : Finset L,
    IsSeparatingBasisIn L s → (∀ x ∈ s, 0 < coordinateDistance s x) → HasBoundedDerivations L

/-- Proposition 17.2.2, a zero distance gives a terminal pair, in the big field `Ω = κ((t^ℝ))`: if a function field `L` in `Ω` has a separating transcendence basis `s` and the coordinate distance of `x ∈ s` is `0`, then `(l, x)` is a terminal pair for `L` for some subfield `l` of `Ω`. The book proves this from Lemma 17.2.1, and the main line does not prove it yet. -/
def TerminalPairOfZeroDistance : Prop :=
  ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L → ∀ s : Finset L,
    IsSeparatingBasisIn L s → ∀ x ∈ s, coordinateDistance s x = 0 →
      ∃ l : IntermediateField k (HahnSeries ℝ κ), IsTerminalPair L l x

variable {k κ}

/-- Theorem 17.2.3, unbounded derivations give a terminal pair, in the big field `Ω = κ((t^ℝ))` over a perfect field `k`: a function field in `Ω` that does not have bounded derivations has a terminal pair. Theorem 17.1.6 with Lemma 17.1.2, and Proposition 17.2.2, are the hypotheses `h1716` and `h1722`. -/
theorem exists_isTerminalPair_of_not_hasBoundedDerivations [PerfectField k]
    (h1716 : BoundedOfPositiveDistances k κ) (h1722 : TerminalPairOfZeroDistance k κ)
    {L : IntermediateField k (HahnSeries ℝ κ)} (hL : IsFunctionFieldIn L)
    (hb : ¬ HasBoundedDerivations L) :
    ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T := by
  obtain ⟨s, hs⟩ := exists_isSeparatingBasisIn hL
  by_cases h : ∀ x ∈ s, 0 < coordinateDistance s x
  · exact absurd (h1716 L hL s hs h) hb
  · push Not at h
    obtain ⟨x, hx, h0⟩ := h
    obtain ⟨l, hl⟩ := h1722 L hL s hs x hx (nonpos_iff_eq_zero.1 h0)
    exact ⟨l, x, hl⟩

end Singularity.Monomialization

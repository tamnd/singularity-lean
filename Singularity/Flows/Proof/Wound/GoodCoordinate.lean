/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Defs
import Singularity.Flows.Proof.Level.HullDefs
import Singularity.Flows.Proof.Wound.DichotomySplit

/-!
# The split of the frames that are not wound by a good coordinate

This file splits item F41 of the plan for Statement F (issue #1434),
`Singularity.Model.FlowOfNotWound`, into two parts.

## Good coordinates

A good coordinate of `(K, v)` (`Singularity.Model.HasGoodCoordinate`) consists of a large valued
field `(P, w)` over `k`, an isometric `k`-embedding `η : K → P`, a finitely generated
intermediate field `M` of `K / k` and an element `y` of `K`, such that the following hold.

* `K` is separable over `M(y)`.
* Let `C` be the closure in `P` of the algebraic closure of the image of `M`. Then the closure of
  `C(η y)` contains the image of `K`.
* The distance from `η y` to `C` is not attained: for every `c ∈ C` there is `c' ∈ C` closer to
  `η y`.

## The two parts

* `Singularity.Model.FlowOfGoodCoordinate`: a good coordinate gives a separating flow, through
  the tame translation of `η y` over `C`.
* `Singularity.Model.FlowOfNotWoundNoGood`: (F41) when there is no good coordinate.

`Singularity.Model.flowOfNotWound_of_split` assembles (F41) from them.
`Singularity.Model.FlowOfGoodCoordinate` is proved in `Proof/Wound/GoodFlow.lean`
(`Singularity.Model.flowOfGoodCoordinate`), so (F41) now reduces to
`Singularity.Model.FlowOfNotWoundNoGood` (`Singularity.Model.flowOfNotWound_of_noGood`).
-/

open NNReal

universe u

namespace Singularity

namespace Model

open Hull Polydisc

/-- **A good coordinate.** There are a large valued field `(P, w)` over `k`, an isometric
`k`-embedding `η : K → P`, a finitely generated intermediate field `M` and `y ∈ K` such that `K`
is separable over `M(y)`, the closure `C` of the algebraic closure of `η(M)` in `P` satisfies
`η(K) ⊆ closure(C(η y))`, and the distance from `η y` to `C` is not attained. -/
def HasGoodCoordinate (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K]
    (v : Valuation K ℝ≥0) : Prop :=
  ∃ (P : Type u) (_ : Field P) (_ : Algebra k P) (w : Valuation P ℝ≥0) (η : K →ₐ[k] P)
    (M : IntermediateField k K) (y : K),
    IsLargeValuedField k w ∧ (∀ g, w (η g) = v g) ∧ M.FG ∧
      Algebra.IsSeparable (IntermediateField.adjoin M {y}) K ∧
      (∀ g, η g ∈ valuedClosure w (Subfield.closure (insert (η y)
        (valuedClosure w (algebraicClosure (M.map η).toSubfield P : Set P))) : Set P)) ∧
      ∀ c ∈ valuedClosure w (algebraicClosure (M.map η).toSubfield P : Set P),
        ∃ c' ∈ valuedClosure w (algebraicClosure (M.map η).toSubfield P : Set P),
          w (η y - c') < w (η y - c)

variable (k : Type u) [Field k] (p : ℕ)

/-- **Flows from a good coordinate** (part of item F41). Over a perfect field `k` of
characteristic `p`, a good coordinate gives a separating flow. -/
def FlowOfGoodCoordinate [Fact p.Prime] : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0),
    HasGoodCoordinate k v → HasSeparatingFlow k v

/-- **Frames that are not wound, without a good coordinate** (part of item F41). The statement of
`FlowOfNotWound` with the extra hypothesis that `(K, v)` has no good coordinate. This
hypothesis keeps the immediate case, where the Taylor flow along the good coordinate applies,
out of the curve route. -/
def FlowOfNotWoundNoGood : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (κ : QuotientKind) (Y : LevelData p w η t j hj κ)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → ¬ HasGoodCoordinate k v → ¬ F.IsWound →
          HasSeparatingFlow k v

variable {k p}

/-- **(F41) from its parts.** Flows from a good coordinate and (F41) without a good coordinate
give (F41), by cases on whether `(K, v)` has a good coordinate. -/
theorem flowOfNotWound_of_split (hG : ∀ _ : Fact p.Prime, FlowOfGoodCoordinate k p)
    (hN : FlowOfNotWoundNoGood k p) : FlowOfNotWound k p := by
  intro _ K _ _ _ v n t s j hj hs hsj hsn P _ _ _ w η hη κ Y F hO hW
  by_cases hg : HasGoodCoordinate k v
  · have : Fact p.Prime := ⟨prime_of_charP_expChar K P⟩
    exact hG inferInstance K v hg
  · exact hN K v t s j hj hs hsj hsn P w η hη κ Y F hO hg hW

end Model

end Singularity

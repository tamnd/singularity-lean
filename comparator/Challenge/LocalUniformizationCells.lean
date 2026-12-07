/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Challenge.CurveRuns

/-!
# Part of the challenge: `Singularity/Valuation/LocalUniformizationCells.lean`

This part is a module of its own, as in the library. The definitions here then use the same auxiliary proof `residueTrdeg._proof_1` as the library.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory

open IsLocalRing TensorProduct

section Invariants

variable {K : Type*} [Field K]

/-- `Singularity/Valuation/LocalUniformizationCells.lean`: the rational rank of a valuation subring. -/
noncomputable def rationalRank (V : ValuationSubring K) : Cardinal :=
  Module.rank ℚ (ℚ ⊗[ℤ] Additive V.ValueGroupˣ)

variable (k : Type*) [Field k] in
/-- `Singularity/Valuation/LocalUniformizationCells.lean`: the transcendence degree of the residue field over `k`. -/
noncomputable def residueTrdeg (V : ValuationSubring K) [Algebra k V] : Cardinal :=
  Algebra.trdeg k (ResidueField V)

end Invariants

/-- `Singularity/Valuation/LocalUniformizationCells.lean`: local uniformization of the valuations of rank 1 in transcendence degree `n`. -/
def LocalUniformizationRankOneInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [CharP k p] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = n → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      ringKrullDim V = 1 → HasLocalUniformization k V

/-- `Singularity/Valuation/LocalUniformizationCells.lean`: the reduction to rank 1 in transcendence degree `n`. -/
def RankOneReductionInDim (p n : ℕ) : Prop :=
  (∀ m ≤ n, LocalUniformizationRankOneInDim.{u} p m) → LocalUniformizationInDim.{u} p n

section DenseSubfield

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]

/-- `Singularity/Valuation/DenseSubfield.lean`: the subfield `E` of `L` is dense for `v`. The
statements of the challenge do not use this definition. `Challenge.T6Statements` uses it to state
`IsCompleteCase` as in the library. -/
def DenseSubfield (v : Valuation L Γ₀) (E : Subfield L) : Prop :=
  ∀ z y : L, y ≠ 0 → ∃ c ∈ E, v (z - c) < v y

end DenseSubfield

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Challenge.LocalUniformizationCells

/-!
# Part of the challenge: `Singularity/Valuation/T6Statements.lean` and the targets of `Singularity/General/Targets.lean`

This part is a module of its own, as in the library. The definitions `LocalUniformizationAlgClosedInDim` and `LocalUniformizationCellAlgClosed` then use the same auxiliary proof `IsCompleteCase._proof_1` as the library.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory

open IsLocalRing TensorProduct

section CompleteCase

variable (k : Type*) [Field k] {K : Type*} [Field K] [Algebra k K]

/-- `Singularity/Valuation/T6Statements.lean`: the complete case. The statements of the challenge do
not use this definition. It comes first, as in the library, so that the definitions below use the
same auxiliary proof `IsCompleteCase._proof_1` as the library. -/
def IsCompleteCase (V : ValuationSubring K) [Algebra k V] : Prop :=
  ∃ F₀ : IntermediateField k K, DenseSubfield V.valuation F₀.toSubfield ∧
    rationalRank V + residueTrdeg k V = Algebra.trdeg k F₀

end CompleteCase

/-- `Singularity/Valuation/T6Statements.lean`: local uniformization in transcendence degree `n` over the algebraically closed fields of characteristic `p`. -/
def LocalUniformizationAlgClosedInDim (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K], HasLocalUniformization k V

/-- `Singularity/Valuation/T6Statements.lean`: the cell `(r, s)` over the algebraically closed fields of characteristic `p`. -/
def LocalUniformizationCellAlgClosed (p r s : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = (r + s : ℕ) →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → residueTrdeg k V = 0 → rationalRank V = r →
          HasLocalUniformization k V

/-- `Singularity/Valuation/T0Statements.lean`: the patching statement in dimension `n`. -/
def T0Statements.PatchInDim (p n : ℕ) : Prop :=
  (∀ m ≤ n, LocalUniformizationInDim.{u} p m) → ResolutionInDim.{u} p n

/-- `Singularity/Valuation/T0OpenInDim.lean`: the open kernels in dimension `n`. -/
structure T0OpenInDim.T0OpenKernelsInDim (p n : ℕ) : Prop where
  two : LocalUniformizationInDim.{u} p 2
  three : LocalUniformizationInDim.{u} p 3
  cell : ∀ m, 4 ≤ m → m ≤ n → ∀ r s : ℕ, r + s = m → 1 ≤ r → 2 ≤ s →
    LocalUniformizationCellAlgClosed.{u} p r s
  ground : ∀ m, 4 ≤ m → m ≤ n →
    LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m
  patch : T0Statements.PatchInDim.{u} p n

/-- `Singularity/Valuation/T0OpenInDim.lean`: the assembly G2.1. The open kernels in dimension `n` give resolution in dimension `n`. -/
theorem T0OpenInDim.resolutionInDim_of_openKernelsInDim {p n : ℕ} (hp : p.Prime)
    (h : T0OpenInDim.T0OpenKernelsInDim.{u} p n) : ResolutionInDim.{u} p n := sorry

/-- `Singularity/General/Targets.lean`: the top target G0, resolution in every dimension. -/
def General.G0 : Prop :=
  ∀ p n : ℕ, p.Prime → ResolutionInDim.{u} p n

/-- `Singularity/General/Targets.lean`: the target G4, Layer I. -/
def General.G4 : Prop :=
  ∀ p m : ℕ, p.Prime → LocalUniformizationAlgClosedInDim.{u} p m

/-- `Singularity/General/Targets.lean`: the target G7, the ground field. -/
def General.G7 : Prop :=
  ∀ p m : ℕ, p.Prime →
    LocalUniformizationAlgClosedInDim.{u} p m → LocalUniformizationInDim.{u} p m

/-- `Singularity/General/Targets.lean`: the target G8, patching. -/
def General.G8 : Prop :=
  ∀ p n : ℕ, p.Prime → T0Statements.PatchInDim.{u} p n

/-- `Singularity/General/Targets.lean`: G4, G7 and G8 give G0. -/
theorem General.G0_of_G4_G7_G8 (h4 : General.G4.{u}) (h7 : General.G7.{u})
    (h8 : General.G8.{u}) : General.G0.{u} := sorry

end Singularity

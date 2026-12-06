/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Challenge.T6Statements

/-!
# Part of the challenge: `Singularity/Valuation/T7Statements.lean` and the targets G2 and G5

This part is a module of its own, as in the library. The definition `RegularCenterPthRootStep` then uses the same auxiliary proof `RegularCenterPthRootStep._proof_1` as the library.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory

open IsLocalRing TensorProduct

/-- `Singularity/Valuation/T7Statements.lean`: Target T7 with a regular center, the model form of the degree `p` step. -/
def RegularCenterPthRootStep (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (IsLocalRing.ResidueField V)) →
          ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                  ∀ s : Finset K, HasRegularCenter k V (s : Set K) →
                    HasRegularCenter k W (algebraMap K L '' (s : Set K))

/-- `Singularity/General/Targets.lean`: the target G5, the degree `p` step in the model form. -/
def General.G5 : Prop :=
  ∀ p m : ℕ, p.Prime → RegularCenterPthRootStep.{u} p m

/-- `Singularity/General/G5DegreeP/Model.lean`: G4 gives G5. -/
theorem General.G5_of_G4 (h4 : General.G4.{u}) : General.G5.{u} := sorry
/-- `Singularity/General/G2Reductions/QuasiOrdinary.lean`: the discriminant of the Artin-Schreier core (G2.6). -/
theorem General.discr_X_pow_char_add {R : Type*} [CommRing R] (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (a b : R) :
    (Polynomial.X ^ p + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial R).discr =
      (-1) ^ (p * (p - 1) / 2) * a ^ p := sorry

/-- `Singularity/General/Targets.lean`: the target G2, the arrows of G2 that have a Lean form. -/
def General.G2 : Prop :=
  (∀ p n : ℕ, p.Prime → T0OpenInDim.T0OpenKernelsInDim.{u} p n → ResolutionInDim.{u} p n) ∧
    (∀ p n : ℕ, RankOneReductionInDim.{u} p n) ∧
    (∀ p r s : ℕ, p.Prime → localUniformization_inseparable.{u} →
      RegularCenterPthRootStep.{u} p (r + s) → LocalUniformizationCellAlgClosed.{u} p r s) ∧
    (∀ p m : ℕ, p.Prime → LocalUniformizationAlgClosedInDim.{u} p m →
      RegularCenterPthRootStep.{u} p m) ∧
    (∀ p : ℕ, p.Prime → ∀ (R : Type u) [CommRing R] [CharP R p] (a b : R),
      (Polynomial.X ^ p + Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial R).discr =
        (-1) ^ (p * (p - 1) / 2) * a ^ p)

/-- `Singularity/General/G2Reductions/Arrows.lean`: G2 holds. -/
theorem General.G2_holds : General.G2.{u} := sorry

end Singularity

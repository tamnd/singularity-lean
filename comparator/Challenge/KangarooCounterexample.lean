/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Challenge.KangarooExample

/-!
# Part of the challenge: `Singularity/Invariant/LogJacobianKangarooCounterexample.lean`

The instance `KangarooCounterexample.factPrimeTwo` comes after the instance of `Challenge.KangarooExample`, so that the statements here and in `Challenge.CurveRuns` use it, as in the library.
-/

universe u

namespace Singularity

open AlgebraicGeometry CategoryTheory

section LogJacobianKangarooCounterexample

open MvPolynomial Finsupp

variable {σ k : Type*} [Field k] [DecidableEq σ] [DecidableEq k] [Fintype σ] (p : ℕ) [CharP k p]

/-- `Singularity/Invariant/LogJacobianKangaroo.lean`: the kangaroo path conjecture (Conjecture
3.11.3 of Volume 7, Section 3.11 of the handbook). -/
def KangarooPathConjecture : Prop :=
  ∀ (m : ℕ) (P Q R : Finset σ × MvPolynomial σ k), IsLogJacobianCaseA P →
    Relation.TransGen (fun A B => RhoStep p m A B ∧ IsLogJacobianCaseB B) P Q →
    RhoStep p m Q R → IsLogJacobianCaseA R →
    logJacobianDirectrixCodim P.1 P.2 ≤ logJacobianDirectrixCodim R.1 R.2

namespace KangarooCounterexample

/-- `Singularity/Invariant/LogJacobianKangarooCounterexample.lean`: `2` is a prime. The theorem
below uses this instance, as in the solution. -/
instance factPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `Singularity/Invariant/LogJacobianKangarooCounterexample.lean`: the kangaroo path conjecture
is false for `p = 2`, three variables and the field `ZMod 2` (Example 3.11.6 of Volume 7, Section
3.11 of the handbook). -/
theorem not_kangarooPathConjecture :
    ¬ KangarooPathConjecture (σ := Fin 3) (k := ZMod 2) 2 := sorry

end KangarooCounterexample

end LogJacobianKangarooCounterexample

end Singularity

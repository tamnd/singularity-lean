/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Valuation.RankOne
import Singularity.Statements.Embedded
import Singularity.Statements.FFinite
import Singularity.Statements.FunctionField

/-!
# Rank one local monomialization

This file states Statement M of the proof: local monomialization of rank one valuations of function fields. Let `K` be a function field of transcendence degree at most `n` over `k`, let `V` be a valuation ring of `K` of rank one that contains `k`, let `A ⊆ V` be an affine model of `K`, and let `Ψ` be a finite set of non-zero elements of `K`. Then there is an affine model `B` of `K` with `A ⊆ B ⊆ V` whose local ring `R` at the center of `V` is regular and has a regular system of parameters in which every element of `Ψ` is a unit times a Laurent monomial.

The statement is used for F-finite ground fields `k`. Over a perfect ground field it is a special case, because a perfect field is F-finite.

## Main definitions

* `RankOneMonomializationOver k n`: Statement M over the field `k`, for function fields of transcendence degree at most `n`.
* `RankOneMonomializationFFiniteInDim p n`: Statement M over every F-finite field of characteristic `p`.
* `RankOneMonomializationPerfectInDim p n`: Statement M over every perfect field of characteristic `p`.

## The choices

The valuation ring has rank one in the sense of Mathlib (`Valuation.RankOne`): its value group embeds into the positive reals, and the valuation is not trivial. A trivial valuation has the generic point as its center, where the statement holds with `B = A`, so nothing is lost.

The monomial is a Laurent monomial: the exponents are integers, and the elements of `Ψ` need not lie in `R`.
-/

universe u

namespace Singularity

/-- Statement M over the field `k`, for function fields of transcendence degree at most `n`.

Let `K` be a function field over `k` with `trdeg_k K ≤ n`, `V` a rank one valuation ring of `K` that contains `k`, `A ⊆ V` an affine model of `K`, and `Ψ` a finite set of non-zero elements of `K`. Then there are an affine model `B` of `K` with `A ⊆ B ⊆ V`, and the local ring `R` of `B` at the center of `V`, such that `R` is a regular local ring with a regular system of parameters `s`, and every `ψ` in `Ψ` is a unit of `R` times a product of integer powers of the members of `s`. -/
def RankOneMonomializationOver (k : Type u) [Field k] (n : ℕ) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K], IsFunctionField k K → Algebra.trdeg k K ≤ n →
    ∀ (V : ValuationSubring K), Nonempty V.valuation.RankOne → (∀ c : k, algebraMap k K c ∈ V) →
      ∀ (A : Subalgebra k K), IsAffineModel A → (∀ a ∈ A, a ∈ V) →
        ∀ (Ψ : Finset K), (∀ ψ ∈ Ψ, ψ ≠ 0) →
          ∃ (B : Subalgebra k K) (R : Subring K), A ≤ B ∧ IsAffineModel B ∧ (∀ b ∈ B, b ∈ V) ∧
            (R : Set K) = centerLocalRing V B ∧
            ∃ (_ : IsRegularLocalRing R) (s : Finset R), IsRegularSystemOfParameters s ∧
              ∀ ψ ∈ Ψ, ∃ (w : Rˣ) (e : R → ℤ), ψ = ((w : R) : K) * ∏ x ∈ s, (x : K) ^ e x

/-- Statement M over every F-finite field of characteristic `p`, for function fields of transcendence degree at most `n`. -/
def RankOneMonomializationFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → RankOneMonomializationOver k n

/-- Statement M over every perfect field of characteristic `p`, for function fields of transcendence degree at most `n`. -/
def RankOneMonomializationPerfectInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p], RankOneMonomializationOver k n

/-- Statement M over F-finite fields gives Statement M over perfect fields. -/
theorem RankOneMonomializationFFiniteInDim.perfect {p n : ℕ} [Fact p.Prime]
    (h : RankOneMonomializationFFiniteInDim.{u} p n) : RankOneMonomializationPerfectInDim.{u} p n :=
  fun k _ _ _ => h k (isFFiniteField_of_perfectRing k p)

end Singularity

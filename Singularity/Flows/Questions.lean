/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.TranscendentalSeparable
import Singularity.Statements.Flow
import Singularity.Monomialization.Statements.StatementT

/-!
# The open questions on flows

This file states the three Questions of Section 19.3 of Volume 10, on what a proof of Statement F still needs, and Question 25.2.2, on the passage from Statement F to Statement T. All of them are open in the book, so they are definitions of propositions and not theorems.

## Main definitions

* `QuestionPositiveDistance p`: Question 19.3.4, a separating transcendence basis whose last member is at positive distance from the algebraic closure of the others.
* `QuestionOverconvergent p`: Question 19.3.5, every approximate additive flow is overconvergent.
* `QuestionAbhyankarNoFlow p`: Question 19.3.6, a thick valuation of corank `0` carries no approximate additive flow.
* `QuestionFToT p`: Question 25.2.2, Statement `F_n(k)` implies Statement `T_n` over a perfect field `k`.

## The choices

A valuation "to which Statement F applies" has the hypotheses of `ApproximateAdditiveFlowOver`: a nontrivial rank one valuation `v : K → ℝ≥0` whose valuation ring contains `k`, absolutely thick, with `rr(v) + s(v) < trdeg_k K`. Thick is absolute thickness, `IsAbsolutelyThick`, as in Statement F (Definition 18.4.3). The ground field of Questions 19.3.4 and 19.3.6 is F-finite, as in Chapter 19, and that of Question 19.3.5 is perfect, as the book asks.

Question 19.3.4 places `K` in the model `Ω = κ((t^ℝ))` of Definition 5.2.2, with `κ` as in `Charts.QuestionRadiusPos`: algebraically closed, of transcendence degree over `k` larger than `ℵ₀` and than the cardinality of `k`. The function field is a subfield `K ⊆ Ω` (`Monomialization.IsFunctionFieldIn`) with the restriction of `Charts.absVal`, and "not Abhyankar" is `0 < Monomialization.corank K`. The distance from `y` to the closure `C` of the algebraic closure `C₀` of `k(x_1, ..., x_{n-1})` in `Ω` equals its distance from `C₀`, so `dist(y, C) > 0` is stated as a positive lower bound for `|y - c|`, `c` algebraic over `k(x_1, ..., x_{n-1})`.

An approximate additive flow `θ` of radius `Λ` is overconvergent (Section 19.3) if there are `Λ' > Λ` and a finitely generated `k`-subalgebra `A ⊆ K` with fraction field `K` such that `‖θ(g)‖_{Λ'} = sup_m |θ_m g| Λ'^m` is finite for every `g ∈ A`. The supremum is finite exactly when the set of the terms is bounded above, and the fraction field condition says that every element of `K` is a quotient of two elements of `A`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open PowerSeries NNReal TensorProduct

universe u

namespace Singularity

open Charts

/-- Question 19.3.4 (positive distance), open in the book. Let `k` be F-finite and `K ⊆ Ω` a separable function field of transcendence degree `n ≥ 2` over `k` to which Statement F applies. Is there a separating transcendence basis `x_1, ..., x_{n-1}, y` of `K / k` with `dist(y, C) > 0`, where `C` is the closure of the algebraic closure of `k(x_1, ..., x_{n-1})` in `Ω`? -/
def QuestionPositiveDistance (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
      Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
        ∀ K : IntermediateField k (HahnSeries ℝ κ), Monomialization.IsFunctionFieldIn K →
          Algebra.IsTranscendentalSeparable k K → 2 ≤ Algebra.trdeg k K →
          IsAbsolutelyThick (absVal.comap (algebraMap K (HahnSeries ℝ κ))) →
          0 < Monomialization.corank K →
            ∃ (m : ℕ) (x : Fin m → K) (y : K),
              IsTranscendenceBasis k (Matrix.vecCons y x) ∧
              Algebra.IsSeparable (IntermediateField.adjoin k (Set.range (Matrix.vecCons y x))) K ∧
              ∃ ε : ℝ≥0, 0 < ε ∧ ∀ c : HahnSeries ℝ κ,
                IsAlgebraic (IntermediateField.adjoin k (Set.range fun i => (x i : HahnSeries ℝ κ)))
                  c → ε ≤ absVal ((y : HahnSeries ℝ κ) - c)

/-- Question 19.3.5 (overconvergence), open in the book. Let `k` be perfect and `K / k` a function field with a valuation `v` to which Statement F applies. Is every approximate additive flow `θ` of radius `Λ` on `K` overconvergent: are there `Λ' > Λ` and a finitely generated `k`-subalgebra `A ⊆ K` with fraction field `K` such that `‖θ(g)‖_{Λ'}` is finite for every `g ∈ A`? -/
def QuestionOverconvergent (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p],
    ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K], IsFunctionField k K →
      ∀ (v : Valuation K ℝ≥0), v.IsNontrivial →
        ∀ [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K],
          IsAbsolutelyThick v →
          Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
              Algebra.trdeg k (IsLocalRing.ResidueField v.valuationSubring) < Algebra.trdeg k K →
            ∀ (θ : K →+* K⟦X⟧) (Λ : ℝ≥0), IsApproximateAdditiveFlow p v θ Λ →
              ∃ Λ' : ℝ≥0, Λ < Λ' ∧ ∃ A : Subalgebra k K, A.FG ∧
                (∀ g : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ g = a / b) ∧
                ∀ g ∈ A, BddAbove (Set.range fun m : ℕ => v (coeff m (θ g)) * Λ' ^ m)

/-- Question 19.3.6 (no flows at Abhyankar points), open in the book. Let `k` be F-finite and `v` a thick rank one valuation of a function field `K / k`, trivial on `k`, of corank `0`: `rr(v) + s(v) = trdeg_k K`. Is it true that `K` has no approximate additive flow of any radius? -/
def QuestionAbhyankarNoFlow (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    ∀ (K : Type u) [Field K] [CharP K p] [Algebra k K], IsFunctionField k K →
      ∀ (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring]
        [IsScalarTower k v.valuationSubring K], IsAbsolutelyThick v →
        Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
            Algebra.trdeg k (IsLocalRing.ResidueField v.valuationSubring) = Algebra.trdeg k K →
          ∀ (θ : K →+* K⟦X⟧) (Λ : ℝ≥0), ¬IsApproximateAdditiveFlow p v θ Λ

/-- Question 25.2.2 (from flows to Statement T), open in the book. Let `k` be a perfect field of characteristic `p` and `n ≥ 1`. Does Statement `F_n(k)` imply Statement `T_n` over `k`, Statement 17.2.9 for function fields of transcendence degree at most `n` in the big field `Ω` of `k`? -/
def QuestionFToT (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p] [PerfectRing k p] (n : ℕ), 1 ≤ n →
    ApproximateAdditiveFlowOver p k n → Monomialization.StatementT k n

end Singularity

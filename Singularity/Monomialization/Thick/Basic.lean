/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.PBasis
import Singularity.Flows.Thick
import Singularity.Monomialization.Basic.Setting

/-!
# Thick valuations and bounded derivations

Definitions 16.4.1 and 17.1.1 of Volume 10 of the handbook.

A function field `L` in `Ω` with a `p`-basis `x_1, ..., x_r` is thick (Definition 16.4.1) if some `C > 0` has `|∑_α c_α^p x^α| ≥ C max_α |c_α^p x^α|` for every family `(c_α)` of elements of `L`, `α ∈ {0, ..., p - 1}^r`.

`L` has bounded derivations (Definition 17.1.1) if every `k`-derivation `D` of `L` is bounded, `|D g| ≤ B |g|` for a constant `B` and all `g ∈ L`. For an abstract valued field this is `Singularity.IsThick` of `Singularity/Flows/Thick.lean`; here it is applied to `L` with the restriction of the absolute value of `Ω`.

## Main definitions

* `IsThicknessConstant L p B C`: Definition 16.4.1, `C` is a thickness constant for the `p`-basis `B` of `L`.
* `IsThickValuation L p B`: Definition 16.4.1, `B` is a `p`-basis of `L` and the valuation of `L` is thick.
* `HasBoundedDerivations L`: Definition 17.1.1, the subfield `L` of `Ω` has bounded derivations.

## Choices

The `p`-basis is a finite set `B ⊆ L` with `Singularity.Algebra.IsPBasis k p B`: the `p`-monomials `x^α = ∏_{b ∈ B} b^{α(b)}`, `α : B → Fin p`, are a basis of `L` over `k L^p`. The book takes `k` perfect, so that `k L^p = L^p`. The maximum over `α` is a supremum in `ℝ≥0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts Singularity.Algebra
open scoped NNReal

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

open scoped Classical in
/-- Definition 16.4.1, a thickness constant: `C > 0` is a thickness constant for the `p`-basis `B` of `L` if `|∑_α c_α^p x^α| ≥ C max_α |c_α^p x^α|` for every family `(c_α)` of elements of `L` indexed by the exponents `α : B → Fin p`, where `x^α` is the `p`-monomial `∏_{b ∈ B} b^{α(b)}`. -/
def IsThicknessConstant (L : IntermediateField k (HahnSeries ℝ κ)) (p : ℕ) (B : Finset L)
    (C : ℝ≥0) : Prop :=
  0 < C ∧ ∀ c : (B → Fin p) → L,
    C * Finset.univ.sup (fun α => absVal ((c α ^ p * pMonomial B α : L) : HahnSeries ℝ κ)) ≤
      absVal ((∑ α, c α ^ p * pMonomial B α : L) : HahnSeries ℝ κ)

/-- Definition 16.4.1, a thick valuation: `B` is a `p`-basis of `L` over `k` and the absolute value of `Ω` restricted to `L` has a thickness constant for `B`. -/
def IsThickValuation (L : IntermediateField k (HahnSeries ℝ κ)) (p : ℕ) (B : Finset L) : Prop :=
  IsPBasis k p B ∧ ∃ C, IsThicknessConstant L p B C

/-- Definition 17.1.1, the subfield `L` of `Ω` has bounded derivations: for every `D ∈ Der_k(L)` there is `B ≥ 0` with `|D g| ≤ B |g|` for all `g ∈ L`, for the absolute value of `Ω` restricted to `L`. -/
def HasBoundedDerivations (L : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  IsThick k (absVal.comap (algebraMap L (HahnSeries ℝ κ)))

end Singularity.Monomialization

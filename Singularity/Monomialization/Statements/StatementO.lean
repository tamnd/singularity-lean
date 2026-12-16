/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.State
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.OneVariable.ResolvingChart
import Singularity.Monomialization.OneVariable.Witness

/-!
# Statement O

Statement 16.5.6 of Volume 10 of the handbook, the outside step: for a state `(l, U)` of transcendence degree `d`, a non-zero `ψ ∈ l[Y]` and a minimal power approximation `(a, j)` of `U` over `l` at radius `δ` with `j ≥ 1`, if `l` has LM, some `c_0 ∈ l` has `|U - c_0| ∉ |l^×|`, and RC holds for every state of transcendence degree `d` whose potential is at most `pot(l, U, ψ) / p`, then there are resolving charts for `(l, U, ψ; A, Ψ)` in which `U^q - a` is divisible by a monomial `β` with `|β| < δ^q`. It is an open statement: the book does not prove it, and lists after it the claims that a proof still needs.

## Main definitions

* `StatementOIn k κ p d`: Statement O in transcendence degree `d` in the big field `Ω = κ((t^ℝ))`.
* `StatementO k p d`: Statement O in transcendence degree `d` over `k`, in every big field `Ω = κ((t^ℝ))` of Proposition 14.1.1.

## Choices

As for `StatementT`, the statement over `k` asks for every big field. The book takes `k` perfect of characteristic `p`; here `p` is a parameter, and a theorem that uses `StatementO k p d` assumes `CharP k p` and that `k` is perfect separately. The distance `δ` of the state is `distance l U`, and `q = p^j`.

## What is not proved

Statement O is open. This file states it and proves nothing.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k]

/-- Statement 16.5.6, Statement O in transcendence degree `d` in the big field `Ω = κ((t^ℝ))`: let `(l, U)` be a state with `trdeg_k l = d`, `ψ ∈ l[Y]` non-zero, `j ≥ 1`, `q = p^j`, and `(a, j)` a minimal power approximation of `U` over `l` at radius `δ = dist(U, l)`. Assume that `l` has LM, that some `c_0 ∈ l` has `|U - c_0| ∉ |l^×|`, and that `RC(l', U', ψ')` holds for every state `(l', U')` of transcendence degree `d` and every non-zero `ψ' ∈ l'[Y]` with `p pot(l', U', ψ') ≤ pot(l, U, ψ)`. Then for every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there are a resolving chart `C` for `(l, U, ψ; A, Ψ)` and a monomial `β` of `C` with `|β| < δ^q` and `(U^q - a) / β ∈ R_C`. -/
def StatementOIn (κ : Type u) [Field κ] [Algebra k κ] (p d : ℕ) : Prop :=
  ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U →
    Algebra.trdeg k l = d → ∀ ψ : Polynomial l, ψ ≠ 0 →
      ∀ (a : HahnSeries ℝ κ) (j : ℕ), 1 ≤ j →
        IsMinimalPowerApproximation p l U (distance l U) a j → HasLM l →
        (∃ c₀ ∈ l, absVal (U - c₀) ∉ valueSet l) →
        (∀ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ), IsState l' U' →
          Algebra.trdeg k l' = d → ∀ ψ' : Polynomial l', ψ' ≠ 0 →
            p * pot l' U' ψ' ≤ pot l U ψ → ResolvingChartsExist l' U' ψ') →
        ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
          ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
            ∃ (C : Chart k κ) (β : HahnSeries ℝ κ), IsResolvingChart l U ψ A Ψ C ∧
              IsMonomial C β ∧ absVal β < distance l U ^ p ^ j ∧
              (U ^ p ^ j - a) / β ∈ C.ring

/-- Statement 16.5.6, Statement O in transcendence degree `d` over the field `k`: `StatementOIn k κ p d` for every algebraically closed `κ ⊇ k` of infinite transcendence degree over `k`, the fields of Proposition 14.1.1. -/
def StatementO (p d : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → StatementOIn k κ p d

end Singularity.Monomialization

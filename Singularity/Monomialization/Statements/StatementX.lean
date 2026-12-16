/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Cases
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# Statement X

Statement 16.6.4 of Volume 10 of the handbook, the inside step: for a state `(l, U)` of transcendence degree `d`, a non-zero `ψ ∈ l[Y]` and a Krasner pair `(a, j)` for `(l, U)` in case W-in, under `LM_d(Ω)`, and for given data `h`, `A` and `Ψ` at `(l, U)`, there are a state `(l', U')` of transcendence degree `d` with `|U'| < 1` and a non-zero `ψ' ∈ l'[Y]` such that (i) the potential drops by the factor `p`, and (ii) resolving charts small for suitable data at `(l', U', ψ')` give resolving charts small for the given data at `(l, U, ψ)`. In particular, if `RC` holds for every state of transcendence degree `d` with smaller potential, then `RC(l, U, ψ)` holds. It is an open statement: the book does not prove it, and lists after it the claims that a proof still needs.

## Main definitions

* `StatementXIn k κ p d`: Statement X in transcendence degree `d` in the big field `Ω = κ((t^ℝ))`.
* `StatementX k p d`: Statement X in transcendence degree `d` over `k`, in every big field `Ω = κ((t^ℝ))` of Proposition 14.1.1.

## Choices

As for `StatementT`, the statement over `k` asks for every big field. The book takes `k` perfect of characteristic `p`; here `p` is a parameter, and a theorem that uses `StatementX k p d` assumes `CharP k p` and that `k` is perfect separately. The condition `j ≥ 1` is part of `IsCaseWIn`. The data `h`, `A` and `Ψ` are quantified before the new state `(l', U', ψ')`: the construction of `l'` uses a chart of `l` chosen for `A` and `Ψ`, so a single new state for all data is more than the proof gives. The measure induction, Theorem 17.3.2, only applies its induction hypothesis to the new state, which holds for every state of smaller measure, so this order is enough there. The consequence for `RC` follows from (ii) and is not part of the definition.

## What is not proved

Statement X is open. This file states it and proves nothing.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k]

/-- Statement 16.6.4, Statement X in transcendence degree `d` in the big field `Ω = κ((t^ℝ))`: let `(l, U)` be a state with `trdeg_k l = d`, `ψ ∈ l[Y]` non-zero, and `(a, j)` a Krasner pair for `(l, U)` in case W-in, with `j ≥ 1` and `q = p^j`. Assume `LM_d(Ω)`. Then for every `h ∈ l[Y]` small integral at `U`, every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there are a state `(l', U')` with `trdeg_k l' = d` and `|U'| < 1` and a non-zero `ψ' ∈ l'[Y]` such that (i) `p pot(l', U', ψ') ≤ pot(l, U, ψ)`, and (ii) there are `h' ∈ l'[Y]` small integral at `U'`, an affine model `A'` of `l'` and a finite `Ψ' ⊆ l'^×` such that, if a resolving chart for `(l', U', ψ'; A', Ψ')` small for `h'` exists, then a resolving chart for `(l, U, ψ; A, Ψ)` small for `h` exists. -/
def StatementXIn (κ : Type u) [Field κ] [Algebra k κ] (p d : ℕ) : Prop :=
  ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U →
    Algebra.trdeg k l = d → ∀ ψ : Polynomial l, ψ ≠ 0 →
      ∀ (a : HahnSeries ℝ κ) (j : ℕ), IsKrasnerPair p l U a j → IsCaseWIn l U a j →
        LMInDim k κ d →
        ∀ h : Polynomial l, IsSmallIntegral l U h →
          ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
            ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
              ∃ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ)
                  (ψ' : Polynomial l'),
                IsState l' U' ∧ Algebra.trdeg k l' = d ∧ absVal U' < 1 ∧ ψ' ≠ 0 ∧
                p * pot l' U' ψ' ≤ pot l U ψ ∧
                ∃ (h' : Polynomial l') (A' : Subalgebra k (HahnSeries ℝ κ))
                    (Ψ' : Finset (HahnSeries ℝ κ)),
                  IsSmallIntegral l' U' h' ∧ IsAffineModelIn l' A' ∧ (∀ f ∈ Ψ', f ∈ l' ∧ f ≠ 0) ∧
                  ((∃ C' : Chart k κ, IsResolvingChart l' U' ψ' A' Ψ' C' ∧
                      IsSmallFor C' (Polynomial.aeval U' h')) →
                    ∃ C : Chart k κ, IsResolvingChart l U ψ A Ψ C ∧
                      IsSmallFor C (Polynomial.aeval U h))

/-- Statement 16.6.4, Statement X in transcendence degree `d` over the field `k`: `StatementXIn k κ p d` for every algebraically closed `κ ⊇ k` of infinite transcendence degree over `k`, the fields of Proposition 14.1.1. -/
def StatementX (p d : ℕ) : Prop :=
  ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → StatementXIn k κ p d

end Singularity.Monomialization

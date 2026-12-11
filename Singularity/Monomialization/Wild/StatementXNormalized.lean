/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.LocalMonomialization
import Singularity.Monomialization.Statements.StatementX

/-!
# Statement X in the normalized form

Item W12 of Statement M splits the proof of Statement X (Statement 16.6.4 of Volume 10 of the
handbook) at the normalization `T = (U - c) / b` of the first claim after Statement 16.6.4
(`Wild/Normalize.lean`). The inside part, from `(F, T)` down to a new state `(l', U')`, is the
proposition `NormalizedInsideStep`. The outside part derives Statement X from it, with Lemma
15.5.2 for the passage from `F = l(a)` to `l` and Lemma 15.5.1 for smallness.

## Main definitions

* `NormalizedInsideStep k κ p d`: the inside step for a normalized state. Let `F` be a function
  field in `Ω` of transcendence degree `d` with `LM_d(Ω)`, and `T` transcendental over `F` with
  `|T| = 1`, such that `F(T)` has the rational rank and the residue transcendence degree of `F`.
  Let `a' ∈ F` with `|a'| ≤ 1`, `j ≥ 1`, `q = p^j` and `0 < ω ≤ 1`, with `|T^q - a'| < ω^2`,
  `|a' - g^p| ≥ ω` for every `g ∈ F`, and the root separation of the normalized state. Then for
  every non-zero `ψ ∈ F[Y]`, every affine model `A` of `F` containing `a'` and the coefficients of
  `ψ`, and every finite `Ψ ⊆ F^×`, there is a state `(l', U')` of transcendence degree `d` with
  `|U'| < 1` and a non-zero `ψ' ∈ l'[Y]` with `p pot(l', U', ψ')` at most the number of zeros
  `τ` of `ψ` with `|τ - T|^q ≤ |T^q - a'|`, and data `h'`, `A'` and `Ψ'` at `(l', U', ψ')` such
  that a resolving chart small for them gives a resolving chart for `(F, T, ψ; A, Ψ)` in which
  `T^q - a'` is a monomial.

## Choices

The hypotheses are the conclusions of `IsKrasnerPair.exists_normalized` for `F = l(a)`,
together with the facts on `F` and `F(T)` that come from the state `(l, U)`. The constant `ω` is
`(δ / |b|)^q` there, with `δ = dist(U, l)`. The model `A` is asked to contain `a'` and the
coefficients of `ψ`, which the outside part arranges. Smallness is not asked at `(F, T)`: the
outside part gets it at `(l, U)` from Lemma 15.5.1.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

/-- **The inside step for a normalized state** (item W12 of Statement M, the part of Statement
16.6.4 below the normalization). For `F` a function field in `Ω` of transcendence degree `d`
with `LM_d(Ω)`, `T` transcendental over `F` with `|T| = 1` and with `F(T)` of the rational rank
and residue transcendence degree of `F`, and `a' ∈ F`, `j ≥ 1` and `0 < ω ≤ 1` with
`|a'| ≤ 1`, `|T^q - a'| < ω^2`, `|a' - g^p| ≥ ω` for `g ∈ F` and the root separation, where
`q = p^j`: for every non-zero `ψ ∈ F[Y]`, every affine model `A` of `F` containing `a'` and the
coefficients of `ψ` and every finite `Ψ ⊆ F^×` there are a state `(l', U')` of transcendence
degree `d` with `|U'| < 1`, a non-zero `ψ' ∈ l'[Y]` whose potential times `p` is at most the
number of zeros `τ` of `ψ` with `|τ - T|^q ≤ |T^q - a'|`, and data `h'`, `A'`, `Ψ'` at
`(l', U', ψ')` such that a resolving chart small for them gives a resolving chart for
`(F, T, ψ; A, Ψ)` in which `T^q - a'` is a monomial. -/
def NormalizedInsideStep (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]
    (p d : ℕ) : Prop :=
  ∀ (F : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ),
    IsFunctionFieldIn F → Algebra.trdeg k F = d → LMInDim k κ d →
    Transcendental F T → ratRank (adjoinOne F T) = ratRank F →
    residueTrdeg (adjoinOne F T) = residueTrdeg F → absVal T = 1 →
    ∀ (a' : HahnSeries ℝ κ) (j : ℕ) (ω : ℝ≥0), 1 ≤ j → a' ∈ F → absVal a' ≤ 1 → 0 < ω →
      ω ≤ 1 → absVal (T ^ p ^ j - a') < ω ^ 2 →
      (∀ g ∈ F, ω ≤ absVal (a' - g ^ p)) →
      (∀ P : Polynomial F, P ≠ 0 → P.natDegree < p ^ j →
        ∀ τ ∈ (P.map (algebraMap F (HahnSeries ℝ κ))).roots,
          absVal (T ^ p ^ j - a') < absVal (T - τ) ^ p ^ j) →
      ∀ ψ : Polynomial F, ψ ≠ 0 →
      ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn F A → a' ∈ A →
        (∀ n, ((ψ.coeff n : F) : HahnSeries ℝ κ) ∈ A) →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ F ∧ f ≠ 0) →
        ∃ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ)
            (ψ' : Polynomial l'),
          IsState l' U' ∧ Algebra.trdeg k l' = d ∧ absVal U' < 1 ∧ ψ' ≠ 0 ∧
          p * pot l' U' ψ' ≤ Multiset.card (((ψ.map (algebraMap F (HahnSeries ℝ κ))).roots).filter
            fun τ => absVal (τ - T) ^ p ^ j ≤ absVal (T ^ p ^ j - a')) ∧
          ∃ (h' : Polynomial l') (A' : Subalgebra k (HahnSeries ℝ κ))
              (Ψ' : Finset (HahnSeries ℝ κ)),
            IsSmallIntegral l' U' h' ∧ IsAffineModelIn l' A' ∧ (∀ f ∈ Ψ', f ∈ l' ∧ f ≠ 0) ∧
            ((∃ C' : Chart k κ, IsResolvingChart l' U' ψ' A' Ψ' C' ∧
                IsSmallFor C' (aeval U' h')) →
              ∃ C : Chart k κ, IsResolvingChart F T ψ A Ψ C ∧ IsMonomial C (T ^ p ^ j - a'))

end Singularity.Monomialization

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Induction.State
import Singularity.Monomialization.OneVariable.Measure
import Singularity.Monomialization.OneVariable.Witness

/-!
# Krasner pairs and the three cases

Definitions 15.4.1 to 15.4.3 of Volume 10 of the handbook. An isolated simple root `a` of a polynomial at radius `ρ` is a simple root at distance at least `ρ` from the other roots. A Krasner pair `(a, j)` for a state `(l, U)` with distance `δ > 0` is an element `a` separable algebraic over `l`, whose minimal polynomial stays irreducible over `l^h`, isolated at radius `δ^q`, which is a minimal power approximation of `U` over `l(a)` at radius `δ`, and which lies in `l^h(τ')` for every `τ'` algebraic over `l` closer to `U` than `δ`. A Krasner pair is in case T if `j = 0`, in case W-out if `j ≥ 1` and some `|U - c|`, `c ∈ l(a)`, is outside the value group of `l(a)`, and in case W-in otherwise.

The henselization `l^h` is `henselizationIn l` of `OneVariable/Measure.lean`, a subfield of `Ω` over `k` that contains `l`. Since `l ⊆ l^h`, the minimal polynomial of `a` over `l` is also its minimal polynomial over `l^h` exactly when the two have the same degree, and (K1) is stated in this form. The field `l^h(τ')` is `adjoinOne (henselizationIn l) τ'`. The characteristic `p` of `k` is a parameter `p : ℕ`, as in `OneVariable/Witness.lean`.

## Main definitions

* `IsIsolatedSimpleRoot f a ρ`: Definition 15.4.1, `a` is an isolated simple root of `f ∈ Ω[Y]` at radius `ρ`.
* `IsKrasnerPair p l U a j`: Definition 15.4.2, `(a, j)` is a Krasner pair for the state `(l, U)`.
* `IsCaseT`, `IsCaseWOut` and `IsCaseWIn`: Definition 15.4.3, the three cases of a Krasner pair.

## Main results

* `IsKrasnerPair.absVal_sub_lt`: for a Krasner pair `(a, 0)`, `|U - a| < δ`.

## Choices

The factorization `f(a + X) = f'(a) X ∏ (1 + X / (a - a'))` and the Hasse bounds `|f^[i](a)| ρ^(i - 1) ≤ |f'(a)|` that Definition 15.4.1 derives for an isolated simple root are proved in `OneVariable/Descent.lean`, which uses them (`IsIsolatedSimpleRoot.taylor_eq`, `IsIsolatedSimpleRoot.absVal_hasseDeriv_mul_pow_le`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Definition 15.4.1, `a` is an isolated simple root of `f ∈ Ω[Y]` at radius `ρ > 0`: `f ≠ 0`, `f(a) = 0`, `f'(a) ≠ 0` and `|a' - a| ≥ ρ` for every other root `a'` of `f`. -/
def IsIsolatedSimpleRoot (f : Polynomial (HahnSeries ℝ κ)) (a : HahnSeries ℝ κ) (ρ : ℝ≥0) :
    Prop :=
  0 < ρ ∧ f ≠ 0 ∧ f.IsRoot a ∧ f.derivative.eval a ≠ 0 ∧
    ∀ a' ∈ f.roots, a' ≠ a → ρ ≤ Charts.absVal (a' - a)

/-- Definition 15.4.2, a Krasner pair `(a, j)` for the state `(l, U)` with distance `δ > 0`, where `q = p^j` and `f` is the minimal polynomial of `a` over `l`: (K1) `a` is separable over `l` and `f` is also its minimal polynomial over `l^h`, that is, the minimal polynomial over `l^h` has the degree of `f`; (K2) `a` is an isolated simple root of `f` at radius `δ^q`; (K3) `(a, j)` is a minimal power approximation of `U` over `l(a)` at radius `δ`; (K4) `a ∈ l^h(τ')` for every `τ' ∈ Ω` algebraic over `l` with `|U - τ'| < δ`. -/
structure IsKrasnerPair (p : ℕ) (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (a : HahnSeries ℝ κ) (j : ℕ) : Prop where
  isState : IsState l U
  distance_pos : 0 < distance l U
  isSeparable : IsSeparable l a
  natDegree_minpoly_henselizationIn :
    (minpoly (henselizationIn l) a).natDegree = (minpoly l a).natDegree
  isIsolatedSimpleRoot : IsIsolatedSimpleRoot ((minpoly l a).map
      (algebraMap l (HahnSeries ℝ κ))) a (distance l U ^ p ^ j)
  isMinimalPowerApproximation : IsMinimalPowerApproximation p (adjoinOne l a) U (distance l U) a j
  mem_adjoin : ∀ τ : HahnSeries ℝ κ, IsAlgebraic l τ → Charts.absVal (U - τ) < distance l U →
    a ∈ adjoinOne (henselizationIn l) τ

/-- For a Krasner pair `(a, 0)` of `(l, U)`, condition (K3) reads `|U - a| < δ`. -/
theorem IsKrasnerPair.absVal_sub_lt {p : ℕ} {l : IntermediateField k (HahnSeries ℝ κ)}
    {U a : HahnSeries ℝ κ} (hK : IsKrasnerPair p l U a 0) :
    Charts.absVal (U - a) < distance l U := by
  simpa using hK.isMinimalPowerApproximation.2.1.2

/-- Definition 15.4.3, a Krasner pair `(a, j)` is in case T if `j = 0`. -/
def IsCaseT (j : ℕ) : Prop :=
  j = 0

/-- Definition 15.4.3, the Krasner pair `(a, j)` for `(l, U)` is in case W-out: `j ≥ 1` and some `c ∈ l(a)` has `|U - c| ∉ |l(a)^×|`. -/
def IsCaseWOut (l : IntermediateField k (HahnSeries ℝ κ)) (U a : HahnSeries ℝ κ) (j : ℕ) : Prop :=
  1 ≤ j ∧ ∃ c ∈ adjoinOne l a, Charts.absVal (U - c) ∉ valueSet (adjoinOne l a)

/-- Definition 15.4.3, the Krasner pair `(a, j)` for `(l, U)` is in case W-in: `j ≥ 1` and `|U - c| ∈ |l(a)^×|` for every `c ∈ l(a)`. -/
def IsCaseWIn (l : IntermediateField k (HahnSeries ℝ κ)) (U a : HahnSeries ℝ κ) (j : ℕ) : Prop :=
  1 ≤ j ∧ ∀ c ∈ adjoinOne l a, Charts.absVal (U - c) ∈ valueSet (adjoinOne l a)

end Singularity.Monomialization

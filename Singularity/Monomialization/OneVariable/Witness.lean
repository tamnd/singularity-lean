/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting

/-!
# Open disc witnesses and power approximants

Definitions 15.3.1 to 15.3.3 of Volume 10 of the handbook, for a subfield `E` of `Ω` and an element `U ∈ Ω`; `(E, U)` need not be a state. An open disc witness is a monic polynomial over `E` all of whose roots lie in the open disc of radius `dist(U, E)` around `U`. A level `j` approximant of `U` at radius `ρ` approximates the Frobenius power `U^q`, `q = p^j`, better than `ρ^q`, and a minimal power approximation is one of least level.

The characteristic `p` of `k` is a parameter `p : ℕ` of the definitions; the book takes `k` perfect of characteristic `p`, and a statement that uses these definitions assumes this separately. The book omits "at radius `ρ`" when `ρ = dist(U, E)`; here the radius is always given, and `distance E U` is that default.

## Main definitions

* `IsOpenDiscWitness E U g`: Definition 15.3.1, `g` is an open disc witness for `U` over `E`, of degree `g.natDegree`.
* `IsPowerApproximant p E U ρ j a`: Definition 15.3.2, `a` is a level `j` approximant of `U` over `E` at radius `ρ`.
* `IsMinimalPowerApproximation p E U ρ a j`: Definition 15.3.3, `(a, j)` is a minimal power approximation of `U` over `E` at radius `ρ`.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Definition 15.3.1, an open disc witness for `U` over `E`: with `ρ = dist(U, E) > 0`, a monic `g ∈ E[Y]` of degree `m ≥ 1` all of whose roots in `Ω` lie in the open disc `D^-(U, ρ)`. Its degree is `g.natDegree`. -/
def IsOpenDiscWitness (E : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (g : Polynomial E) : Prop :=
  0 < distance E U ∧ g.Monic ∧ 1 ≤ g.natDegree ∧
    ∀ τ ∈ (g.map (algebraMap E (HahnSeries ℝ κ))).roots, absVal (U - τ) < distance E U

/-- Definition 15.3.2, a level `j` approximant of `U` over `E` at radius `ρ`: an element `a ∈ E` with `|U^q - a| < ρ^q`, where `q = p^j`. -/
def IsPowerApproximant (p : ℕ) (E : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (ρ : ℝ≥0) (j : ℕ) (a : HahnSeries ℝ κ) : Prop :=
  a ∈ E ∧ absVal (U ^ p ^ j - a) < ρ ^ p ^ j

/-- Definition 15.3.3, a minimal power approximation of `U` over `E` at radius `ρ > 0`: a pair `(a, j)` with `a` a level `j` approximant of `U` over `E` at radius `ρ`, such that no level `i` approximant at radius `ρ` exists in `E` for any `i < j`. -/
def IsMinimalPowerApproximation (p : ℕ) (E : IntermediateField k (HahnSeries ℝ κ))
    (U : HahnSeries ℝ κ) (ρ : ℝ≥0) (a : HahnSeries ℝ κ) (j : ℕ) : Prop :=
  0 < ρ ∧ IsPowerApproximant p E U ρ j a ∧ ∀ i < j, ∀ c, ¬ IsPowerApproximant p E U ρ i c

end Singularity.Monomialization

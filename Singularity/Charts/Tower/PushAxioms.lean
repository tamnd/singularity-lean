/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Defs
import Singularity.Charts.Letter.PushClauses

/-!
# The pushed-action axioms

The tower is built from a Henselian point action `Θ` with `e` parameters, its inverse `Θi`, and,
for each isometric family `FF t`, a twist system given by a coefficient family `c t`. This file
packages these data and the pushed-action clauses they satisfy, and relates the twist
polynomials to the evaluation `addSysEval` of the tower.

## Main definitions

* `Tower.PushAxioms p K a FF`: the pushed-action data and clauses for the families `FF`.

## Main results

* `Tower.eval_twistPoly`: the value of a twist polynomial at `(y on inl, x on inr)` is
  `addSysEval` of the one-variable `p`-polynomials `∑_d c i j d X ^ (p ^ d)` at `(x, y)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

namespace Tower

open Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The twist polynomials evaluated at `y` on the `inl` block and `x` on the `inr` block are
`addSysEval` of the one-variable `p`-polynomials `∑_d c i j d X ^ (p ^ d)` at `(x, y)`. -/
theorem eval_twistPoly (p : ℕ) {e D : ℕ}
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ) (x y : Fin e → HahnSeries ℝ κ)
    (i : Fin e) :
    MvPolynomial.eval (Sum.elim y x) (twistPoly p c i) =
      addSysEval (fun i j => ∑ d, Polynomial.C (c i j d) * Polynomial.X ^ p ^ (d : ℕ)) x y i := by
  simp [twistPoly, addSysEval, Fintype.sum_sum_type, Polynomial.eval_finsetSum,
    Finset.sum_add_distrib, add_comm]

/-- The pushed-action data for the isometric families `FF t`: a Henselian point action `Θ`
with `e ≥ 1` parameters and its inverse `Θi`, both keeping the graded data and near-Lipschitz,
`Θ` additive up to nearness, moving every point over `k` to a point not near it for some
parameter of the closed unit polydisc, and commuting up to nearness with the moves of every
graded trivial family; and, for each `t`, a bounded top-normalized coefficient family `c t` of
`p`-degree at most `D` on whose small zero locus `Θ` conjugates the moves of `FF t`. -/
structure PushAxioms (p : ℕ) (K : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) {n : ℕ} (FF : Fin n → Bridge.IsometricFamily K a) where
  /-- The number of parameters. -/
  e : ℕ
  /-- The pushed action. -/
  Θ : HenselianPointAction K e
  /-- Its inverse. -/
  Θi : HenselianPointAction K e
  e_pos : 1 ≤ e
  gr : PreservesSameGraded Θ ∧ PreservesSameGraded Θi
  inv : IsInverseAction Θ Θi
  cont : IsNearLipschitz Θ ∧ IsNearLipschitz Θi
  add : IsNearAdditive Θ
  notNull : ∀ P : K →ₐ[k] HahnSeries ℝ κ, IsPt P → ∃ s : Fin e → HahnSeries ℝ κ,
    (∀ i, absVal (s i) ≤ 1) ∧ ¬ Charts.IsNear K (P : K →+* HahnSeries ℝ κ) (Θ.act P s)
  comm : ∀ t, (FF t).IsGradedTrivial → CommutesWithMovesUpToNear (FF t) Θ
  /-- The top `p`-degree of the twist systems. -/
  D : ℕ
  /-- The twist coefficients: `c t i j d` multiplies `X_j ^ (p ^ d)` in the `i`-th twist
  polynomial of the family `t`. -/
  c : Fin n → Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ
  ψ_bound : ∀ t, IsLetterCharacterBound K a D (c t)
  ψ_conj : ∀ t, ConjugatesMovesOnZeroLocus p (FF t) Θ (c t)

end

end Tower

end Singularity.Charts

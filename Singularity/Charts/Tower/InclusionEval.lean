/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.StableTorus
import Singularity.Charts.Proof.BallPoint

/-!
# Evaluations of a henselized chart ring over the inclusion

An evaluation of `H(C, a)` over the inclusion of the base, at the parameters of the closed polydisc of radius `ρ`: at each such parameter it is a ball point of `H(C, a)` with bound `0` that fixes the entries of `a`. Only the inclusion is evaluated, so the record keeps no point argument, and its radius is a parameter, so a smaller radius needs no new data.

## Main definitions

* `Tower.InclusionEval K C a e ρ`: an evaluation of `H(C, a)` at the parameters `|s| ≤ ρ`.
* `Tower.InclusionEval.mono`: the same evaluation at a smaller radius.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

namespace Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- An evaluation of the henselized chart ring `H(C, a)` over the inclusion of the base, at the parameters `s` of the closed polydisc of radius `ρ`: at each such `s` it is a ball point of `H(C, a)` with bound `0` that fixes the entries of `a`. The record is meant for a chart with non-zero coordinates (regular local charts have `z_ne_zero`): at a zero coordinate the ball point condition asks for a move below `0`, so no evaluation exists there. The subfield `K` is the field whose chart `C` is. -/
structure InclusionEval (K : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) (e : ℕ) (ρ : ℝ≥0) where
  /-- The evaluation at a parameter. -/
  eval : (Fin e → HahnSeries ℝ κ) → (chartHenselSubring C a →+* HahnSeries ℝ κ)
  /-- On the closed polydisc of radius `ρ` the evaluation is a ball point of `H(C, a)`. -/
  ballPoint : ∀ s, (∀ i, absVal (s i) ≤ ρ) →
    IsBallPoint k (chartHenselSubring C a) C.z 0 (eval s)
  /-- On the closed polydisc of radius `ρ` the evaluation fixes the entries of `a`. -/
  eval_a : ∀ s, (∀ i, absVal (s i) ≤ ρ) → ∀ i (h : a i ∈ chartHenselSubring C a),
    eval s ⟨a i, h⟩ = a i

/-- The evaluation `E` at a smaller radius `ρ' ≤ ρ`. -/
def InclusionEval.mono {K : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {e : ℕ} {ρ ρ' : ℝ≥0} (E : InclusionEval K C a e ρ)
    (h : ρ' ≤ ρ) : InclusionEval K C a e ρ' where
  eval := E.eval
  ballPoint s hs := E.ballPoint s fun i => (hs i).trans h
  eval_a s hs := E.eval_a s fun i => (hs i).trans h

end Tower

end Singularity.Charts

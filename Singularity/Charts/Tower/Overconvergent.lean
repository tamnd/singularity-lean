/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.LiftInputs
import Singularity.Charts.Proof.OverconvergentEval

/-!
# Overconvergent evaluation

This file proves the statement `HenselFun.OverconvergentEvaluation κ` used by the lift of a
Henselian point action, from `HenselFun.IsHenselFun.overconvergent`.

## Main results

* `HenselFun.overconvergentEvaluation`: overconvergent evaluation of Henselian functions on the
  closed unit polydisc.

This is item O3 of block B2 of route R1 for Statement C (issue #1435).
-/

universe u

namespace Singularity.Charts

namespace HenselFun

variable {κ : Type u} [Field κ]

variable (κ) in
/-- **Overconvergent evaluation**: a Henselian function with value below `|ϖ|` at a Gauss point
is `P ϖ` times a Henselian function with residue `0` in the variables scaled by `P ν`, on the
isometric points of the closed polydisc, for every `ν` with `|ν|` close enough to `1`. -/
theorem overconvergentEvaluation : OverconvergentEvaluation κ := by
  intro k _ _ L e f hf P₀ hP₀ s₀ hs₀ θ hθ ϖ hϖ hL
  exact IsHenselFun.overconvergent hf hP₀ hs₀ hθ hϖ hL

end HenselFun

end Singularity.Charts

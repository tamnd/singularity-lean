/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.GoodCoordinate
import Singularity.Flows.Proof.Action.ActionAssembly
import Singularity.Flows.Proof.Action.CanonicalAction
import Singularity.Flows.Proof.Action.CurveFlow
import Singularity.Flows.Proof.Action.ResidueConstant
import Singularity.Flows.Proof.Action.RestrictedLift
import Singularity.Flows.Proof.Action.SmallLift
import Singularity.Flows.Proof.Action.SmallSet

/-!
# Frames that are not wound, from the action at a level

This file reduces part of item F41 of the plan for Statement F (issue #1434),
`Singularity.Model.FlowOfNotWoundNoGood`, to two open hypotheses about the curve setting of a level
(`Singularity.Arc.CurveSetting.ofLevel`).

## The two hypotheses

* `Singularity.Model.SmallLiftsAtLevel`: at the curve setting of every level, lifts that are small
  on the base are small on the unit ball (`Singularity.Arc.CurveSetting.SmallLiftsAreSmallOnBall`).
* `Singularity.Model.ApproxAtLevel`: the approximation condition of `ofLevel`. If `η(h)` is within
  `s` of `Z^(p^e)` for some `Z` in the closed small field of the level, then it is within `s` of
  `η(a)^(p^e)` for some `a ∈ K`.

Both keep the whole context of `FlowOfNotWoundNoGood`. The other arguments of `ofLevel` are proved:
the Gauss points and the extension of isometries come from the hull setting of the level, the
residue constants from the tangent setting and the frame, and the lift of an action of the additive
group is the canonical lift of the frame, which is not wound.

## The proof

The action at frame settings gives a lift `D` and a scale `λ`. With them, the curve setting of the
level has the moved bound on the arc of every restricted series lift
(`Singularity.Arc.exists_liftArcMovedLe_ofLevel`). Restricted series lifts exist, and the first
hypothesis makes such a lift not uniformly small on `η(K)`
(`Singularity.Arc.CurveSetting.liftNotUniformlySmall_of_smallLiftsAreSmallOnBall`). A curve setting
with such a lift gives a separating flow (`Singularity.Arc.hasSeparatingFlow_of_curveSetting`).

## Main results

* `Singularity.Model.flowOfNotWoundNoGood_of_action`: the two hypotheses give
  `Singularity.Model.FlowOfNotWoundNoGood`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Model

open Hull Polydisc

variable (k : Type u) [Field k] (p : ℕ)

/-- **Small lifts at a level** (open). In the context of `FlowOfNotWoundNoGood`, the curve setting
of the level satisfies `Singularity.Arc.CurveSetting.SmallLiftsAreSmallOnBall`, for every choice of
the arguments of `Singularity.Arc.CurveSetting.ofLevel`.

In the source proof (see the Source section of this file) this is the statement that null arcs have
constant residue (`Singularity.Arc.NullArcsHaveConstantResidue`). It is the field `nullArcs` of the
approximating subring with a curve (`Singularity.Arc.FrameSetting.ApproxSubringWithCurve`), which on
the branch where the frame is not wound is the whole frame algebra. It is to be proved by step b3
of item F41, from the point data at a level (PointDataAtLevel, steps R1 to R8). -/
def SmallLiftsAtLevel [Fact p.Prime] : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P)
      (hη : ∀ g, w (η g) = v g) (κ : QuotientKind) (Y : LevelData p w η t j hj κ)
      (F : OrthonormalFlagFrame Y.T.toTangentSetting),
      Y.T.toTangentSetting.OrthonormalPreserved → ¬ HasGoodCoordinate k v → ¬ F.IsWound →
        ∀ (happrox : ∀ (h : K) (e : ℕ) (Z : P), Z ∈ Y.T.KK → ∀ s : ℝ≥0,
            w (η h - Z ^ p ^ e) < s → ∃ a : K, w (η (h - a ^ p ^ e)) < s)
          (hgauss : Arc.HasGaussPoints (k := k) w (Y.T.KK : Set P))
          (hext : Arc.ExtendsIsometries k w Y.T.KK)
          (hconst : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ Y.T.K', w (η g ^ p ^ e - c) < w (η g) ^ p ^ e)
          (D : ℕ → Y.T.adjoinClosureSubring → Y.T.adjoinClosureSubring)
          (hga : Arc.IsLiftOfGaAction w Y.T.K' Y.T.adjoinClosureSubring D),
          (Arc.CurveSetting.ofLevel hη Y F happrox hgauss hext hconst D
            hga).SmallLiftsAreSmallOnBall

/-- **The approximation condition at a level** (open). In the context of `FlowOfNotWoundNoGood`,
if `η(h)` is within `s` of `Z^(p^e)` for some `Z` in the closed small field of the level, then
`η(h)` is within `s` of `η(a)^(p^e)` for some `a ∈ K`. This is the argument `happrox` of
`Singularity.Arc.CurveSetting.ofLevel`.

In the source proof (see the Source section of this file) this is the consequence drawn from the
tensor norm field `tens` of the valued curve setting, through the full tensor norm. It is to be
proved by the tensor norm stack of the level, through
`Singularity.Model.LevelData.happrox_of_hasTensorNorm` (`Action/LevelApprox.lean`). -/
def ApproxAtLevel : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j ≤ n), StateFrame k p v t s → s ≤ j → s < n →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (κ : QuotientKind) (Y : LevelData p w η t j hj κ)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → ¬ HasGoodCoordinate k v → ¬ F.IsWound →
          ∀ (h : K) (e : ℕ) (Z : P), Z ∈ Y.T.KK → ∀ s : ℝ≥0, w (η h - Z ^ p ^ e) < s →
            ∃ a : K, w (η (h - a ^ p ^ e)) < s

variable {k p}

/-- **Frames that are not wound, from the action at a level.** Small lifts at the levels and the
approximation condition at the levels give `FlowOfNotWoundNoGood`. The canonical lift of the frame
builds the curve setting of the level. The action at frame settings gives a lift `D` and a scale,
and the curve setting rebuilt with them has the moved bound on the arc of every restricted series
lift. Such a lift exists, and it is not uniformly small on `η(K)` by the first hypothesis, so the
curve setting gives a separating flow. -/
theorem flowOfNotWoundNoGood_of_action (hA : ∀ _ : Fact p.Prime, SmallLiftsAtLevel k p)
    (hB : ApproxAtLevel k p) : FlowOfNotWoundNoGood k p := by
  intro _ K _ _ _ v n t s j hj hs hsj hsn P _ _ _ w η hη κ Y F hO hg hW
  have : Fact p.Prime := ⟨prime_of_charP_expChar K P⟩
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hs.isFunctionField
  have happrox := hB K v t s j hj hs hsj hsn P w η hη κ Y F hO hg hW
  have hgauss := Y.T.toTangentSetting.hasGaussPoints (k := k)
  have hext := Y.T.extendsIsometries
  have hconst := Y.T.toTangentSetting.exists_pow_sub_lt F
  obtain ⟨D, hga, lam, hlam, hne, hmv⟩ := Arc.exists_liftArcMovedLe_ofLevel hη Y F happrox
    hgauss hext hconst (Y.T.toTangentSetting.canonicalLift F hW)
    (Y.T.toTangentSetting.isLiftOfGaAction_canonicalLift F hW) hO hW
  set S := (Arc.CurveSetting.ofLevel hη Y F happrox hgauss hext hconst
    (Y.T.toTangentSetting.canonicalLift F hW)
    (Y.T.toTangentSetting.isLiftOfGaAction_canonicalLift F hW)).withLift D hga lam hlam hne
  obtain ⟨φ₀, hφ₀⟩ := S.exists_lift (Arc.existsRestrictedSeriesLift p)
  have hSL : S.SmallLiftsAreSmallOnBall :=
    hA inferInstance K v t s j hj hs hsj hsn P w η hη κ Y F hO hg hW happrox hgauss hext hconst
      D hga
  exact Arc.hasSeparatingFlow_of_curveSetting hs.isThick S hφ₀
    (Arc.CurveSetting.liftNotUniformlySmall_of_smallLiftsAreSmallOnBall hSL hφ₀) (hmv φ₀ hφ₀)

end Model

end Singularity

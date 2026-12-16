/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.CanonicalTransition
import Singularity.Flows.Proof.Action.LevelCurve
import Singularity.Flows.Proof.Action.PreArc
import Singularity.Flows.Proof.Action.TransportClosure

/-!
# The action of isometries from the action core

This file is a step of item F41 of the plan for Statement F (issue #1434). It assembles the action
core at frame settings (`Singularity.Arc.actionCoreAtFrameSettings`, a proof of
`Singularity.Arc.ActionCoreAtFrameSettings`) with the existence of transports
(`Singularity.Arc.GenericFrameSetting.existsTransport`). Neither result below takes a hypothesis
for the action core.

* At a frame setting. Let `S` be a curve setting built on a tangent setting `T` that preserves
  orthonormality, and let `F` be an orthonormal flag frame of `T` that is not wound. The action
  core gives a lift `D` and a scale `λ` with the residue transition at the generic frame setting
  of `T`. The curve setting `S` rebuilt with `D` and `λ` keeps that generic frame setting, which
  has transports, so isometries act on its points
  (`Singularity.Arc.exists_hasLiftedAct_of_frame`).
* At a level. For the curve setting of a level, the tangent setting of the level is such a
  tangent setting, so the curve setting of the level, rebuilt with some lift and some scale, has
  the moved bound on the arc of every restricted series lift
  (`Singularity.Arc.exists_liftArcMovedLe_ofLevel`).

## Main results

* `Singularity.Arc.exists_hasLiftedAct_of_frame`: the action of isometries on points at a frame
  setting.
* `Singularity.Arc.exists_liftArcMovedLe_ofLevel`: the moved bound at the curve setting of a
  level.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Arc

open Polydisc Hull Model

/-- **The action of isometries at a frame setting.** Let `S` be a curve setting built on a tangent
setting `T` that preserves orthonormality, whose field `P₀` lies in that of `S`, and let `F` be an
orthonormal flag frame of `T` that is not wound. Some lift `D` of an action of the additive group
and some nonzero scale `λ ∈ P₀` make isometries act on the points of the curve setting `S` rebuilt
with `D` and `λ`: by the action core at frame settings, the canonical lift and the canonical scale
of `F` serve. -/
theorem exists_hasLiftedAct_of_frame {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u}
    [Field K] [Algebra k K] {v : Valuation K ℝ≥0} (S : CurveSetting k p v) {n n' : ℕ} (T : TangentSetting p S.w S.η n n' S.j)
    (hK' : T.K' = S.K') (hA : (S.A : Set S.P) = T.adjoinClosure)
    (hu : ∀ i, (T.u i : S.P) = S.u i) (hT : T.OrthonormalPreserved) (hP₀ : T.P₀ ≤ S.P₀)
    (F : OrthonormalFlagFrame T) (hF : ¬ F.IsWound) :
    ∃ (D : ℕ → S.A → S.A) (hga : IsLiftOfGaAction S.w S.K' S.A D) (lam : S.P)
      (hlam : lam ∈ S.P₀) (hne : lam ≠ 0), (S.withLift D hga lam hlam hne).HasLiftedAct := by
  obtain ⟨D, lam, hga, hlam, hne, htr⟩ :=
    actionCoreAtFrameSettings (k := k) (p := p) (v := v) S T hK' hA hu hT hP₀ F hF
  set G := GenericFrameSetting.ofTangentSetting S T hK' hA hu hT
  exact ⟨D, hga, lam, hlam, hne, (G.withLift D hga lam hlam hne).hasLiftedAct
    (G.withLift D hga lam hlam hne).existsTransport
    ((G.residueTransitionAt_withLift).2 htr)⟩

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [Fact p.Prime] [ExpChar P p] {v : Valuation K ℝ≥0} {w : Valuation P ℝ≥0} {η : K →ₐ[k] P}
  {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : QuotientKind}

/-- **The moved bound at the curve setting of a level.** Let `Y` be level data whose tangent
setting preserves orthonormality, and let `F` be an orthonormal flag frame of that tangent setting
that is not wound. Some lift `D` of an action of the additive group and some nonzero scale
`λ ∈ P₀` have the following property: the curve setting of the level, rebuilt with `D` and `λ`,
has the moved bound on the arc of every restricted series lift for `D`. The lift `D₀` serves only
to build the curve setting of the level. -/
theorem exists_liftArcMovedLe_ofLevel [PerfectField k] (hη : ∀ g, w (η g) = v g)
    (Y : LevelData p w η t j hj κ)
    (F : OrthonormalFlagFrame Y.T.toTangentSetting)
    (happrox : ∀ (h : K) (e : ℕ) (Z : P), Z ∈ Y.T.KK → ∀ s : ℝ≥0, w (η h - Z ^ p ^ e) < s →
      ∃ a : K, w (η (h - a ^ p ^ e)) < s)
    (hgauss : HasGaussPoints (k := k) w (Y.T.KK : Set P))
    (hext : ExtendsIsometries k w Y.T.KK)
    (hconst : ∀ g : K, g ≠ 0 → ∃ e : ℕ, ∃ c ∈ Y.T.K', w (η g ^ p ^ e - c) < w (η g) ^ p ^ e)
    (D₀ : ℕ → Y.T.adjoinClosureSubring → Y.T.adjoinClosureSubring)
    (hga₀ : IsLiftOfGaAction w Y.T.K' Y.T.adjoinClosureSubring D₀)
    (hO : Y.T.OrthonormalPreserved) (hF : ¬ F.IsWound) :
    ∃ (D : ℕ → Y.T.adjoinClosureSubring → Y.T.adjoinClosureSubring)
      (hga : IsLiftOfGaAction w Y.T.K' Y.T.adjoinClosureSubring D) (lam : P)
      (hlam : lam ∈ Y.T.P₀) (hne : lam ≠ 0),
      ∀ (φ₀ : Y.T.adjoinClosureSubring →+* PowerSeries P)
        (hφ₀ : IsRestrictedSeriesLift w Y.T.K' Y.T.KK Y.T.adjoinClosureSubring D φ₀),
        ((CurveSetting.ofLevel hη Y F happrox hgauss hext hconst D₀ hga₀).withLift
          D hga lam hlam hne).LiftArcMovedLe hφ₀ := by
  obtain ⟨D, hga, lam, hlam, hne, hact⟩ :=
    exists_hasLiftedAct_of_frame (CurveSetting.ofLevel hη Y F happrox hgauss hext hconst
      D₀ hga₀) Y.T.toTangentSetting rfl rfl (fun _ => rfl) hO le_rfl F hF
  exact ⟨D, hga, lam, hlam, hne, fun _ hφ₀ =>
    CurveSetting.liftArcMovedLe_of_hasLiftedAct hφ₀ hact⟩

end Arc

end Singularity

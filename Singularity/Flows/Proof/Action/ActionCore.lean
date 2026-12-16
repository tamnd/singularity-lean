/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.FrameOfTangent
import Singularity.Flows.Proof.Frame.Reduced

/-!
# The action core at frame settings

This file is a step of item F41 of the plan for Statement F (issue #1434). It assembles the action
of isometries on the points of a curve from transports and the residue transition, and states the
action core at the frame settings of a level, which `Action/CanonicalTransition.lean` proves.

* Assembly. If a generic frame setting `G` of a curve setting `S` has transports
  (`Singularity.Arc.GenericFrameSetting.ExistsTransport`) and satisfies the residue transition at
  the lift and the scale of `S` (`Singularity.Arc.GenericFrameSetting.ResidueTransitionAt`), then
  isometries act on the points of the curve (`Singularity.Arc.CurveSetting.HasLiftedAct`), with
  the factor `0`: a transport agrees with `h ∘ x` on `η(K)`
  (`Singularity.Arc.GenericFrameSetting.hasLiftedAct`).
* The action core. For a curve setting `S` built on a tangent setting `T` that preserves
  orthonormality, and an orthonormal flag frame of `T` that is not wound, some lift of an action
  of the additive group and some nonzero scale in `P₀` satisfy the residue transition at the
  generic frame setting of `T` (`Singularity.Arc.ActionCoreAtFrameSettings`, proved as
  `Singularity.Arc.actionCoreAtFrameSettings` in `Action/CanonicalTransition.lean`). The consumer
  rebuilds the curve setting with this lift and this scale; the generic frame setting carries
  over, since none of its fields mention the lift or the scale.

## Main definitions

* `Singularity.Arc.ActionCoreAtFrameSettings`: the action core at frame settings.

## Main results

* `Singularity.Arc.GenericFrameSetting.hasLiftedAct`: the action of isometries on points from
  transports and the residue transition.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Arc

open Polydisc Hull

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v}

/-- **The action of isometries from transports.** If a generic frame setting `G` of `S` has
transports and satisfies the residue transition at the lift `S.D` and the scale `S.lam`, then
every isometry `h` of `P` fixing `η(K)` acts on the points of the curve. The transport `x'` of a
point `x` agrees with `h ∘ x` on `η(K)`, so the factor of the action is `0`. -/
theorem hasLiftedAct (G : GenericFrameSetting S) (hT : G.ExistsTransport)
    (hTr : G.ResidueTransitionAt S.D S.lam) : S.HasLiftedAct := by
  intro h hh t ht x hx hflow
  obtain ⟨τ, σ, hind, htr⟩ := hTr h hh
  obtain ⟨x', hx', hxx'⟩ := hT h hh τ σ hind x hx
  refine ⟨x', hx', ⟨0, zero_lt_one, fun g => ?_⟩, htr x x' t ht hx hx' hflow hxx'⟩
  rw [hxx'.2.1 g, sub_self, map_zero, zero_mul]

end GenericFrameSetting

/-- **The action core at frame settings.** Let `S` be a curve setting built on a
tangent setting `T`: `S` has the field `K'` and the `p`-basis of `T`, its ring is the closure of
`K'[η(K)]`, `T` preserves orthonormality, and the field `P₀` of `T` lies in that of `S`. For every
orthonormal flag frame `F` of `T` that is not wound, some lift `D` of an action of the additive
group and some nonzero scale `λ ∈ P₀` satisfy the residue transition at the generic frame setting of `T`
(`Singularity.Arc.GenericFrameSetting.ofTangentSetting`). The witnesses are the lift of the action
on the canonical curve of the frame and the pivot ratio `A_{l₀l₀} / A_{a₀a₀}` of its matrix
(`Singularity.Arc.actionCoreAtFrameSettings`). -/
def ActionCoreAtFrameSettings (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] {K : Type u}
    [Field K] [Algebra k K] (v : Valuation K ℝ≥0) : Prop :=
  ∀ (S : CurveSetting k p v) {n n' : ℕ} (T : TangentSetting p S.w S.η n n' S.j)
    (hK' : T.K' = S.K') (hA : (S.A : Set S.P) = T.adjoinClosure)
    (hu : ∀ i, (T.u i : S.P) = S.u i) (hT : T.OrthonormalPreserved), T.P₀ ≤ S.P₀ →
    ∀ F : OrthonormalFlagFrame T, ¬ F.IsWound →
      ∃ (D : ℕ → S.A → S.A) (lam : S.P), IsLiftOfGaAction S.w S.K' S.A D ∧ lam ∈ S.P₀ ∧
        lam ≠ 0 ∧
          (GenericFrameSetting.ofTangentSetting S T hK' hA hu hT).ResidueTransitionAt D lam

end Arc

end Singularity

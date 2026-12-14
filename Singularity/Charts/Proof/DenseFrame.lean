/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.SeparatingJacobian
import Singularity.Charts.Proof.SwapAssembly

/-!
# Dense frames

A Hensel frame `z''` for the axes `z` (`Charts.IsHenselFrame`) asks that every original axis lies in `E(z'')^h`. By `Charts.forall_mem_henselization_iff` this splits into density, every `z_i` a limit of elements of `E(z'')`, and a separating Jacobian of `z` over `E(z'')`. A *dense frame* is a Hensel frame with this clause written in the split form, and `Charts.DenseFrameResidual` is `Charts.HenselFrameResidual` with dense frames in place of Hensel frames.

The two residuals are equivalent (`Charts.henselFrameResidual_of_denseFrameResidual`, `Charts.denseFrameResidual_of_henselFrameResidual`): the dense form is not a weakening. It is meant for the density route, on which the work towards the residual targets density and the witness condition, while separability is checked on a Jacobian.

## Main definitions and results

* `Charts.IsDenseFrame`: a Hensel frame with `z_i ∈ E(z'')^h` replaced by density and a separating Jacobian.
* `Charts.isHenselFrame_iff_isDenseFrame`: a dense frame is the same as a Hensel frame.
* `Charts.DenseFrameResidual`: every hull independent `z` with a non-tight axis that is in neither case (C1) nor case (C2) has a dense frame.
* `Charts.henselFrameResidual_of_denseFrameResidual`, `Charts.denseFrameResidual_of_henselFrameResidual`: the two residuals are equivalent.
-/

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
variable {E : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- A dense frame `z''` for `z`: a Hensel frame (`Charts.IsHenselFrame`) in which the clause `z_i ∈ E(z'')^h` is replaced by density, every `z_i` a limit of elements of `E(z'')`, and a separating Jacobian of `z` over `E(z'')`. -/
structure IsDenseFrame (E : IntermediateField k (HahnSeries ℝ κ))
    (z z'' : Fin e → HahnSeries ℝ κ) : Prop where
  hullIndependent : IsHullIndependent E z''
  algHull_eq : algHull (adjoinTuple E z'') = algHull (adjoinTuple E z)
  H0 : ∀ i, IsNonTightAxis E z'' i ∨ IsWitnessZeroAxis E z'' i
  dense : ∀ i, z i ∈ limitClosure (adjoinTuple E z'')
  jacobian : HasSeparatingJacobian (adjoinTuple E z'') z
  frame_mem : ∀ i, z'' i ∈ henselization (adjoinTuple E z)

/-- A dense frame is a Hensel frame: density and a separating Jacobian put every `z_i` in `E(z'')^h` (`Charts.forall_mem_henselization_iff`). -/
theorem IsDenseFrame.isHenselFrame {z z'' : Fin e → HahnSeries ℝ κ} (h : IsDenseFrame E z z'') :
    IsHenselFrame E z z'' where
  hullIndependent := h.hullIndependent
  algHull_eq := h.algHull_eq
  H0 := h.H0
  sepH := forall_mem_henselization_iff.2 ⟨h.dense, h.jacobian⟩
  frame_mem := h.frame_mem

/-- A Hensel frame is a dense frame. -/
theorem IsHenselFrame.isDenseFrame {z z'' : Fin e → HahnSeries ℝ κ} (h : IsHenselFrame E z z'') :
    IsDenseFrame E z z'' where
  hullIndependent := h.hullIndependent
  algHull_eq := h.algHull_eq
  H0 := h.H0
  dense := (forall_mem_henselization_iff.1 h.sepH).1
  jacobian := (forall_mem_henselization_iff.1 h.sepH).2
  frame_mem := h.frame_mem

/-- Hensel frames and dense frames are the same. -/
theorem isHenselFrame_iff_isDenseFrame {z z'' : Fin e → HahnSeries ℝ κ} :
    IsHenselFrame E z z'' ↔ IsDenseFrame E z z'' :=
  ⟨IsHenselFrame.isDenseFrame, IsDenseFrame.isHenselFrame⟩

/-- **The dense residual.** Every hull independent `z` with a non-tight axis that is covered neither by a re-centring with the same henselization (case (C1)) nor by a single Krasner swap (case (C2), `Charts.SingleSwapData`) has a dense frame. This is an equivalent form of `Charts.HenselFrameResidual`, not a weakening, meant for the density route: what is left to prove is density and the witness condition, with separability checked on a Jacobian. -/
def DenseFrameResidual (E : IntermediateField k (HahnSeries ℝ κ)) : Prop :=
  ∀ {e : ℕ} (z : Fin e → HahnSeries ℝ κ), IsHullIndependent E z → (∃ m, IsNonTightAxis E z m) →
    (¬ ∃ z', IsRecentredOutput E z z' ∧ (∀ i, z i ∈ henselization (adjoinTuple E z')) ∧
      ∀ i, z' i ∈ henselization (adjoinTuple E z)) →
    (¬ ∃ z' n j a b ω, SingleSwapData E z z' n j a b ω) →
    ∃ z'', IsDenseFrame E z z''

/-- The dense residual gives the named residual `Charts.HenselFrameResidual`. -/
theorem henselFrameResidual_of_denseFrameResidual (h : DenseFrameResidual E) :
    HenselFrameResidual E := fun z hz hm h1 h2 =>
  let ⟨z'', hd⟩ := h z hz hm h1 h2
  ⟨z'', hd.isHenselFrame⟩

/-- The named residual `Charts.HenselFrameResidual` gives the dense residual. -/
theorem denseFrameResidual_of_henselFrameResidual (h : HenselFrameResidual E) :
    DenseFrameResidual E := fun z hz hm h1 h2 =>
  let ⟨z'', hf⟩ := h z hz hm h1 h2
  ⟨z'', hf.isDenseFrame⟩

end Singularity.Charts

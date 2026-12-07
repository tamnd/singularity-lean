/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Examples.NonCompact

/-!
# P8 is needed

This file formalizes Example 10.5.2 of Volume 10 of the handbook. Over the compact set `X = [0, 1]` the threshold data of Example 10.5.1 form a patching system. It satisfies P1 to P7, with `D = 2` in P3, but P8 fails at the point `0`, and no model sees a log function at every point of `L_∅`. So P8 cannot be dropped from the abstract patching theorem.

## Main definitions

* `Examples.ChartsNearFibres`: the statement of P8 for a patching system.
* `Examples.chartsSystem`: the patching system of Example 10.5.2.

## Main results

* `Examples.chartsSystem_hypotheses`: P8 is the only hypothesis that can fail.
* `Examples.not_chartsNearFibres`: P8 fails.
* `Examples.chartsNearFibres_needed`: Example 10.5.2.
-/

open Set

namespace Singularity

namespace Patching

namespace Examples

/-- P8 (charts near level fibres) for a patching system. -/
def ChartsNearFibres (G : PatchingSystem.{0, 0}) : Prop :=
  ∀ (w : G.L ∅) (f : G.L ∅ → ℝ), f ∈ G.Φ ∅ → ∃ s : G.M ∅, G.levelFibre w ⊆ interior (G.Vis s f)

instance compactSpace_thresholdData_Icc (S : Finset Var) :
    CompactSpace ((thresholdData (Icc (0 : ℝ) 1)).L S) :=
  inferInstanceAs (CompactSpace (ExL (Icc (0 : ℝ) 1) S))

/-- The patching system of Example 10.5.2: the threshold data over `[0, 1]`. -/
abbrev chartsSystem : PatchingSystem.{0, 0} :=
  (thresholdData (Icc (0 : ℝ) 1)).toSystem

/-- The system of Example 10.5.2 satisfies P1 to P7, with `D = 2` in P3: with P8 it would satisfy all the hypotheses. -/
theorem chartsSystem_hypotheses (h8 : ChartsNearFibres chartsSystem) :
    chartsSystem.Hypotheses 2 :=
  PatchingData.hypotheses_toSystem (thresholdData_hypotheses_of (fun _ hx => hx.1) h8)

/-- P8 fails for the system of Example 10.5.2, at the point `0`. -/
theorem not_chartsNearFibres : ¬ ChartsNearFibres chartsSystem := by
  intro h
  let w : ExL (Icc (0 : ℝ) 1) ∅ :=
    (⟨0, left_mem_Icc.mpr zero_le_one⟩, fun v => (Finset.notMem_empty _ v.2).elim)
  obtain ⟨s, hs⟩ := h w (fun _ => 0) (chartsSystem.zero_mem ∅)
  have hw : w ∈ chartsSystem.Vis s (fun _ => 0) := interior_subset (hs fun _ _ => rfl)
  exact absurd (show thr s ≤ 0 from hw) (not_le.mpr (thr_pos s))

/-- Example 10.5.2: P8 is needed. The system satisfies P1 to P7, with `D = 2` in P3, P8 fails, and no model sees the log function `0`, and so no log function, at every point of `L_∅`. -/
theorem chartsNearFibres_needed : ∃ G : PatchingSystem.{0, 0},
    (ChartsNearFibres G → G.Hypotheses 2) ∧ ¬ ChartsNearFibres G ∧
      ∃ lam ∈ G.Φ ∅, ∀ s : G.M ∅, G.Vis s lam ≠ univ :=
  ⟨chartsSystem, chartsSystem_hypotheses, not_chartsNearFibres, fun _ => 0, isExLog_zero,
    fun s => thresholdData_vis_ne_univ (fun _ hε => ⟨0, left_mem_Icc.mpr zero_le_one, hε⟩) s fun _ => 0⟩

end Examples

end Patching

end Singularity

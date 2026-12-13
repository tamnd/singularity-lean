/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GaussRelations

/-!
# The twist matrix carries the reduced relations on the Gauss residue

This file is part of item F41 of the plan for Statement F (issue #1434). It shows that the twist
matrix of the matrix of an orthonormal flag frame `F` carries the reduced relations of `F` on the
residue of the Gauss norm. The first step, here, writes the reduced relations as the members of
degree at most `N` of the reduction ideal, so that the carrying of the whole reduction ideal into
its extension (Lemma RS without a degree bound,
`Singularity.Arc.GenericFrameSetting.mem_map_reductionIdeal`) gives the carrying of the reduced
relations over a field (`Singularity.Wound.carries_inter_totalDegree_le`).

## Main results

* `Singularity.Hull.OrthonormalFlagFrame.reducedRelations_eq_inter_totalDegree`: the reduced
  relations are the members of degree at most `N` of the reduction ideal.
-/

open NNReal

noncomputable section

universe u

namespace Singularity

namespace Hull.OrthonormalFlagFrame

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n n' j : ℕ}
  {T : TangentSetting p w η n n' j}

/-- The reduced relations of a frame are the members of degree at most `N` of its reduction
ideal, by the span lemma (`Singularity.Hull.OrthonormalFlagFrame.mem_reductionIdeal_iff`). -/
theorem reducedRelations_eq_inter_totalDegree (F : OrthonormalFlagFrame T) :
    F.reducedRelations = {Gb | Gb ∈ F.reductionIdeal ∧ Gb.totalDegree ≤ F.N} := by
  ext Gb
  exact ⟨fun h => ⟨mem_reductionIdeal_iff.2 h.2, h.1⟩, fun h => ⟨h.2, mem_reductionIdeal_iff.1 h.1⟩⟩

end Hull.OrthonormalFlagFrame

end Singularity

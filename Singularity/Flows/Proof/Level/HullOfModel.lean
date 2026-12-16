/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.FibreEquiv
import Singularity.Flows.Proof.Level.FibreInvariant
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Level.Isometric.Hensel

/-!
# Hulls of a model

This file is item F20c of the plan for Statement F (issue #1434). It proves
`Singularity.Model.existsHullOfModel`: the proposition `Singularity.Model.ExistsHullOfModel` holds
for every field `k` and every `p`.

* The characteristic. Over a state frame the characteristic `p` of `K` is a prime, since a graded
  `p`-basis of a nontrivially valued field forces `p ≠ 0`
  (`Singularity.Model.IsGradedPBasis.ne_zero_char`).
* The hulls. The big extension is the large field itself and the base change is the model mapped
  to it (`Singularity.Model.PowerSeriesModel.isBaseChange_map`). For `0 < |π| < 1` the mapped model
  has fibre hull data (`Singularity.Model.PowerSeriesModel.exists_fibreHullData`), whose expansion
  is homogeneous and invariant over the state frame, so it is a polydisc hull lying over the shrunk
  fibre restriction (`Singularity.Model.PowerSeriesModel.FibreHullData.isFibreHull_toHull`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity

namespace Model

open Hull PowerSeriesModel

variable (k : Type u) [Field k] (p : ℕ)

/-- **Hulls of a model** (item F20c). The proposition `Singularity.Model.ExistsHullOfModel` holds:
over a large field, after passing to the large field itself as a big isometric extension and to
the model mapped to it, every `π` with `0 < |π| < 1` has a polydisc hull of the subfield of the
model over the base field, lying over the shrunk fibre restriction of the virtual coordinates. -/
theorem existsHullOfModel : ExistsHullOfModel k p := by
  unfold ExistsHullOfModel
  intro K _ _ _ v n t s j hS _ P _ _ w η hP _ S _
  have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero K p).resolve_right
    (hS.isGradedPBasis.ne_zero_char hS.isNontrivial)⟩
  let E := BigIsometricExtension.self hP
  refine ⟨E, S.map E.i E.val_i, S.isBaseChange_map E, fun π hπ0 hπ1 => ?_⟩
  have : CharP E.Q p := charP_of_injective_ringHom (E.i.comp η : K →+* E.Q).injective p
  have hπ : π ≠ 0 := (Valuation.ne_zero_iff _).1 hπ0.ne'
  obtain ⟨D⟩ := (S.map E.i E.val_i).exists_fibreHullData (Fact.out : p.Prime).one_lt hπ0 hπ1
  exact ⟨D.toHull (D.isHomogeneousExpansion hS hπ) (D.isInvariantExpansion hS hπ),
    D.isFibreHull_toHull _ _⟩

end Model

end Singularity

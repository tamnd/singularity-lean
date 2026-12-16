/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Hensel.Closure
import Singularity.Valuation.T3CompletionDegree
import Singularity.Charts.RealExtension
import Mathlib.Topology.Algebra.Valued.WithVal

/-!
# The completion of a valued field and an algebraically closed extension

Let `Ω` be a field with a valuation `w` with values in `ℝ≥0`. The completion of `Ω` for `w` is
Mathlib's valuation completion `w.Completion`, the uniform completion of `WithVal w`, with the
extension of `w` as its valuation. This file adds the map from `Ω`, its values and its dense range,
and for a nontrivial `w` the normed field of the completion, whose norm is the valuation and which
is ultrametric. The norm follows main's idiom, `Valued.toNormedField` with
`Singularity.T3CompletionDegree.rankOne`.

It also shows that each field `K` with a valuation in `ℝ≥0` embeds, keeping the values, into an
algebraically closed field with a valuation in `ℝ≥0`: the algebraic closure of `K` with the
extension of `Singularity.Charts.exists_comap_eq_of_isAlgebraic`. This is the setting `(Ω, w)` of
the later R-W files.

## Main results

* `Singularity.Hensel.toCompletion`, `Singularity.Hensel.valuation_toCompletion`,
  `Singularity.Hensel.denseRange_toCompletion`: the map `Ω → w.Completion` keeps the values and has
  dense range.
* `Singularity.Hensel.completionNormedField`, `Singularity.Hensel.norm_toCompletion`,
  `Singularity.Hensel.isUltrametricDist_completion`: the norm of the completion extends `w`, and
  the completion is an ultrametric normed field.
* `Singularity.Hensel.exists_isAlgClosed_extension`: an algebraically closed extension with a
  valuation that extends `v`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped NNReal

namespace Singularity.Hensel

section Completion

variable {Ω : Type*} [Field Ω] (w : Valuation Ω ℝ≥0)

/-- The map from `Ω` to its completion `w.Completion` for `w`. -/
noncomputable def toCompletion : Ω →+* w.Completion :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv w).symm.toRingHom

/-- The image of `x` in the completion is the class of `x` seen in `WithVal w`. -/
theorem toCompletion_apply (x : Ω) :
    toCompletion w x = ((WithVal.toVal w x : WithVal w) : w.Completion) :=
  rfl

/-- The valuation of the completion extends `w`. -/
@[simp]
theorem valuation_toCompletion (x : Ω) : Valued.v (toCompletion w x) = w x := by
  rw [toCompletion_apply, Valued.valuedCompletion_apply, WithVal.valued_toVal]

/-- The image of `Ω` is dense in its completion. -/
theorem denseRange_toCompletion : DenseRange (toCompletion w) := by
  change Dense (Set.range (((↑) : WithVal w → w.Completion) ∘ (WithVal.equiv w).symm))
  rw [(WithVal.equiv w).symm.surjective.range_comp]
  exact UniformSpace.Completion.denseRange_coe

/-- If `w` is nontrivial, so is the valuation of `WithVal w`. -/
instance isNontrivial_withVal [h : w.IsNontrivial] :
    (Valued.v : Valuation (WithVal w) ℝ≥0).IsNontrivial := by
  obtain ⟨x, hx⟩ := h.exists_val_nontrivial
  exact ⟨⟨WithVal.toVal w x, by rwa [WithVal.valued_toVal]⟩⟩

variable [w.IsNontrivial]

/-- For a nontrivial `w`, the normed field structure of the completion whose norm is the valuation
of the completion, as in `Singularity.T3CompletionDegree.norm_eq`. -/
@[instance_reducible]
noncomputable def completionNormedField : NormedField w.Completion :=
  letI := T3CompletionDegree.rankOne (Valued.v : Valuation w.Completion ℝ≥0)
  Valued.toNormedField w.Completion ℝ≥0

/-- The norm of an element of the completion is its valuation. -/
theorem norm_eq_valuation (x : w.Completion) :
    letI := completionNormedField w; ‖x‖ = ((Valued.v x : ℝ≥0) : ℝ) :=
  T3CompletionDegree.norm_eq x

/-- The norm of the image of `x ∈ Ω` in the completion is `w x`. -/
theorem norm_toCompletion (x : Ω) :
    letI := completionNormedField w; ‖toCompletion w x‖ = (w x : ℝ) := by
  let := completionNormedField w
  rw [norm_eq_valuation, valuation_toCompletion]

/-- The completion is an ultrametric normed field. -/
theorem isUltrametricDist_completion :
    letI := completionNormedField w; IsUltrametricDist w.Completion := by
  let := completionNormedField w
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  rw [norm_eq_valuation, norm_eq_valuation, norm_eq_valuation, ← NNReal.coe_max, NNReal.coe_le_coe]
  exact Valued.v.map_add x y

end Completion

universe u

/-- **An algebraically closed extension.** A field `K` with a valuation `v` in `ℝ≥0` embeds into
an algebraically closed field `Ω` with a valuation `w` in `ℝ≥0` that extends `v`: the algebraic
closure of `K`, with the extension of `Singularity.Charts.exists_comap_eq_of_isAlgebraic`. -/
theorem exists_isAlgClosed_extension {K : Type u} [Field K] (v : Valuation K ℝ≥0) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (w : Valuation Ω ℝ≥0) (ι : K →+* Ω),
      ∀ x, w (ι x) = v x := by
  obtain ⟨w, hw⟩ := Charts.exists_comap_eq_of_isAlgebraic (AlgebraicClosure K) v
  exact ⟨_, inferInstance, inferInstance, w, algebraMap K _, fun x => DFunLike.congr_fun hw x⟩

end Singularity.Hensel

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Known.TameCoordinate
import Singularity.Flows.Proof.Action.AxSenTateLarge
import Singularity.Flows.Proof.Level.HullDefs

/-!
# The normed field of a large valued field

This file is the norm bridge B1 to B5 of the input F41 of the plan for Statement F (issue #1434),
from a large valued field `(P, w)` to the setting of Theorem 19.2.6
(`Singularity.RatFuncTranslation.tameTranslation_isApproximateAdditiveFlow_of_infDist`), which
asks for a complete ultrametric normed field.

## Main results

* `Singularity.IsLargeValuedField.normedField`: the normed field of `w`, with `‖x‖ = w x`.
* `Singularity.IsLargeValuedField.isUltrametricDist` and
  `Singularity.IsLargeValuedField.completeSpace`: it is ultrametric and complete.
* `Singularity.IsLargeValuedField.valuedClosure_eq_closure`: the closure for `w` is the closure
  for the metric.
* `Singularity.IsLargeValuedField.exists_radius`: if no point of a closed set `C` is nearest to `z`,
  the distance `ρ` from `z` to `C` is positive and `|z - c| > ρ` for every `c ∈ C`.
* `Singularity.IsLargeValuedField.coe_closureAlgClosure` and
  `Singularity.IsLargeValuedField.coe_tameField`: the sets `C` and `E` of Theorem 19.2.6 are
  closures for `w`.

## Proof

The norm is the one of `Valued.toNormedField` for the rank one structure of `w`, so `‖x‖ = w x`
(`Singularity.T3CompletionDegree.norm_eq`), and every statement about distances is one about `w`.
Completeness is the sequential completeness of a spherically complete field
(`Singularity.Arc.isSequentiallyComplete_of_isSphericallyComplete`), read in this metric.
-/

open NNReal

noncomputable section

namespace Singularity

namespace IsLargeValuedField

open Polydisc RatFuncTranslation

variable {k P : Type*} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- **The normed field of a large valued field.** The norm of `Valued.toNormedField` for the
nontrivial absolute value `w`, so that `‖x‖ = w x`. -/
@[instance_reducible]
def normedField (h : IsLargeValuedField k w) : NormedField P :=
  letI : Valued P ℝ≥0 := Valued.mk' w
  letI : (Valued.v : Valuation P ℝ≥0).IsNontrivial := h.isNontrivial
  letI := T3CompletionDegree.rankOne (Valued.v : Valuation P ℝ≥0)
  Valued.toNormedField P ℝ≥0

variable (h : IsLargeValuedField k w)

/-- The norm of a large valued field is its absolute value. -/
theorem norm_eq (x : P) : letI := h.normedField; ‖x‖ = (w x : ℝ) := by
  let _ : Valued P ℝ≥0 := Valued.mk' w
  let _ : (Valued.v : Valuation P ℝ≥0).IsNontrivial := h.isNontrivial
  exact T3CompletionDegree.norm_eq x

/-- The distance of a large valued field is the absolute value of the difference. -/
theorem dist_eq (x y : P) : letI := h.normedField; dist x y = (w (x - y) : ℝ) := by
  let _ := h.normedField
  rw [dist_eq_norm, h.norm_eq]

/-- A large valued field is ultrametric. -/
theorem isUltrametricDist : letI := h.normedField; IsUltrametricDist P := by
  let _ := h.normedField
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  rw [h.norm_eq, h.norm_eq, h.norm_eq, ← NNReal.coe_max, NNReal.coe_le_coe]
  exact w.map_add x y

/-- **A large valued field is complete.** A Cauchy sequence for the metric is one for `w`, and the
limit given by spherical completeness is a limit for the metric. -/
theorem completeSpace : letI := h.normedField; CompleteSpace P := by
  let _ := h.normedField
  refine Metric.complete_of_cauchySeq_tendsto fun a ha => ?_
  obtain ⟨x, hx⟩ := Arc.isSequentiallyComplete_of_isSphericallyComplete h.isSphericallyComplete a
    fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 ha ε (by exact_mod_cast hε)
      refine ⟨N, fun i j hi hj => ?_⟩
      have h1 := hN i hi j hj
      rw [h.dist_eq] at h1
      exact_mod_cast h1
  refine ⟨x, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hx ⟨ε, hε.le⟩ hε
  refine ⟨N, fun i hi => ?_⟩
  rw [h.dist_eq]
  exact_mod_cast hN i hi

/-- The valuation of the normed field of a large valued field is its absolute value. -/
theorem valuation_eq (x : P) :
    letI := h.normedField
    haveI : IsUltrametricDist P := h.isUltrametricDist
    NormedField.valuation x = w x := by
  let _ := h.normedField
  have _ : IsUltrametricDist P := h.isUltrametricDist
  apply NNReal.eq
  rw [NormedField.valuation_apply, coe_nnnorm, h.norm_eq]

/-- **The closure for `w` is the metric closure.** -/
theorem valuedClosure_eq_closure (S : Set P) :
    letI := h.normedField; valuedClosure w S = closure S := by
  let _ := h.normedField
  ext x
  rw [Metric.mem_closure_iff]
  constructor
  · intro hx ε hε
    obtain ⟨y, hy, hxy⟩ := hx ⟨ε, hε.le⟩ hε
    exact ⟨y, hy, by rw [h.dist_eq]; exact_mod_cast hxy⟩
  · intro hx ε hε
    obtain ⟨y, hy, hxy⟩ := hx ε (by exact_mod_cast hε)
    rw [h.dist_eq] at hxy
    exact ⟨y, hy, by exact_mod_cast hxy⟩

/-- **The distance data of Theorem 19.2.6.** Let `C` be a nonempty set, closed for `w`, with no
point nearest to `z`. Then the distance `ρ` from `z` to `C` is positive and `|z - c| > ρ` for every
`c ∈ C`. Taking `c = z` shows `z ∉ C`. -/
theorem exists_radius {C : Set P} (hC0 : C.Nonempty) (hC : IsValuedClosed w C) {z : P}
    (hna : ∀ c ∈ C, ∃ c' ∈ C, w (z - c') < w (z - c)) :
    letI := h.normedField
    ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ) = Metric.infDist z C ∧ ∀ c ∈ C, (ρ : ℝ) < ‖z - c‖ := by
  let _ := h.normedField
  have hzC : z ∉ C := fun hz => by
    obtain ⟨c', -, hc'⟩ := hna z hz
    rw [sub_self, map_zero] at hc'
    exact not_lt_zero' hc'
  have hclosed : IsClosed C := by
    rw [← closure_subset_iff_isClosed, ← h.valuedClosure_eq_closure]
    exact hC
  refine ⟨⟨_, Metric.infDist_nonneg⟩, NNReal.coe_pos.1 ((hclosed.notMem_iff_infDist_pos hC0).1 hzC),
    rfl, fun c hc => ?_⟩
  obtain ⟨c', hc', hlt⟩ := hna c hc
  calc Metric.infDist z C ≤ dist z c' := Metric.infDist_le_dist_of_mem hc'
    _ = w (z - c') := h.dist_eq z c'
    _ < w (z - c) := by exact_mod_cast hlt
    _ = ‖z - c‖ := (h.norm_eq _).symm

/-- The closure `C` of the algebraic closure of `M` in Theorem 19.2.6 is its closure for `w`. -/
theorem coe_closureAlgClosure (ML : Subfield P) :
    letI := h.normedField
    (closureAlgClosure ML : Set P) = valuedClosure w (algebraicClosure ML P : Set P) := by
  let _ := h.normedField
  rw [h.valuedClosure_eq_closure]
  rfl

/-- The closure `E` of `C(z)` in Theorem 19.2.6 is its closure for `w`. -/
theorem coe_tameField (ML : Subfield P) (z : P) :
    letI := h.normedField
    (tameField ML z : Set P) = valuedClosure w
      (Subfield.closure (insert z (valuedClosure w (algebraicClosure ML P : Set P))) : Set P) := by
  let _ := h.normedField
  rw [← h.coe_closureAlgClosure, h.valuedClosure_eq_closure]
  rfl

/-- **The hypotheses (a) and (b) of Theorem 19.2.6.** If no point of the closure `C` of the
algebraic closure of `M` is nearest to `z`, then `ρ = dist(z, C) > 0` and `|z - c| > ρ` for every
`c ∈ C`. -/
theorem exists_radius_closureAlgClosure (ML : Subfield P) {z : P}
    (hna : ∀ c ∈ valuedClosure w (algebraicClosure ML P : Set P),
      ∃ c' ∈ valuedClosure w (algebraicClosure ML P : Set P), w (z - c') < w (z - c)) :
    letI := h.normedField
    ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ) = Metric.infDist z (closureAlgClosure ML : Set P) ∧
      ∀ c ∈ closureAlgClosure ML, (ρ : ℝ) < ‖z - c‖ := by
  let _ := h.normedField
  rw [← h.coe_closureAlgClosure] at hna
  refine h.exists_radius ⟨0, (closureAlgClosure ML).zero_mem⟩ (fun x hx => ?_) hna
  rw [h.valuedClosure_eq_closure] at hx
  exact (Subfield.isClosed_topologicalClosure _).closure_subset hx

end IsLargeValuedField

end Singularity

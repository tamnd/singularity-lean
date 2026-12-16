/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Topology.Algebra.Valued.NormedValued
import Singularity.Flows.Proof.Hensel.Completion
import Singularity.Valuation.T3DenseAlgClosed

/-!
# Complete algebraically closed isometric extensions

Part of item R-W of the plan for Statement F (issue #1434). Every ultrametric normed field `N`
embeds isometrically into a complete ultrametric normed field `S` that is algebraically closed, in
the same universe. The amalgamation of ultrametric normed fields starts from such embeddings, and
it is applied to arbitrary normed fields, so fields whose norm is trivial are included.

## Main results

* `Singularity.NormField.isUltrametricDist_of_norm_eq_one`,
  `Singularity.NormField.completeSpace_of_norm_eq_one`: a normed field in which every nonzero
  element has norm `1` is ultrametric and complete.
* `Singularity.NormField.exists_isometry_completeAlgClosed_of_norm_ne_one`: the embedding when
  some element has norm different from `0` and `1`.
* `Singularity.NormField.exists_isometry_completeAlgClosed_of_norm_eq_one`: the embedding when
  the norm is trivial.
* `Singularity.NormField.exists_isometry_completeAlgClosed`: the embedding in general.

## Proof

Suppose first that some `a ≠ 0` has `‖a‖ ≠ 1`. The norm of `N` is a valuation, which extends to a
valuation `w` on an algebraically closed field `Ω`
(`Singularity.Hensel.exists_isAlgClosed_extension`). The valuation `w` is nontrivial at the image
of `a`, so the completion of `Ω` for `w` is a complete ultrametric normed field whose norm extends
`w`, and `Ω` is dense in it
(`Singularity.Hensel.completionNormedField`). A complete ultrametric normed field with a dense
algebraically closed subfield is algebraically closed
(`Singularity.T3CompletionAlgClosed.isAlgClosed_of_denseRange`), so the completion is the field
sought.

If every nonzero element of `N` has norm `1`, put the trivial absolute value on the algebraic
closure of `N`. Its norm takes only the values `0` and `1`, so it is ultrametric, and two distinct
points are at distance `1`, so a Cauchy sequence is eventually constant and the field is complete.
The algebra map is injective, so it keeps the norms.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped NNReal

namespace Singularity.NormField

universe u

section Trivial

variable {S : Type*} [NormedField S]

/-- A normed field in which every nonzero element has norm `1` is ultrametric: the norm of a sum
is `0` or `1`, and it is `1` only when one of the summands is not `0`. -/
theorem isUltrametricDist_of_norm_eq_one (h : ∀ x : S, x ≠ 0 → ‖x‖ = 1) :
    IsUltrametricDist S := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => ?_
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · rw [hxy, norm_zero]
    exact le_max_of_le_left (norm_nonneg x)
  rw [h _ hxy]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add] at hxy
    exact le_max_of_le_right (h y hxy).ge
  · exact le_max_of_le_left (h x hx).ge

/-- A normed field in which every nonzero element has norm `1` is complete: distinct points are at
distance `1`, so a Cauchy sequence is eventually constant. -/
theorem completeSpace_of_norm_eq_one (h : ∀ x : S, x ≠ 0 → ‖x‖ = 1) : CompleteSpace S := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨n₀, hn₀⟩ := Metric.cauchySeq_iff'.1 hu 1 one_pos
  refine ⟨u n₀, tendsto_atTop_of_eventually_const (i₀ := n₀) fun n hn => ?_⟩
  by_contra hne
  have hlt := hn₀ n hn
  rw [dist_eq_norm, h _ (sub_ne_zero.2 hne)] at hlt
  exact lt_irrefl _ hlt

/-- **The trivially normed case.** If every nonzero element of `N` has norm `1`, then `N` embeds
isometrically into its algebraic closure with the trivial absolute value, a complete ultrametric
algebraically closed normed field. -/
theorem exists_isometry_completeAlgClosed_of_norm_eq_one (N : Type u) [NormedField N]
    (hN : ∀ x : N, x ≠ 0 → ‖x‖ = 1) :
    ∃ (S : Type u) (_ : NormedField S) (_ : IsUltrametricDist S) (_ : CompleteSpace S)
      (_ : IsAlgClosed S) (ι : N →+* S), ∀ x, ‖ι x‖ = ‖x‖ := by
  classical
  let v : AbsoluteValue (AlgebraicClosure N) ℝ := AbsoluteValue.trivial
  have hv : ∀ y : WithAbs v, y ≠ 0 → ‖y‖ = 1 := fun y hy => by
    have hy' : y.ofAbs ≠ 0 := (WithAbs.equiv v).map_ne_zero_iff.2 hy
    rw [WithAbs.norm_eq_apply_ofAbs]
    show (if y.ofAbs = 0 then (0 : ℝ) else 1) = 1
    simp [hy']
  refine ⟨WithAbs v, inferInstance, isUltrametricDist_of_norm_eq_one hv,
    completeSpace_of_norm_eq_one hv, IsAlgClosed.of_ringEquiv _ _ (WithAbs.equiv v).symm,
    (WithAbs.equiv v).symm.toRingHom.comp (algebraMap N (AlgebraicClosure N)), fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [hN x hx]
    exact hv _ ((map_ne_zero _).2 hx)

end Trivial

/-- **The nontrivially normed case.** If some `a ≠ 0` in `N` has `‖a‖ ≠ 1`, then `N` embeds
isometrically into the completion of an algebraically closed valued extension, which is a
complete ultrametric algebraically closed normed field. -/
theorem exists_isometry_completeAlgClosed_of_norm_ne_one (N : Type u) [NormedField N]
    [IsUltrametricDist N] {a : N} (ha0 : a ≠ 0) (ha1 : ‖a‖ ≠ 1) :
    ∃ (S : Type u) (_ : NormedField S) (_ : IsUltrametricDist S) (_ : CompleteSpace S)
      (_ : IsAlgClosed S) (ι : N →+* S), ∀ x, ‖ι x‖ = ‖x‖ := by
  obtain ⟨Ω, _, _, w, ι, hι⟩ := Hensel.exists_isAlgClosed_extension (NormedField.valuation (K := N))
  have hw : w.IsNontrivial := by
    refine ⟨⟨ι a, ?_, ?_⟩⟩
    · rw [hι, NormedField.valuation_apply]
      exact nnnorm_ne_zero_iff.2 ha0
    · rw [hι, NormedField.valuation_apply]
      exact fun h => ha1 (by rw [← coe_nnnorm, h, NNReal.coe_one])
  let := Hensel.completionNormedField w
  let := (Hensel.toCompletion w).toAlgebra
  have hS := Hensel.isUltrametricDist_completion w
  refine ⟨w.Completion, Hensel.completionNormedField w, hS, inferInstance,
    T3CompletionAlgClosed.isAlgClosed_of_denseRange (K := Ω) (Hensel.denseRange_toCompletion w),
    (Hensel.toCompletion w).comp ι, fun x => ?_⟩
  rw [RingHom.comp_apply, Hensel.norm_toCompletion, hι, NormedField.valuation_apply, coe_nnnorm]

/-- **Complete algebraically closed isometric extensions.** Every ultrametric normed field `N`
embeds isometrically into a complete ultrametric normed field that is algebraically closed and
lies in the universe of `N`. -/
theorem exists_isometry_completeAlgClosed (N : Type u) [NormedField N] [IsUltrametricDist N] :
    ∃ (S : Type u) (_ : NormedField S) (_ : IsUltrametricDist S) (_ : CompleteSpace S)
      (_ : IsAlgClosed S) (ι : N →+* S), ∀ x, ‖ι x‖ = ‖x‖ := by
  by_cases h : ∃ a : N, a ≠ 0 ∧ ‖a‖ ≠ 1
  · obtain ⟨a, ha0, ha1⟩ := h
    exact exists_isometry_completeAlgClosed_of_norm_ne_one N ha0 ha1
  · push Not at h
    exact exists_isometry_completeAlgClosed_of_norm_eq_one N h

end Singularity.NormField

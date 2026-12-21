/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Hensel.Completion
import Singularity.Valuation.T3CompletionEmbedding
import Singularity.Valuation.T3DenseAlgClosed

/-!
# A complete algebraically closed extension of a valued field

This file is part of item F33 of the plan for the proof of Statement F (issue #1434), input (f) of
step ET. Each field `K` with a valuation `w` in `ℝ≥0` embeds, keeping the values, into a field `Nh`
that is algebraically closed and sequentially complete for a valuation in `ℝ≥0`, in the universe
of `K`. The statement uses valuations only, so it applies to every valuation, trivial ones
included.

## Main results

* `Singularity.Hensel.isSequentiallyComplete_of_eq_one`: a valuation whose nonzero values are all
  `1` is sequentially complete.
* `Singularity.Hensel.exists_isSequentiallyComplete_isAlgClosed_extension`: the embedding.

## Proof

First embed `K` into an algebraically closed field `Ω` with a valuation `v` that extends `w`
(`Singularity.Hensel.exists_isAlgClosed_extension`). If `v` takes a value other than `0` and `1`,
take the completion of `Ω` for `v`. It is complete, so it is sequentially complete
(`Singularity.T3CompletionEmbedding.isSequentiallyComplete_of_completeSpace`), and it is an
ultrametric normed field in which `Ω` is dense, so it is algebraically closed
(`Singularity.T3CompletionAlgClosed.isAlgClosed_of_denseRange`). Otherwise every nonzero value of
`v` is `1`. Then a sequence that is Cauchy for `v` is constant from some index on, so `Ω` itself is
sequentially complete.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open scoped NNReal

universe u

namespace Singularity.Hensel

/-- **Trivial valuations are complete.** If every nonzero value of `v` is `1`, then `v` is
sequentially complete: a Cauchy sequence has `v (a i - a j) < 1`, so `a i = a j`, from some index
on, and its value there is a limit. -/
theorem isSequentiallyComplete_of_eq_one {F : Type*} [Field F] {v : Valuation F ℝ≥0}
    (h : ∀ x, v x ≠ 0 → v x = 1) : IsSequentiallyComplete v := by
  intro a ha
  obtain ⟨n₀, hn₀⟩ := ha 1 one_pos
  refine ⟨a n₀, fun ε hε => ⟨n₀, fun i hi => ?_⟩⟩
  by_cases h0 : v (a i - a n₀) = 0
  · rw [h0]
    exact hε
  · have hlt := hn₀ i n₀ hi le_rfl
    rw [h _ h0] at hlt
    exact absurd hlt (lt_irrefl 1)

/-- **A complete algebraically closed extension.** A field `K` with a valuation `w` in `ℝ≥0`
embeds, keeping the values, into an algebraically closed field `Nh` with a sequentially complete
valuation `v` in `ℝ≥0`, in the universe of `K`. -/
theorem exists_isSequentiallyComplete_isAlgClosed_extension {K : Type u} [Field K]
    (w : Valuation K ℝ≥0) :
    ∃ (Nh : Type u) (_ : Field Nh) (_ : IsAlgClosed Nh) (v : Valuation Nh ℝ≥0) (j : K →+* Nh),
      IsSequentiallyComplete v ∧ ∀ a, v (j a) = w a := by
  obtain ⟨Ω, _, _, v, ι, hι⟩ := exists_isAlgClosed_extension w
  by_cases hv : ∃ x, v x ≠ 0 ∧ v x ≠ 1
  · have : v.IsNontrivial := ⟨hv⟩
    have hcs : IsSequentiallyComplete (Valued.v : Valuation v.Completion ℝ≥0) :=
      T3CompletionEmbedding.isSequentiallyComplete_of_completeSpace
    let := completionNormedField v
    let := (toCompletion v).toAlgebra
    have := isUltrametricDist_completion v
    refine ⟨v.Completion, inferInstance,
      T3CompletionAlgClosed.isAlgClosed_of_denseRange (K := Ω) (denseRange_toCompletion v),
      Valued.v, (toCompletion v).comp ι, hcs, fun a => ?_⟩
    rw [RingHom.comp_apply, valuation_toCompletion, hι]
  · push Not at hv
    exact ⟨Ω, inferInstance, inferInstance, v, ι, isSequentiallyComplete_of_eq_one hv, hι⟩

end Singularity.Hensel

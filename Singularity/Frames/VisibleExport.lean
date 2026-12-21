/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.DirectionCarry

/-!
# The export of a solution of Statement C to the frames

This file is step B4f of the plan for Statement P (issue #1432). It collects in one property what the frame step and the valuative charts read from a solution `S` of Statement C for a datum `D`. Clauses (3b) and (3c) of every translation `α'_l` of `S`, rescaled by its new variable, are read on any field `K'` presented onto `K(u)` (`Solution.pullbackα`). The strict bound of clause (3a) is read on any field `K₀` presented onto `K`. Both readings go through an embedding into `Ω` that is isometric for an absolute value of the abstract field.

The lower bound on the radius `c_{ℓ(l)}` that the valuative charts need is not read from the solution: it comes from the choice of the cap or the window on the frame side.

## Main definitions

* `Charts.Datum.Solution.IsVisibleExport`: clauses (3b) and (3c) read on `K'`, and the strict bound of (3a) read on `K₀`.

## Main results

* `Charts.Datum.Solution.IsSolution.isVisibleExport`: a solution of Statement C has the export.
* `Charts.Datum.exists_visibleExport`: under Statement C over `k` in transcendence degree `n`, every datum has a solution with the export.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

open NNReal

namespace Singularity.Charts.Datum

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {D : Datum k κ}

/-- What a solution `S` of a datum `D` gives to the frames. For every field `K'` with a `k`-embedding `ι'` onto `K(u)` that is isometric for an absolute value `v`, each translation `α'_l`, rescaled by `u_{ℓ(l)}` and read on `K'`, is carried by the chart `S.C` read through `ι'`, and visible there when `c_{ℓ(l)}` is below the cap. For every field `K₀` with such an embedding `ι₀` onto `K` and every `β` with the coefficients of `α_l` through `ι₀`, if `β` is not norm-nonincreasing at `s > 0` then `c_{ℓ(l)} < γ s`. -/
def Solution.IsVisibleExport (S : D.Solution) : Prop :=
  (∀ {K' : Type u} [Field K'] [Algebra k K'] (ι' : K' →ₐ[k] HahnSeries ℝ κ)
      (hrange : ι'.fieldRange = S.field) {v : ValuedField.AbsValue k K'},
      (∀ a, absVal (ι' a) = v.val a) → ∀ l,
        ValuedField.IsPushCarried v (S.C.toValuedField ι')
            ((PowerSeries.rescale (S.pullbackU ι' hrange l)).comp (S.pullbackα ι' hrange l)) ∧
          (S.c (S.ℓ l) < D.cap l → ValuedField.IsPushVisible v (S.C.toValuedField ι')
            ((PowerSeries.rescale (S.pullbackU ι' hrange l)).comp (S.pullbackα ι' hrange l)))) ∧
  ∀ {K₀ : Type u} [Field K₀] [Algebra k K₀] (ι₀ : K₀ →ₐ[k] HahnSeries ℝ κ),
    ι₀.fieldRange = D.field → ∀ {v₀ : ValuedField.AbsValue k K₀},
      (∀ a, absVal (ι₀ a) = v₀.val a) → ∀ (l : Fin D.m) {β : K₀ → PowerSeries K₀},
        (∀ f e, ι₀ (PowerSeries.coeff e (β f)) = seriesCoeff D.field (D.α l) e (ι₀ f)) →
          ∀ {s : ℝ≥0}, 0 < s → ¬ ValuedField.IsNormNonincreasingAt v₀ β s →
            S.c (S.ℓ l) < D.γ * s

/-- A solution of Statement C has the export: (3b) through its flat part, (3c) and the strict bound of (3a) from the clauses `visible` and `radius`. -/
theorem Solution.IsSolution.isVisibleExport {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    {S : D.Solution} (hS : S.IsSolution G) : S.IsVisibleExport :=
  ⟨fun ι' hrange _ hι l => ⟨hS.isFlatSolution.isPushCarried_pullbackα S ι' hrange hι l,
      fun hc => hS.isPushVisible_pullbackα S ι' hrange hι hc⟩,
    fun ι₀ hrange₀ _ hι₀ _ _ hβ _ hs hn =>
      hS.c_lt_of_not_isNormNonincreasingAt ι₀ hrange₀ hι₀ hβ hs hn⟩

/-- Step B4f: under Statement C over `k` in transcendence degree `n`, every datum over a large algebraically closed `κ` has a solution with the export. -/
theorem exists_visibleExport {n : ℕ} (hSC : StableChartOver k n) [IsAlgClosed κ]
    (h₀ : Cardinal.aleph0 < Algebra.trdeg k κ) (h₁ : Cardinal.mk k < Algebra.trdeg k κ)
    (hD : D.IsDatum (nearIdentityFlows k κ) n) :
    ∃ S : D.Solution, S.IsSolution (nearIdentityFlows k κ) ∧ S.IsVisibleExport :=
  (hSC κ h₀ h₁ D hD).imp fun _ hS => ⟨hS, hS.isVisibleExport⟩

end Singularity.Charts.Datum

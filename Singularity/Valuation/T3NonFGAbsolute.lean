/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3NonFGChain

/-!
# Part I of Theorem A11.1 for one valued field

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box D12 of the plan for (UP_m) when the value group is not finitely generated. It closes gap G7 of the design note D12-assembly-plan.md. The goal of box D12, `Singularity.NonFGStepDownProblem`, speaks about two subfields `E ⊆ L` of one field `Ω` with the restrictions of a valuation `v` of `Ω`. The results that the proof uses (for example `T3PolynomialLineTransport.exists_polynomial_line_of_finrank_eq`, link L1 of the note A11) speak about one field `G` with a valuation `Valued.v` and an intermediate field `E` of `G` with `[G : E] = p`. This file states Part I in this second form and proves that it gives the first form.

## Main definitions

* `Singularity.NonFGStepDownAbsStatement k G p m`: Part I of Theorem A11.1 for one valued field `G` over `k`. Let `E` be an intermediate field of `G` over `k` with `G^p ⊆ E` and `[G : E] = p`. If `G` is a rational complete field of rational rank `m` in the analytic regime and its value group is not finitely generated, then `E` is a rational complete field of rational rank `m`. This is a definition of a proposition. It is not proved here.
* `Singularity.NonFGStepDownAbsProblem p m`: the statement for each prime `p`, each algebraically closed field `k` of characteristic `p` and each valued field `G` over `k`.

## Main results

* `Singularity.T3NonFGAbsolute.finrank_restrict_eq`: for `E ≤ L` in `Ω`, `[L : E]` is the degree of `L` over `E` seen as an intermediate field of `L`.
* `Singularity.T3NonFGAbsolute.nonFGStepDownStatement_of_abs`: the form for one field gives the form for subfields of `Ω`.
* `Singularity.T3NonFGAbsolute.nonFGStepDownProblem_of_abs`: `NonFGStepDownAbsProblem p m` gives `NonFGStepDownProblem p m`.
* `Singularity.T3NonFGAbsolute.stepByPthRootProblem_of_nonFGStepDownAbsProblem`: `NonFGStepDownAbsProblem p m` gives `StepByPthRootProblem p m`, that is (UP_m).

## The proof

Give the field `L` the valuation `v` restricted to `L` (`Valued.mk'`), and let `E'` be `E` as an intermediate field of `L` (`IntermediateField.restrict`). The map `E → E'` is an isomorphism over `k` that keeps the values (`IntermediateField.restrictAlgEquiv`), so `E` is rational complete if and only if `E'` is (`T3RationalDense.isRationalCompleteField_of_algEquiv`). The image of `E'` and of `⊤` in `Ω` are `E` and `L`, so `[L : E'] = [L : E]` (`IntermediateField.relfinrank_map_map`).

## The scope

* Part I of Theorem A11.1 is not proved here.
* The results use no quoted literature and no named hypothesis. `#print axioms` of the main results shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* The handbook, Volume 9, Chapter 6, Section 6.11 (the statement (UP)) and Definition 6.11.7, and Chapter 7, Section 7.4 (Definition 7.4.8 and Definition 7.4.26).
* The research notes on Target T3: A11 (Theorem A11.1, Part I, and link L1) and D12-assembly-plan.md (gap G7).
-/

open scoped NNReal

open Module

universe u

namespace Singularity

section Statement

variable (k G : Type*) [Field k] [Field G] [Algebra k G] [Valued G ℝ≥0]

/-- **Part I of Theorem A11.1 for one valued field.** The research notes on Target T3, A11, Theorem A11.1, Part I, for an intermediate field `E` of the valued field `G` over `k`. If `G^p ⊆ E`, `[G : E] = p`, `G` is a rational complete field of rational rank `m` in the analytic regime and the value group of `G` is not finitely generated, then `E` is a rational complete field of rational rank `m`. This is a definition of a proposition. It is not proved here. -/
def NonFGStepDownAbsStatement (p m : ℕ) : Prop :=
  ∀ E : IntermediateField k G, (∀ x : G, x ^ p ∈ E) → finrank E G = p →
    IsRationalCompleteField k (Valued.v : Valuation G ℝ≥0) m → IsAnalyticRegime G p m →
    ¬ ((Valued.v : Valuation G ℝ≥0) : G →*₀ ℝ≥0).valueGroup.FG →
    IsRationalCompleteField k ((Valued.v : Valuation G ℝ≥0).comap (algebraMap E G)) m

end Statement

/-- **Part I of Theorem A11.1 for each valued field.** The statement `NonFGStepDownAbsStatement` for each prime `p`, each algebraically closed field `k` of characteristic `p` and each valued field `G` over `k`. This is a definition of a proposition. `Singularity.T3Main.nonFGStepDownAbsProblem_holds` proves it. -/
def NonFGStepDownAbsProblem (p m : ℕ) : Prop :=
  p.Prime → ∀ (k G : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field G] [Algebra k G]
    [Valued G ℝ≥0], NonFGStepDownAbsStatement k G p m

namespace T3NonFGAbsolute

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

/-- **The degree of `L` over `E` inside `L`.** If `E ≤ L` are intermediate fields of `Ω`, then the degree of `L` over `E`, seen as an intermediate field of `L`, is `[L : E]`. -/
theorem finrank_restrict_eq {E L : IntermediateField k Ω} (h : E ≤ L) :
    finrank (IntermediateField.restrict h) L = E.relfinrank L := by
  rw [← IntermediateField.relfinrank_top_right,
    ← IntermediateField.relfinrank_map_map (IntermediateField.restrict h) ⊤ L.val]
  change (IntermediateField.lift (IntermediateField.restrict h)).relfinrank
    (IntermediateField.lift (⊤ : IntermediateField k L)) = _
  rw [IntermediateField.lift_restrict, IntermediateField.lift_top]

/-- **The absolute form gives the form for subfields.** If Part I holds for the field `L` with the valuation `v` restricted to `L`, then it holds for each `E ≤ L` in `Ω`. -/
theorem nonFGStepDownStatement_of_abs {v : Valuation Ω ℝ≥0} {p m : ℕ}
    (h : ∀ L : IntermediateField k Ω,
      letI : Valued L ℝ≥0 := Valued.mk' (v.comap (algebraMap L Ω))
      NonFGStepDownAbsStatement k L p m) :
    NonFGStepDownStatement k v p m := by
  intro L E hEL hpow hrel hL hreg hnfg
  let : Valued L ℝ≥0 := Valued.mk' (v.comap (algebraMap L Ω))
  let E' := IntermediateField.restrict hEL
  let σ : E ≃ₐ[k] E' := IntermediateField.restrictAlgEquiv hEL
  have hpow' : ∀ x : L, x ^ p ∈ E' := fun x =>
    (IntermediateField.mem_restrict hEL _).2 (by
      rw [IntermediateField.coe_pow]
      exact hpow x.1 x.2)
  have hfin : finrank E' L = p := (finrank_restrict_eq hEL).trans hrel
  have hE' := h L E' hpow' hfin hL hreg hnfg
  refine T3RationalDense.isRationalCompleteField_of_algEquiv σ.symm one_pos (fun x => ?_) hE'
  rw [NNReal.rpow_one]
  obtain ⟨y, rfl⟩ := σ.surjective x
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- **The absolute form of the problem gives the goal of box D12.** -/
theorem nonFGStepDownProblem_of_abs {p m : ℕ} (h : NonFGStepDownAbsProblem.{u} p m) :
    NonFGStepDownProblem.{u} p m := by
  intro hp k Ω _ _ _ _ _ v
  exact nonFGStepDownStatement_of_abs fun L =>
    letI : Valued L ℝ≥0 := Valued.mk' (v.comap (algebraMap L Ω))
    h hp k L

/-- **The absolute form of Part I gives (UP_m).** -/
theorem stepByPthRootProblem_of_nonFGStepDownAbsProblem {p m : ℕ}
    (h : NonFGStepDownAbsProblem.{u} p m) : StepByPthRootProblem.{u} p m :=
  T3NonFGChain.stepByPthRootProblem_of_nonFGStepDownProblem (nonFGStepDownProblem_of_abs h)

end T3NonFGAbsolute

end Singularity

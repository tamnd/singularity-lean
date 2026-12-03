/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T4Assembly
import Singularity.Valuation.T4CompletionPrinciple
import Singularity.Valuation.T4Perturbation
import Singularity.Valuation.T4RationalField
import Singularity.Valuation.T4HenselianRational
import Singularity.Valuation.T1PropertyM
import Singularity.Valuation.T4ClosureForm

/-!
# Target T4 with no hypothesis

This file is Level 7 of the Lean work on Target T4 of the milestone S12 (issue #676), the complete case over the first level. It proves boxes A1, A2, A4 and A5 of the issue. Let `k` be an algebraically closed field of characteristic `p`, let `F` be a function field over `k`, and let `V` be a valuation of `F/k` of rank one. Let `x ∈ F ^ m` and `t₁ ∈ F` satisfy the hypotheses of Target T4 (`Singularity.IsCompleteOverFirstLevel k V x t₁`). Then `F` has the property M, `V` has local uniformization, and `F` is henselian rational. The Lean statements are in `Singularity/Valuation/TranscendenceDefectTwo.lean` and `Singularity/Valuation/T4Assembly.lean`.

## Main results

* `Singularity.T4Final.rationalFieldM_holds`: the property M for the rational field `k(x, z)` (Volume 9, Theorem 3.47.2 of the handbook).
* `Singularity.T4Final.hypotheses_holds`: the three named statements of `Singularity.T4Assembly.T4Hypotheses p` hold.
* `Singularity.T4Final.propertyMCompleteFirstLevel_holds`: Target T4 with the conclusion M (Volume 9, Theorem 3.57.5 of the handbook).
* `Singularity.T4Final.localUniformizationCompleteFirstLevel_holds`: Target T4 with the conclusion local uniformization (Volume 9, Corollary 3.57.6 of the handbook).
* `Singularity.T4Final.henselianRationalCompleteFirstLevel_holds`: Target T4 with the conclusion henselian rationality (Volume 9, Theorem 3.57.5, the first part).
* `Singularity.T4Final.propertyMCompleteFirstLevelClosure_holds`, `Singularity.T4Final.localUniformizationCompleteFirstLevelClosure_holds` and `Singularity.T4Final.henselianRationalCompleteFirstLevelClosure_holds`: Target T4 in the closure form, with `t₁` in a valued field `Ω` over `F` (Volume 9, Theorem 8.1.2 of the handbook, box A4 of the issue).
* `Singularity.T4Final.propertyM_dimFour` and `Singularity.T4Final.localUniformization_dimFour`: Target T4 in transcendence degree 4 (box A5 of the issue).

## The proof

This file only puts merged results together.

* `Singularity.T4CompletionPrinciple.completionPrinciple_holds` proves `Singularity.T4Assembly.CompletionPrinciple p` (Volume 9, Theorem 3.45.12 of the handbook).
* `Singularity.T4Perturbation.perturbationInClosure_holds` proves `Singularity.T4Assembly.PerturbationInClosure p` (Volume 9, Lemmas 3.57.3 and 3.57.4 of the handbook).
* `Singularity.T4RationalField.rationalFieldM_of_propertyM` gives `Singularity.T4Assembly.RationalFieldM p` from the property M of Target T1, and `Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds` proves this property M.
* `Singularity.T4Assembly.propertyMCompleteFirstLevel_of_hypotheses` and `Singularity.T4Assembly.localUniformizationCompleteFirstLevel_of_hypotheses` give Target T4 from the three named statements.
* `Singularity.T4HenselianRational.henselianRationalCompleteFirstLevel_of_perturbation` gives the henselian rationality of `F` from `PerturbationInClosure p`.

## The scope of the result

* The statements of `Singularity/Valuation/TranscendenceDefectTwo.lean` take `t₁ ∈ F`. The handbook takes `t₁` in the completion of `F`. The closure form of `Singularity/Valuation/T4ClosureForm.lean` takes `t₁` in a valued field `Ω` over `F`, with `F` in the closure of `k(x, t₁)`. This covers the handbook statement. This file proves both forms.
* Target T4 is one case of local uniformization in characteristic `p`. Local uniformization in characteristic `p` in dimension 4 or more in general is not proved here. Resolution of singularities in characteristic `p` in dimension 4 or more is not proved here.
* `#print axioms` of the main theorems shows only `propext`, `Classical.choice` and `Quot.sound`.

## References

* Volume 9, Sections 3.45, 3.47 and 3.57 of the handbook (the completion principle, the rational function field over a monomial base, and the complete case over the first level).
* Volume 9, Theorem 8.1.2 and Corollary 8.1.3 of the handbook.
-/

namespace Singularity

namespace T4Final

universe u

/-- **The property M for the rational field** (Volume 9, Theorem 3.47.2 of the handbook). The field `k(x, z)` is in the setting of Target T1 (`Singularity.T4RationalField.hypotheses_of_rationalField`), so the property M of Target T1 (`Singularity.T1PropertyM.propertyMDefectOneFinitelyGenerated_holds`) gives the property M for it. -/
theorem rationalFieldM_holds (p : ℕ) : T4Assembly.RationalFieldM.{u} p :=
  T4RationalField.rationalFieldM_of_propertyM fun hp r => by
    haveI := Fact.mk hp
    exact T1PropertyM.propertyMDefectOneFinitelyGenerated_holds p r

/-- **The three named statements of Target T4 hold.** For each `p`, the statements `CompletionPrinciple p`, `PerturbationInClosure p` and `RationalFieldM p` of `Singularity.T4Assembly.T4Hypotheses p` hold. -/
theorem hypotheses_holds (p : ℕ) : T4Assembly.T4Hypotheses.{u} p :=
  ⟨T4CompletionPrinciple.completionPrinciple_holds p,
    T4Perturbation.perturbationInClosure_holds p, rationalFieldM_holds p⟩

/-- **Target T4, the property M** (Volume 9, Theorem 3.57.5 of the handbook). For each `p`, the statement `Singularity.PropertyMCompleteFirstLevel p` holds. -/
theorem propertyMCompleteFirstLevel_holds (p : ℕ) : PropertyMCompleteFirstLevel.{u} p :=
  T4Assembly.propertyMCompleteFirstLevel_of_hypotheses (hypotheses_holds p)

/-- **Target T4, local uniformization** (Volume 9, Corollary 3.57.6 of the handbook). For each `p`, the statement `Singularity.LocalUniformizationCompleteFirstLevel p` holds. -/
theorem localUniformizationCompleteFirstLevel_holds (p : ℕ) :
    LocalUniformizationCompleteFirstLevel.{u} p :=
  T4Assembly.localUniformizationCompleteFirstLevel_of_hypotheses (hypotheses_holds p)

/-- **Target T4, henselian rationality** (Volume 9, Theorem 3.57.5 of the handbook, the first part). For each `p`, the statement `Singularity.T4Assembly.HenselianRationalCompleteFirstLevel p` holds. -/
theorem henselianRationalCompleteFirstLevel_holds (p : ℕ) :
    T4Assembly.HenselianRationalCompleteFirstLevel.{u} p :=
  T4HenselianRational.henselianRationalCompleteFirstLevel_of_perturbation
    (T4Perturbation.perturbationInClosure_holds p)

/-- **Target T4 in dimension four, the property M** (box A5 of the issue). Let `k` be an algebraically closed field of characteristic `p`, let `F` be a function field over `k` with `trdeg_k F = 4`, and let `V` be a valuation of `F/k` of rank one. Let `m + s = 4` with `m ≥ 1` and `s ≥ 1`. If `x` and `t₁` satisfy the hypotheses of Target T4, then `F` has the property M. -/
theorem propertyM_dimFour (p : ℕ) (hp : p.Prime) (k F : Type u) [Field k] [IsAlgClosed k]
    [CharP k p] [Field F] [Algebra k F] (hF : IsFunctionField k F) (V : ValuationSubring F)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) (m s : ℕ) (x : Fin m → F)
    (t₁ : F) (hm : 0 < m) (hs : 1 ≤ s) (hms : m + s = 4) (htr : Algebra.trdeg k F = 4)
    (hd : IsCompleteOverFirstLevel k V x t₁) : HasPropertyM k V :=
  propertyMCompleteFirstLevel_holds p hp k F hF V hk hV m s x t₁ hm hs
    (by rw [hms]; exact_mod_cast htr) hd

/-- **Target T4 in dimension four, local uniformization** (box A5 of the issue). The hypotheses are those of `Singularity.T4Final.propertyM_dimFour`. Then `V` has local uniformization. -/
theorem localUniformization_dimFour (p : ℕ) (hp : p.Prime) (k F : Type u) [Field k]
    [IsAlgClosed k] [CharP k p] [Field F] [Algebra k F] (hF : IsFunctionField k F)
    (V : ValuationSubring F) (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (m s : ℕ) (x : Fin m → F) (t₁ : F) (hm : 0 < m) (hs : 1 ≤ s) (hms : m + s = 4)
    (htr : Algebra.trdeg k F = 4) (hd : IsCompleteOverFirstLevel k V x t₁) :
    HasLocalUniformization k V :=
  localUniformizationCompleteFirstLevel_holds p hp k F hF V hk hV m s x t₁ hm hs
    (by rw [hms]; exact_mod_cast htr) hd

/-- **Target T4 in the closure form, the property M** (Volume 9, Theorem 8.1.2 of the handbook, box A4 of the issue). The element `t₁` lies in a valued field `Ω` over `F`, and `F` lies in the closure of `k(x, t₁)`. Then `F` has the property M. -/
theorem propertyMCompleteFirstLevelClosure_holds (p : ℕ) :
    T4ClosureForm.PropertyMCompleteFirstLevelClosure.{u} p :=
  T4ClosureForm.propertyMCompleteFirstLevelClosure_of_rationalFieldM (rationalFieldM_holds p)

/-- **Target T4 in the closure form, local uniformization** (Volume 9, Corollary 8.1.3 of the handbook, box A4 of the issue). The hypotheses are those of `Singularity.T4Final.propertyMCompleteFirstLevelClosure_holds`. The conclusion is that `V` has local uniformization. -/
theorem localUniformizationCompleteFirstLevelClosure_holds (p : ℕ) :
    T4ClosureForm.LocalUniformizationCompleteFirstLevelClosure.{u} p :=
  T4ClosureForm.localUniformizationCompleteFirstLevelClosure_of_rationalFieldM
    (rationalFieldM_holds p)

/-- **Target T4 in the closure form, the henselian rationality** (Volume 9, Theorem 8.1.2 of the handbook, box A4 of the issue). This is `Singularity.T4ClosureForm.henselianRationalCompleteFirstLevelClosure_holds`. -/
theorem henselianRationalCompleteFirstLevelClosure_holds (p : ℕ) :
    T4ClosureForm.HenselianRationalCompleteFirstLevelClosure.{u} p :=
  T4ClosureForm.henselianRationalCompleteFirstLevelClosure_holds p

end T4Final

end Singularity

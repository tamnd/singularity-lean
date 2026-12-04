/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3ClosurePDegree
import Singularity.Valuation.T1Henselization

/-!
# A complete field of rank one is henselian

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B8 of the proof tree. It gives fact (F2) of Section 7.2 of Volume 9 of the handbook (Section 6.8 in Chapter 6), a field that is complete for a valuation of rank one is henselian, in the form that the henselization uses. The proof of Proposition 7.4.18 (Proposition 6.9.8) uses this fact in Steps 1 and 2, and the proof of Proposition 7.4.25 (statement 1 gives statement 3) uses it for the closure of `k(y, t)`.

## Main results

* `Singularity.T3HenselComplete.henselianLocalRing_of_isHenselianIn`: if conjugates over a subfield `H` of an algebraically closed valued field `Ω` have the same value (`T3AxSenTate.IsHenselianIn`), then the valuation ring of `H` is a henselian local ring.
* `Singularity.T3HenselComplete.isHenselianIn_iff_henselianLocalRing`: the two forms of "henselian" are the same.
* `Singularity.T3HenselComplete.henselianLocalRing_of_isClosed`: fact (F2). Let `Ω` be algebraically closed and complete for a valuation with values in `ℝ≥0`. Then the valuation ring of each closed subfield with a valuation that is not trivial is a henselian local ring.
* `Singularity.T3HenselComplete.isHenselianIn_of_isClosed`: the same for an intermediate field `E` of `Ω | K`, in the form `Singularity.IsHenselianIn` of the henselization.
* `Singularity.T3HenselComplete.henselization_le_of_isClosed`: Lemma 3.52.1, part 1, with fact (F2). If `F ≤ E`, `E` is closed and the valuation is not trivial on `F`, then the henselization of `F` in `Ω` lies in `E`.

## The proof

The repository has the fact in the form of conjugates (`T3ClosurePDegree.isHenselianIn_of_isClosed`, by the spectral norm). If `x` and `x'` are conjugate over `H` and `c ∈ H`, then `x - c` and `x' - c` are conjugate over `H`, so they have the same value. So `v (x - c) < 1` gives `v (x' - c) < 1`, and `henselianLocalRing_of_valuation_lt_one` gives that the valuation ring of `H` is henselian. The converse is `valuation_eq_of_isConjRoot_of_henselian`. The valuation ring of `v` has a valuation that is equivalent to `v`, so the values move between the two valuations.

## The scope

* The field `Ω` is algebraically closed and complete. In the handbook `Ω` is the completion of an algebraic closure of `F̂`, which is algebraically closed by fact (F6), and each complete field of rank one in the proof is a closed subfield of `Ω`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.2: fact (F2).
* The handbook, Volume 9, Section 3.52: Lemma 3.52.1, part 1.
* The handbook, Volume 9, Section 7.4: Propositions 7.4.18 and 7.4.25.
* The handbook, Volume 9, Sections 6.8 and 6.9: Proposition 6.9.8.
-/

open scoped NNReal

namespace Singularity

namespace T3HenselComplete

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0]

/-- **Conjugates with equal values give a henselian valuation ring.** Let `Ω` be algebraically closed, and let `H` be a subfield of `Ω` such that conjugates over `H` have the same value. Then the valuation ring of `H` is a henselian local ring. -/
theorem henselianLocalRing_of_isHenselianIn [IsAlgClosed Ω] {H : Subfield Ω}
    (hH : T3AxSenTate.IsHenselianIn H) :
    HenselianLocalRing
      ((Valued.v : Valuation Ω ℝ≥0).valuationSubring.comap (algebraMap H Ω)) := by
  have e := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  refine henselianLocalRing_of_valuation_lt_one _ fun x x' hx hxx' c hc => ?_
  have hv := hH _ _ (hx.isIntegral.sub isIntegral_algebraMap) (hxx'.sub_algebraMap c)
  rw [← e.lt_one_iff_lt_one] at hc ⊢
  rwa [hv]

/-- **A henselian valuation ring gives conjugates with equal values.** Let `Ω` be algebraically closed, and let `H` be a subfield of `Ω` whose valuation ring is a henselian local ring. Then conjugates over `H` have the same value. -/
theorem isHenselianIn_of_henselianLocalRing [IsAlgClosed Ω] {H : Subfield Ω}
    (hH : HenselianLocalRing
      ((Valued.v : Valuation Ω ℝ≥0).valuationSubring.comap (algebraMap H Ω))) :
    T3AxSenTate.IsHenselianIn H := fun _ _ hx hxy =>
  (Valuation.IsEquiv.eq_iff
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0))).2
    (valuation_eq_of_isConjRoot_of_henselian _ hx hxy)

/-- **The two forms of henselian agree.** For a subfield `H` of an algebraically closed valued field `Ω`, conjugates over `H` have the same value if and only if the valuation ring of `H` is a henselian local ring. -/
theorem isHenselianIn_iff_henselianLocalRing [IsAlgClosed Ω] {H : Subfield Ω} :
    T3AxSenTate.IsHenselianIn H ↔
      HenselianLocalRing
        ((Valued.v : Valuation Ω ℝ≥0).valuationSubring.comap (algebraMap H Ω)) :=
  ⟨henselianLocalRing_of_isHenselianIn, isHenselianIn_of_henselianLocalRing⟩

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] [IsAlgClosed Ω] [CompleteSpace Ω]

/-- **A complete field of rank one is henselian.** Fact (F2) of Volume 9, Section 7.2, of the handbook. Let `Ω` be algebraically closed and complete for a valuation with values in `ℝ≥0`, and let `H` be a closed subfield of `Ω` with a valuation that is not trivial. Then the valuation ring of `H` is a henselian local ring. -/
theorem henselianLocalRing_of_isClosed {H : Subfield Ω} (hHc : IsClosed (H : Set Ω))
    (hHv : ∃ x ∈ H, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) :
    HenselianLocalRing
      ((Valued.v : Valuation Ω ℝ≥0).valuationSubring.comap (algebraMap H Ω)) :=
  henselianLocalRing_of_isHenselianIn (T3ClosurePDegree.isHenselianIn_of_isClosed hHc hHv)

variable {K : Type*} [Field K] [Algebra K Ω]

/-- **A closed intermediate field is henselian.** Fact (F2) in the form `Singularity.IsHenselianIn` of the henselization. Let `E` be an intermediate field of `Ω | K` that is closed in `Ω`, with a valuation that is not trivial. Then `E` is henselian for the valuation of `Ω`. -/
theorem isHenselianIn_of_isClosed {E : IntermediateField K Ω} (hEc : IsClosed (E : Set Ω))
    (hEv : ∃ x ∈ E, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) :
    IsHenselianIn (Valued.v : Valuation Ω ℝ≥0) E := by
  have hH := T3ClosurePDegree.isHenselianIn_of_isClosed (H := E.toSubfield) hEc hEv
  have e := Valuation.isEquiv_valuation_valuationSubring (Valued.v : Valuation Ω ℝ≥0)
  refine henselianLocalRing_of_valuation_lt_one _ fun x x' hx hxx' c hc => ?_
  have hv := hH (x - algebraMap E Ω c) (x' - algebraMap E Ω c)
    (hx.isIntegral.sub isIntegral_algebraMap) (hxx'.sub_algebraMap c)
  rw [← e.lt_one_iff_lt_one] at hc ⊢
  rwa [hv]

/-- **The henselization lies in each closed field.** Lemma 3.52.1, part 1, of Volume 9 of the handbook, with fact (F2). Let `F ≤ E` be intermediate fields of `Ω | K`, let `E` be closed in `Ω`, and let the valuation be not trivial on `F`. Then the henselization of `F` in `Ω` lies in `E`. -/
theorem henselization_le_of_isClosed {F E : IntermediateField K Ω} (hFE : F ≤ E)
    (hEc : IsClosed (E : Set Ω)) (hFv : ∃ x ∈ F, Valued.v x ≠ 0 ∧ Valued.v x ≠ 1) :
    henselization (Valued.v : Valuation Ω ℝ≥0) F ≤ E :=
  (isHenselizationIn_henselization _ F).le_of_isHenselianIn E
    (isHenselianIn_of_isClosed hEc (hFv.imp fun _ h => ⟨hFE h.1, h.2⟩)) hFE

end T3HenselComplete

end Singularity

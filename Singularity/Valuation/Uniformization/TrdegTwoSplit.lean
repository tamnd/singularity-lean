/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Abhyankar.PerfectUniformization
import Singularity.Valuation.LocalUniformizationCells
import Singularity.Valuation.UniformizationCorollaries

/-!
# Local uniformization in transcendence degree 2: the split into a proved part and the hard rest

Let `k` be a field, let `K/k` be a function field with `trdeg_k K = 2`, and let `V` be a valuation of `K/k`. This file splits the hypothesis `LocalUniformizationTrdegTwo` (Volume 5, Proposition 3.1.2 of the handbook) into a part that the library proves and a smaller rest, the hypothesis `Singularity.LocalUniformizationTrdegTwoHard`. The file `Singularity/Valuation/Uniformization/TrdegTwoHard.lean` explains the split, proves that the rest has rational rank 1 over a perfect field, and uses the rest in the main reduction in dimension 4.

The file is short and imports only files of the main line, so that the main line (the files of Propositions 22.3.4 and 22.3.5) can use the weak hypothesis.

## Main definitions

* `Singularity.IsBelowAbhyankar`: the rational rank of `V` is less than the transcendence degree of `E` over `k`. The definition does not use an algebra structure on `V`. For a residue field that is algebraic over `k`, it is the negation of `IsAbhyankarValuation`.
* `Singularity.LocalUniformizationTrdegTwoHard`: `LocalUniformizationTrdegTwo` for the hard rest only. This is a hypothesis.

## Main results

* `Singularity.isBelowAbhyankar_iff_not_isAbhyankarValuation`: for a residue field that is algebraic over `k`, `IsBelowAbhyankar` is the negation of `IsAbhyankarValuation`.
* `Singularity.hasLocalUniformization_of_trdeg_eq_two`: the case split for one valuation.
* `Singularity.localUniformizationTrdegTwoHard_of_localUniformizationTrdegTwo` and `Singularity.localUniformizationTrdegTwo_of_hard`: the two directions. The old and the new hypothesis are equivalent (`Singularity.localUniformizationTrdegTwo_iff_hard`).

## What is not proved

The library does not prove `LocalUniformizationTrdegTwoHard`. It is a known theorem ([Abh56], [Lip78]), and it is an explicit hypothesis.

## References

* Volume 5, Proposition 3.1.2 and Theorem 2.2.1 of the handbook.
* [Abh56] S. Abhyankar, *Local uniformization on algebraic surfaces over ground fields of characteristic p ≠ 0*, Ann. of Math. 63 (1956).
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. 107 (1978).
-/

open IsLocalRing

universe u

namespace Singularity

section Below

variable (k : Type*) [Field k] {E : Type*} [Field E] [Algebra k E]

/-- **The rational rank is less than the transcendence degree.** The rational rank of the valuation subring `V` of `E` is less than `trdeg_k E`. The definition does not use an algebra structure on `V`, so it applies to the restriction of `V` to each subfield. For a residue field that is algebraic over `k`, it says that `V` is not an Abhyankar valuation (`Singularity.isBelowAbhyankar_iff_not_isAbhyankarValuation`). -/
def IsBelowAbhyankar (V : ValuationSubring E) : Prop :=
  rationalRank V < Algebra.trdeg k E

variable {k}

/-- **A valuation with an algebraic residue field is Abhyankar if and only if its rational rank is the transcendence degree.** Let `V` be a valuation of `E/k` with a residue field that is algebraic over `k`. Then `IsBelowAbhyankar k V` holds if and only if `V` is not an Abhyankar valuation. The direction from right to left uses the inequality of Abhyankar (`Singularity.abhyankar_inequality`). -/
theorem isBelowAbhyankar_iff_not_isAbhyankarValuation (V : ValuationSubring E) [Algebra k V]
    [IsScalarTower k V E] (hV : Algebra.IsAlgebraic k (ResidueField V)) :
    IsBelowAbhyankar k V ↔ ¬ IsAbhyankarValuation k V := by
  have h0 : Algebra.trdeg k (ResidueField V) = 0 := trdeg_eq_zero_iff.2 hV
  have hle : rationalRank V ≤ Algebra.trdeg k E := by
    have h := abhyankar_inequality V (k := k)
    rwa [h0, add_zero] at h
  rw [IsAbhyankarValuation, h0, add_zero]
  exact ⟨fun h => h.ne, fun h => lt_of_le_of_ne hle h⟩

end Below

section Split

/-- **Local uniformization in transcendence degree 2, for the hard rest only.** Let `k` be a field of any characteristic, let `K/k` be a function field with `trdeg_k K = 2`, and let `V` be a valuation of `K/k` with a residue field that is algebraic over `k`. Assume that the rational rank of `V` is less than 2 (`IsBelowAbhyankar k V`), or that the residue field is not separable over `k`. Then `V` has local uniformization.

This is a hypothesis. The library does not prove it. It is weaker than `LocalUniformizationTrdegTwo` (`Singularity.localUniformizationTrdegTwoHard_of_localUniformizationTrdegTwo`). The valuations of the first kind have rational rank 1 (`Singularity.rationalRank_eq_one_of_trdeg_eq_two`). The valuations of the second kind are Abhyankar valuations over an imperfect field `k`. Over a perfect field only the first kind occurs (`Singularity.isBelowAbhyankar_or_not_isSeparable_iff_of_perfectField`). -/
def LocalUniformizationTrdegTwoHard : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K], IsFunctionField k K →
    Algebra.trdeg k K = 2 → ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
      Algebra.IsAlgebraic k (ResidueField V) →
        (IsBelowAbhyankar k V ∨ ¬ Algebra.IsSeparable k (ResidueField V)) →
          HasLocalUniformization k V

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- **The case split in transcendence degree 2.** Let `K/k` be a function field with `trdeg_k K = 2`, and let `V` be a valuation of `K/k`. Assume local uniformization of `V` in the case where the residue field is algebraic over `k` and the rational rank is less than 2 or the residue field is not separable over `k`. Then `V` has local uniformization.

If the residue field is not algebraic over `k`, then `Singularity.hasLocalUniformization_of_trdeg_eq_two_of_one_le` gives it. If it is algebraic, separable over `k` and the rational rank is 2, then `V` is an Abhyankar valuation, the residue field is separably generated over `k`, and `localUniformization_abhyankar` gives it. The library proves that theorem (`Singularity.localUniformization_abhyankar_holds`). -/
theorem hasLocalUniformization_of_trdeg_eq_two
    (hK : IsFunctionField k K) (htr : Algebra.trdeg k K = 2)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hhard : Algebra.IsAlgebraic k (ResidueField V) →
      (IsBelowAbhyankar k V ∨ ¬ Algebra.IsSeparable k (ResidueField V)) →
        HasLocalUniformization k V) :
    HasLocalUniformization k V := by
  by_cases h0 : residueTrdeg k V = 0
  · have hVa : Algebra.IsAlgebraic k (ResidueField V) := (residueTrdeg_eq_zero_iff V).1 h0
    by_cases hB : IsBelowAbhyankar k V
    · exact hhard hVa (Or.inl hB)
    by_cases hs : Algebra.IsSeparable k (ResidueField V)
    · have hA : IsAbhyankarValuation k V := by
        by_contra hA
        exact hB ((isBelowAbhyankar_iff_not_isAbhyankarValuation V hVa).2 hA)
      exact localUniformization_abhyankar_holds k K hK V hA inferInstance
    · exact hhard hVa (Or.inr hs)
  · exact hasLocalUniformization_of_trdeg_eq_two_of_one_le hK htr V
      (Cardinal.one_le_iff_ne_zero.mpr h0)

/-- **The new hypothesis is weaker.** `LocalUniformizationTrdegTwo` gives `LocalUniformizationTrdegTwoHard`. -/
theorem localUniformizationTrdegTwoHard_of_localUniformizationTrdegTwo
    (H : LocalUniformizationTrdegTwo.{u}) : LocalUniformizationTrdegTwoHard.{u} :=
  fun k K _ _ _ hK htr V _ _ _ _ => H k K hK htr V

/-- **The new hypothesis gives the old hypothesis.** `LocalUniformizationTrdegTwoHard` gives `LocalUniformizationTrdegTwo`, over each field. The proof uses the theorem of Knaf and Kuhlmann, which is proved (`Singularity.localUniformization_abhyankar_holds`). -/
theorem localUniformizationTrdegTwo_of_hard
    (H : LocalUniformizationTrdegTwoHard.{u}) : LocalUniformizationTrdegTwo.{u} :=
  fun k K _ _ _ hK htr V _ _ => hasLocalUniformization_of_trdeg_eq_two hK htr V (H k K hK htr V)

/-- **The two hypotheses are equivalent.** The proof uses the theorem of Knaf and Kuhlmann, which is proved (`Singularity.localUniformization_abhyankar_holds`). -/
theorem localUniformizationTrdegTwo_iff_hard :
    LocalUniformizationTrdegTwo.{u} ↔ LocalUniformizationTrdegTwoHard.{u} :=
  ⟨localUniformizationTrdegTwoHard_of_localUniformizationTrdegTwo,
    localUniformizationTrdegTwo_of_hard⟩

end Split

end Singularity

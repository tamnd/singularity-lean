/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.OpenCaseNonAbhyankar
import Singularity.Valuation.UniformizationCorollaries
import Singularity.Valuation.ValuationRingProperties

/-!
# Local uniformization in transcendence degree 2: the hard rest

The main reduction `Singularity.resolutionDimFourCharP_of_problemW_nonAbhyankar` of `Singularity/Valuation/OpenCaseNonAbhyankar.lean` has the hypothesis `LocalUniformizationTrdegTwo` (Volume 5, Proposition 3.1.2 of the handbook): each valuation of a function field of transcendence degree 2 over any field has local uniformization. This file makes the hypothesis smaller. It removes the valuations that the library already handles and the Abhyankar valuations with a separable residue field, which the theorem of Knaf and Kuhlmann [KK05] (`localUniformization_abhyankar`) handles. That theorem is a published result, but the library does not prove it. It is an explicit hypothesis here.

Let `k` be a field, let `K/k` be a function field with `trdeg_k K = 2`, and let `V` be a valuation of `K/k` with rational rank `r` and residue transcendence degree `s`. The inequality of Abhyankar gives `r + s ≤ 2`. There are three cases.

1. `s ≥ 1`. The library proves local uniformization with no hypothesis (`Singularity.hasLocalUniformization_of_trdeg_eq_two_of_one_le`).
2. `s = 0` and `r = 2`. Then `V` is an Abhyankar valuation. If the residue field is separable over `k`, then it is separably generated over `k`, and `localUniformization_abhyankar` gives local uniformization. Over a perfect field `k` the residue field is always separable over `k`. Over an imperfect field `k` it need not be separable, and then the premise of `localUniformization_abhyankar` fails.
3. `s = 0` and `r ≤ 1`. Then `r = 1` (`Singularity.rationalRank_eq_one_of_trdeg_eq_two`). This is the hard rest.

The weak hypothesis `Singularity.LocalUniformizationTrdegTwoHard` asks for local uniformization only for the valuations with an algebraic residue field and with `r < 2` or a residue field that is not separable over `k`. Over a perfect field these are the valuations with an algebraic residue field and rational rank 1 (`Singularity.isBelowAbhyankar_or_not_isSeparable_iff_of_perfectField`).

## Main definitions

* `Singularity.LocalUniformizationTrdegTwoHard`: `LocalUniformizationTrdegTwo` for the hard rest only. This is a hypothesis.

## Main results

* `Singularity.rationalRank_ne_zero_of_isAlgebraic_residueField`: a valuation with an algebraic residue field of a field that is not algebraic over `k` has a rational rank that is not 0.
* `Singularity.rationalRank_eq_one_of_trdeg_eq_two`: in transcendence degree 2, a valuation with an algebraic residue field that is not Abhyankar has rational rank 1.
* `Singularity.hasLocalUniformization_of_trdeg_eq_two`: the case split for one valuation.
* `Singularity.hasLocalUniformization_of_trdeg_eq_two_of_perfectField`: over a perfect field, only rational rank 1 with an algebraic residue field stays.
* `Singularity.localUniformizationTrdegTwoHard_of_localUniformizationTrdegTwo` and `Singularity.localUniformizationTrdegTwo_of_hard`: the two directions. With `localUniformization_abhyankar`, the old and the new hypothesis are equivalent (`Singularity.localUniformizationTrdegTwo_iff_hard`).
* `Singularity.resolutionDimFourCharP_of_problemW_trdegTwoHard`: the main reduction with the weak hypothesis.

## What is not proved

The library does not prove `localUniformization_abhyankar` or `LocalUniformizationTrdegTwoHard`. Both are known theorems ([KK05], and [Abh56], [Lip78]), and both are explicit hypotheses. So the gain is a split of `LocalUniformizationTrdegTwo` into a part that the library proves, a published part and a smaller rest.

The rest contains two kinds of valuations. The first kind is the valuations with an algebraic residue field and rational rank 1, over each field `k`. The second kind is the Abhyankar valuations with a residue field that is algebraic and not separable over `k`, over an imperfect field `k` only. The main reduction needs `LocalUniformizationTrdegTwo` over fields that are not perfect, also for a perfect base field: the reduction of `Singularity.hasLocalUniformization_of_residueTrdeg_ne_zero` changes the ground field to a purely transcendental extension. So the second kind stays in the hypothesis. A form of the theorem of Knaf and Kuhlmann without the separability premise would remove it. The library does not state such a form.

The file does not prove that a valuation of the first kind has rank 1. It proves only that its rational rank is 1. This file does not prove resolution in dimension 4.

## References

* Volume 5, Proposition 3.1.2 and Theorem 2.2.1 of the handbook.
* [Abh56] S. Abhyankar, *Local uniformization on algebraic surfaces over ground fields of characteristic p ≠ 0*, Ann. of Math. 63 (1956).
* [KK05] H. Knaf and F.-V. Kuhlmann, *Abhyankar places admit local uniformization in any characteristic*, Ann. Sci. École Norm. Sup. 38 (2005).
* [Lip78] J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. 107 (1978).
-/

open IsLocalRing Polynomial

universe u

namespace Singularity

section RationalRank

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The rational rank is not 0.** Let `V` be a valuation of `K/k` with a residue field that is algebraic over `k`, and let `trdeg_k K ≠ 0`. Then the rational rank of `V` is not 0.

If the rational rank is 0, then the value group is trivial, so `V` is a field and `V = K`. Then each `x ∈ K` lies in `V`, and its residue is algebraic over `k`: there is a nonzero `q ∈ k[X]` such that `q(x)` is not a unit of `V`. Since `V = K`, this gives `q(x) = 0`. So `K` is algebraic over `k`, and `trdeg_k K = 0`. -/
theorem rationalRank_ne_zero_of_isAlgebraic_residueField (htr : Algebra.trdeg k K ≠ 0)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hV : Algebra.IsAlgebraic k (ResidueField V)) : rationalRank V ≠ 0 := by
  intro h0
  rw [rationalRank_eq_rank_int, rank_zero_iff] at h0
  have hT : V = ⊤ := by
    by_contra h
    exact not_isField_of_ne_top h (isField_of_subsingleton_units_valueGroup V h0)
  have hmem : ∀ y : K, y ∈ V := fun y => by
    rw [hT]
    exact ValuationSubring.mem_top y
  have hR := (isResidueAlgebraic_iff V).2 hV
  refine htr (trdeg_eq_zero_iff.2 ⟨fun x => ?_⟩)
  obtain ⟨q, hq, hz⟩ := hR x (hmem x)
  refine ⟨q, hq, ?_⟩
  by_contra hne
  exact hz _ (hmem _) (mul_inv_cancel₀ hne)

/-- **The hard rest has rational rank 1.** Let `trdeg_k K = 2`, and let `V` be a valuation of `K/k` with a residue field that is algebraic over `k` and a rational rank less than 2 (`IsBelowAbhyankar k V`). Then the rational rank of `V` is 1. -/
theorem rationalRank_eq_one_of_trdeg_eq_two (htr : Algebra.trdeg k K = 2)
    (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hV : Algebra.IsAlgebraic k (ResidueField V)) (hB : IsBelowAbhyankar k V) :
    rationalRank V = 1 := by
  have hne := rationalRank_ne_zero_of_isAlgebraic_residueField
    (by rw [htr]; exact two_ne_zero) V hV
  have hlt : rationalRank V < ((2 : ℕ) : Cardinal) := by
    have h : rationalRank V < Algebra.trdeg k K := hB
    rw [htr] at h
    exact_mod_cast h
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp (hlt.trans Cardinal.natCast_lt_aleph0)
  rw [hr] at hlt hne ⊢
  have h2 : r < 2 := by exact_mod_cast hlt
  have h0 : r ≠ 0 := by
    rintro rfl
    exact hne Nat.cast_zero
  obtain rfl : r = 1 := by omega
  exact Nat.cast_one

/-- **Over a perfect field the hard rest is rational rank 1.** Let `k` be perfect, let `trdeg_k K = 2`, and let `V` be a valuation of `K/k` with a residue field that is algebraic over `k`. Then the residue field is separable over `k`. So the premise of `LocalUniformizationTrdegTwoHard` holds if and only if the rational rank of `V` is 1. -/
theorem isBelowAbhyankar_or_not_isSeparable_iff_of_perfectField [PerfectField k]
    (htr : Algebra.trdeg k K = 2) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hV : Algebra.IsAlgebraic k (ResidueField V)) :
    (IsBelowAbhyankar k V ∨ ¬ Algebra.IsSeparable k (ResidueField V)) ↔ rationalRank V = 1 := by
  have := hV
  have hs : Algebra.IsSeparable k (ResidueField V) := inferInstance
  constructor
  · rintro (hB | hn)
    · exact rationalRank_eq_one_of_trdeg_eq_two htr V hV hB
    · exact absurd hs hn
  · intro h1
    left
    change rationalRank V < Algebra.trdeg k K
    rw [h1, htr]
    exact Cardinal.one_lt_two

end RationalRank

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

/-- **The case split in transcendence degree 2.** Let `K/k` be a function field with `trdeg_k K = 2`, and let `V` be a valuation of `K/k`. Assume the theorem of Knaf and Kuhlmann (`localUniformization_abhyankar`), and assume local uniformization of `V` in the case where the residue field is algebraic over `k` and the rational rank is less than 2 or the residue field is not separable over `k`. Then `V` has local uniformization.

If the residue field is not algebraic over `k`, then `Singularity.hasLocalUniformization_of_trdeg_eq_two_of_one_le` gives it. If it is algebraic, separable over `k` and the rational rank is 2, then `V` is an Abhyankar valuation, the residue field is separably generated over `k`, and `localUniformization_abhyankar` gives it. -/
theorem hasLocalUniformization_of_trdeg_eq_two (habh : localUniformization_abhyankar.{u})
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
      exact habh k K hK V hA inferInstance
    · exact hhard hVa (Or.inr hs)
  · exact hasLocalUniformization_of_trdeg_eq_two_of_one_le hK htr V
      (Cardinal.one_le_iff_ne_zero.mpr h0)

/-- **The case split over a perfect field.** Let `k` be a perfect field, let `K/k` be a function field with `trdeg_k K = 2`, and let `V` be a valuation of `K/k`. Assume the theorem of Knaf and Kuhlmann (`localUniformization_abhyankar`), and assume local uniformization of `V` in the case where the residue field is algebraic over `k` and the rational rank is 1. Then `V` has local uniformization. -/
theorem hasLocalUniformization_of_trdeg_eq_two_of_perfectField [PerfectField k]
    (habh : localUniformization_abhyankar.{u}) (hK : IsFunctionField k K)
    (htr : Algebra.trdeg k K = 2) (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K]
    (hhard : Algebra.IsAlgebraic k (ResidueField V) → rationalRank V = 1 →
      HasLocalUniformization k V) :
    HasLocalUniformization k V :=
  hasLocalUniformization_of_trdeg_eq_two habh hK htr V fun hVa h =>
    hhard hVa ((isBelowAbhyankar_or_not_isSeparable_iff_of_perfectField htr V hVa).1 h)

/-- **The new hypothesis is weaker.** `LocalUniformizationTrdegTwo` gives `LocalUniformizationTrdegTwoHard`. -/
theorem localUniformizationTrdegTwoHard_of_localUniformizationTrdegTwo
    (H : LocalUniformizationTrdegTwo.{u}) : LocalUniformizationTrdegTwoHard.{u} :=
  fun k K _ _ _ hK htr V _ _ _ _ => H k K hK htr V

/-- **The new hypothesis and the theorem of Knaf and Kuhlmann give the old hypothesis.** `LocalUniformizationTrdegTwoHard` and `localUniformization_abhyankar` give `LocalUniformizationTrdegTwo`, over each field. -/
theorem localUniformizationTrdegTwo_of_hard (habh : localUniformization_abhyankar.{u})
    (H : LocalUniformizationTrdegTwoHard.{u}) : LocalUniformizationTrdegTwo.{u} :=
  fun k K _ _ _ hK htr V _ _ => hasLocalUniformization_of_trdeg_eq_two habh hK htr V (H k K hK htr V)

/-- **With the theorem of Knaf and Kuhlmann, the two hypotheses are equivalent.** -/
theorem localUniformizationTrdegTwo_iff_hard (habh : localUniformization_abhyankar.{u}) :
    LocalUniformizationTrdegTwo.{u} ↔ LocalUniformizationTrdegTwoHard.{u} :=
  ⟨localUniformizationTrdegTwoHard_of_localUniformizationTrdegTwo,
    localUniformizationTrdegTwo_of_hard habh⟩

end Split

section Reduction

/-- **Resolution in dimension 4 from Problem W, with the weak hypothesis in transcendence degree 2.** This is `resolutionDimFourCharP_of_problemW_nonAbhyankar` with `LocalUniformizationTrdegTwo` replaced by the weaker `LocalUniformizationTrdegTwoHard`. The theorem of Knaf and Kuhlmann (`localUniformization_abhyankar`) is already a hypothesis of `resolutionDimFourCharP_of_problemW_nonAbhyankar`, so there is no added hypothesis. The library does not prove these hypotheses, and this theorem does not prove resolution in dimension 4. -/
theorem resolutionDimFourCharP_of_problemW_trdegTwoHard
    (hW : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      ProblemW.{u} p 4 k)
    (hout : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      FoliatedLogMonomializationOutsideOpenCaseNonAbhyankar.{u} p 4 k)
    (htem : localUniformization_inseparable.{u})
    (hmono : ∀ p : ℕ, p.Prime → ∀ (k : Type u) [Field k] [CharP k p] [PerfectField k],
      MonomialInseparableStepResidueAlgebraic.{u} p 4 k)
    (habh : localUniformization_abhyankar.{u})
    (hperf : LocalUniformizationOfPerfectFour.{u})
    (htwo : LocalUniformizationTrdegTwoHard.{u}) (hthree : localUniformization_three.{u})
    (hpatch : resolution_of_localUniformization_four.{u}) :
    ResolutionDimFourCharP.{u} :=
  resolutionDimFourCharP_of_problemW_nonAbhyankar hW hout htem hmono habh hperf
    (localUniformizationTrdegTwo_of_hard habh htwo) hthree hpatch

end Reduction

end Singularity

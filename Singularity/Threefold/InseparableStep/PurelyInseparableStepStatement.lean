/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.LocalUniformizationCells
import Singularity.Valuation.Temkin.PthPowerApproximation

/-!
# The statement of Target T7: one purely inseparable step of degree p

This file states Target T7 of the milestone HR4 as a definition of type `Prop`. Let `k` be an algebraically closed field of characteristic `p`, let `K/k` be a function field of transcendence degree `n`, and let `V` be a valuation of `K/k` of rank 1 with residue field `k`. Assume that `V` has local uniformization. Let `a ∈ K` not be a `p`-th power, and let `L = K(z)` with `z ^ p = a`. Target T7 asks that the extension `W` of `V` to `L` has local uniformization. This is one step `z ^ p = a` of the tower of Volume 9, Theorem 2.8.3 of the handbook. The statement is open for `n ≥ 4` and `p` prime. The definition is a `Prop`. It is not an axiom, and no theorem of the library assumes it. Nothing in this file proves local uniformization.

The file also states the two cases of the step (Volume 9, Definition 2.8.5 of the handbook). Let `A(a)` be the set of the values `v(a - h ^ p)` for `h ∈ K`. The step is in case R if `A(a)` has a largest element in additive notation, and in case D if it has no largest element. In case R the step is ramified, and in case D it is immediate, so it has a defect. The file proves that the two case statements together are equivalent to the statement of Target T7. This is only the case split. It does not prove a case.

## Main definitions

* `Singularity.HasBestPthPowerApproximation`: the set `A(a)` has a largest element in additive notation, that is case R.
* `Singularity.LocalUniformizationPthRootStep`: the statement of Target T7 for the transcendence degree `n`.
* `Singularity.LocalUniformizationPthRootStepRamified`: the statement of Target T7 in case R.
* `Singularity.LocalUniformizationPthRootStepDefect`: the statement of Target T7 in case D.
* `Singularity.LocalUniformizationPthRootStepFour`: the statement of Target T7 in dimension 4.

## Main results

* `Singularity.ne_pow_of_not_hasBestPthPowerApproximation`: in case D, the element `a` is not a `p`-th power.
* `Singularity.localUniformizationPthRootStep_of_cases`: the two case statements give the statement of Target T7.
* `Singularity.localUniformizationPthRootStepRamified_of_pthRootStep` and `Singularity.localUniformizationPthRootStepDefect_of_pthRootStep`: the statement of Target T7 gives each case statement.
* `Singularity.localUniformizationPthRootStep_iff_cases`: the statement of Target T7 is equivalent to the two case statements together.
* `Singularity.localUniformizationPthRootStepFour_of_cases`: the two case statements in dimension 4 give the statement of Target T7 in dimension 4.

## The proof

Each element `a` is in case R or in case D. So the two case statements give the statement of Target T7. Each case statement has one more hypothesis than the statement of Target T7, so the statement of Target T7 gives each case statement. In case D, if `a = b ^ p`, then `v(a - b ^ p) = 0` is the largest element of `A(a)` in additive notation (`Singularity.ne_pow_of_not_exists`). So in case D the element `a` is not a `p`-th power.

## The choices

The field `k` is algebraically closed (`IsAlgClosed k`) and has characteristic `p` (`CharP k p`). The function field, the transcendence degree `trdeg_k K = n`, the rank 1 condition `ringKrullDim V = 1` and the residue field condition have the form of `Singularity.LocalUniformizationDefectOneFinitelyGenerated`. The residue field is `k` when the map `algebraMap k (ResidueField V)` is surjective. The hypothesis on `V` is `HasLocalUniformization k V`.

The file does not build the field `K(a ^ (1/p))`. The statement asks the conclusion for each field `L` with `[Algebra K L]` and `[Algebra k L]` over `K`, each `z ∈ L` with `z ^ p = a` and `Algebra.adjoin K {z} = ⊤`, and each valuation subring `W` of `L` with `W.comap (algebraMap K L) = V`. The condition `Algebra.adjoin K {z} = ⊤` is the hypothesis `hL` of `Singularity.range_eq_of_not_exists`. The condition `W.comap (algebraMap K L) = V` is the form of `Singularity.LocalUniformizationInseparableStep`. For a purely inseparable extension `L/K` there is exactly one such `W` (`Singularity.existsUnique_valuationSubring_comap_eq`), so `W` is the unique extension of `V`.

The valuations are multiplicative, as in the file `Singularity/Valuation/Temkin/PthPowerApproximation.lean`. So the largest element of `A(a)` in additive notation is a smallest value `V.valuation (a - h ^ p)` in multiplicative notation. Case R is the form `∃ h, ∀ h', v (a - h ^ p) ≤ v (a - h' ^ p)` of `Singularity.valuation_sub_pow_ne_of_isLeast` and `Singularity.relIndex_valueGroup_eq_of_isLeast`. Case D is its negation, the hypothesis `hno` of `Singularity.range_eq_of_not_exists`.

## What is not proved

This file does not prove local uniformization for any valuation. The definition `Singularity.LocalUniformizationPthRootStep` is a statement. It is not a theorem of the library.

* Case R and case D are not proved. In case R the step is ramified, and Volume 9, Proposition 2.8.17 of the handbook gives a good ring after the step for the valuations of Section 3.50. Case D is the immediate step of Volume 9, Problem 2.8.19 of the handbook. It is open.
* The file does not prove that `L/K` is purely inseparable of degree `p`. So it does not prove a relation between the statement of Target T7 and `Singularity.LocalUniformizationInseparableStep`.
* The file does not state the monomial Jacobian statement of Volume 9, Definition 2.8.12 of the handbook, the normal form of an element with a monomial log Jacobian ideal (Proposition 2.8.10), or the property M. The library has no log Jacobian ideal along a valuation.
* The file does not prove that the class of Target T7 contains a valuation for a given `n`.

## References

* Volume 9, Section 2.8 of the handbook (one step along a valuation).
* Volume 5, Chapter 4, Section 4.6 of the handbook (the two cases of a purely inseparable step).
* [Tem13] M. Temkin, *Inseparable local uniformization*, J. Algebra 373 (2013).
-/

open IsLocalRing

universe u

namespace Singularity

section Cases

variable {K : Type*} [Field K]

/-- **Case R of a purely inseparable step.** The set `A(a)` of the values `v(a - h ^ p)` for `h ∈ K` has a largest element in additive notation. In multiplicative notation, there is `h ∈ K` with `v(a - h ^ p) ≤ v(a - h' ^ p)` for each `h' ∈ K`. This is the hypothesis `hmax` of `Singularity.valuation_sub_pow_ne_of_isLeast` for the valuation of `V`. Its negation is case D, the hypothesis `hno` of `Singularity.range_eq_of_not_exists`. -/
def HasBestPthPowerApproximation (p : ℕ) (V : ValuationSubring K) (a : K) : Prop :=
  ∃ h : K, ∀ h' : K, V.valuation (a - h ^ p) ≤ V.valuation (a - h' ^ p)

/-- **In case D the element is not a `p`-th power.** If `A(a)` has no largest element in additive notation, then `a` is not a `p`-th power in `K`. If `a = b ^ p`, then `v(a - b ^ p) = 0` is the largest element. -/
theorem ne_pow_of_not_hasBestPthPowerApproximation {p : ℕ} (V : ValuationSubring K) {a : K}
    (h : ¬ HasBestPthPowerApproximation p V a) (b : K) : b ^ p ≠ a :=
  fun hb => ne_pow_of_not_exists (p := p) (f := a) V.valuation h b hb.symm

end Cases

section Statements

/-- **The statement of Target T7 of the milestone HR4**, for the transcendence degree `n`: let `k` be an algebraically closed field with `CharP k p`, let `K` be a function field over `k` with `trdeg_k K = n`, and let `V` be a valuation of `K/k` of rank 1 (`dim V = 1`) with residue field `k` (the map from `k` to the residue field is surjective) that has local uniformization. Let `a ∈ K` not be a `p`-th power. Let `L` be an extension of `K` and of `k` with `z ∈ L`, `z ^ p = a` and `L = K[z]`, and let `W` be a valuation subring of `L` over `V`. Then `W` has local uniformization.

This is one step of degree `p` of the tower of Volume 9, Theorem 2.8.3 of the handbook. This is a definition of a proposition, not an axiom. It is open for `n ≥ 4` and `p` prime. The two case statements together are equivalent to it (`Singularity.localUniformizationPthRootStep_iff_cases`). -/
def LocalUniformizationPthRootStep (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          HasLocalUniformization k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                  HasLocalUniformization k W

/-- **The statement of Target T7 in case R**: the statement `Singularity.LocalUniformizationPthRootStep` for the elements `a` such that `A(a)` has a largest element in additive notation (`Singularity.HasBestPthPowerApproximation`). Then the step is ramified. This is a definition of a proposition, not an axiom. It is open for `n ≥ 4` and `p` prime. -/
def LocalUniformizationPthRootStepRamified (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          HasLocalUniformization k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            HasBestPthPowerApproximation p V a →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                  HasLocalUniformization k W

/-- **The statement of Target T7 in case D**: the statement `Singularity.LocalUniformizationPthRootStep` for the elements `a` such that `A(a)` has no largest element in additive notation. Then the step is immediate, so it has a defect. This is a definition of a proposition, not an axiom. It is open for `n ≥ 4` and `p` prime. Volume 9, Problem 2.8.19 of the handbook asks a related question on good rings in this case. -/
def LocalUniformizationPthRootStepDefect (p n : ℕ) : Prop :=
  ∀ (k K : Type u) [Field k] [IsAlgClosed k] [CharP k p] [Field K] [Algebra k K],
    IsFunctionField k K → Algebra.trdeg k K = n →
      ∀ (V : ValuationSubring K) [Algebra k V] [IsScalarTower k V K],
        ringKrullDim V = 1 → Function.Surjective (algebraMap k (ResidueField V)) →
          HasLocalUniformization k V → ∀ a : K, (∀ b : K, b ^ p ≠ a) →
            ¬ HasBestPthPowerApproximation p V a →
            ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (z : L),
              z ^ p = algebraMap K L a → Algebra.adjoin K {z} = ⊤ →
                ∀ W : ValuationSubring L, W.comap (algebraMap K L) = V →
                  HasLocalUniformization k W

/-- **The statement of Target T7 in dimension 4**: the statement `Singularity.LocalUniformizationPthRootStep` for `n = 4`. This is a definition of a proposition, not an axiom. It is open for `p` prime. -/
def LocalUniformizationPthRootStepFour (p : ℕ) : Prop :=
  LocalUniformizationPthRootStep.{u} p 4

end Statements

section CaseSplit

variable {p n : ℕ}

/-- **The two cases give the statement of Target T7.** Each element `a` is in case R or in case D, so the statement in case R and the statement in case D give the statement of Target T7. The theorem does not prove a case. -/
theorem localUniformizationPthRootStep_of_cases
    (hR : LocalUniformizationPthRootStepRamified.{u} p n)
    (hD : LocalUniformizationPthRootStepDefect.{u} p n) :
    LocalUniformizationPthRootStep.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hLU a ha L _ _ _ _ z hz hL W hW
  by_cases hc : HasBestPthPowerApproximation p V a
  · exact hR k K hK htr V hV hres hLU a ha hc L z hz hL W hW
  · exact hD k K hK htr V hV hres hLU a ha hc L z hz hL W hW

/-- **The statement of Target T7 gives the statement in case R.** The statement in case R has one more hypothesis. -/
theorem localUniformizationPthRootStepRamified_of_pthRootStep
    (h : LocalUniformizationPthRootStep.{u} p n) :
    LocalUniformizationPthRootStepRamified.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hLU a ha _ L _ _ _ _ z hz hL W hW
  exact h k K hK htr V hV hres hLU a ha L z hz hL W hW

/-- **The statement of Target T7 gives the statement in case D.** The statement in case D has one more hypothesis. -/
theorem localUniformizationPthRootStepDefect_of_pthRootStep
    (h : LocalUniformizationPthRootStep.{u} p n) :
    LocalUniformizationPthRootStepDefect.{u} p n := by
  intro k K _ _ _ _ _ hK htr V _ _ hV hres hLU a ha _ L _ _ _ _ z hz hL W hW
  exact h k K hK htr V hV hres hLU a ha L z hz hL W hW

/-- **The statement of Target T7 is the two case statements.** The statement of Target T7 holds if and only if the statement in case R and the statement in case D hold. The theorem does not prove a case. -/
theorem localUniformizationPthRootStep_iff_cases :
    LocalUniformizationPthRootStep.{u} p n ↔
      LocalUniformizationPthRootStepRamified.{u} p n ∧
        LocalUniformizationPthRootStepDefect.{u} p n :=
  ⟨fun h => ⟨localUniformizationPthRootStepRamified_of_pthRootStep h,
    localUniformizationPthRootStepDefect_of_pthRootStep h⟩,
    fun h => localUniformizationPthRootStep_of_cases h.1 h.2⟩

/-- **The two cases in dimension 4 give the statement of Target T7 in dimension 4.** The theorem does not prove a case. Both cases are open in dimension 4 for `p` prime. -/
theorem localUniformizationPthRootStepFour_of_cases
    (hR : LocalUniformizationPthRootStepRamified.{u} p 4)
    (hD : LocalUniformizationPthRootStepDefect.{u} p 4) :
    LocalUniformizationPthRootStepFour.{u} p :=
  localUniformizationPthRootStep_of_cases hR hD

end CaseSplit

end Singularity

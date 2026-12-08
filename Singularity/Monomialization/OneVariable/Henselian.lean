/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Conjugates
import Singularity.Monomialization.OneVariable.Progress

/-!
# Henselian subfields of the big field

The facts (H2) and (H5) of Proposition 13.3.2 of Volume 10 of the handbook, for subfields of `Ω = κ((t^ℝ))` with `Ω` algebraically closed. A subfield `E` of `Ω` is henselian when the valuation ring of the restricted absolute value is a henselian local ring (`Singularity.IsHenselianIn Charts.absVal E`, Definition 4.5.1).

## Main results

* `henselizationIn_le_of_isHenselianIn`: (H2), every henselian subfield of `Ω` that contains `F` contains `F^h`.
* `isHenselianIn_of_isAlgebraic`: (H2), an algebraic extension of a henselian subfield is henselian.
* `isHenselianIn_of_isClosed`: (H2), a subfield of `Ω` that contains all limits in `Ω` of its elements is henselian.
* `isHenselianIn_henselizationIn`: the henselization `F^h` is henselian.
* `henselizationIn_adjoinOne`: (H5), `F(a)^h = F^h(a)` for `a` algebraic over `F`.

## The proof

(H2) is the universal property of the henselization (`Singularity.isHenselizationIn_henselization`), the fact that an algebraic extension of a henselian field is henselian (`Singularity.isHenselianIn_restrictScalars_of_isAlgebraic`), and Hensel's lemma by the Newton method for the closure of a subfield (`Singularity.henselianLocalRing_valuationClosure`). The value group of `Ω` is a subgroup of `ℝ≥0`, so it is archimedean, which the Newton method needs.

The book says that a field complete for an absolute value of rank one is henselian. A subfield of `Ω` that is complete for the restricted absolute value contains the limits in `Ω` of its Cauchy sequences, so it is closed in `Ω`. This file states the fact for closed subfields, which is the form the book uses inside `Ω`.

(H5) is Step 3 of the book's proof. The field `F^h(a)` is algebraic over the henselian field `F^h`, so it is henselian by (H2), and it contains `F(a)`, so it contains `F(a)^h`. Conversely `F(a)^h` contains `F^h` (monotonicity) and `a`.
-/

open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The value group of `Ω` is archimedean: if `w(e) < 1` and `y ≠ 0`, then `w(e)^n < w(y)` for some `n`, for the valuation `w` of the valuation ring of the absolute value of `Ω`. -/
theorem exists_pow_lt_valuationSubring_absVal (e y : HahnSeries ℝ κ)
    (he : (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.valuation e < 1)
    (hy : y ≠ 0) :
    ∃ n : ℕ, (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.valuation e ^ n <
      (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.valuation y := by
  have hW := Valuation.isEquiv_valuation_valuationSubring
    (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0)
  rw [← map_one (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.valuation,
    ← hW.lt_iff_lt, map_one] at he
  obtain ⟨n, hn⟩ :=
    exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hy)) he
  refine ⟨n, ?_⟩
  rw [← map_pow, ← hW.lt_iff_lt, map_pow]
  exact hn

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Proposition 13.3.2 (H2)**, minimality: let `Ω` be algebraically closed. Every henselian subfield `E` of `Ω` that contains `F` contains the henselization `F^h`. -/
theorem henselizationIn_le_of_isHenselianIn {F E : IntermediateField k (HahnSeries ℝ κ)}
    (hE : IsHenselianIn absVal E) (hFE : F ≤ E) : henselizationIn F ≤ E :=
  (isHenselizationIn_henselization absVal F).le_of_isHenselianIn E hE hFE

/-- The henselization `F^h` of `F` in `Ω` is henselian (Definition 4.5.1). -/
theorem isHenselianIn_henselizationIn (F : IntermediateField k (HahnSeries ℝ κ)) :
    IsHenselianIn absVal (henselizationIn F) :=
  (isHenselizationIn_henselization absVal F).isHenselianIn

/-- **Proposition 13.3.2 (H2)**, algebraic extensions: let `Ω` be algebraically closed, and let `E ⊆ E'` be subfields of `Ω` such that every element of `E'` is algebraic over `E`. If `E` is henselian, then so is `E'`. -/
theorem isHenselianIn_of_isAlgebraic {E E' : IntermediateField k (HahnSeries ℝ κ)}
    (hE : IsHenselianIn absVal E) (hEE' : E ≤ E') (halg : ∀ x ∈ E', IsAlgebraic E x) :
    IsHenselianIn absVal E' := by
  set L := IntermediateField.extendScalars hEE'
  have : Algebra.IsAlgebraic E L := ⟨fun y =>
    (isAlgebraic_algHom_iff L.val Subtype.val_injective).1 (halg y y.2)⟩
  have h := isHenselianIn_restrictScalars_of_isAlgebraic absVal hE L
  rwa [IntermediateField.extendScalars_restrictScalars] at h

/-- **Proposition 13.3.2 (H2)**, closed fields: let `Ω` be algebraically closed, and let `E` be a subfield of `Ω` that contains each limit in `Ω` of elements of `E`: if for every `ε > 0` there is `c ∈ E` with `|z - c| < ε`, then `z ∈ E`. Then `E` is henselian. This is the book's statement that a field complete for an absolute value of rank one is henselian, inside `Ω`. -/
theorem isHenselianIn_of_isClosed {E : IntermediateField k (HahnSeries ℝ κ)}
    (hE : ∀ z : HahnSeries ℝ κ, (∀ ε : ℝ≥0, 0 < ε → ∃ c ∈ E, absVal (z - c) < ε) → z ∈ E) :
    IsHenselianIn absVal E := by
  set W := (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring
  have hW := Valuation.isEquiv_valuation_valuationSubring
    (absVal : Valuation (HahnSeries ℝ κ) ℝ≥0)
  set C := valuationClosure E W
  have hC : C.restrictScalars k = E := by
    refine le_antisymm (fun z hz => hE z fun ε hε => ?_) fun z hz => ?_
    · obtain ⟨y, hy0, hy⟩ : ∃ y : HahnSeries ℝ κ, y ≠ 0 ∧ absVal y ≤ ε := by
        set t : HahnSeries ℝ κ := HahnSeries.single (1 : ℝ) (1 : κ)
        have ht : absVal t < 1 := absVal_lt_one_of_order_pos
          (by rw [HahnSeries.order_single one_ne_zero]; exact one_pos)
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ht
        exact ⟨t ^ n, pow_ne_zero n (HahnSeries.single_ne_zero one_ne_zero),
          ((map_pow _ _ _).trans_lt hn).le⟩
      obtain ⟨c, hc⟩ := ((IntermediateField.mem_restrictScalars k).1 hz) y hy0
      exact ⟨c, c.2, (hW.lt_iff_lt.2 hc).trans_le hy⟩
    · exact (IntermediateField.mem_restrictScalars k).2
        (isValuationLimit_algebraMap (F := E) W ⟨z, hz⟩)
  have h : IsHenselianIn absVal (C.restrictScalars k) :=
    henselianLocalRing_valuationClosure (F := E) W exists_pow_lt_valuationSubring_absVal
  rwa [hC] at h

/-- **Proposition 13.3.2 (H5)**: let `Ω` be algebraically closed, and let `a ∈ Ω` be algebraic over `F`. Then `F(a)^h = F^h(a)`. -/
theorem henselizationIn_adjoinOne {F : IntermediateField k (HahnSeries ℝ κ)} {a : HahnSeries ℝ κ}
    (ha : IsAlgebraic F a) : henselizationIn (adjoinOne F a) = adjoinOne (henselizationIn F) a := by
  refine le_antisymm (henselizationIn_le_of_isHenselianIn ?_
    (adjoinOne_le ((le_henselizationIn F).trans (le_adjoinOne _ a)) mem_adjoinOne_self))
    (adjoinOne_le (henselizationIn_mono (le_adjoinOne F a))
      (le_henselizationIn _ mem_adjoinOne_self))
  refine isHenselianIn_of_isAlgebraic (isHenselianIn_henselizationIn F) (le_adjoinOne _ a)
    fun x hx => ?_
  have haH : IsAlgebraic (henselizationIn F) a := isAlgebraic_of_le (le_henselizationIn F) ha
  have : FiniteDimensional (henselizationIn F) (IntermediateField.adjoin (henselizationIn F) {a}) :=
    IntermediateField.adjoin.finiteDimensional haH.isIntegral
  rw [adjoinOne_eq_adjoin_restrictScalars] at hx
  have hx' := Algebra.IsAlgebraic.isAlgebraic (R := henselizationIn F)
    (⟨x, hx⟩ : IntermediateField.adjoin (henselizationIn F) {a})
  exact (isAlgebraic_algHom_iff (IntermediateField.adjoin (henselizationIn F) {a}).val
    Subtype.val_injective).2 hx'

end Singularity.Monomialization

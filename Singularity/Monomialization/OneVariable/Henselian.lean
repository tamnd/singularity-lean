/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Conjugates
import Singularity.Monomialization.OneVariable.Progress

/-!
# Henselian subfields of the big field

The facts (H2), (H3) and (H5) of Proposition 13.3.2 of Volume 10 of the handbook, for subfields of `Ω = κ((t^ℝ))` with `Ω` algebraically closed. A subfield `E` of `Ω` is henselian when the valuation ring of the restricted absolute value is a henselian local ring (`Singularity.IsHenselianIn Charts.absVal E`, Definition 4.5.1).

## Main results

* `henselizationIn_le_of_isHenselianIn`: (H2), every henselian subfield of `Ω` that contains `F` contains `F^h`.
* `isHenselianIn_of_isAlgebraic`: (H2), an algebraic extension of a henselian subfield is henselian.
* `isHenselianIn_of_isClosed`: (H2), a subfield of `Ω` that contains all limits in `Ω` of its elements is henselian.
* `isHenselianIn_henselizationIn`: the henselization `F^h` is henselian.
* `isHenselianIn_iff_absVal_eq`: (H3), a subfield `E` of `Ω` is henselian if and only if all conjugates over `E` of an element algebraic over `E` have the same absolute value, with the halves `absVal_eq_of_isConjRoot_of_isHenselianIn` and `isHenselianIn_of_absVal_eq`.
* `absVal_algHom_apply_of_isHenselianIn`: (H3), over a henselian `E` every `E`-embedding of an algebraic extension into `Ω` is an isometry.
* `henselizationIn_adjoinOne`: (H5), `F(a)^h = F^h(a)` for `a` algebraic over `F`.

## The proof

(H2) is the universal property of the henselization (`Singularity.isHenselizationIn_henselization`), the fact that an algebraic extension of a henselian field is henselian (`Singularity.isHenselianIn_restrictScalars_of_isAlgebraic`), and Hensel's lemma by the Newton method for the closure of a subfield (`Singularity.henselianLocalRing_valuationClosure`). The value group of `Ω` is a subgroup of `ℝ≥0`, so it is archimedean, which the Newton method needs.

The book says that a field complete for an absolute value of rank one is henselian. A subfield of `Ω` that is complete for the restricted absolute value contains the limits in `Ω` of its Cauchy sequences, so it is closed in `Ω`. This file states the fact for closed subfields, which is the form the book uses inside `Ω`.

(H3) is Step 1 of the book's proof. Over a henselian field, conjugate separable elements have the same values (`Singularity.valuation_aeval_eq_of_isConjRoot`), and a power of an algebraic element is separable (`exists_isSeparable_pow_isConjRoot`). For the converse the book cites the conjugation theorem [EP, Theorem 3.2.15]. Inside `Ω` the approximation argument of Step 2 of the book proves it: an element of `E^h` is a limit of elements of `E` by (H1), and so a conjugate different from it would be as close to it as those elements.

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

/-- A power of an integral element is separable, and the same power of a conjugate is a conjugate of it: if `x` is integral over the field `E` and `x'` is a conjugate of `x`, then there is `m > 0` with `x^m` separable over `E` and `x'^m` a conjugate of `x^m`. The exponent is `q^n` for the exponential characteristic `q` of `E`, from the separable contraction `g` of the minimal polynomial: `g(X^{q^n})` is the minimal polynomial of `x`, and `g` is irreducible and separable. -/
theorem exists_isSeparable_pow_isConjRoot {E A : Type*} [Field E] [Field A] [Algebra E A]
    {x x' : A} (hx : IsIntegral E x) (h : IsConjRoot E x x') :
    ∃ m : ℕ, 0 < m ∧ IsSeparable E (x ^ m) ∧ IsConjRoot E (x ^ m) (x' ^ m) := by
  obtain ⟨q, hq⟩ := ExpChar.exists E
  obtain ⟨g, hgs, n, hg⟩ := (minpoly.irreducible hx).hasSeparableContraction q
  have hq0 : q ^ n ≠ 0 := pow_ne_zero n (expChar_pos E q).ne'
  have hgirr : Irreducible g :=
    Polynomial.of_irreducible_expand hq0 (hg ▸ minpoly.irreducible hx)
  have hgx : Polynomial.aeval (x ^ q ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hg, minpoly.aeval]
  have hgx' : Polynomial.aeval (x' ^ q ^ n) g = 0 := by
    rw [← Polynomial.expand_aeval, hg]
    exact h.aeval_eq_zero
  refine ⟨q ^ n, Nat.pos_of_ne_zero hq0, hgs.of_dvd (minpoly.dvd E _ hgx),
    isConjRoot_of_aeval_eq_zero (hx.pow _) ?_⟩
  rw [← minpoly.eq_of_irreducible hgirr hgx, Polynomial.aeval_mul, hgx', zero_mul]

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

/-- **Proposition 13.3.2 (H3)**, the first half: let `Ω` be algebraically closed and `E` a henselian subfield of `Ω`. If `x ∈ Ω` is algebraic over `E` and `x'` is a conjugate of `x` over `E`, then `|x'| = |x|`. For `x` separable this is `Singularity.valuation_aeval_eq_of_isConjRoot`. In general a power `x^m` is separable, with `x'^m` a conjugate of it (`exists_isSeparable_pow_isConjRoot`), so `|x'|^m = |x|^m`. -/
theorem absVal_eq_of_isConjRoot_of_isHenselianIn {E : IntermediateField k (HahnSeries ℝ κ)}
    (hE : IsHenselianIn absVal E) {x x' : HahnSeries ℝ κ} (hx : IsAlgebraic E x)
    (h : IsConjRoot E x x') : absVal x' = absVal x := by
  have : HenselianLocalRing ((absVal : Valuation (HahnSeries ℝ κ) ℝ≥0).valuationSubring.comap
      (algebraMap E (HahnSeries ℝ κ))) := hE
  obtain ⟨m, hm, hsep, hconj⟩ := exists_isSeparable_pow_isConjRoot hx.isIntegral h
  have key := valuation_aeval_eq_of_isConjRoot absVal hsep (IsAlgClosed.splits _) hconj
    Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.aeval_X, map_pow, map_pow] at key
  exact (pow_left_inj₀ zero_le zero_le hm.ne').1 key

/-- **Proposition 13.3.2 (H3)**, embeddings: let `Ω` be algebraically closed and `E` a henselian subfield of `Ω`. Every `E`-embedding `σ` into `Ω` of an algebraic extension `L ⊆ Ω` of `E` is an isometry: `|σ(x)| = |x|`, since `σ(x)` is a conjugate of `x`. -/
theorem absVal_algHom_apply_of_isHenselianIn {E : IntermediateField k (HahnSeries ℝ κ)}
    (hE : IsHenselianIn absVal E) {L : IntermediateField E (HahnSeries ℝ κ)}
    [Algebra.IsAlgebraic E L] (σ : L →ₐ[E] HahnSeries ℝ κ) (x : L) :
    absVal (σ x) = absVal (x : HahnSeries ℝ κ) := by
  have hx : IsIntegral E (x : HahnSeries ℝ κ) :=
    (isIntegral_algHom_iff L.val Subtype.val_injective).2 (Algebra.IsIntegral.isIntegral x)
  refine absVal_eq_of_isConjRoot_of_isHenselianIn hE hx.isAlgebraic
    (isConjRoot_of_aeval_eq_zero hx ?_)
  rw [← IntermediateField.minpoly_eq, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]

/-- **Proposition 13.3.2 (H3)**, the converse half: let `Ω` be algebraically closed and `E` a subfield of `Ω` such that all conjugates over `E` of an element of `Ω` algebraic over `E` have the same absolute value. Then `E` is henselian.

The book uses the conjugation theorem [EP, Theorem 3.2.15]. Inside `Ω` the argument of Step 2 of the book suffices: by (H1) an element `z` of `E^h` is separable over `E` and a limit of elements of `E`. If `z ∉ E`, it has a conjugate `z' ≠ z`. For `c ∈ E` with `|z - c| < |z - z'|`, the conjugate `z' - c` of `z - c` has `|z' - c| = |z - c|`, so `|z - z'| ≤ |z - c|`, a contradiction. Hence `E^h = E`, which is henselian. -/
theorem isHenselianIn_of_absVal_eq {E : IntermediateField k (HahnSeries ℝ κ)}
    (h : ∀ x x' : HahnSeries ℝ κ, IsAlgebraic E x → IsConjRoot E x x' → absVal x' = absVal x) :
    IsHenselianIn absVal E := by
  classical
  suffices hle : henselizationIn E ≤ E by
    have hH := isHenselianIn_henselizationIn E
    rwa [le_antisymm hle (le_henselizationIn E)] at hH
  intro z hz
  obtain ⟨hzs, happ⟩ := mem_henselizationIn_iff.1 hz
  by_contra hzE
  have hzi := hzs.isIntegral
  have h2 : 2 ≤ (minpoly E z).natDegree := (minpoly.two_le_natDegree_iff hzi).2 (by
    rintro ⟨c, rfl⟩
    exact hzE c.2)
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := HahnSeries ℝ κ) hzs
    (IsAlgClosed.splits _)
  have hq0 := minpoly.ne_zero hzi
  have hzr : z ∈ (minpoly E z).rootSet (HahnSeries ℝ κ) :=
    (Polynomial.mem_rootSet_of_ne hq0).2 (minpoly.aeval E z)
  have h1 : 1 < Fintype.card ((minpoly E z).rootSet (HahnSeries ℝ κ)) := by
    have := (show 1 < 2 by norm_num).trans_le (h2.trans_eq hcard.symm)
    convert this
  obtain ⟨⟨z', hz'r⟩, hne⟩ :=
    Fintype.exists_ne_of_one_lt_card h1 (⟨z, hzr⟩ : (minpoly E z).rootSet _)
  have hne' : z - z' ≠ 0 := sub_ne_zero.2 fun e => hne (Subtype.ext e.symm)
  have hconj : IsConjRoot E z z' :=
    isConjRoot_of_aeval_eq_zero hzi ((Polynomial.mem_rootSet_of_ne hq0).1 hz'r)
  obtain ⟨c, hc, hzc⟩ := happ _ (pos_iff_ne_zero.2 (absVal.ne_zero_iff.2 hne'))
  have hcc : algebraMap E (HahnSeries ℝ κ) ⟨c, hc⟩ = c := rfl
  have hc' := h (z - c) (z' - c)
    (by rw [← hcc]; exact (hzi.sub isIntegral_algebraMap).isAlgebraic)
    (by rw [← hcc]; exact hconj.sub_algebraMap _)
  have hle : absVal (z - z') ≤ absVal (z - c) :=
    calc absVal (z - z') = absVal ((z - c) - (z' - c)) := by rw [sub_sub_sub_cancel_right]
      _ ≤ max (absVal (z - c)) (absVal (z' - c)) := absVal.map_sub _ _
      _ = absVal (z - c) := by rw [hc', max_self]
  exact lt_irrefl _ (hle.trans_lt hzc)

/-- **Proposition 13.3.2 (H3)**: let `Ω` be algebraically closed. A subfield `E` of `Ω` is henselian if and only if, for every `x ∈ Ω` algebraic over `E`, all conjugates of `x` over `E` have the absolute value of `x`. -/
theorem isHenselianIn_iff_absVal_eq {E : IntermediateField k (HahnSeries ℝ κ)} :
    IsHenselianIn absVal E ↔
      ∀ x x' : HahnSeries ℝ κ, IsAlgebraic E x → IsConjRoot E x x' → absVal x' = absVal x :=
  ⟨fun hE _ _ hx h => absVal_eq_of_isConjRoot_of_isHenselianIn hE hx h,
    isHenselianIn_of_absVal_eq⟩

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

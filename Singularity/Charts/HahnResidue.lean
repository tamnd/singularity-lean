/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.GroupTheory.Divisible
import Singularity.Charts.HahnField
import Singularity.Monomialization.Valuation.AlgClosed

/-!
# Value group and residue field of the Hahn field, and algebraic closedness

Theorem 5.1.4 and Theorem 5.1.6(a) of Volume 10 of the handbook, for any ordered abelian group `Γ` and any field `κ`. Let `v` be the valuation `HahnSeries.addVal` of the Hahn field `κ((t^Γ))`, with valuation ring `O_v`.

* The value group of `v` is `Γ`: the monomial `t^γ` has value `γ`.
* An element lies in `O_v` if and only if its order is nonnegative, and in the maximal ideal if and only if its order is positive.
* The residue field of `v` is `κ`, and the residue of an element of `O_v` is its constant coefficient.
* The leading coefficient of Definition 5.1.2 is multiplicative: `lc(ab) = lc(a) lc(b)`.
* If `Γ` is divisible and `κ` is algebraically closed, then `κ((t^Γ))` is algebraically closed.

## Main results

* `Singularity.HahnField.addVal_single`: the value of `t^γ` is `γ`.
* `Singularity.HahnField.mem_valuationSubring_addVal_iff` and `Singularity.HahnField.mem_maximalIdeal_addVal_iff`: the valuation ring and its maximal ideal.
* `Singularity.HahnField.residueEquiv`: Theorem 5.1.4, the residue field of `v` is `κ`, through the constants.
* `Singularity.HahnField.residueEquiv_symm_residue`: the residue of an element of `O_v` is its constant coefficient.
* `Singularity.HahnField.leadingCoeffHom`: Theorem 5.1.4, the leading coefficient is a homomorphism of monoids with zero `κ((t^Γ)) → κ`.
* `Singularity.HahnField.isAlgClosed`: Theorem 5.1.6(a).

## The proof

The book argues as in the remark after Theorem 5.1.6: the Hahn field is maximal (Theorem 5.1.5(a), `Singularity.HahnField.isMaximallyComplete_addVal`), its value group `Γ` is divisible and its residue field `κ` is algebraically closed, so it is algebraically closed by `Singularity.Monomialization.isAlgClosed_of_isMaximallyComplete`. For `Γ = ℝ` the field is also algebraically closed by the Newton polygon argument of `Singularity/Valuation/HahnAlgClosed/Basic.lean`.

For the residue field, an element `a` of `O_v` differs from its constant coefficient `a_0` by an element of positive order, so `a` and `a_0` have the same residue. The constants form a copy of `κ` in `O_v`, and they map onto the residue field, injectively since `κ` is a field.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open HahnSeries IsLocalRing

namespace Singularity

namespace HahnField

variable {Γ κ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field κ]

/-- **Theorem 5.1.4, the value group.** The monomial `t^γ` has value `γ`, so the value group of `v` is `Γ`. -/
theorem addVal_single (γ : Γ) : addVal Γ κ (single γ (1 : κ)) = γ := by
  rw [addVal_apply, orderTop_single one_ne_zero]

/-- A Hahn series lies in the valuation ring `O_v` if and only if its order is nonnegative. -/
theorem mem_valuationSubring_addVal_iff {x : HahnSeries Γ κ} :
    x ∈ (addVal Γ κ).toValuation.valuationSubring ↔ 0 ≤ x.orderTop := by
  rw [Valuation.mem_valuationSubring_iff, ← _root_.map_one (addVal Γ κ).toValuation,
    toValuation_addVal_le_iff, orderTop_one]

/-- An element of `O_v` lies in the maximal ideal if and only if its order is positive. -/
theorem mem_maximalIdeal_addVal_iff {x : (addVal Γ κ).toValuation.valuationSubring} :
    x ∈ maximalIdeal (addVal Γ κ).toValuation.valuationSubring ↔
      0 < (x : HahnSeries Γ κ).orderTop := by
  rw [ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring _).lt_one_iff_lt_one,
    ← _root_.map_one (addVal Γ κ).toValuation, ← not_le, toValuation_addVal_le_iff, not_le,
    orderTop_one]

/-- A Hahn series whose coefficients vanish at all exponents `γ ≤ 0` has positive order. -/
theorem zero_lt_orderTop_of_coeff_eq_zero {x : HahnSeries Γ κ}
    (h : ∀ γ ≤ (0 : Γ), x.coeff γ = 0) : 0 < x.orderTop := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← order_eq_orderTop_of_ne_zero hx, WithTop.coe_pos]
  by_contra hle
  exact coeff_orderTop_ne (order_eq_orderTop_of_ne_zero hx).symm (h _ (not_lt.1 hle))

variable (Γ κ) in
/-- The constants `κ → O_v`, `c ↦ c t^0`. -/
noncomputable def constRingHom : κ →+* (addVal Γ κ).toValuation.valuationSubring :=
  (HahnSeries.C : κ →+* HahnSeries Γ κ).codRestrict _ fun c =>
    mem_valuationSubring_addVal_iff.2 (by rw [HahnSeries.C_apply]; exact orderTop_single_le)

/-- An element `a` of `O_v` and its constant coefficient `a_0` have the same residue. -/
theorem residue_constRingHom_coeff_zero (x : (addVal Γ κ).toValuation.valuationSubring) :
    residue _ (constRingHom Γ κ ((x : HahnSeries Γ κ).coeff 0)) = residue _ x := by
  have hx := mem_valuationSubring_addVal_iff.1 x.2
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, mem_maximalIdeal_addVal_iff]
  refine zero_lt_orderTop_of_coeff_eq_zero fun γ hγ => ?_
  change (HahnSeries.C ((x : HahnSeries Γ κ).coeff 0) - (x : HahnSeries Γ κ)).coeff γ = 0
  rw [coeff_sub, HahnSeries.C_apply]
  rcases hγ.lt_or_eq with hγ | rfl
  · rw [coeff_single_of_ne hγ.ne, coeff_eq_zero_of_lt_orderTop
      (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hγ) hx), sub_zero]
  · rw [coeff_single_same, sub_self]

variable (Γ κ) in
/-- **Theorem 5.1.4, the residue field.** The residue field of the valuation `v` of the Hahn field `κ((t^Γ))` is `κ`: the constants map isomorphically onto it. -/
noncomputable def residueEquiv : κ ≃+* ResidueField (addVal Γ κ).toValuation.valuationSubring :=
  RingEquiv.ofBijective ((residue _).comp (constRingHom Γ κ))
    ⟨RingHom.injective _, fun r => by
      obtain ⟨x, rfl⟩ := residue_surjective r
      exact ⟨_, residue_constRingHom_coeff_zero x⟩⟩

/-- **Theorem 5.1.4.** The residue of an element of `O_v` is its constant coefficient. -/
theorem residueEquiv_symm_residue (x : (addVal Γ κ).toValuation.valuationSubring) :
    (residueEquiv Γ κ).symm (residue _ x) = (x : HahnSeries Γ κ).coeff 0 :=
  (RingEquiv.symm_apply_eq _).2 (residue_constRingHom_coeff_zero x).symm

variable (Γ κ) in
/-- **Theorem 5.1.4, the leading coefficient.** The leading coefficient `lc` of Definition 5.1.2 is multiplicative, `lc(ab) = lc(a) lc(b)`, with `lc(1) = 1` and `lc(0) = 0`: it is a homomorphism of monoids with zero `κ((t^Γ)) → κ`. The proof is Step 2 of the book, `HahnSeries.leadingCoeff_mul`. -/
noncomputable def leadingCoeffHom : HahnSeries Γ κ →*₀ κ where
  toFun := leadingCoeff
  map_zero' := leadingCoeff_zero
  map_one' := leadingCoeff_one
  map_mul' x y := leadingCoeff_mul x y

/-- The map `leadingCoeffHom` is the leading coefficient. -/
@[simp]
theorem leadingCoeffHom_apply (a : HahnSeries Γ κ) : leadingCoeffHom Γ κ a = a.leadingCoeff :=
  rfl

/-- If `κ` is algebraically closed, then so is the residue field of `v`. -/
theorem isAlgClosed_residueField [IsAlgClosed κ] :
    IsAlgClosed (ResidueField (addVal Γ κ).toValuation.valuationSubring) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hirr => ?_
  set f := (residueEquiv Γ κ).symm.toRingHom
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root (p.map f)
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne')
  refine ⟨residueEquiv Γ κ c, (residueEquiv Γ κ).symm.injective ?_⟩
  have hfc : f (residueEquiv Γ κ c) = c := (residueEquiv Γ κ).symm_apply_apply c
  change f _ = f 0
  rw [map_zero, ← Polynomial.eval₂_at_apply, hfc, ← Polynomial.eval_map]
  exact hc

/-- **Theorem 5.1.6(a).** If the ordered abelian group `Γ` is divisible and the field `κ` is algebraically closed, then the Hahn field `κ((t^Γ))` is algebraically closed. -/
theorem isAlgClosed [DivisibleBy Γ ℕ] [IsAlgClosed κ] : IsAlgClosed (HahnSeries Γ κ) := by
  have := isAlgClosed_residueField (Γ := Γ) (κ := κ)
  refine Monomialization.isAlgClosed_of_isMaximallyComplete (isMaximallyComplete_addVal Γ κ)
    fun n hn x => ?_
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, zero_pow hn]⟩
  refine ⟨single (DivisibleBy.div x.order n) 1, ?_⟩
  rw [← (Valuation.isEquiv_valuation_valuationSubring _).eq_iff, single_pow, one_pow,
    DivisibleBy.div_cancel _ hn, AddValuation.toValuation_apply, AddValuation.toValuation_apply,
    addVal_single, addVal_apply_of_ne hx]

end HahnField

end Singularity

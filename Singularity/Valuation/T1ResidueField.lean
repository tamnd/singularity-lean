/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T1HahnBase

/-!
# The residue field of the T1 fields

This file is part of the Lean proof of Target T1 (milestone S10). Many T1 theorems have the hypothesis `hres : ∀ y, w y ≤ 1 → ∃ e : k, w (y - ι e) < 1`. This hypothesis says that the residue field of `w` is the image of `k`. This file proves `hres` for the actual T1 fields.

## Main definitions

* `Singularity.ResidueSurjective w ι`: the hypothesis `hres` for the valuation `w` of `L` and the map `ι : k →+* L`. Each `y` with `w y ≤ 1` has `e : k` with `w (y - ι e) < 1`.
* `Singularity.lfConst Γ' k`: the constant series `k → LF`.

## Main results

* `Singularity.ResidueSurjective.comap`: the property goes down to a subfield that contains the image of `k`.
* `Singularity.ImmediateOver.residueSurjective`: the property goes up to an immediate extension.
* `Singularity.ResidueSurjective.exists_sub_lt_one_of_isAlgebraic` and `Singularity.ResidueSurjective.of_isAlgebraic`: **the residue field of an algebraic extension.** Let `k` be algebraically closed, let `w` on `L` extend `v` on `K`, and let the residue field of `v` be `k`. Then the residue field of `w` at each element algebraic over `K` is `k`. The rank of the valuation is arbitrary.
* `Singularity.residueSurjective_hahnClosure`: the residue field of `Ω`, the algebraic closure of the field `LF` of the locally finite Hahn series, is `k`.
* `Singularity.residueSurjective_of_valuationSubring_eq`: the same holds for each field `N` with an embedding `j : N → Ω`, for each valuation of `N` with the valuation ring `W ∩ N`.
* `Singularity.residueSurjective_t1Valuation`: the residue field of `K = B^h` is `k`. This does not use that `k` is algebraically closed.
* `Singularity.tie_value_mem_pGroup_of_t1Base_immediate`: `Singularity.tie_value_mem_pGroup_of_t1Base` without the hypothesis `hres`.
* `Singularity.tie_value_mem_pGroup_of_hahnClosure`: `Singularity.tie_value_mem_pGroup` for a field `N` in `Ω`, without the hypotheses `hι` and `hres`.

## What is not proved

* The other hypotheses of the T1 theorems stay hypotheses. This includes the approximation type (H2).
* Target T1 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.4.
-/

open Finset Polynomial

namespace Singularity

section General

variable {k K L M Γ₀ Γ₁ : Type*} [Field k] [Field K] [Field L] [Field M]
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Γ₁]

/-- **The residue field is `k`.** Each `y ∈ L` with `w y ≤ 1` has `e : k` with `w (y - ι e) < 1`. This is the hypothesis `hres` of the T1 theorems. -/
def ResidueSurjective (w : Valuation L Γ₀) (ι : k →+* L) : Prop :=
  ∀ y : L, w y ≤ 1 → ∃ e : k, w (y - ι e) < 1

/-- **The property goes down.** Let `j : L → M` send `ι` to `ιM`. If the residue field of `w` on `M` is `k`, then the residue field of the restriction of `w` to `L` is `k`. The element `e` is in `k`, so `y - ι e` is in `L`. -/
theorem ResidueSurjective.comap {w : Valuation M Γ₀} {ιM : k →+* M} (h : ResidueSurjective w ιM)
    (j : L →+* M) {ι : k →+* L} (hj : ∀ e : k, j (ι e) = ιM e) :
    ResidueSurjective (w.comap j) ι := by
  intro y hy
  obtain ⟨e, he⟩ := h (j y) hy
  refine ⟨e, ?_⟩
  show w (j (y - ι e)) < 1
  rwa [map_sub, hj]

/-- The property depends only on the valuation ring. -/
theorem ResidueSurjective.of_isEquiv {w : Valuation L Γ₀} {w' : Valuation L Γ₁} {ι : k →+* L}
    (h : ResidueSurjective w ι) (hw : w.IsEquiv w') : ResidueSurjective w' ι := by
  intro y hy
  obtain ⟨e, he⟩ := h y (hw.le_one_iff_le_one.2 hy)
  exact ⟨e, hw.lt_one_iff_lt_one.1 he⟩

/-- The property depends only on the values. -/
theorem ResidueSurjective.congr {w w' : Valuation L Γ₀} {ι : k →+* L}
    (h : ResidueSurjective w ι) (hw : ∀ y, w y = w' y) : ResidueSurjective w' ι := by
  intro y hy
  obtain ⟨e, he⟩ := h y (by rwa [hw])
  exact ⟨e, by rwa [← hw]⟩

/-- **The property goes up to an immediate extension.** Let `L` be an immediate extension of `K`. If the residue field of `v` is `k`, then the residue field of `w` is `k`. -/
theorem ImmediateOver.residueSurjective [Algebra K L] {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (hL : ImmediateOver v w) {ι : k →+* K} (h : ResidueSurjective v ι) :
    ResidueSurjective w ((algebraMap K L).comp ι) := by
  intro y hy
  rcases hy.lt_or_eq with hlt | heq
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  obtain ⟨c, hc⟩ := hL.exists_valuation_sub_lt_one y heq
  have hc1 : v c ≤ 1 := by
    rw [← hL.valuation_algebraMap, show algebraMap K L c = y - (y - algebraMap K L c) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le hy hc.le)
  obtain ⟨e, he⟩ := h c hc1
  refine ⟨e, ?_⟩
  have hsplit : y - (algebraMap K L).comp ι e = (y - algebraMap K L c) + algebraMap K L (c - ι e) := by
    rw [RingHom.comp_apply, map_sub]
    ring
  rw [hsplit]
  refine (Valuation.map_add w _ _).trans_lt (max_lt hc ?_)
  rwa [hL.valuation_algebraMap]

variable [IsAlgClosed k] [Algebra K L]

/-- **The residue of an algebraic element.** Let `k` be algebraically closed, let `w` on `L` extend `v` on `K`, let `v (ι e) = 1` for `e ≠ 0`, and let the residue field of `v` be `k`. Let `y ∈ L` be algebraic over `K` with `w y ≤ 1`. Then some `e : k` has `w (y - ι e) < 1`.

Proof. Take a nonzero polynomial `P` with `P(y) = 0`, and divide it by a coefficient of the largest value. Then the coefficients `a_i` have `v a_i ≤ 1`, and one of them is `1`. Take `e_i : k` with `v (a_i - ι e_i) < 1`, and let `R = ∑ e_i X ^ i`. Then `R ≠ 0` and `w (R(y)) < 1`, because `w (P(y) - R(y)) < 1`. The polynomial `R` splits over `k`: `R = c ∏ (X - r)`. So `w (y - ι r) < 1` for some root `r`. -/
theorem ResidueSurjective.exists_sub_lt_one_of_isAlgebraic {v : Valuation K Γ₀}
    {w : Valuation L Γ₀} (hv : ∀ a : K, w (algebraMap K L a) = v a) {ι : k →+* K}
    (hι : ∀ e : k, e ≠ 0 → v (ι e) = 1) (h : ResidueSurjective v ι) {y : L}
    (hy : IsAlgebraic K y) (hy1 : w y ≤ 1) : ∃ e : k, w (y - algebraMap K L (ι e)) < 1 := by
  classical
  obtain ⟨P, hP0, hPy⟩ := hy
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image P.support (fun i => v (P.coeff i))
    (Polynomial.support_nonempty.2 hP0)
  have hc0 : P.coeff n ≠ 0 := Polynomial.mem_support_iff.1 hn
  have hvc0 : v (P.coeff n) ≠ 0 := (Valuation.ne_zero_iff v).2 hc0
  set a : ℕ → K := fun i => (P.coeff n)⁻¹ * P.coeff i with ha
  have ha1 : ∀ i, v (a i) ≤ 1 := by
    intro i
    simp only [ha]
    rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 hvc0), mul_one]
    by_cases hi : i ∈ P.support
    · exact hmax i hi
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero]
      exact zero_le
  have han : a n = 1 := by
    simp only [ha]
    exact inv_mul_cancel₀ hc0
  choose e he using fun i => h (a i) (ha1 i)
  set φ : k →+* L := (algebraMap K L).comp ι with hφ
  -- the sum `∑ a_i y ^ i` over the support of `P` is `0`
  have hsum0 : ∑ i ∈ P.support, algebraMap K L (a i) * y ^ i = 0 := by
    have h' : (aeval y) P = ∑ i ∈ P.support, algebraMap K L (P.coeff i) * y ^ i := by
      rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
    calc ∑ i ∈ P.support, algebraMap K L (a i) * y ^ i
        = algebraMap K L (P.coeff n)⁻¹ * (aeval y) P := by
          rw [h', Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [ha, map_mul]
          ring
      _ = 0 := by rw [hPy, mul_zero]
  set R : k[X] := ∑ i ∈ P.support, monomial i (e i) with hR
  have hRn : R.coeff n = e n := by
    rw [hR, finsetSum_coeff, Finset.sum_eq_single n]
    · rw [coeff_monomial, ite_eq_left rfl]
    · intro i _ hi
      rw [coeff_monomial, ite_eq_right hi]
    · intro hn'
      exact absurd hn hn'
  have hen : e n ≠ 0 := by
    intro h0
    have h1 := he n
    rw [h0, map_zero, sub_zero, han, map_one] at h1
    exact lt_irrefl _ h1
  have hR0 : R ≠ 0 := fun h0 => hen (by rw [← hRn, h0, coeff_zero])
  have hReval : R.eval₂ φ y = ∑ i ∈ P.support, φ (e i) * y ^ i := by
    rw [hR, eval₂_finsetSum]
    simp only [eval₂_monomial]
  -- `w (R(y)) < 1`
  have hRlt : w (R.eval₂ φ y) < 1 := by
    have hdiff : R.eval₂ φ y = -∑ i ∈ P.support, algebraMap K L (a i - ι (e i)) * y ^ i := by
      rw [hReval, ← sub_eq_zero, sub_neg_eq_add, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hsum0
      rw [hφ, RingHom.comp_apply, map_sub]
      ring
    rw [hdiff, Valuation.map_neg]
    refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
    rw [map_mul, hv, map_pow]
    calc v (a i - ι (e i)) * w y ^ i ≤ v (a i - ι (e i)) * 1 := by
          gcongr
          exact pow_le_one' hy1 i
      _ < 1 := by rw [mul_one]; exact he i
  -- `R` splits over `k`
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := R))
  by_contra hne
  simp only [not_exists, not_lt] at hne
  have hge : 1 ≤ w (R.eval₂ φ y) := by
    rw [← hsplit, eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map, map_mul,
      map_multiset_prod, Multiset.map_map]
    have hlc : w (φ R.leadingCoeff) = 1 := by
      rw [hφ, RingHom.comp_apply, hv, hι _ (leadingCoeff_ne_zero.2 hR0)]
    rw [hlc, one_mul]
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hx
    simp only [Function.comp_apply, eval₂_sub, eval₂_X, eval₂_C]
    exact hne r
  exact absurd hRlt (not_lt.2 hge)

/-- **The residue field of an algebraic extension.** Let `L` be algebraic over `K`, let `w` on `L` extend `v` on `K`, and let `k` be algebraically closed with `v (ι e) = 1` for `e ≠ 0`. If the residue field of `v` is `k`, then the residue field of `w` is `k`. The rank of the valuations is arbitrary. -/
theorem ResidueSurjective.of_isAlgebraic [Algebra.IsAlgebraic K L] {v : Valuation K Γ₀}
    {w : Valuation L Γ₀} (hv : ∀ a : K, w (algebraMap K L a) = v a) {ι : k →+* K}
    (hι : ∀ e : k, e ≠ 0 → v (ι e) = 1) (h : ResidueSurjective v ι) :
    ResidueSurjective w ((algebraMap K L).comp ι) := fun y hy =>
  h.exists_sub_lt_one_of_isAlgebraic hv hι (Algebra.IsAlgebraic.isAlgebraic y) hy

end General

section Hahn

variable {Γ' k : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ'] [Archimedean Γ']
  [Field k]

variable (Γ' k) in
/-- The constant series `k → LF`, `a ↦ a t ^ 0`. -/
noncomputable def lfConst : k →+* locallyFiniteSubfield Γ' k :=
  (HahnSeries.C : k →+* HahnSeries Γ' k).codRestrict _ fun a => by
    rw [HahnSeries.C_apply]
    exact hahnLocallyFinite_single 0 a

theorem coe_lfConst (a : k) : (lfConst Γ' k a : HahnSeries Γ' k) = HahnSeries.C a :=
  rfl

/-- An element of `LF` has value at most `1` in `Ω` if and only if its order is at least `0`. -/
theorem hahnClosure_valuation_le_one_iff (a : locallyFiniteSubfield Γ' k) :
    (hahnClosureValuationSubring Γ' k).valuation (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) ≤ 1 ↔
      0 ≤ (a : HahnSeries Γ' k).orderTop := by
  rw [ValuationSubring.valuation_le_one_iff, mem_hahnClosureValuationSubring_iff]

/-- An element of `LF` has value less than `1` in `Ω` if and only if its order is positive. -/
theorem hahnClosure_valuation_lt_one_iff (a : locallyFiniteSubfield Γ' k) :
    (hahnClosureValuationSubring Γ' k).valuation (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a) < 1 ↔
      0 < (a : HahnSeries Γ' k).orderTop := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [map_zero, zero_lt_one, true_iff, ZeroMemClass.coe_zero, HahnSeries.orderTop_zero]
    exact WithTop.coe_lt_top 0
  have ha' : (a : HahnSeries Γ' k) ≠ 0 := fun h => ha (Subtype.ext h)
  have hx : algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a ≠ 0 :=
    (_root_.map_ne_zero _).2 ha
  rw [← inv_inv (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) a),
    ← Valuation.one_lt_val_iff _ (inv_ne_zero hx), ← not_le, ← map_inv₀,
    hahnClosure_valuation_le_one_iff, Subfield.coe_inv,
    ← HahnSeries.order_eq_orderTop_of_ne_zero (inv_ne_zero ha'), hahn_order_inv ha',
    ← HahnSeries.order_eq_orderTop_of_ne_zero ha', ← WithTop.coe_zero, WithTop.coe_le_coe,
    WithTop.coe_lt_coe, neg_nonneg, not_le]

/-- The constants have value `1` in `Ω`. -/
theorem hahnClosure_valuation_lfConst {a : k} (ha : a ≠ 0) :
    (hahnClosureValuationSubring Γ' k).valuation (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k a)) = 1 := by
  have h0 : (lfConst Γ' k a : HahnSeries Γ' k).orderTop = 0 := by
    rw [coe_lfConst, HahnSeries.C_apply, HahnSeries.orderTop_single ha, WithTop.coe_zero]
  refine le_antisymm ((hahnClosure_valuation_le_one_iff _).2 h0.ge) (not_lt.1 fun h => ?_)
  rw [hahnClosure_valuation_lt_one_iff, h0] at h
  exact lt_irrefl _ h

omit [Archimedean Γ'] in
/-- **The residue of a series of order at least `0`.** Let `f` have order at least `0`. Then `f - C (f 0)` has positive order. -/
theorem hahn_orderTop_sub_C_coeff_zero_pos {f : HahnSeries Γ' k} (hf : 0 ≤ f.orderTop) :
    0 < (f - HahnSeries.C (f.coeff 0)).orderTop := by
  set g := f - HahnSeries.C (f.coeff 0) with hg
  by_contra hle
  rw [not_lt] at hle
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, HahnSeries.orderTop_zero] at hle
    exact absurd hle (not_le.2 (WithTop.coe_lt_top 0))
  have hord : g.order ≤ 0 := by
    rw [← WithTop.coe_le_coe, WithTop.coe_zero, HahnSeries.order_eq_orderTop_of_ne_zero hg0]
    exact hle
  have hcoeff := hahn_coeff_order_ne_zero hg0
  have hgc : ∀ i, g.coeff i = f.coeff i - (HahnSeries.single 0 (f.coeff 0)).coeff i := fun i => by
    rw [hg, HahnSeries.coeff_sub, HahnSeries.C_apply]
  rcases hord.lt_or_eq with hlt | heq
  · apply hcoeff
    rw [hgc, HahnSeries.coeff_single_of_ne hlt.ne, sub_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (WithTop.coe_lt_coe.2 hlt) hf)
  · apply hcoeff
    rw [heq, hgc, HahnSeries.coeff_single_same, sub_self]

/-- **The residue field of `LF` is `k`.** The constant coefficient of a series of order at least `0` is its residue. -/
theorem residueSurjective_locallyFinite :
    ResidueSurjective ((hahnClosureValuationSubring Γ' k).valuation.comap (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)))
      (lfConst Γ' k) := by
  intro a ha
  refine ⟨(a : HahnSeries Γ' k).coeff 0, ?_⟩
  show (hahnClosureValuationSubring Γ' k).valuation (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) _) < 1
  rw [hahnClosure_valuation_lt_one_iff, Subfield.coe_sub, coe_lfConst]
  exact hahn_orderTop_sub_C_coeff_zero_pos ((hahnClosure_valuation_le_one_iff a).1 ha)

/-- **The residue field of `Ω` is `k`.** Let `k` be algebraically closed. The field `Ω` is algebraic over `LF`, and the residue field of `LF` is `k`. So the residue field of `Ω` for the valuation ring `W` is `k` (`Singularity.ResidueSurjective.of_isAlgebraic`). -/
theorem residueSurjective_hahnClosure [IsAlgClosed k] :
    ResidueSurjective (hahnClosureValuationSubring Γ' k).valuation
      ((algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).comp (lfConst Γ' k)) :=
  ResidueSurjective.of_isAlgebraic (K := locallyFiniteSubfield Γ' k) (L := HahnClosure Γ' k)
    (v := (hahnClosureValuationSubring Γ' k).valuation.comap
      (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)))
    (fun a => (Valuation.comap_apply _ _ a).symm)
    (fun _ he => hahnClosure_valuation_lfConst he) residueSurjective_locallyFinite

/-- A valuation of `N` with the valuation ring `W ∩ N` is equivalent to the restriction of the valuation of `W`. -/
theorem isEquiv_of_valuationSubring_eq {N Γ₀ : Type*} [Field N] [LinearOrderedCommGroupWithZero Γ₀]
    (j : N →+* HahnClosure Γ' k) {wN : Valuation N Γ₀}
    (hW : wN.valuationSubring = (hahnClosureValuationSubring Γ' k).comap j) :
    ((hahnClosureValuationSubring Γ' k).valuation.comap j).IsEquiv wN := by
  rw [Valuation.isEquiv_iff_valuationSubring, hW]
  ext y
  rw [Valuation.mem_valuationSubring_iff, ValuationSubring.mem_comap, Valuation.comap_apply,
    ValuationSubring.valuation_le_one_iff]

/-- **The residue field of a field in `Ω` is `k`.** Let `j : N → Ω` be a field embedding that sends `ι` to the constants, and let the valuation ring of `wN` be `W ∩ N`. Then the residue field of `wN` is `k`. This holds for each intermediate field of `Ω` over `K`, for example `N = K(t)^h` and `K' = K(y)`. -/
theorem residueSurjective_of_valuationSubring_eq [IsAlgClosed k] {N Γ₀ : Type*} [Field N]
    [LinearOrderedCommGroupWithZero Γ₀] (j : N →+* HahnClosure Γ' k) {wN : Valuation N Γ₀}
    (hW : wN.valuationSubring = (hahnClosureValuationSubring Γ' k).comap j) {ι : k →+* N}
    (hι : ∀ a : k, j (ι a) = algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
      (lfConst Γ' k a)) :
    ResidueSurjective wN ι :=
  (residueSurjective_hahnClosure.comap j hι).of_isEquiv (isEquiv_of_valuationSubring_eq j hW)

/-- The constants have value `1` in a field in `Ω`. -/
theorem valuation_eq_one_of_valuationSubring_eq {N Γ₀ : Type*} [Field N]
    [LinearOrderedCommGroupWithZero Γ₀] (j : N →+* HahnClosure Γ' k) {wN : Valuation N Γ₀}
    (hW : wN.valuationSubring = (hahnClosureValuationSubring Γ' k).comap j) {ι : k →+* N}
    (hι : ∀ a : k, j (ι a) = algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)
      (lfConst Γ' k a)) {a : k} (ha : a ≠ 0) : wN (ι a) = 1 := by
  have h := isEquiv_of_valuationSubring_eq j hW
  have h1 : ((hahnClosureValuationSubring Γ' k).valuation.comap j) (ι a) = 1 := by
    rw [Valuation.comap_apply, hι, hahnClosure_valuation_lfConst ha]
  exact le_antisymm (h.le_one_iff_le_one.1 h1.le)
    (not_lt.1 fun hlt => (h.lt_one_iff_lt_one.2 hlt).ne h1)

end Hahn

section T1

variable {σ k Γ' Γ₀ : Type*} [Field k] [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [LinearOrderedCommGroupWithZero Γ₀] [DecidableEq σ]
  (ε : (σ → ℤ) ≃+ Γ') (χ : AddChar Γ' Γ₀) (hχ : ∀ g g' : Γ', g ≤ g' ↔ χ g' ≤ χ g)

/-- The coefficient `a` of `K` is the constant `a` of `LF` in `Ω`. -/
theorem coe_t1Coeff (a : k) :
    ((t1Coeff k ε a : t1Base k ε) : HahnClosure Γ' k) =
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k a) :=
  (coe_hahnHenselizationOf (rationalHahnLF k ε)
    (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) (MvPolynomial.C a))).trans
    (congrArg (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k))
      (Subtype.ext (rationalHahn_C _ _ a)))

/-- The map `K → LF` sends the coefficient `a` to the constant `a`. -/
theorem hahnHenselizationToLF_t1Coeff (a : k) :
    hahnHenselizationToLF (rationalHahnLF k ε) (t1Coeff k ε a) = lfConst Γ' k a :=
  (algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k)).injective
    ((algebraMap_hahnHenselizationToLF _ _).trans (coe_t1Coeff ε a))

/-- **The residue field of `K = B^h` is `k`.** This is the hypothesis `hres` for `K = Singularity.t1Base k ε` with the valuation `Singularity.t1Valuation k ε χ hχ`. An element of value at most `1` has a Hahn series of order at least `0`, and its constant coefficient is its residue. The field `k` need not be algebraically closed. -/
theorem residueSurjective_t1Valuation :
    ResidueSurjective (t1Valuation k ε χ hχ) (t1Coeff k ε) := by
  refine (residueSurjective_locallyFinite.comap (hahnHenselizationToLF (rationalHahnLF k ε))
    (hahnHenselizationToLF_t1Coeff ε)).of_isEquiv ?_
  rw [Valuation.isEquiv_iff_valuationSubring, valuationSubring_t1Valuation]
  ext y
  rw [Valuation.mem_valuationSubring_iff, ValuationSubring.mem_comap, Valuation.comap_apply,
    Valuation.comap_apply, algebraMap_hahnHenselizationToLF, ValuationSubring.valuation_le_one_iff]
  rfl

/-- **The residue field of an algebraic extension of `K = B^h` is `k`.** Let `k` be algebraically closed, let `N` be algebraic over `K`, and let `wN` extend the valuation of `K`. Then the residue field of `wN` is `k`. -/
theorem residueSurjective_of_isAlgebraic_t1Base [IsAlgClosed k] {N : Type*} [Field N]
    [Algebra (t1Base k ε) N] [Algebra.IsAlgebraic (t1Base k ε) N] {wN : Valuation N Γ₀}
    (hNK : ∀ a : t1Base k ε, wN (algebraMap (t1Base k ε) N a) = t1Valuation k ε χ hχ a) :
    ResidueSurjective wN ((algebraMap (t1Base k ε) N).comp (t1Coeff k ε)) :=
  ResidueSurjective.of_isAlgebraic hNK (fun _ he => t1Valuation_t1Coeff ε χ hχ he)
    (residueSurjective_t1Valuation ε χ hχ)

/-- **The residue field of a field in `Ω` over `K = B^h` is `k`.** Let `k` be algebraically closed, and let `j : N → Ω` be a field embedding that is the inclusion on `K`. Let the valuation ring of `wN` be `W ∩ N`. Then the residue field of `wN` is `k`. This covers each intermediate field of `Ω` over `K`. -/
theorem residueSurjective_of_t1Base [IsAlgClosed k] {N : Type*} [Field N] [Algebra (t1Base k ε) N]
    (j : N →+* HahnClosure Γ' k) (hj : ∀ a : t1Base k ε, j (algebraMap (t1Base k ε) N a) = a)
    {wN : Valuation N Γ₀}
    (hW : wN.valuationSubring = (hahnClosureValuationSubring Γ' k).comap j) :
    ResidueSurjective wN ((algebraMap (t1Base k ε) N).comp (t1Coeff k ε)) :=
  residueSurjective_of_valuationSubring_eq j hW fun a => by
    rw [RingHom.comp_apply, hj, coe_t1Coeff]

variable [Fintype σ]

/-- **The tie theorem for `K = B^h` without `hres`.** This is `Singularity.tie_value_mem_pGroup_of_t1Base` without the hypothesis `hres`. The field `L` is an immediate extension of `K`, and `wN` is the restriction of `w`. So the residue field of `N` is the residue field of `K`, and this is `k` (`Singularity.residueSurjective_t1Valuation`). -/
theorem tie_value_mem_pGroup_of_t1Base_immediate {N L ιB : Type*} [Field N] [Field L] [Fintype ιB]
    [Algebra (t1Base k ε) N] [Algebra N L] [Algebra (t1Base k ε) L]
    [IsScalarTower (t1Base k ε) N L] {p : ℕ} [Fact p.Prime] [CharP k p] [PerfectRing k p]
    [CharP L p] [MulArchimedean Γ₀] [CharP N p] [IsAlgClosed k]
    (hχc : ∀ r : Γ₀, 0 < r → ∃ g : Γ', χ g < r) {w : Valuation L Γ₀} {wN : Valuation N Γ₀}
    [HenselianLocalRing wN.valuationSubring] {xB : ιB → t1Base k ε}
    (hB : GradedPBasis (t1Valuation k ε χ hχ) p xB) (hL : ImmediateOver (t1Valuation k ε χ hχ) w)
    (hNL : ∀ y : N, w (algebraMap N L y) = wN y) (f : N[X]) {d : ℕ}
    (hd : f.natDegree ≤ d) {Λ t : N} (hΛ : Λ ≠ 0) {μ : σ → ℤ} (ι : k →+* N)
    (hι : ∀ a : k, ι a = algebraMap (t1Base k ε) N (t1Coeff k ε a))
    (hdom : ∀ j ∈ Icc 1 d,
      wN (tieCoeff f Λ (algebraMap (t1Base k ε) N (t1Monomial k ε μ)) t j) ≤ 1)
    (hpow : ∀ j ∈ Icc 1 d,
      wN (tieCoeff f Λ (algebraMap (t1Base k ε) N (t1Monomial k ε μ)) t j) = 1 → ∃ i, j = p ^ i)
    (h1 : wN (tieCoeff f Λ (algebraMap (t1Base k ε) N (t1Monomial k ε μ)) t 1) = 1) {J : ℕ}
    (hJ1 : 1 < J) (hJd : J ≤ d)
    (hJ : wN (tieCoeff f Λ (algebraMap (t1Base k ε) N (t1Monomial k ε μ)) t J) = 1) {S : Set N}
    (happrox : ∀ η₀ : Γ₀, η₀ < 1 → ∃ a ∈ S, ∃ δ : Γ₀, (∀ j ∈ Icc 1 d,
      wN ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤
        δ * wN ((hasseDeriv j f).eval t)) ∧
      max δ η₀ * max 1 (wN ((t - a) * Λ⁻¹)) ^ d < 1)
    (hS : ∀ a ∈ S, ∃ A : t1Base k ε, f.eval a = algebraMap (t1Base k ε) N A) {θ : L}
    (hT : IsTranscendentalApproximationType (t1Valuation k ε χ hχ) w θ)
    (hθ : θ ^ p - θ = algebraMap N L (f.eval t)) (hμ : 1 ≤ t1Valuation k ε χ hχ (t1Monomial k ε μ))
    (hdist_le : ∀ c : t1Base k ε, t1Valuation k ε χ hχ (t1Monomial k ε μ) ≤
      w (algebraMap N L (f.eval t) - algebraMap (t1Base k ε) L c))
    (hdist_ge : ∀ r : Γ₀, t1Valuation k ε χ hχ (t1Monomial k ε μ) < r →
      ∃ c : t1Base k ε, w (algebraMap N L (f.eval t) - algebraMap (t1Base k ε) L c) < r) :
    ∃ γ : σ → ℤ, wN ((hasseDeriv J f).eval t) = t1Valuation k ε χ hχ (t1Monomial k ε (p • γ)) := by
  have hres : ResidueSurjective wN ι :=
    ((hL.residueSurjective (residueSurjective_t1Valuation ε χ hχ)).comap (algebraMap N L)
      fun a => by
        rw [hι, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]).congr hNL
  exact tie_value_mem_pGroup_of_t1Base ε χ hχ hχc hB hL hNL f hd hΛ ι hι hres hdom hpow h1 hJ1
    hJd hJ happrox hS hT hθ hμ hdist_le hdist_ge

end T1

section Tie

variable {Γ' k N Γ₀ : Type*} [AddCommGroup Γ'] [LinearOrder Γ'] [IsOrderedAddMonoid Γ']
  [Archimedean Γ'] [Field k] [Field N] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation N Γ₀}
  {p : ℕ} [Fact p.Prime] [CharP k p] [CharP N p]

/-- **The tie theorem for a field in `Ω`.** This is `Singularity.tie_value_mem_pGroup` for a field `N` with an embedding `j : N → Ω` and the valuation ring `W ∩ N`, without the hypotheses `hι` and `hres`. The map `ι` must go to the constants of `LF`. -/
theorem tie_value_mem_pGroup_of_hahnClosure [IsAlgClosed k] [HenselianLocalRing w.valuationSubring]
    (jΩ : N →+* HahnClosure Γ' k)
    (hW : w.valuationSubring = (hahnClosureValuationSubring Γ' k).comap jΩ)
    (f : N[X]) {d : ℕ} (hd : f.natDegree ≤ d) {Λ m t : N} (hΛ : Λ ≠ 0) (hm : m ≠ 0)
    (ι : k →+* N) (hjι : ∀ a : k, jΩ (ι a) =
      algebraMap (locallyFiniteSubfield Γ' k) (HahnClosure Γ' k) (lfConst Γ' k a))
    (hdom : ∀ j ∈ Icc 1 d, w (tieCoeff f Λ m t j) ≤ 1)
    (hpow : ∀ j ∈ Icc 1 d, w (tieCoeff f Λ m t j) = 1 → ∃ i, j = p ^ i)
    (h1 : w (tieCoeff f Λ m t 1) = 1) {J : ℕ} (hJ1 : 1 < J) (hJd : J ≤ d)
    (hJ : w (tieCoeff f Λ m t J) = 1) {S : Set N}
    (happrox : ∀ η₀ : Γ₀, η₀ < 1 → ∃ a ∈ S, ∃ δ : Γ₀, (∀ j ∈ Icc 1 d,
      w ((hasseDeriv j f).eval a - (hasseDeriv j f).eval t) ≤ δ * w ((hasseDeriv j f).eval t)) ∧
      max δ η₀ * max 1 (w ((t - a) * Λ⁻¹)) ^ d < 1)
    (hobs : TieObstruction w ι p f t m S) :
    ∃ y : N, w ((hasseDeriv J f).eval t) = w y ^ p :=
  tie_value_mem_pGroup f hd hΛ hm ι
    (fun _ he => valuation_eq_one_of_valuationSubring_eq jΩ hW hjι he)
    (residueSurjective_of_valuationSubring_eq jΩ hW hjι) hdom hpow h1 hJ1 hJd hJ happrox hobs

end Tie

end Singularity

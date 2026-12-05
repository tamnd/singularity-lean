/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5HenselInClosure
import Singularity.Valuation.T5Bridge
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.Algebra.AlgebraicCard
import Mathlib.SetTheory.Cardinal.Subfield

/-!
# The members of regime (A) over a base with one recurring class `0`

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Part T5-R. It proves the items of Corollary 9.37.17 and Example 9.37.18 of the handbook that `Singularity.T5RegimeANonempty` and `Singularity.T5HenselInClosure` left open. As there, the valuation `ν` is `HahnSeries.orderTop` on `HahnSeries ℝ k`, `K_Δ = KD k Δ`, `H_Δ = HD k Δ`, `B_Δ = K_Δ(Y)` and `L_Δ = h(B_Δ)`.

## Main definitions

* `hahnV` is the valuation ring of `ν`, so that the vocabulary of `Singularity.TranscendenceDefectTwo` applies to `HahnSeries ℝ k`.
* `toIF S hS` is a subfield `S` that contains the constants, as an intermediate field over `k`. `baseIF Γ₀ Y` is `B = K₀(Y)` in this form.
* `TranscendentalOverKD Δ Y`: `Y` is transcendental over `K_Δ`. This is the first claim of Lemma 9.33.6, part 1. Its proof in the handbook uses [Kuh10, Theorem 1.1]. `Singularity.T5FrobeniusTranscendence` proves it in characteristic `p` for `Y = ∑ₙ aₙ^p u^{-δₙ}` with a different method.
* `IsRegimeAMember Γ₀ B z`: `z` is a member of regime (A) for `B` (Definition 9.33.39).
* `ExistsTranscendentalTail Γ₀ Y`: above every bound there is a series with support in `Γ₀` that is transcendental over `K₀(Y)`.

## Main results

* **Item 1, the `p`-basis proof.** `henselization_le_sepSubfield`: a henselization is separable over its base. `mem_of_isSeparable_of_pow_mem`: a separable element `x` with `x^p` in the base lies in the base. `not_pow_eq_mul_of_transcendental`: if `Y` is transcendental over `K` and `μ ∈ K^×`, then `μY` is not a `p`-th power in `K(Y)`. Together, `not_mem_henselization_of_pow_eq_mul` and `not_mem_LDelta_of_pow_eq_mul` prove Proposition 9.33.30, `Z ∉ L_Δ`, for every root `W` of `X^p - μY` with `μ ∈ K_Δ^×`, from `TranscendentalOverKD Δ Y`.
* **Item 1 for `R = {0}`, with no hypothesis.** `not_isInClosure_LDelta`: for every group `Δ ⊇ Γ₀`, `Z` is not in the completion of `L_Δ`, so `Z ∉ L_Δ`. Here `Δ` need not be admissible.
* **Item 2.** `isImmediateOver_of_le_HD`: every field between `K_Δ` and `H_Δ` is immediate over every field that contains `K_Δ`. `isImmediateOver_adjoin_LDelta` applies this to `L_Δ(Z)/L_Δ`.
* **Item 3.** `isAlgebraicApproximationType_member`, `hasFiniteDistance_member` and `isRegimeAMember_mul_rootSeries_add`: for `z = μZ + x` with `μ ∈ K₀^×`, `ν(x) > ν(μ)` and `x` transcendental over `B`, the element `z` is of algebraic type over `B`, not dense over `B`, transcendental over `B`, and a member of regime (A) for `B`.
* **Item 4.** `existsTranscendentalTail_of_countable`: if `k` and `Γ₀` are countable and `Γ₀` has an element `g > 0`, then `ExistsTranscendentalTail Γ₀ Y` holds. `exists_isRegimeAMember_of_countable`: so regime (A) for `B` has a member. `exists_isRegimeAMember` gives the same for every `k` from `ExistsTranscendentalTail Γ₀ Y`.

## What is not proved

* Target T5 is not proved, and this file closes no field of (O2).
* `TranscendentalOverKD Δ Y` (Lemma 9.33.6, part 1) is not proved in this file. The handbook proof uses Kuhlmann's theorem that an Abhyankar valuation is defectless [Kuh10, Theorem 1.1]. For `R = {0}` the claim `Z ∉ L_Δ` does not need it (`not_isInClosure_LDelta`). `Singularity.T5FrobeniusTranscendence` proves it in characteristic `p` (`transcendentalOverKD_ySeries`).
* `ExistsTranscendentalTail Γ₀ Y` is proved in this file only for a countable field `k`. The handbook proof for every `k` uses the transcendence degree of `k((t))` over `k` (the paragraph after Proposition 9.33.40). `Singularity.T5FrobeniusTranscendence` proves it for every field `k` of characteristic `p` (`existsTranscendentalTail_ySeries`).
* The case `ρ₀ ≠ 0` of Proposition 9.33.30 has no series `W_{ρ₀}` in Lean. The abstract statement `not_mem_henselization_of_pow_eq_mul` covers it once such a series is given.

## References

* The handbook, Section 9.33 (Lemma 9.33.6, Proposition 9.33.30, Definition 9.33.39, Corollary 9.33.41) and Section 9.37 (Corollary 9.37.17, Example 9.37.18).
* [Kuh10] F.-V. Kuhlmann, Elimination of ramification I: the generalized stability theorem, Trans. Amer. Math. Soc. 362 (2010).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5RegimeAMembers

open Set Polynomial Module
open HahnSeries hiding C
open Singularity.T5ConditionNR Singularity.T5TestTwoHahn Singularity.T5RegimeANonempty
  Singularity.T5HenselInClosure

variable {k : Type*} [Field k]

/-- The henselization `h(B)` of `Singularity.T5RegimeANonempty`. -/
local notation "hens" => T5RegimeANonempty.henselization

/-! ### The valuation ring of `ν` -/

section Valuation

variable (k) in
/-- The valuation ring `{x | ν(x) ≥ 0}` of `HahnSeries ℝ k`. -/
noncomputable def hahnV : ValuationSubring (HahnSeries ℝ k) where
  carrier := {x | 0 ≤ x.orderTop}
  mul_mem' {x y} hx hy := by
    show 0 ≤ (x * y).orderTop
    rw [orderTop_mul]
    exact add_nonneg hx hy
  one_mem' := by
    show 0 ≤ (1 : HahnSeries ℝ k).orderTop
    rw [orderTop_one]
  add_mem' {x y} hx hy := by
    show 0 ≤ (x + y).orderTop
    exact (le_min hx hy).trans min_orderTop_le_orderTop_add
  zero_mem' := by
    show 0 ≤ (0 : HahnSeries ℝ k).orderTop
    simp
  neg_mem' {x} hx := by
    show 0 ≤ (-x).orderTop
    rw [orderTop_neg]
    exact hx
  mem_or_inv_mem' x := by
    by_cases hx : x = 0
    · left
      show 0 ≤ x.orderTop
      simp [hx]
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hx)
    rcases le_total 0 g with h | h
    · left
      show 0 ≤ x.orderTop
      rw [← hg]
      exact_mod_cast h
    · right
      show 0 ≤ x⁻¹.orderTop
      rw [orderTop_inv hg.symm]
      exact_mod_cast neg_nonneg.2 h

theorem mem_hahnV {x : HahnSeries ℝ k} : x ∈ hahnV k ↔ 0 ≤ x.orderTop := Iff.rfl

/-- The valuation of `hahnV` reverses the order of `ν`. -/
theorem valuation_le_iff {x y : HahnSeries ℝ k} :
    (hahnV k).valuation x ≤ (hahnV k).valuation y ↔ y.orderTop ≤ x.orderTop := by
  by_cases hy : y = 0
  · subst hy
    simp only [map_zero, le_zero_iff, Valuation.zero_iff, orderTop_zero, top_le_iff,
      orderTop_eq_top]
  have hvy : 0 < (hahnV k).valuation y := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hy
  rw [← div_le_one₀ hvy, ← map_div₀, ValuationSubring.valuation_le_one_iff, mem_hahnV,
    div_eq_mul_inv, orderTop_mul]
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hy)
  rw [orderTop_inv hg.symm, ← hg]
  generalize x.orderTop = t
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe a =>
    rw [← WithTop.coe_add, WithTop.coe_nonneg, WithTop.coe_le_coe]
    constructor <;> intro h <;> linarith

theorem valuation_lt_iff {x y : HahnSeries ℝ k} :
    (hahnV k).valuation x < (hahnV k).valuation y ↔ y.orderTop < x.orderTop := by
  rw [← not_le, valuation_le_iff, not_le]

theorem valuation_eq_iff {x y : HahnSeries ℝ k} :
    (hahnV k).valuation x = (hahnV k).valuation y ↔ x.orderTop = y.orderTop :=
  ⟨fun h => le_antisymm (valuation_le_iff.1 h.ge) (valuation_le_iff.1 h.le),
    fun h => le_antisymm (valuation_le_iff.2 h.ge) (valuation_le_iff.2 h.le)⟩

theorem algebraMap_eq_C (a : k) : algebraMap k (HahnSeries ℝ k) a = HahnSeries.C a := by
  rw [HahnSeries.algebraMap_apply, Algebra.algebraMap_self_apply]

/-- A subfield of `HahnSeries ℝ k` that contains the constants, as an intermediate field over `k`. -/
noncomputable def toIF (S : Subfield (HahnSeries ℝ k)) (hS : ∀ a : k, HahnSeries.C a ∈ S) :
    IntermediateField k (HahnSeries ℝ k) :=
  S.toIntermediateField fun a => by
    rw [algebraMap_eq_C]
    exact hS a

theorem mem_toIF {S : Subfield (HahnSeries ℝ k)} {hS : ∀ a : k, HahnSeries.C a ∈ S}
    {x : HahnSeries ℝ k} :
    x ∈ toIF S hS ↔ x ∈ S := Iff.rfl

/-- The base `B = K₀(Y)` as an intermediate field over `k`. -/
noncomputable def baseIF (Γ₀ : AddSubgroup ℝ) (Y : HahnSeries ℝ k) :
    IntermediateField k (HahnSeries ℝ k) :=
  toIF (baseField Γ₀ Y) fun a => KD_le_baseField (C_mem_KD a)

theorem mem_baseIF {Γ₀ : AddSubgroup ℝ} {Y x : HahnSeries ℝ k} :
    x ∈ baseIF Γ₀ Y ↔ x ∈ baseField Γ₀ Y := Iff.rfl

end Valuation

/-! ### Item 1: the `p`-basis proof of `Z ∉ L_Δ` -/

section PBasis

/-- The separable closure of `B` in `HahnSeries ℝ k`, as a subfield. -/
noncomputable def sepSubfield (B : Subfield (HahnSeries ℝ k)) : Subfield (HahnSeries ℝ k) :=
  (separableClosure B (HahnSeries ℝ k)).toSubfield

theorem mem_sepSubfield {B : Subfield (HahnSeries ℝ k)} {x : HahnSeries ℝ k} :
    x ∈ sepSubfield B ↔ IsSeparable B x :=
  mem_separableClosure_iff

theorem le_sepSubfield (B : Subfield (HahnSeries ℝ k)) : B ≤ sepSubfield B :=
  fun x hx => (separableClosure B (HahnSeries ℝ k)).algebraMap_mem ⟨x, hx⟩

/-- **The separable closure is henselian.** The root of Hensel's lemma in `HahnSeries ℝ k` is a simple root of `f`, so it is separable over the field of the coefficients of `f`, and so over `B`. -/
theorem isHenselian_sepSubfield (B : Subfield (HahnSeries ℝ k)) : IsHenselian (sepSubfield B) := by
  intro f hf hcoeff a ha ha0 hfa hf'a
  obtain ⟨b, -, hb, hba⟩ := isHenselian_of_closed (C := ⊤) (fun _ _ => Subfield.mem_top _) f hf
    (fun i => ⟨Subfield.mem_top _, (hcoeff i).2⟩) a (Subfield.mem_top _) ha0 hfa hf'a
  refine ⟨b, ?_, hb, hba⟩
  -- `f'(b) ≠ 0`, since `ν(f'(b) - f'(a)) > 0` and `ν(f'(a)) = 0`.
  set O := intRing (⊤ : Subfield (HahnSeries ℝ k))
  have hO : ∀ x : HahnSeries ℝ k, x ∈ O ↔ 0 ≤ x.orderTop := fun x => by
    rw [mem_intRing]
    exact ⟨fun h => h.2, fun h => ⟨Subfield.mem_top _, h⟩⟩
  have hsub : (↑f.coeffs : Set (HahnSeries ℝ k)) ⊆ O := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact (hO _).2 (hcoeff n).2
  set g := f.toSubring O hsub
  have hg : g.map O.subtype = f := map_toSubring f _ hsub
  have heval : ∀ (q : O[X]) (y : O), ((q.eval y : O) : HahnSeries ℝ k) =
      (q.map O.subtype).eval (y : HahnSeries ℝ k) := by
    intro q y
    rw [eval_map]
    exact (eval₂_at_apply (p := q) O.subtype y).symm
  have hb0 : 0 ≤ b.orderTop := by
    rw [show b = a + (b - a) by ring]
    exact le_orderTop_add ha0 hba.le
  set a' : O := ⟨a, (hO a).2 ha0⟩
  set b' : O := ⟨b, (hO b).2 hb0⟩
  obtain ⟨q, hq⟩ := sub_dvd_eval_sub b' a' (derivative g)
  have hq' : f.derivative.eval b - f.derivative.eval a = (b - a) * (q : HahnSeries ℝ k) := by
    have := congrArg (fun y : O => (y : HahnSeries ℝ k)) hq
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at this
    rw [heval, heval, ← derivative_map, hg] at this
    exact this
  have hpos : 0 < (f.derivative.eval b - f.derivative.eval a).orderTop := by
    rw [hq', orderTop_mul]
    have hq0 : 0 ≤ (q : HahnSeries ℝ k).orderTop := (hO _).1 q.2
    calc (0 : WithTop ℝ) < (b - a).orderTop := hba
      _ = (b - a).orderTop + 0 := (add_zero _).symm
      _ ≤ _ := add_le_add le_rfl hq0
  have hf'b : f.derivative.eval b ≠ 0 := by
    have h1 : (f.derivative.eval b).orderTop = 0 := by
      rw [show f.derivative.eval b =
          f.derivative.eval a + (f.derivative.eval b - f.derivative.eval a) by ring,
        orderTop_add_eq_left (by rw [hf'a]; exact hpos), hf'a]
    intro h0
    rw [h0, orderTop_zero] at h1
    exact absurd h1 (by simp)
  -- the minimal polynomial of `b` over the separable closure `E` of `B` is separable
  set E := separableClosure B (HahnSeries ℝ k)
  have hlifts : f ∈ lifts (algebraMap E (HahnSeries ℝ k)) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨f.coeff n, (hcoeff n).1⟩, rfl⟩
  obtain ⟨fE, hfE, -, hfEm⟩ := lifts_and_natDegree_eq_and_monic hlifts hf
  have haev : aeval b fE = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, hfE, hb]
  have hint : IsIntegral E b := ⟨fE, hfEm, by rw [← aeval_def]; exact haev⟩
  obtain ⟨g', hg'⟩ := minpoly.dvd E b haev
  have hder : (minpoly E b).derivative ≠ 0 := by
    intro h0
    apply hf'b
    have h1 : ((minpoly E b).map (algebraMap E (HahnSeries ℝ k))).eval b = 0 := by
      rw [eval_map, ← aeval_def, minpoly.aeval]
    rw [← hfE, hg', Polynomial.map_mul, derivative_mul, eval_add, eval_mul, eval_mul, h1,
      derivative_map, h0, Polynomial.map_zero, eval_zero]
    simp
  have hsepE : IsSeparable E b :=
    (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2 hder
  have hmem : b ∈ separableClosure E (HahnSeries ℝ k) := mem_separableClosure_iff.2 hsepE
  rw [← IntermediateField.mem_restrictScalars B,
    ← separableClosure.eq_restrictScalars_of_isSeparable B E (HahnSeries ℝ k)] at hmem
  exact hmem

/-- **A henselization is separable over its base.** -/
theorem henselization_le_sepSubfield (B : Subfield (HahnSeries ℝ k)) :
    hens B ≤ sepSubfield B :=
  sInf_le ⟨le_sepSubfield B, isHenselian_sepSubfield B⟩

variable {p : ℕ}

/-- **A separable element whose `p`-th power lies in the base lies in the base.** In characteristic `p`, if `x` is separable over `B` and `x^p ∈ B`, then `x ∈ B`. Otherwise `X^p - x^p` is the minimal polynomial of `x`, and its derivative is `0`. -/
theorem mem_of_isSeparable_of_pow_mem {F : Type*} [Field F] [hpF : Fact p.Prime] [CharP F p]
    {B : Subfield F} {x : F} (hx : IsSeparable B x) (hxp : x ^ p ∈ B) : x ∈ B := by
  by_contra hxB
  obtain ⟨hirr, -⟩ := irreducible_and_finrank_of_pow_mem B hxB hxp
  have hmon : (X ^ p - C (⟨x ^ p, hxp⟩ : B)).Monic := monic_X_pow_sub_C _ hpF.out.ne_zero
  have haev : aeval x (X ^ p - C (⟨x ^ p, hxp⟩ : B)) = 0 := by
    simp only [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have heq := minpoly.eq_of_irreducible_of_monic hirr haev hmon
  have hsep : (X ^ p - C (⟨x ^ p, hxp⟩ : B)).Separable := by
    rw [heq]
    exact hx
  have hp0 : ((p : ℕ) : B) = 0 := Subtype.ext (by simp)
  have hd : derivative (X ^ p - C (⟨x ^ p, hxp⟩ : B)) = 0 := by
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, hp0, map_zero, zero_mul]
  rw [Polynomial.separable_def, hd] at hsep
  have h0 := natDegree_eq_zero_of_isUnit (isCoprime_zero_right.1 hsep)
  rw [natDegree_X_pow_sub_C] at h0
  exact hpF.out.ne_zero h0

/-- **The `p`-basis monomial `μY` is not a `p`-th power in `K(Y)`.** Let `Y` be transcendental over `K`, let `μ ∈ K` be nonzero, and let `p ≥ 2`. Then no `w ∈ K(Y)` has `w^p = μY`. Write `w = r(Y)/s(Y)`: then `r^p = μXs^p`, and the degrees `p deg r` and `1 + p deg s` differ modulo `p`. -/
theorem not_pow_eq_mul_of_transcendental {F : Type*} [Field F] (hp : 1 < p) {K : Subfield F}
    {Y : F} (hY : Transcendental K Y) {μ : F} (hμ : μ ∈ K) (hμ0 : μ ≠ 0) {w : F}
    (hw : w ∈ IntermediateField.adjoin K {Y}) : w ^ p ≠ μ * Y := by
  intro h
  have hY0 : Y ≠ 0 := fun h0 => hY (h0 ▸ isAlgebraic_zero)
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K w).1 hw
  have hs : aeval Y s ≠ 0 := by
    intro h0
    rw [h0, div_zero, zero_pow (by omega)] at h
    exact mul_ne_zero hμ0 hY0 h.symm
  rw [div_pow, div_eq_iff (pow_ne_zero _ hs)] at h
  set μ' : K := ⟨μ, hμ⟩
  have hpoly : r ^ p = C μ' * X * s ^ p := by
    have h1 : aeval Y (r ^ p - C μ' * X * s ^ p) = 0 := by
      simp only [map_sub, map_mul, map_pow, aeval_X, aeval_C]
      rw [h]
      exact sub_self _
    exact sub_eq_zero.1 ((transcendental_iff.1 hY) _ h1)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (map_zero _)
  have hμ'0 : μ' ≠ 0 := fun h0 => hμ0 (congrArg Subtype.val h0)
  have hdeg := congrArg natDegree hpoly
  rw [natDegree_pow, natDegree_mul (mul_ne_zero (C_ne_zero.2 hμ'0) X_ne_zero)
    (pow_ne_zero _ hs0), natDegree_C_mul_X _ hμ'0, natDegree_pow] at hdeg
  have hmod := congrArg (· % p) hdeg
  simp only [Nat.mul_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp] at hmod
  exact absurd hmod (by omega)

/-- **Proposition 9.33.30, `Z ∉ L_Δ`, by the `p`-basis.** In characteristic `p`, let `Y` be transcendental over a subfield `K`, let `μ ∈ K` be nonzero, and let `W^p = μY`. Then `W` is not in the henselization of `K(Y)`. The henselization is separable over `K(Y)` (`henselization_le_sepSubfield`), so `W` would lie in `K(Y)` (`mem_of_isSeparable_of_pow_mem`), and `μY` would be a `p`-th power there (`not_pow_eq_mul_of_transcendental`). -/
theorem not_mem_henselization_of_pow_eq_mul [hpF : Fact p.Prime] [CharP k p]
    {K : Subfield (HahnSeries ℝ k)} {Y : HahnSeries ℝ k} (hY : Transcendental K Y)
    {μ : HahnSeries ℝ k} (hμ : μ ∈ K) (hμ0 : μ ≠ 0) {W : HahnSeries ℝ k} (hW : W ^ p = μ * Y) :
    W ∉ hens (Subfield.closure (insert Y (K : Set (HahnSeries ℝ k)))) := by
  intro hWL
  set B := Subfield.closure (insert Y (K : Set (HahnSeries ℝ k)))
  have hsep := mem_sepSubfield.1 (henselization_le_sepSubfield B hWL)
  have hWp : W ^ p ∈ B := by
    rw [hW]
    exact mul_mem (Subfield.subset_closure (Set.mem_insert_of_mem _ hμ))
      (Subfield.subset_closure (Set.mem_insert _ _))
  have := charP_hahn (k := k) p
  have hWB := mem_of_isSeparable_of_pow_mem hsep hWp
  have hBle : B ≤ (IntermediateField.adjoin K {Y}).toSubfield := by
    rw [Subfield.closure_le]
    rintro x (rfl | hx)
    · exact IntermediateField.mem_adjoin_simple_self K x
    · exact (IntermediateField.adjoin K {Y}).algebraMap_mem ⟨x, hx⟩
  exact not_pow_eq_mul_of_transcendental hpF.out.one_lt hY hμ hμ0 (hBle hWB) hW

variable (k) in
/-- **Lemma 9.33.6, part 1, the transcendence of `Y`.** The series `Y` is transcendental over `K_Δ`. The handbook proves it with Kuhlmann's theorem that the henselization of `K_Δ` is defectless [Kuh10, Theorem 1.1]. `T5FrobeniusTranscendence.transcendentalOverKD_ySeries` proves it in characteristic `p` for `Y = ∑ₙ aₙ^p u^{-δₙ}`. -/
def TranscendentalOverKD (Δ : AddSubgroup ℝ) (Y : HahnSeries ℝ k) : Prop :=
  Transcendental (KD k Δ) Y

/-- **Proposition 9.33.30, `Z ∉ L_Δ`, from Lemma 9.33.6, part 1.** In characteristic `p`, assume `TranscendentalOverKD Δ Y`. Let `μ ∈ K_Δ` be nonzero, and let `W^p = μY`. Then `W ∉ L_Δ = h(K_Δ(Y))`, the polynomial `X^p - μY` is irreducible over `L_Δ`, and `[L_Δ(W) : L_Δ] = p`. For `μ = u^{g_{ρ₀}}` and `W = W_{ρ₀}` this is the claim `Z ∉ L_Δ` of Proposition 9.33.30. -/
theorem not_mem_LDelta_of_pow_eq_mul [hpF : Fact p.Prime] [CharP k p] {Δ : AddSubgroup ℝ}
    {Y : HahnSeries ℝ k} (hY : TranscendentalOverKD k Δ Y) {μ : HahnSeries ℝ k}
    (hμ : μ ∈ KD k Δ) (hμ0 : μ ≠ 0) {W : HahnSeries ℝ k} (hW : W ^ p = μ * Y) :
    W ∉ hens (baseField Δ Y) ∧
      finrank (hens (baseField Δ Y))
        (IntermediateField.adjoin (hens (baseField Δ Y)) {W}) = p := by
  have hWL : W ∉ hens (baseField Δ Y) :=
    not_mem_henselization_of_pow_eq_mul hY hμ hμ0 hW
  have hWp : W ^ p ∈ hens (baseField Δ Y) := by
    rw [hW]
    exact le_henselization _ (mul_mem (KD_le_baseField hμ) Y_mem_baseField)
  have := charP_hahn (k := k) p
  exact ⟨hWL, (irreducible_and_finrank_of_pow_mem _ hWL hWp).2⟩

variable {Γ₀ : AddSubgroup ℝ} {δ : ℕ → ℝ}

/-- **Proposition 9.33.30 for `R = {0}`, with no hypothesis.** Let `Γ₀` have a finite basis, let `p` be a prime, let `(δₙ)` be an exponent sequence in `Γ₀` with `R = {0}`, let `Y` have its support in `{-δₘ}`, and let `Z` have a nonzero coefficient at `-δₙ/p` for every `n`. Then for every group `Δ ⊇ Γ₀` no element of the completion of `L_Δ = h(K_Δ(Y))` has a distance greater than `0` from `Z`. So `Z` is not in the completion of `L_Δ`, and `Z ∉ L_Δ`. The proof is that of Corollary 9.37.17 with `Δ` in place of `Γ₀`. -/
theorem not_isInClosure_LDelta {ι : Type*} [Finite ι] (bΓ : Basis ι ℤ Γ₀) (hp : p.Prime)
    (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) {Δ : AddSubgroup ℝ} (hΓΔ : Γ₀ ≤ Δ)
    {Y Z : HahnSeries ℝ k} (hY : Y.support ⊆ range fun m => -δ m)
    (hZ : ∀ n, Z.coeff (-(δ n / p)) ≠ 0) :
    (∀ c, IsInClosure (hens (baseField Δ Y)) c → ¬0 < (Z - c).orderTop) ∧
      ¬IsInClosure (hens (baseField Δ Y)) Z ∧
        Z ∉ hens (baseField Δ Y) := by
  have hδΔ : IsExponentSeq Δ δ := ⟨fun n => hΓΔ (hδ.mem n), hδ.strictAnti, hδ.tendsto⟩
  have hN := (theorem_9_37_16 bΓ hp hδ hR).2.1
  have h1 : ∀ c, IsInClosure (hens (baseField Δ Y)) c → ¬0 < (Z - c).orderTop :=
    fun c hc => not_orderTop_sub_pos_of_isInClosure hδΔ hp.pos hN hY hZ
      (henselizationInClosure k _) hc
  have h2 : ¬IsInClosure (hens (baseField Δ Y)) Z := fun h =>
    h1 Z h (by rw [sub_self, orderTop_zero]; exact WithTop.coe_lt_top 0)
  exact ⟨h1, h2, fun h => h2 (isInClosure_of_mem h)⟩

end PBasis

/-! ### Item 2: `L(Z)/L` is immediate -/

section Immediate

variable {Δ : AddSubgroup ℝ}

theorem exists_orderTop_eq_of_mem_HD {z : HahnSeries ℝ k} (hz : z ∈ HD k Δ) :
    ∃ c ∈ KD k Δ, c.orderTop = z.orderTop := by
  by_cases hz0 : z = 0
  · exact ⟨0, zero_mem _, by rw [hz0]⟩
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hz0)
  have hgΔ : g ∈ Δ := mem_HD.1 hz (coeff_orderTop_ne hg.symm)
  exact ⟨single g (1 : k), single_one_mem_KD hgΔ, by rw [orderTop_single one_ne_zero, hg]⟩

/-- **Fields between `K_Δ` and `H_Δ` are immediate.** Let `K` contain `K_Δ`, and let `M` lie in `H_Δ`. Then `M` is immediate over `K`: each element of `M` has the value of a monomial of `K_Δ`, and each unit of `M` has the residue of a constant. -/
theorem isImmediateOver_of_le_HD {K M : Subfield (HahnSeries ℝ k)} (hK : KD k Δ ≤ K)
    (hM : M ≤ HD k Δ) (hMC : ∀ a : k, HahnSeries.C a ∈ M) :
    IsImmediateOver (hahnV k) (toIF K fun a => hK (C_mem_KD a)) (toIF M hMC) := by
  refine ⟨fun z hz => ?_, fun z hz hz1 => ?_⟩
  · obtain ⟨c, hc, hcz⟩ := exists_orderTop_eq_of_mem_HD (hM hz)
    exact ⟨c, hK hc, valuation_eq_iff.2 hcz.symm⟩
  · have h0 : 0 ≤ z.orderTop := by
      rw [← map_one (hahnV k).valuation, valuation_eq_iff, orderTop_one] at hz1
      rw [hz1]
    refine ⟨HahnSeries.C (z.coeff 0), hK (C_mem_KD _), ?_⟩
    rw [← map_one (hahnV k).valuation, valuation_lt_iff, orderTop_one]
    exact orderTop_sub_C_pos h0

theorem henselization_le_HD {Y : HahnSeries ℝ k} (hY : Y.support ⊆ Δ) :
    hens (baseField Δ Y) ≤ HD k Δ := fun x hx =>
  mem_HD.2 ((isSupportClass_subset Δ).of_isInClosure (baseField_le_HD hY)
    (henselizationInClosure k _ x hx))

theorem C_mem_henselization {Y : HahnSeries ℝ k} (a : k) :
    HahnSeries.C a ∈ hens (baseField Δ Y) :=
  le_henselization _ (KD_le_baseField (C_mem_KD a))

/-- `L_Δ = h(K_Δ(Y))` as an intermediate field over `k`. -/
noncomputable def LIF (Δ : AddSubgroup ℝ) (Y : HahnSeries ℝ k) :
    IntermediateField k (HahnSeries ℝ k) :=
  toIF (hens (baseField Δ Y)) C_mem_henselization

/-- `L_Δ(Z)` as an intermediate field over `k`. -/
noncomputable def LZIF (Δ : AddSubgroup ℝ) (Y Z : HahnSeries ℝ k) :
    IntermediateField k (HahnSeries ℝ k) :=
  toIF (Subfield.closure (insert Z (hens (baseField Δ Y) : Set (HahnSeries ℝ k))))
    fun a => Subfield.subset_closure (Set.mem_insert_of_mem _ (C_mem_henselization a))

/-- **Proposition 9.33.30, the immediacy.** If `Y` and `Z` have their supports in `Δ`, then `L_Δ(Z)` is immediate over `L_Δ`. With `not_isInClosure_LDelta` and `corollary_9_37_17_series'`, this gives that `L(Z)/L` is a proper immediate purely inseparable extension that is not in the completion (Corollary 9.37.17). -/
theorem isImmediateOver_adjoin_LDelta {Y Z : HahnSeries ℝ k} (hY : Y.support ⊆ Δ)
    (hZ : Z.support ⊆ Δ) : IsImmediateOver (hahnV k) (LIF Δ Y) (LZIF Δ Y Z) := by
  have hM : Subfield.closure (insert Z (hens (baseField Δ Y) : Set (HahnSeries ℝ k))) ≤ HD k Δ := by
    rw [Subfield.closure_le]
    exact Set.insert_subset (mem_HD.2 hZ) (henselization_le_HD hY)
  exact isImmediateOver_of_le_HD (KD_le_baseField.trans (le_henselization _)) hM _

end Immediate

/-! ### Item 3: the members of regime (A) -/

section Members

variable (Γ₀ : AddSubgroup ℝ) in
/-- **A member of regime (A)** (Definition 9.33.39). The element `z` lies in `H = HD k Γ₀`, has `ν(z) > 0`, is transcendental over `B`, is of algebraic type over `B`, and is not dense over `B`: its distance from `B` is finite. -/
def IsRegimeAMember (B : IntermediateField k (HahnSeries ℝ k)) (z : HahnSeries ℝ k) : Prop :=
  z ∈ HD k Γ₀ ∧ 0 < z.orderTop ∧ Transcendental B z ∧
    IsAlgebraicApproximationType (hahnV k) B z ∧ HasFiniteDistance (hahnV k) B z

variable {Γ₀ : AddSubgroup ℝ} {p : ℕ} {δ : ℕ → ℝ}

theorem rootSeries_mem_HD (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p) (hpΓ : ∀ n, δ n ∈ pPow p 1 Γ₀)
    (a : ℕ → k) : rootSeries hδ hp a ∈ HD k Γ₀ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  refine mem_HD.2 fun g hg => ?_
  obtain ⟨n, rfl⟩ := support_seqSeries_subset _ _ hg
  obtain ⟨y, hy, hyx⟩ := mem_pPow.1 (hpΓ n)
  show -(δ n / p) ∈ Γ₀
  rw [← hyx, pow_one, mul_div_cancel_left₀ _ hp0.ne']
  exact Γ₀.neg_mem hy

variable [hpF : Fact p.Prime] [CharP k p] {ι : Type*} [Finite ι]

omit [CharP k p] in
/-- No element of `B` has a distance greater than `0` from `Z` (Corollary 9.37.17). -/
theorem not_orderTop_sub_pos_baseField (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ)
    (hR : RecurringEqZero Γ₀ p δ) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) :
    ∀ c ∈ baseField Γ₀ (ySeries p hδ a), ¬0 < (rootSeries hδ hpF.out.pos a - c).orderTop :=
  fun c hc => (corollary_9_37_17' bΓ hpF.out hδ hR (support_ySeries (p := p) hδ a)
    (fun n => by rw [coeff_rootSeries]; exact ha n)).1 c
      (isInClosure_of_mem (le_henselization _ hc))

variable (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ)
  (hpΓ : ∀ n, δ n ∈ pPow p 1 Γ₀) {a : ℕ → k} (ha : ∀ n, a n ≠ 0) {μ : HahnSeries ℝ k}
  (hμ : μ ∈ KD k Γ₀) (hμ0 : μ ≠ 0) {x : HahnSeries ℝ k}

include bΓ hR ha hpΓ hμ hμ0 in
/-- **The members are of algebraic type** (Corollary 9.33.41, part 2, with `Λ' = ν(μ)`). Let `z = μZ + x` with `μ ∈ K₀^×` and `ν(x) > ν(μ)`. The values `ν(z - c)` for `c ∈ B` have no largest element, and the polynomial `f = X^p - μ^pY` over `B` separates them: in characteristic `p`, `f(c) = (c - μZ)^p`, so `ν(f(c)) = p ν(z - c)`. -/
theorem isAlgebraicApproximationType_member (hx : μ.orderTop < x.orderTop) :
    IsAlgebraicApproximationType (hahnV k) (baseIF Γ₀ (ySeries p hδ a))
      (μ * rootSeries hδ hpF.out.pos a + x) := by
  set Z := rootSeries hδ hpF.out.pos a
  set Y := ySeries p hδ a
  obtain ⟨h1, h2, -⟩ := regimeA_members hδ hpF.out.pos hpΓ a (KD_le_baseField (Y := Y))
    (not_orderTop_sub_pos_baseField bΓ hδ hR ha) hμ hμ0 hx
  have hnomin : ∀ c₀ : baseIF Γ₀ Y, ∃ c : baseIF Γ₀ Y,
      (hahnV k).valuation (μ * Z + x - c) < (hahnV k).valuation (μ * Z + x - c₀) := by
    intro c₀
    have hlt := h1 c₀ c₀.2
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt hlt)
    obtain ⟨c, hc, hrc⟩ := h2 r (hr ▸ hlt)
    refine ⟨⟨c, KD_le_baseField hc⟩, ?_⟩
    rw [valuation_lt_iff, ← hr]
    exact hrc
  refine ⟨hnomin, ?_⟩
  have hYB : μ ^ p * Y ∈ baseIF Γ₀ Y := mul_mem (pow_mem (KD_le_baseField hμ) p) Y_mem_baseField
  refine ⟨X ^ p - C ⟨μ ^ p * Y, hYB⟩, fun c₀ => ?_⟩
  obtain ⟨c', hc'⟩ := hnomin c₀
  refine ⟨c₀, c', le_rfl, hc'.le, ?_⟩
  have key : ∀ c : baseIF Γ₀ Y,
      (hahnV k).valuation (((X ^ p - C ⟨μ ^ p * Y, hYB⟩ : Polynomial (baseIF Γ₀ Y)).eval c :
        baseIF Γ₀ Y) : HahnSeries ℝ k) = (hahnV k).valuation (μ * Z + x - c) ^ p := by
    intro c
    have hval : (((X ^ p - C ⟨μ ^ p * Y, hYB⟩ : Polynomial (baseIF Γ₀ Y)).eval c :
        baseIF Γ₀ Y) : HahnSeries ℝ k) = ((c : HahnSeries ℝ k) - μ * Z) ^ p := by
      have := charP_hahn (k := k) p
      simp only [eval_sub, eval_pow, eval_X, eval_C, AddSubgroupClass.coe_sub,
        SubmonoidClass.coe_pow]
      rw [sub_pow_char, mul_pow, show Z ^ p = Y from rootSeries_pow hδ a]
    rw [hval, map_pow]
    congr 1
    rw [valuation_eq_iff, show (c : HahnSeries ℝ k) - μ * Z = -((μ * Z + x - c) - x) by ring,
      orderTop_neg, orderTop_sub ((h1 c c.2).trans hx)]
  rw [key, key]
  exact (pow_lt_pow_left₀ hc' zero_le hpF.out.ne_zero).ne'

omit [CharP k p] in
include bΓ hR ha hpΓ hμ hμ0 in
/-- **The members are not dense.** The distance of `z = μZ + x` from `B` is at most `ν(μ)`. -/
theorem hasFiniteDistance_member (hx : μ.orderTop < x.orderTop) :
    HasFiniteDistance (hahnV k) (baseIF Γ₀ (ySeries p hδ a))
      (μ * rootSeries hδ hpF.out.pos a + x) := by
  obtain ⟨h1, -, -⟩ := regimeA_members hδ hpF.out.pos hpΓ a
    (KD_le_baseField (Y := ySeries p hδ a)) (not_orderTop_sub_pos_baseField bΓ hδ hR ha) hμ hμ0 hx
  exact ⟨μ, hμ0, fun c hc => valuation_le_iff.2 (h1 c hc).le⟩

include hμ in
/-- **The members are transcendental.** Since `(μZ)^p = μ^pY ∈ B`, the element `μZ` is algebraic over `B`. So `z = μZ + x` is transcendental over `B` when `x` is. -/
theorem transcendental_member (hxt : Transcendental (baseIF Γ₀ (ySeries p hδ a)) x) :
    Transcendental (baseIF Γ₀ (ySeries p hδ a)) (μ * rootSeries hδ hpF.out.pos a + x) := by
  intro hz
  apply hxt
  have hYB : μ ^ p * ySeries p hδ a ∈ baseIF Γ₀ (ySeries p hδ a) :=
    mul_mem (pow_mem (KD_le_baseField hμ) p) Y_mem_baseField
  have hZ' : IsAlgebraic (baseIF Γ₀ (ySeries p hδ a)) (μ * rootSeries hδ hpF.out.pos a) := by
    refine IsAlgebraic.of_pow hpF.out.pos ?_
    have h : (μ * rootSeries hδ hpF.out.pos a) ^ p =
        algebraMap (baseIF Γ₀ (ySeries p hδ a)) (HahnSeries ℝ k) ⟨_, hYB⟩ := by
      rw [mul_pow, rootSeries_pow]
      rfl
    rw [h]
    exact isAlgebraic_algebraMap _
  have := hz.sub hZ'
  rwa [add_sub_cancel_left] at this

include bΓ hR ha hpΓ hμ hμ0 in
/-- **Corollary 9.37.17, the members of regime (A).** Let `k` have characteristic `p`, let `Γ₀` have a finite basis, let `(δₙ)` be an exponent sequence in `pΓ₀` with `R = {0}`, and let every `aₙ` be nonzero. Put `Y = ∑ₙ aₙ^p u^{-δₙ}`, `Z = ∑ₙ aₙ u^{-δₙ/p}` and `B = K₀(Y)`. Let `μ ∈ K₀^×` have `ν(μZ) > 0`, and let `x ∈ H` have `ν(x) > ν(μ)`, `ν(x) > 0`, and be transcendental over `B`. Then `z = μZ + x` is a member of regime (A) for `B`, and its approximation type over `B` is not transcendental. -/
theorem isRegimeAMember_mul_rootSeries_add (hμZ : 0 < (μ * rootSeries hδ hpF.out.pos a).orderTop)
    (hxH : x ∈ HD k Γ₀) (hx : μ.orderTop < x.orderTop) (hx0 : 0 < x.orderTop)
    (hxt : Transcendental (baseIF Γ₀ (ySeries p hδ a)) x) :
    IsRegimeAMember Γ₀ (baseIF Γ₀ (ySeries p hδ a)) (μ * rootSeries hδ hpF.out.pos a + x) ∧
      ¬T5Bridge.HasTranscendentalApproximationType (hahnV k) (baseIF Γ₀ (ySeries p hδ a))
        (μ * rootSeries hδ hpF.out.pos a + x) := by
  have halg := isAlgebraicApproximationType_member bΓ hδ hR hpΓ ha hμ hμ0 hx
  refine ⟨⟨add_mem (mul_mem (KD_le_HD Γ₀ hμ) (rootSeries_mem_HD hδ hpF.out.pos hpΓ a)) hxH,
    orderTop_add_pos hμZ hx0, transcendental_member hδ hμ hxt, halg,
    hasFiniteDistance_member bΓ hδ hR hpΓ ha hμ hμ0 hx⟩, fun h => h.2 halg⟩

end Members

/-! ### Item 4: a transcendental member exists -/

section Existence

variable (Γ₀ : AddSubgroup ℝ) in
/-- **Transcendental tails.** For every real `r` there is a series `x` with support in `Γ₀`, `ν(x) > r`, and `x` transcendental over `B = K₀(Y)`. The handbook proves this for every `k` (the paragraph after Proposition 9.33.40). In Lean it is proved for a countable field `k` (`existsTranscendentalTail_of_countable`), and for every field `k` of characteristic `p` and `Y = ∑ₙ aₙ^p u^{-δₙ}` (`T5FrobeniusTranscendence.existsTranscendentalTail_ySeries`). -/
def ExistsTranscendentalTail (Y : HahnSeries ℝ k) : Prop :=
  ∀ r : ℝ, ∃ x ∈ HD k Γ₀, (r : WithTop ℝ) < x.orderTop ∧ Transcendental (baseIF Γ₀ Y) x

variable {Γ₀ : AddSubgroup ℝ}

theorem countable_baseField [Countable k] [Countable Γ₀] (Y : HahnSeries ℝ k) :
    Countable (baseField Γ₀ Y) := by
  have hKD : Countable (KD k Γ₀) := by
    have hs : (Set.range (HahnSeries.C : k →+* HahnSeries ℝ k) ∪
        (fun g => single g (1 : k)) '' (Γ₀ : Set ℝ)).Countable :=
      (Set.countable_range _).union ((Set.to_countable (Γ₀ : Set ℝ)).image _)
    rw [← Cardinal.mk_le_aleph0_iff]
    exact (Subfield.cardinalMk_closure_le_max _).trans
      (max_le (Cardinal.mk_le_aleph0_iff.2 hs.to_subtype) le_rfl)
  have hs : (insert Y (KD k Γ₀ : Set (HahnSeries ℝ k))).Countable :=
    (Set.to_countable (KD k Γ₀ : Set (HahnSeries ℝ k))).insert Y
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Subfield.cardinalMk_closure_le_max _).trans
    (max_le (Cardinal.mk_le_aleph0_iff.2 hs.to_subtype) le_rfl)

/-- The elements of `HahnSeries ℝ k` that are algebraic over a countable intermediate field `E` form a countable set. -/
theorem countable_isAlgebraic (E : IntermediateField k (HahnSeries ℝ k)) [Countable E] :
    Countable {x : HahnSeries ℝ k // IsAlgebraic E x} := by
  have : Module.IsTorsionFree E (HahnSeries ℝ k) := DivisionSemiring.to_moduleIsTorsionFree
  rw [← Cardinal.mk_le_aleph0_iff]
  exact (Algebraic.cardinalMk_le_max E (HahnSeries ℝ k)).trans
    (max_le (Cardinal.mk_le_aleph0_iff.2 inferInstance) le_rfl)

/-- The series `∑_{n ∈ s} u^{(N + n)g}` for a set `s` of natural numbers. -/
noncomputable def setSeries {g : ℝ} (hg : 0 < g) (N : ℕ) (s : Set ℕ) : HahnSeries ℝ k :=
  seqSeries (fun n => ((N + n : ℕ) : ℝ) * g)
    (fun _ _ h => mul_lt_mul_of_pos_right (by exact_mod_cast Nat.add_lt_add_left h N) hg)
    (s.indicator fun _ => 1)

theorem coeff_setSeries {g : ℝ} (hg : 0 < g) (N : ℕ) (s : Set ℕ) (n : ℕ) :
    (setSeries (k := k) hg N s).coeff (((N + n : ℕ) : ℝ) * g) = s.indicator (fun _ => 1) n :=
  coeff_seqSeries _ _ n

theorem setSeries_injective {g : ℝ} (hg : 0 < g) (N : ℕ) :
    Function.Injective (setSeries (k := k) hg N) := by
  intro s t hst
  ext n
  have h := congrArg (fun x : HahnSeries ℝ k => x.coeff (((N + n : ℕ) : ℝ) * g)) hst
  simp only [coeff_setSeries] at h
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hs, ht] at h ⊢

/-- **Item 4 for a countable field.** If `k` and `Γ₀` are countable and `Γ₀` has an element `g > 0`, then the series `∑_{n ∈ s} u^{(N + n)g}` for the subsets `s` of `ℕ` are uncountably many, while the elements algebraic over `B` are countably many. So one of them is transcendental over `B`. -/
theorem existsTranscendentalTail_of_countable [Countable k] [Countable Γ₀] {g : ℝ} (hgΓ : g ∈ Γ₀)
    (hg : 0 < g) (Y : HahnSeries ℝ k) : ExistsTranscendentalTail Γ₀ Y := by
  intro r
  obtain ⟨N, hN⟩ := exists_nat_gt (r / g)
  have hrN : r < (N : ℝ) * g := by rwa [div_lt_iff₀ hg] at hN
  have : Countable (baseIF Γ₀ Y) := countable_baseField (k := k) Y
  have := countable_isAlgebraic (baseIF Γ₀ Y)
  by_contra hcon
  push Not at hcon
  have hmemH : ∀ s : Set ℕ, setSeries (k := k) hg N s ∈ HD k Γ₀ := fun s =>
    mem_HD.2 fun x hx => by
      obtain ⟨n, rfl⟩ := support_seqSeries_subset _ _ hx
      show ((N + n : ℕ) : ℝ) * g ∈ Γ₀
      rw [← nsmul_eq_mul]
      exact Γ₀.nsmul_mem hgΓ _
  have horder : ∀ s : Set ℕ, (r : WithTop ℝ) < (setSeries (k := k) hg N s).orderTop := by
    intro s
    refine lt_of_lt_of_le (WithTop.coe_lt_coe.2 hrN) (le_orderTop_iff_forall.2 fun j hj => ?_)
    by_contra hj0
    obtain ⟨n, hn⟩ := support_seqSeries_subset _ _ hj0
    have hj' : j < (N : ℝ) * g := by exact_mod_cast hj
    have : (N : ℝ) * g ≤ ((N + n : ℕ) : ℝ) * g :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right N n) hg.le
    simp only at hn
    linarith
  have halg : ∀ s : Set ℕ,
      IsAlgebraic (baseIF Γ₀ Y) (setSeries (k := k) hg N s) := fun s =>
    not_not.1 (hcon _ (hmemH s) (horder s))
  have hinj : Function.Injective fun s : Set ℕ =>
      (⟨setSeries hg N s, halg s⟩ : {x : HahnSeries ℝ k // IsAlgebraic (baseIF Γ₀ Y) x}) :=
    fun s t h => setSeries_injective hg N (congrArg Subtype.val h)
  have : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

variable {p : ℕ} {δ : ℕ → ℝ}

theorem orderTop_rootSeries_ge (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p) (a : ℕ → k) :
    ((-(δ 0 / p) : ℝ) : WithTop ℝ) ≤ (rootSeries hδ hp a).orderTop := by
  refine le_orderTop_iff_forall.2 fun j hj => ?_
  by_contra hj0
  obtain ⟨n, hn⟩ := support_seqSeries_subset _ _ hj0
  have hj' : j < -(δ 0 / p) := by exact_mod_cast hj
  have hmono := (strictMono_neg_div hδ hp).monotone (Nat.zero_le n)
  simp only at hn hmono
  linarith

variable [hpF : Fact p.Prime] [CharP k p] {ι : Type*} [Finite ι]

/-- **Corollary 9.37.17, a member of regime (A) exists.** Let `k` have characteristic `p`, let `Γ₀` have a finite basis, let `(δₙ)` be an exponent sequence in `pΓ₀` with `R = {0}`, and let every `aₙ` be nonzero. If `ExistsTranscendentalTail Γ₀ Y` holds for `Y = ∑ₙ aₙ^p u^{-δₙ}`, then regime (A) for `B = K₀(Y)` has a member `z = u^{δ₀}Z + x`. -/
theorem exists_isRegimeAMember (bΓ : Basis ι ℤ Γ₀) (hδ : IsExponentSeq Γ₀ δ)
    (hR : RecurringEqZero Γ₀ p δ) (hpΓ : ∀ n, δ n ∈ pPow p 1 Γ₀) {a : ℕ → k} (ha : ∀ n, a n ≠ 0)
    (hT : ExistsTranscendentalTail Γ₀ (ySeries p hδ a)) :
    ∃ z, IsRegimeAMember Γ₀ (baseIF Γ₀ (ySeries p hδ a)) z := by
  have hδ0 : 0 < δ 0 := hδ.pos 0
  set μ : HahnSeries ℝ k := single (δ 0) 1
  have hμ : μ ∈ KD k Γ₀ := single_one_mem_KD (hδ.mem 0)
  have hμ0 : μ ≠ 0 := single_ne_zero one_ne_zero
  have hμv : μ.orderTop = (δ 0 : WithTop ℝ) := orderTop_single one_ne_zero
  obtain ⟨x, hxH, hxr, hxt⟩ := hT (δ 0)
  have hμZ : 0 < (μ * rootSeries hδ hpF.out.pos a).orderTop := by
    rw [orderTop_mul, hμv]
    have hZ := orderTop_rootSeries_ge hδ hpF.out.pos a
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpF.out.one_lt
    have hlt : δ 0 / p < δ 0 := div_lt_self hδ0 hp1
    calc (0 : WithTop ℝ) < ((δ 0 + -(δ 0 / p) : ℝ) : WithTop ℝ) := by
          exact_mod_cast (by linarith : (0 : ℝ) < δ 0 + -(δ 0 / p))
      _ = (δ 0 : WithTop ℝ) + ((-(δ 0 / p) : ℝ) : WithTop ℝ) := WithTop.coe_add _ _
      _ ≤ _ := add_le_add le_rfl hZ
  have hx0 : 0 < x.orderTop := lt_trans (by exact_mod_cast hδ0) hxr
  exact ⟨_, (isRegimeAMember_mul_rootSeries_add bΓ hδ hR hpΓ ha hμ hμ0 hμZ hxH
    (by rw [hμv]; exact hxr) hx0 hxt).1⟩

/-- **Item 4, Corollary 9.37.17 for a countable field.** If `k` is countable, then regime (A) for `B = K₀(Y)` has a member, with no open hypothesis. -/
theorem exists_isRegimeAMember_of_countable [Countable k] (bΓ : Basis ι ℤ Γ₀)
    (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) (hpΓ : ∀ n, δ n ∈ pPow p 1 Γ₀)
    {a : ℕ → k} (ha : ∀ n, a n ≠ 0) :
    ∃ z, IsRegimeAMember Γ₀ (baseIF Γ₀ (ySeries p hδ a)) z := by
  have : Countable Γ₀ := by
    letI := Fintype.ofFinite ι
    exact Countable.of_equiv _ bΓ.equivFun.toEquiv.symm
  exact exists_isRegimeAMember bΓ hδ hR hpΓ ha
    (existsTranscendentalTail_of_countable (hδ.mem 0) (hδ.pos 0) _)

end Existence

end Singularity.T5RegimeAMembers

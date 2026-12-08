/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Singularity.Valuation.T5QuadraticReduction
import Singularity.Valuation.T1ChainTameDescent
import Singularity.Valuation.T1HenselExtension
import Singularity.Valuation.Extension.FundamentalInequality
import Singularity.Valuation.Extension.HenselizationImmediate
import Singularity.Valuation.HenselianUnitRoots
import Singularity.Valuation.DecompositionField
import Singularity.Valuation.Chevalley

/-!
# Target T5, Part T5-R: Proposition 9.21.11 for `C_{Γ₀}`

This module is part of Target T5 (issue #678), Part T5-R. It proves the statement
`Singularity.T5QuadraticReduction.OddDegreeExtension k`, Proposition 9.21.11 of the handbook for
`F = C_{Γ₀}`: each finite extension `E` of `F` of odd degree `n` is isomorphic over `F` to `C_Δ`
for a group `Δ` of odd index over `Γ₀`. With `Singularity.T5QuadraticReduction` this gives
Corollary 9.31.7 (`AlgMaxStatement`).

The proof does not use the defect. It uses the case of Proposition 3.1.6 where the degree is prime
to the residue characteristic (`Singularity.finrank_eq_one_of_henselian`).

1. The field `C_Δ` is the sum of the spaces `C_{Γ₀} u^r`, where `r` runs through representatives
   of `Δ / Γ₀`. We take the part of the support of `x ∈ C_Δ` in each coset of `Γ₀`. So `C_Δ` is
   algebraic over `C_{Γ₀}`.
2. Let `Ω` be an algebraic closure of `E` and let `V` be a valuation ring of `Ω` over the valuation
   ring of `ν` on `F` (Chevalley). The field `F` is henselian, so each conjugate of `x ∈ E` has the
   value of `x`, and the norm gives `c ∈ F` with `w(c) = w(x)^n`.
3. Let `Δ` be the set of `g ∈ ℝ` with `n g ∈ Γ₀` such that `u^{ng}` is an `n`-th power in `E`. It
   is a group that contains `Γ₀`, and `n Δ ⊆ Γ₀`. So `Δ / Γ₀` is finite of odd order.
4. Let `x ∈ E` be nonzero and let `c ∈ F` have `w(c) = w(x)^n` and `ν(c) = t`. The residue field
   `k` of `F` is algebraically closed, so `x^n / u^t` is congruent to a constant `e ∈ k`. Hensel's
   lemma in `E` gives an `n`-th root of `x^n / (e u^t)`, since `n` is odd. So `t / n ∈ Δ`, and the
   value of `x` is the value of `u^{t/n} ∈ C_Δ`.
5. Embed `C_Δ` into `Ω` over `F`. The image of `u^g` is `ζ y` with `y ∈ E` and `ζ^n = 1`. The
   roots of unity of order `n` come from `k ⊆ E`, so the image of `C_Δ` lies in `E`.
6. The degree `[E : C_Δ]` is odd, so it is `1` in characteristic `2`. The extension has the values
   and the residues of `C_Δ` by steps 4 and 2, and `C_Δ` is henselian. Proposition 3.1.6 gives
   `E = C_Δ`.

## Main results

* `hasDecomp_of_mem_CD`: each `x ∈ C_Δ` is `∑ a_q u^{r_q}` with `a_q ∈ C_{Γ₀}`.
* `isAlgebraic_CDI`: `C_Δ` is algebraic over `C_{Γ₀}`.
* `isOddIndex_of_mul_mem`: if `n` is odd and `n Δ ⊆ Γ₀ ⊆ Δ`, then `Δ` has odd index.
* `henselianLocalRing_intVS`: the valuation ring of `ν` on `C_{Γ₀}` is henselian.
* `oddDegreeExtension`: **Proposition 9.21.11 for `C_{Γ₀}`.**
* `quadraticReduction`, `artinSchreierReduction`: Proposition 9.21.12 for `C_Δ`.
* `algMaxStatement`: **Corollary 9.31.7.** `AlgMaxStatement` holds.
-/

namespace Singularity.T5OddDegreeExtension

open HahnSeries Polynomial Module IntermediateField IsLocalRing
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn Singularity.T5TestTwoAlgMax
  Singularity.T5HenselInClosure Singularity.T5AlgMaxSplit Singularity.T5RegimeANonempty
  Singularity.T5QuadraticReduction Singularity.T1ChainTameDescent

universe u

variable {k : Type u} [Field k]

/-! ### The part of a series on a set of exponents -/

/-- The part of `x` with exponents in `S`. -/
noncomputable def restr (S : Set ℝ) : HahnSeries ℝ k →+ HahnSeries ℝ k where
  toFun x := ⟨S.indicator x.coeff, x.isPWO_support.mono fun g hg => by
    rw [Function.mem_support] at hg
    rw [HahnSeries.mem_support]
    intro h
    exact hg (by simp [Set.indicator_apply, h])⟩
  map_zero' := by
    ext g
    simp
  map_add' x y := by
    ext g
    by_cases hg : g ∈ S <;> simp [hg]

theorem coeff_restr (S : Set ℝ) (x : HahnSeries ℝ k) (g : ℝ) :
    (restr S x).coeff g = S.indicator x.coeff g :=
  rfl

theorem orderTop_le_restr (S : Set ℝ) (x : HahnSeries ℝ k) :
    x.orderTop ≤ (restr S x).orderTop := by
  by_cases h : restr S x = 0
  · rw [h, orderTop_zero]
    exact le_top
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 h)
  rw [← hg]
  apply orderTop_le_of_coeff_ne_zero
  have h1 := coeff_orderTop_ne hg.symm
  rw [coeff_restr] at h1
  intro h0
  exact h1 (by simp [Set.indicator_apply, h0])

/-! ### The cosets of `Γ₀` in `Δ` -/

/-- The quotient `Δ / Γ₀`. -/
abbrev QD (Δ : AddSubgroup ℝ) := Δ ⧸ Gamma0.addSubgroupOf Δ

/-- A representative in `Δ` of a class in `Δ / Γ₀`. -/
noncomputable def rep {Δ : AddSubgroup ℝ} (q : QD Δ) : ℝ :=
  ((Quotient.out q : Δ) : ℝ)

theorem rep_mem {Δ : AddSubgroup ℝ} (q : QD Δ) : rep q ∈ Δ :=
  (Quotient.out q).2

theorem mk_eq_mk_iff {Δ : AddSubgroup ℝ} {a b : Δ} :
    (a : QD Δ) = b ↔ (b : ℝ) - a ∈ Gamma0 := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_add,
    AddSubgroup.coe_neg, neg_add_eq_sub]

theorem eq_mk_iff {Δ : AddSubgroup ℝ} (q : QD Δ) (b : Δ) :
    q = b ↔ (b : ℝ) - rep q ∈ Gamma0 := by
  conv_lhs => rw [← QuotientAddGroup.out_eq' q]
  exact mk_eq_mk_iff

theorem sub_rep_mem {Δ : AddSubgroup ℝ} {g : ℝ} (hg : g ∈ Δ) :
    g - rep ((⟨g, hg⟩ : Δ) : QD Δ) ∈ Gamma0 :=
  (eq_mk_iff _ ⟨g, hg⟩).1 rfl

/-- The coset `r_q + Γ₀` of a class `q`. -/
def cls {Δ : AddSubgroup ℝ} (q : QD Δ) : Set ℝ :=
  {g | g - rep q ∈ Gamma0}

theorem rep_sub_rep_mem {Δ : AddSubgroup ℝ} {q q' : QD Δ} (h : rep q' - rep q ∈ Gamma0) :
    q = q' := by
  have h1 := (eq_mk_iff q (Quotient.out q')).2 h
  rwa [QuotientAddGroup.out_eq'] at h1

theorem sum_restr {Δ : AddSubgroup ℝ} [Fintype (QD Δ)] {x : HahnSeries ℝ k}
    (hx : x.support ⊆ Δ) : ∑ q : QD Δ, restr (cls q) x = x := by
  classical
  ext g
  rw [HahnSeries.coeff_sum]
  by_cases hg : g ∈ Δ
  · rw [Finset.sum_eq_single ((⟨g, hg⟩ : Δ) : QD Δ)]
    · rw [coeff_restr, Set.indicator_of_mem
        (show g ∈ cls ((⟨g, hg⟩ : Δ) : QD Δ) from sub_rep_mem hg)]
    · intro q _ hq
      rw [coeff_restr, Set.indicator_of_notMem]
      intro hmem
      exact hq ((eq_mk_iff q ⟨g, hg⟩).2 hmem)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have h0 : x.coeff g = 0 := by
      by_contra h
      exact hg (hx h)
    rw [h0]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [coeff_restr, Set.indicator_apply]
    split_ifs
    exacts [h0, rfl]

open Classical in
theorem restr_mul_single {Δ : AddSubgroup ℝ} {a : HahnSeries ℝ k} (ha : a.support ⊆ Gamma0)
    (q q' : QD Δ) :
    restr (cls q) (a * single (rep q') 1) = if q' = q then a * single (rep q') 1 else 0 := by
  ext g
  rw [coeff_restr, Set.indicator_apply]
  by_cases hq : q' = q
  · subst hq
    rw [if_pos rfl]
    split_ifs with hg
    · rfl
    · rw [HahnSeries.coeff_mul_single, mul_one]
      by_contra hne
      exact hg (ha (Ne.symm hne))
  · rw [if_neg hq, HahnSeries.coeff_zero]
    split_ifs with hg
    · rw [HahnSeries.coeff_mul_single, mul_one]
      by_contra hne
      have h1 : g - rep q' ∈ Gamma0 := ha hne
      apply hq
      refine rep_sub_rep_mem ?_
      have h2 := Gamma0.sub_mem h1 hg
      rwa [sub_sub_sub_cancel_left] at h2
    · rfl

/-! ### `C_Δ` is a finite sum of the spaces `C_{Γ₀} u^r` -/

variable (k) in
/-- `x = ∑_q a_q u^{r_q}` with `a_q ∈ C_{Γ₀}`. -/
def HasDecomp (Δ : AddSubgroup ℝ) [Fintype (QD Δ)] (x : HahnSeries ℝ k) : Prop :=
  ∃ a : QD Δ → HahnSeries ℝ k, (∀ q, a q ∈ CD k Gamma0) ∧ x = ∑ q, a q * single (rep q) 1

theorem hasDecomp_of_mem_adjoin {Δ : AddSubgroup ℝ} [Fintype (QD Δ)] {x : HahnSeries ℝ k}
    (hx : x ∈ Algebra.adjoin (CD k Gamma0) (monos k Δ)) : HasDecomp k Δ x := by
  classical
  have hx' : x ∈ Subalgebra.toSubmodule (Algebra.adjoin (CD k Gamma0) (monos k Δ)) := hx
  rw [Algebra.adjoin_eq_span] at hx'
  clear hx
  induction hx' using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨g, hg, rfl⟩ := mem_closure_monos hm
    set q₀ : QD Δ := ((⟨g, hg⟩ : Δ) : QD Δ)
    refine ⟨fun q => if q = q₀ then single (g - rep q₀) 1 else 0, fun q => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact single_mem_CD (sub_rep_mem hg) 1
      · exact zero_mem _
    · simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [single_mul_single, sub_add_cancel, mul_one]
  | zero => exact ⟨0, fun _ => zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    refine ⟨a + b, fun q => add_mem (ha q) (hb q), ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine ⟨fun q => (c : HahnSeries ℝ k) * a q, fun q => mul_mem c.2 (ha q), ?_⟩
    rw [Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [mul_assoc]
    rfl

/-- **`C_Δ` as a sum of cosets.** Let `Δ` have odd index. Each `x ∈ C_Δ` is
`∑_q a_q u^{r_q}` with `a_q ∈ C_{Γ₀}`. We take `a_q = u^{-r_q} x_q`, where `x_q` is the part of `x`
with exponents in `r_q + Γ₀`. An element `b ∈ B_Δ` near `x` is such a sum, and its parts give
elements of `C_{Γ₀}` near `a_q`. -/
theorem hasDecomp_of_mem_CD {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) [Fintype (QD Δ)]
    {x : HahnSeries ℝ k} (hx : x ∈ CD k Δ) : HasDecomp k Δ x := by
  classical
  set A := IntermediateField.adjoin (CD k Gamma0) (monos k Δ)
  have hA : A.toSubalgebra = Algebra.adjoin (CD k Gamma0) (monos k Δ) :=
    adjoin_toSubalgebra_of_isAlgebraic (by
      rintro _ ⟨g, hg, rfl⟩
      exact (isIntegral_single hΔ hg).isAlgebraic)
  have hK : KD k Δ ≤ A.toSubfield := by
    rw [KD, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact A.algebraMap_mem ⟨C a, C_mem_CD Gamma0 a⟩
    · exact subset_adjoin _ _ ⟨g, hg, rfl⟩
  have hB : BD k Δ ≤ A.toSubfield := by
    rw [BD, Subfield.closure_le]
    rintro y (rfl | hy)
    · exact A.algebraMap_mem ⟨Y k, le_closureField _ (Y_mem_BD Gamma0)⟩
    · exact hK hy
  have hdec : ∀ e ∈ BD k Δ, HasDecomp k Δ e := fun e he =>
    hasDecomp_of_mem_adjoin (by rw [← hA]; exact hB he)
  have hsupp : ∀ {a : HahnSeries ℝ k}, a ∈ CD k Gamma0 → a.support ⊆ Gamma0 := fun ha =>
    mem_HD.1 (CD_le_HD le_rfl ha)
  refine ⟨fun q => single (-rep q) 1 * restr (cls q) x, fun q => ?_, ?_⟩
  · refine mem_closureField_of_isInClosure fun R => ?_
    obtain ⟨b, hb, hR⟩ := (mem_closureField.1 hx) (R + rep q)
    obtain ⟨a, ha, hab⟩ := hdec b hb
    refine ⟨a q, ha q, ?_⟩
    have hrb : restr (cls q) b = a q * single (rep q) 1 := by
      rw [hab, map_sum]
      simp_rw [restr_mul_single (hsupp (ha _))]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have heq : single (-rep q) 1 * restr (cls q) x - a q =
        single (-rep q) (1 : k) * restr (cls q) (x - b) := by
      rw [map_sub, hrb, mul_sub, mul_comm (a q), ← mul_assoc, single_mul_single, neg_add_cancel,
        mul_one, single_zero_one, one_mul]
    rw [heq]
    have h1 : ((-rep q : ℝ) : WithTop ℝ) ≤ (single (-rep q) (1 : k)).orderTop := by
      rw [orderTop_single one_ne_zero]
    have h2 : ((R + rep q : ℝ) : WithTop ℝ) < (restr (cls q) (x - b)).orderTop :=
      hR.trans_le (orderTop_le_restr _ _)
    have h3 := coe_lt_orderTop_mul h1 h2
    have h4 : -rep q + (R + rep q) = R := by ring
    rwa [h4] at h3
  · conv_lhs => rw [← sum_restr (mem_HD.1 (CD_le_HD hΔ.1 hx))]
    refine Finset.sum_congr rfl fun q _ => ?_
    show restr (cls q) x = single (-rep q) (1 : k) * restr (cls q) x * single (rep q) 1
    rw [mul_comm (single (-rep q) (1 : k)), mul_assoc, single_mul_single, neg_add_cancel,
      mul_one, single_zero_one, mul_one]

theorem finite_QD {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) : Finite (QD Δ) :=
  Nat.finite_of_card_ne_zero hΔ.2.pos.ne'

/-- `C_Δ` is algebraic over `C_{Γ₀}`. -/
theorem isAlgebraic_CDI {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) :
    Algebra.IsAlgebraic (CD k Gamma0) (CDI k hΔ.1) := by
  have := finite_QD hΔ
  let _ : Fintype (QD Δ) := Fintype.ofFinite (QD Δ)
  refine ⟨fun x => (?_ : IsIntegral (CD k Gamma0) x).isAlgebraic⟩
  rw [IntermediateField.isIntegral_iff]
  obtain ⟨a, ha, hx⟩ := hasDecomp_of_mem_CD hΔ x.2
  rw [hx]
  refine IsIntegral.sum _ fun q _ => IsIntegral.mul ?_ (isIntegral_single hΔ (rep_mem q))
  exact isIntegral_algebraMap (R := CD k Gamma0) (A := HahnSeries ℝ k) (x := ⟨a q, ha q⟩)

/-! ### Groups of odd index -/

/-- If `n` is odd and `Γ₀ ⊆ Δ` with `n Δ ⊆ Γ₀`, then `Δ / Γ₀` is finite of odd order. A class is
determined by the residues mod `n` of the coordinates of `n r` in `ℤ + ℤ√2`. -/
theorem isOddIndex_of_mul_mem {Δ : AddSubgroup ℝ} {n : ℕ} (hn : Odd n) (hΔ : Gamma0 ≤ Δ)
    (h : ∀ g ∈ Δ, (n : ℝ) * g ∈ Gamma0) : IsOddIndex Δ := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.pos.ne'
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn.pos
  have hz : ∀ q : QD Δ, ∃ z : ℤ√2, toR z = n * rep q := fun q => mem_gamma0.1 (h _ (rep_mem q))
  choose z hz using hz
  set φ : QD Δ → ℤ × ℤ := fun q => ((z q).re % n, (z q).im % n) with hφ
  have hinj : Function.Injective φ := by
    intro q q' hqq
    simp only [hφ, Prod.mk.injEq] at hqq
    obtain ⟨a, ha⟩ := Int.ModEq.dvd hqq.1
    obtain ⟨b, hb⟩ := Int.ModEq.dvd hqq.2
    refine rep_sub_rep_mem (mem_gamma0.2 ⟨⟨a, b⟩, ?_⟩)
    rw [toR_mk]
    apply mul_left_cancel₀ hn0
    have e1 := hz q
    have e2 := hz q'
    rw [toR_apply] at e1 e2
    have ha' : ((z q').re : ℝ) - (z q).re = n * a := by exact_mod_cast ha
    have hb' : ((z q').im : ℝ) - (z q).im = n * b := by exact_mod_cast hb
    linear_combination (-1 : ℝ) * ha' - √2 * hb' + e2 - e1
  set B : Finset (ℤ × ℤ) := Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n
  have hB : ∀ q, φ q ∈ B := fun q => by
    simp only [hφ, B, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨Int.emod_nonneg _ hnZ.ne', Int.emod_lt_of_pos _ hnZ⟩,
      ⟨Int.emod_nonneg _ hnZ.ne', Int.emod_lt_of_pos _ hnZ⟩⟩
  have : Finite (QD Δ) := Finite.of_injective (fun q => (⟨φ q, hB q⟩ : B))
    fun q q' hqq => hinj (congrArg Subtype.val hqq)
  let _ : Fintype (QD Δ) := Fintype.ofFinite (QD Δ)
  refine ⟨hΔ, ?_⟩
  have hcard : Gamma0.relIndex Δ = Fintype.card (QD Δ) := by
    rw [← Nat.card_eq_fintype_card]
    rfl
  rw [hcard, Nat.odd_iff]
  by_contra hev
  have h2 : 2 ∣ Fintype.card (QD Δ) := Nat.dvd_of_mod_eq_zero (by omega)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, ht⟩ := exists_prime_addOrderOf_dvd_card 2 h2
  have hnt : n • t = 0 := by
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    simpa [nsmul_eq_mul] using h _ g.2
  have h3 := addOrderOf_dvd_of_nsmul_eq_zero hnt
  rw [ht] at h3
  exact (Nat.not_even_iff_odd.2 hn) (even_iff_two_dvd.2 h3)

/-! ### The valuation ring of `C_{Γ₀}` -/

variable (k) in
/-- The valuation ring `{x : ν(x) ≥ 0}` of `C_{Γ₀}`. -/
noncomputable def intVS : ValuationSubring (CD k Gamma0) where
  carrier := {x | 0 ≤ (x : HahnSeries ℝ k).orderTop}
  mul_mem' {x y} hx hy := by
    change 0 ≤ ((x * y : CD k Gamma0) : HahnSeries ℝ k).orderTop
    rw [Subfield.coe_mul, orderTop_mul]
    exact add_nonneg hx hy
  one_mem' := by
    change 0 ≤ ((1 : CD k Gamma0) : HahnSeries ℝ k).orderTop
    rw [Subfield.coe_one, orderTop_one]
  add_mem' {x y} hx hy := by
    change 0 ≤ ((x + y : CD k Gamma0) : HahnSeries ℝ k).orderTop
    rw [Subfield.coe_add]
    exact le_orderTop_add hx hy
  zero_mem' := by
    change 0 ≤ ((0 : CD k Gamma0) : HahnSeries ℝ k).orderTop
    rw [Subfield.coe_zero, orderTop_zero]
    exact le_top
  neg_mem' {x} hx := by
    change 0 ≤ ((-x : CD k Gamma0) : HahnSeries ℝ k).orderTop
    rw [Subfield.coe_neg, orderTop_neg]
    exact hx
  mem_or_inv_mem' x := by
    by_cases hx : (x : HahnSeries ℝ k) = 0
    · left
      change 0 ≤ (x : HahnSeries ℝ k).orderTop
      rw [hx, orderTop_zero]
      exact le_top
    obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hx)
    rcases le_total 0 g with h | h
    · left
      change 0 ≤ (x : HahnSeries ℝ k).orderTop
      rw [← hg]
      exact_mod_cast h
    · right
      change 0 ≤ ((x⁻¹ : CD k Gamma0) : HahnSeries ℝ k).orderTop
      rw [Subfield.coe_inv, orderTop_inv hg.symm]
      exact_mod_cast neg_nonneg.2 h

theorem mem_intVS {x : CD k Gamma0} : x ∈ intVS k ↔ 0 ≤ (x : HahnSeries ℝ k).orderTop :=
  Iff.rfl

theorem isUnit_intVS_iff (a : intVS k) :
    IsUnit a ↔ ((a : CD k Gamma0) : HahnSeries ℝ k).orderTop = 0 := by
  constructor
  · intro h
    obtain ⟨b, hab⟩ := isUnit_iff_exists_inv.1 h
    have h1 : ((a : CD k Gamma0) : HahnSeries ℝ k) * ((b : CD k Gamma0) : HahnSeries ℝ k) = 1 :=
      congrArg (fun z : intVS k => ((z : CD k Gamma0) : HahnSeries ℝ k)) hab
    have h2 := congrArg HahnSeries.orderTop h1
    rw [orderTop_mul, orderTop_one] at h2
    refine le_antisymm ?_ a.2
    rw [← h2]
    exact le_add_of_nonneg_right b.2
  · intro h
    have ha0 : ((a : CD k Gamma0) : HahnSeries ℝ k) ≠ 0 := by
      intro h0
      rw [h0, orderTop_zero] at h
      exact WithTop.top_ne_zero h
    have ha0' : (a : CD k Gamma0) ≠ 0 := fun h0 => ha0 (by rw [h0]; rfl)
    have hinv : (a : CD k Gamma0)⁻¹ ∈ intVS k := by
      rw [mem_intVS, Subfield.coe_inv, orderTop_inv (g := 0) (by rw [h]; rfl)]
      simp
    exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : intVS k) (Subtype.ext (mul_inv_cancel₀ ha0'))

theorem mem_maximalIdeal_intVS_iff (a : intVS k) :
    a ∈ maximalIdeal (intVS k) ↔ 0 < ((a : CD k Gamma0) : HahnSeries ℝ k).orderTop := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_intVS_iff]
  exact ⟨fun h => lt_of_le_of_ne a.2 (Ne.symm h), fun h => h.ne'⟩

/-- **`C_{Γ₀}` is henselian** (`Singularity.T5HenselInClosure.isHenselian_closureField`), in the
form of a henselian local ring. -/
instance henselianLocalRing_intVS : HenselianLocalRing (intVS k) :=
  { (inferInstance : IsLocalRing (intVS k)) with
    is_henselian := by
      intro f hf a₀ h₁ h₂
      set φ : intVS k →+* HahnSeries ℝ k := (CD k Gamma0).subtype.comp (intVS k).subtype with hφ
      have hφF : ∀ a, φ a ∈ CD k Gamma0 := fun a => (a : CD k Gamma0).2
      have hφ0 : ∀ a, 0 ≤ (φ a).orderTop := fun a => a.2
      have hev : ∀ (P : (intVS k)[X]) (a : intVS k), (P.map φ).eval (φ a) = φ (P.eval a) :=
        fun P a => by rw [eval_map, eval₂_at_apply]
      obtain ⟨b, hbF, hb0, hba⟩ := isHenselian_closureField (BD k Gamma0) (f.map φ) (hf.map φ)
        (fun i => by rw [coeff_map]; exact ⟨hφF _, hφ0 _⟩) (φ a₀) (hφF a₀) (hφ0 a₀)
        (by rw [hev]; exact (mem_maximalIdeal_intVS_iff _).1 h₁)
        (by rw [derivative_map, hev]; exact (isUnit_intVS_iff _).1 h₂)
      have hbν : 0 ≤ b.orderTop := by
        have e : b = φ a₀ + (b - φ a₀) := by ring
        rw [e]
        exact le_orderTop_add (hφ0 a₀) hba.le
      refine ⟨⟨⟨b, hbF⟩, hbν⟩, ?_, ?_⟩
      · have h0 : φ (f.eval ⟨⟨b, hbF⟩, hbν⟩) = 0 := by
          rw [← hev]
          exact hb0
        exact Subtype.ext (Subtype.ext h0)
      · rw [mem_maximalIdeal_intVS_iff]
        exact hba }

/-! ### Values in an algebraic closure -/

/-- In characteristic `2`, an odd number is `1`. -/
theorem natCast_odd_eq_one {R : Type*} [AddGroupWithOne R] [CharP R 2] {n : ℕ} (hn : Odd n) :
    (n : R) = 1 := by
  rw [CharP.cast_eq_mod R 2, Nat.odd_iff.1 hn, Nat.cast_one]

/-- If `0 ≤ ν(x)`, then `ν(x - x₀) > 0`. -/
theorem orderTop_sub_C_pos {x : HahnSeries ℝ k} (hx : 0 ≤ x.orderTop) :
    0 < (x - HahnSeries.C (x.coeff 0)).orderTop := by
  by_contra hle
  push_neg at hle
  set d := x - HahnSeries.C (x.coeff 0) with hd
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, orderTop_zero] at hle
    exact absurd hle (by simp)
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hd0)
  have hcoef := coeff_orderTop_ne hg.symm
  have hg0 : g ≤ 0 := by
    rw [← hg] at hle
    exact_mod_cast hle
  rcases hg0.lt_or_eq with hlt | heq
  · apply hcoef
    rw [hd, HahnSeries.coeff_sub, HahnSeries.C_apply, coeff_single_of_ne hlt.ne, sub_zero]
    exact coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hlt) hx)
  · apply hcoef
    rw [heq, hd, HahnSeries.coeff_sub, HahnSeries.C_apply, coeff_single_same, sub_self]

/-- The constants `k → C_{Γ₀}`. -/
noncomputable def constF : k →+* CD k Gamma0 :=
  (HahnSeries.C : k →+* HahnSeries ℝ k).codRestrict (CD k Gamma0) fun a => C_mem_CD Gamma0 a


section Closure

variable {Ω : Type*} [Field Ω] [Algebra (CD k Gamma0) Ω] {V : ValuationSubring Ω}

theorem valuation_le_one_iff (hV : V.comap (algebraMap (CD k Gamma0) Ω) = intVS k)
    (c : CD k Gamma0) :
    V.valuation (algebraMap (CD k Gamma0) Ω c) ≤ 1 ↔ 0 ≤ (c : HahnSeries ℝ k).orderTop := by
  rw [ValuationSubring.valuation_le_one_iff, ← ValuationSubring.mem_comap, hV]
  rfl

theorem valuation_eq_one (hV : V.comap (algebraMap (CD k Gamma0) Ω) = intVS k)
    {c : CD k Gamma0} (hc : (c : HahnSeries ℝ k).orderTop = 0) :
    V.valuation (algebraMap (CD k Gamma0) Ω c) = 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Subfield.coe_zero, orderTop_zero] at hc
    exact WithTop.top_ne_zero hc
  have h1 := (valuation_le_one_iff hV c).2 hc.ge
  have h2 := (valuation_le_one_iff hV c⁻¹).2 (by
    rw [Subfield.coe_inv, orderTop_inv (g := 0) (by rw [hc]; rfl)]
    simp)
  rw [map_inv₀, map_inv₀] at h2
  have hpos : 0 < V.valuation (algebraMap (CD k Gamma0) Ω c) := by
    rw [zero_lt_iff]
    simpa using hc0
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

theorem valuation_lt_one (hV : V.comap (algebraMap (CD k Gamma0) Ω) = intVS k)
    {c : CD k Gamma0} (hc : 0 < (c : HahnSeries ℝ k).orderTop) :
    V.valuation (algebraMap (CD k Gamma0) Ω c) < 1 := by
  refine lt_of_le_of_ne ((valuation_le_one_iff hV c).2 hc.le) fun h1 => ?_
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at h1
  have hc0' : (c : HahnSeries ℝ k) ≠ 0 := fun h => hc0 (Subtype.ext h)
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hc0')
  have h2 := (valuation_le_one_iff hV c⁻¹).1 (by rw [map_inv₀, map_inv₀, h1, inv_one])
  rw [Subfield.coe_inv, orderTop_inv hg.symm] at h2
  rw [← hg] at hc
  have h3 : (0 : ℝ) < g := by exact_mod_cast hc
  have h4 : (0 : ℝ) ≤ -g := by exact_mod_cast h2
  linarith

theorem valuation_eq_of_orderTop_eq (hV : V.comap (algebraMap (CD k Gamma0) Ω) = intVS k)
    {c c' : CD k Gamma0} (hc' : c' ≠ 0)
    (h : (c : HahnSeries ℝ k).orderTop = (c' : HahnSeries ℝ k).orderTop) :
    V.valuation (algebraMap (CD k Gamma0) Ω c) = V.valuation (algebraMap (CD k Gamma0) Ω c') := by
  have hc0 : (c' : HahnSeries ℝ k) ≠ 0 := fun h0 => hc' (Subtype.ext h0)
  obtain ⟨g, hg⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hc0)
  have e : c = (c * c'⁻¹) * c' := by field_simp
  rw [e, map_mul, map_mul, valuation_eq_one hV, one_mul]
  rw [Subfield.coe_mul, Subfield.coe_inv, orderTop_mul, orderTop_inv hg.symm, h, ← hg,
    ← WithTop.coe_add, add_neg_cancel]
  rfl

/-- The residue field of `C_{Γ₀}` is `k`: each `c` with `ν(c) ≥ 0` is congruent to a constant. -/
theorem exists_valuation_sub_lt_one (hV : V.comap (algebraMap (CD k Gamma0) Ω) = intVS k)
    [IsAlgClosed k] {x : Ω} (hx : IsAlgebraic (CD k Gamma0) x) (hx1 : V.valuation x ≤ 1) :
    ∃ e : k, V.valuation (x - algebraMap (CD k Gamma0) Ω (constF e)) < 1 := by
  refine exists_sub_lt_one_of_isAlgebraic (v := V.valuation.comap (algebraMap (CD k Gamma0) Ω))
    (w := V.valuation) (fun a => rfl) (fun e he => valuation_eq_one hV ?_) (fun c hc => ?_) hx hx1
  · change (HahnSeries.C e : HahnSeries ℝ k).orderTop = 0
    rw [HahnSeries.C_apply, orderTop_single he]
    rfl
  · refine ⟨(c : HahnSeries ℝ k).coeff 0, valuation_lt_one hV ?_⟩
    exact orderTop_sub_C_pos ((valuation_le_one_iff hV c).1 hc)

variable [IsAlgClosed Ω] {E : Type*} [Field E] [Algebra (CD k Gamma0) E] [Algebra E Ω]
  [IsScalarTower (CD k Gamma0) E Ω] [FiniteDimensional (CD k Gamma0) E]

/-- **The norm.** For `x ∈ E` there is `c ∈ C_{Γ₀}` with `w(c) = w(x)^n`, where `n = [E : C_{Γ₀}]`.
The constant coefficient of the minimal polynomial of `x` has the value `w(x)^d`, and `d ∣ n`. -/
theorem exists_valuation_eq_pow (hV : V.comap (algebraMap (CD k Gamma0) Ω) = intVS k)
    [Algebra.IsSeparable (CD k Gamma0) E] (x : E) :
    ∃ c : CD k Gamma0, V.valuation (algebraMap (CD k Gamma0) Ω c) =
      V.valuation (algebraMap E Ω x) ^ finrank (CD k Gamma0) E := by
  have : HenselianLocalRing (V.comap (algebraMap (CD k Gamma0) Ω)) := by
    rw [hV]
    infer_instance
  have hsep : IsSeparable (CD k Gamma0) (algebraMap E Ω x) := by
    unfold IsSeparable
    rw [minpoly.algebraMap_eq (algebraMap E Ω).injective]
    exact Algebra.IsSeparable.isSeparable (CD k Gamma0) x
  have h := valuation_algebraMap_coeff_zero_eq_pow V hsep
  rw [minpoly.algebraMap_eq (algebraMap E Ω).injective] at h
  obtain ⟨m, hm⟩ := minpoly.degree_dvd (Algebra.IsIntegral.isIntegral (R := CD k Gamma0) x)
  refine ⟨(minpoly (CD k Gamma0) x).coeff 0 ^ m, ?_⟩
  rw [map_pow, map_pow, h, ← pow_mul, ← hm]

/-- **`n`-th roots by Hensel's lemma.** Let `n` be odd, let `x ∈ E` and `s ∈ C_{Γ₀}` be nonzero
with `w(x)^n = w(s)`. Then `s` is an `n`-th power in `E`. The element `x^n / s` has value `1`, so
it is `e (1 + m)` with `e ∈ k` and `w(m) < 1`. Both `e` and `1 + m` have `n`-th roots, since `k` is
algebraically closed and `n` is a unit. -/
theorem exists_pow_eq (hV : V.comap (algebraMap (CD k Gamma0) Ω) = intVS k) [CharP k 2]
    [IsAlgClosed k] {n : ℕ} (hodd : Odd n) {x : E} (hx : x ≠ 0) {s : CD k Gamma0} (hs : s ≠ 0)
    (hxs : V.valuation (algebraMap E Ω x) ^ n = V.valuation (algebraMap (CD k Gamma0) Ω s)) :
    ∃ y : E, y ^ n = algebraMap (CD k Gamma0) E s := by
  have : CharP (HahnSeries ℝ k) 2 :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective 2
  have : CharP (CD k Gamma0) 2 := (CD k Gamma0).subtype.charP Subtype.val_injective 2
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (CD k Gamma0) E).injective 2
  have : HenselianLocalRing (V.comap (algebraMap (CD k Gamma0) Ω)) := by
    rw [hV]
    infer_instance
  have : HenselianLocalRing (V.comap (algebraMap E Ω)) :=
    henselianLocalRing_of_isAlgebraic (E := CD k Gamma0) (F := E) V
  have hs' : algebraMap (CD k Gamma0) E s ≠ 0 := by simpa using hs
  have hsΩ : V.valuation (algebraMap (CD k Gamma0) Ω s) ≠ 0 := by simpa using hs
  -- The element `v = x^n / s` has value `1`.
  have hwv : V.valuation (algebraMap E Ω (x ^ n / algebraMap (CD k Gamma0) E s)) = 1 := by
    rw [map_div₀, map_div₀, map_pow, map_pow, ← IsScalarTower.algebraMap_apply, hxs,
      div_self hsΩ]
  have hvalg : IsAlgebraic (CD k Gamma0)
      (algebraMap E Ω (x ^ n / algebraMap (CD k Gamma0) E s)) :=
    (Algebra.IsIntegral.isIntegral (R := CD k Gamma0)
      (x ^ n / algebraMap (CD k Gamma0) E s)).algebraMap.isAlgebraic
  obtain ⟨e, he⟩ := exists_valuation_sub_lt_one hV hvalg hwv.le
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero, sub_zero, hwv] at he
    exact lt_irrefl _ he
  have hwιe : V.valuation (algebraMap E Ω (algebraMap (CD k Gamma0) E (constF e))) = 1 := by
    rw [← IsScalarTower.algebraMap_apply]
    refine valuation_eq_one hV ?_
    change (HahnSeries.C e : HahnSeries ℝ k).orderTop = 0
    rw [HahnSeries.C_apply, orderTop_single he0]
    rfl
  have hιe0 : algebraMap (CD k Gamma0) E (constF e) ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hwιe
    exact zero_ne_one hwιe
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq e hodd.pos
  -- The unit `a = v / e` with `w(a - 1) < 1`.
  obtain ⟨a, ha⟩ : ∃ a : E,
      a = x ^ n / algebraMap (CD k Gamma0) E s / algebraMap (CD k Gamma0) E (constF e) :=
    ⟨_, rfl⟩
  have hwa : V.valuation (algebraMap E Ω a) = 1 := by
    rw [ha, map_div₀, map_div₀, hwv, hwιe, div_one]
  have haR : a ∈ V.comap (algebraMap E Ω) := by
    rw [ValuationSubring.mem_comap]
    exact (V.valuation_le_one_iff _).1 hwa.le
  have ha1 : (⟨a, haR⟩ : V.comap (algebraMap E Ω)) - 1 ∈
      maximalIdeal (V.comap (algebraMap E Ω)) := by
    rw [mem_maximalIdeal_iff_of_comap_eq rfl]
    change V.valuation (algebraMap E Ω (a - 1)) < 1
    have e1 : a - 1 = (x ^ n / algebraMap (CD k Gamma0) E s -
        algebraMap (CD k Gamma0) E (constF e)) / algebraMap (CD k Gamma0) E (constF e) := by
      rw [ha, sub_div, div_self hιe0]
    rw [e1, map_div₀, map_div₀, hwιe, div_one, map_sub, ← IsScalarTower.algebraMap_apply]
    exact he
  have hnR : IsUnit ((n : ℕ) : V.comap (algebraMap E Ω)) := by
    have h1 : ((n : ℕ) : V.comap (algebraMap E Ω)) = 1 := Subtype.ext (by
      change ((n : ℕ) : E) = 1
      exact natCast_odd_eq_one hodd)
    rw [h1]
    exact isUnit_one
  obtain ⟨r, hr, -⟩ := Singularity.exists_pow_eq_of_sub_one_mem hnR ha1
  have hr' : (r : E) ^ n = a := congrArg Subtype.val hr
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, map_zero, map_zero] at hwa
    exact zero_ne_one hwa
  have hr0 : (r : E) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hodd.pos.ne'] at hr'
    exact ha0 hr'.symm
  have hιb : algebraMap (CD k Gamma0) E (constF b) ^ n =
      algebraMap (CD k Gamma0) E (constF e) := by
    rw [← map_pow, ← map_pow, hb]
  have hιb0 : algebraMap (CD k Gamma0) E (constF b) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hodd.pos.ne'] at hιb
    exact hιe0 hιb.symm
  refine ⟨x / (algebraMap (CD k Gamma0) E (constF b) * r), ?_⟩
  rw [div_pow, mul_pow, hιb, hr', ha]
  field_simp

end Closure

/-! ### The group `Δ` of an extension -/

variable (k) in
/-- The group of `g ∈ ℝ` such that `u^{ng}` lies in `C_{Γ₀}` and is an `n`-th power in `E`. -/
noncomputable def valGroup (E : Type*) [Field E] [Algebra (CD k Gamma0) E] (n : ℕ) :
    AddSubgroup ℝ where
  carrier := {g | ∃ s : CD k Gamma0, (s : HahnSeries ℝ k) = single ((n : ℝ) * g) 1 ∧
    ∃ y : E, y ^ n = algebraMap (CD k Gamma0) E s}
  zero_mem' := ⟨1, by simp, 1, by rw [one_pow, map_one]⟩
  add_mem' {g h} hg hh := by
    obtain ⟨s, hs, y, hy⟩ := hg
    obtain ⟨t, ht, z, hz⟩ := hh
    refine ⟨s * t, ?_, y * z, ?_⟩
    · rw [Subfield.coe_mul, hs, ht, single_mul_single, mul_one, mul_add]
    · rw [mul_pow, hy, hz, map_mul]
  neg_mem' {g} hg := by
    obtain ⟨s, hs, y, hy⟩ := hg
    refine ⟨s⁻¹, ?_, y⁻¹, ?_⟩
    · rw [Subfield.coe_inv, hs, mul_neg]
      refine inv_eq_of_mul_eq_one_right ?_
      rw [single_mul_single, add_neg_cancel, mul_one, single_zero_one]
    · rw [inv_pow, hy, map_inv₀]

theorem gamma0_le_valGroup (E : Type*) [Field E] [Algebra (CD k Gamma0) E] (n : ℕ) :
    Gamma0 ≤ valGroup k E n := by
  intro g hg
  have hng : (n : ℝ) * g ∈ Gamma0 := by
    rw [← nsmul_eq_mul]
    exact Gamma0.nsmul_mem hg n
  refine ⟨⟨single ((n : ℝ) * g) 1, single_mem_CD hng 1⟩, rfl,
    algebraMap (CD k Gamma0) E ⟨single g 1, single_mem_CD hg 1⟩, ?_⟩
  rw [← map_pow]
  congr 1
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, single_pow, one_pow, nsmul_eq_mul]

theorem mul_mem_of_mem_valGroup {E : Type*} [Field E] [Algebra (CD k Gamma0) E] {n : ℕ} {g : ℝ}
    (hg : g ∈ valGroup k E n) : (n : ℝ) * g ∈ Gamma0 := by
  obtain ⟨s, hs, -⟩ := hg
  have h := mem_HD.1 (CD_le_HD le_rfl s.2)
  rw [hs, support_single_of_ne one_ne_zero] at h
  exact h rfl


/-! ### Proposition 9.21.11 -/

theorem coe_algebraMap_CDI {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) (s : CD k Gamma0) :
    ((algebraMap (CD k Gamma0) (CDI k hΔ) s : CDI k hΔ) : HahnSeries ℝ k) = s := by
  rw [IntermediateField.coe_algebraMap_apply, Subfield.algebraMap_ofSubfield]
  rfl

/-- In `C_Δ`, the `n`-th power of `u^g` is `u^{ng}`. -/
theorem single_pow_CDI {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) {g : ℝ} (hg : g ∈ Δ) {n : ℕ}
    {s : CD k Gamma0} (hs : (s : HahnSeries ℝ k) = single ((n : ℝ) * g) 1) :
    (⟨single g 1, single_mem_CD hg 1⟩ : CDI k hΔ) ^ n = algebraMap (CD k Gamma0) (CDI k hΔ) s := by
  apply Subtype.ext
  rw [SubmonoidClass.coe_pow, coe_algebraMap_CDI, hs]
  show single g (1 : k) ^ n = _
  rw [single_pow, one_pow, nsmul_eq_mul]

/-- Each element of `C_Δ` is a sum of the elements `a_q u^{r_q}` with `a_q ∈ C_{Γ₀}`. -/
theorem exists_eq_sum_CDI {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) [Fintype (QD Δ)]
    (x : CDI k hΔ.1) : ∃ a : QD Δ → CD k Gamma0, x = ∑ q, algebraMap (CD k Gamma0) (CDI k hΔ.1)
      (a q) * ⟨single (rep q) 1, single_mem_CD (rep_mem q) 1⟩ := by
  classical
  obtain ⟨a, ha, hx⟩ := hasDecomp_of_mem_CD hΔ x.2
  refine ⟨fun q => ⟨a q, ha q⟩, Subtype.ext ?_⟩
  rw [hx, IntermediateField.coe_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MulMemClass.coe_mul, coe_algebraMap_CDI]

/-- Let `u^{ng} = s` be an `n`-th power `y^n` in `E` and let `μ` be a primitive `n`-th root of unity
in `k`. Then each map of `C_Δ` into a field `Ω` over `E` sends `u^g` into the image of `E`, because
the image of `u^g` is `μ^i y`. -/
theorem mem_range_of_mem_valGroup {E Ω : Type*} [Field E] [Field Ω] [Algebra (CD k Gamma0) E]
    [Algebra (CD k Gamma0) Ω] [Algebra E Ω] [IsScalarTower (CD k Gamma0) E Ω]
    {Δ : AddSubgroup ℝ} (hΔ : Gamma0 ≤ Δ) {n : ℕ} (hn : n ≠ 0) {μ : k}
    (hμ : IsPrimitiveRoot (algebraMap (CD k Gamma0) Ω (constF μ)) n)
    (τ : CDI k hΔ →ₐ[CD k Gamma0] Ω) {g : ℝ} (hg : g ∈ Δ) (hgE : g ∈ valGroup k E n) :
    τ ⟨single g 1, single_mem_CD hg 1⟩ ∈ (IsScalarTower.toAlgHom (CD k Gamma0) E Ω).range := by
  have : NeZero n := ⟨hn⟩
  obtain ⟨s, hs, y, hy⟩ := hgE
  have hm := single_pow_CDI hΔ hg hs
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [Subfield.coe_zero, eq_comm, single_eq_zero_iff] at hs
    exact one_ne_zero hs
  have hy0 : algebraMap E Ω y ≠ 0 := by
    rw [_root_.map_ne_zero]
    rintro rfl
    rw [zero_pow hn, eq_comm, map_eq_zero] at hy
    exact hs0 hy
  have hs0' : algebraMap (CD k Gamma0) Ω s ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply (CD k Gamma0) E Ω, ← hy, map_pow]
    exact pow_ne_zero _ hy0
  have hζ : (τ ⟨single g 1, single_mem_CD hg 1⟩ / algebraMap E Ω y) ^ n = 1 := by
    rw [div_pow, ← map_pow τ, ← map_pow (algebraMap E Ω), hm, AlgHom.commutes, hy,
      ← IsScalarTower.algebraMap_apply, div_self hs0']
  obtain ⟨i, -, hi⟩ := hμ.eq_pow_of_pow_eq_one hζ
  refine (AlgHom.mem_range _).2 ⟨algebraMap (CD k Gamma0) E (constF μ) ^ i * y, ?_⟩
  rw [IsScalarTower.toAlgHom_apply, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, hi,
    div_mul_cancel₀ _ hy0]

/-- **The embedding of `C_Δ` into `E`.** Let `n` be odd and let `Δ` have odd index, with `u^{ng}`
an `n`-th power `y^n` in `E` for each `g ∈ Δ`. Embed `C_Δ` into an algebraic closure `Ω` of `E` over
`C_{Γ₀}`. The image of `u^g` is `ζ y` with `ζ^n = 1`, and `ζ` is a power of a root of unity in `k`.
So the image of each `u^{r_q}` lies in `E`, and the image of `C_Δ` lies in `E`. -/
theorem nonempty_algHom [CharP k 2] [IsAlgClosed k] {E : Type*} [Field E]
    [Algebra (CD k Gamma0) E] {n : ℕ} (hn : Odd n) {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    (hΔE : Δ ≤ valGroup k E n) : Nonempty (CDI k hΔ.1 →ₐ[CD k Gamma0] E) := by
  classical
  have : Algebra.IsAlgebraic (CD k Gamma0) (CDI k hΔ.1) := isAlgebraic_CDI hΔ
  have : Module.Free (CD k Gamma0) (CDI k hΔ.1) := Module.Free.of_divisionRing _ _
  have : Module.Free (CD k Gamma0) (AlgebraicClosure E) := Module.Free.of_divisionRing _ _
  have := finite_QD hΔ
  let _ : Fintype (QD Δ) := Fintype.ofFinite (QD Δ)
  have : NeZero (n : k) := ⟨by rw [natCast_odd_eq_one hn]; exact one_ne_zero⟩
  have : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k n
  let ι : k →+* AlgebraicClosure E := (algebraMap (CD k Gamma0) (AlgebraicClosure E)).comp constF
  have hμ' : IsPrimitiveRoot (ι μ) n := hμ.map_of_injective ι.injective
  let τ : CDI k hΔ.1 →ₐ[CD k Gamma0] AlgebraicClosure E := IsAlgClosed.lift
  let j := IsScalarTower.toAlgHom (CD k Gamma0) E (AlgebraicClosure E)
  have hτ : ∀ x : CDI k hΔ.1, τ x ∈ j.range := by
    intro x
    obtain ⟨a, hx⟩ := exists_eq_sum_CDI hΔ x
    rw [hx, map_sum]
    refine Subalgebra.sum_mem _ fun q _ => ?_
    rw [map_mul, AlgHom.commutes]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (mem_range_of_mem_valGroup hΔ.1 hn.pos.ne' hμ' τ (rep_mem q) (hΔE (rep_mem q)))
  let e₀ := AlgEquiv.ofInjective j (algebraMap E (AlgebraicClosure E)).injective
  exact ⟨e₀.symm.toAlgHom.comp (τ.codRestrict j.range hτ)⟩

/-- **Each embedding of `C_Δ` into `E` is onto.** Let `n = [E : C_{Γ₀}]` be odd and let `Δ` contain
the group `valGroup k E n`. Let `L ⊆ E` be the image of `C_Δ`. Then `[E : L]` is odd, so it is `1`
in characteristic `2`. Each value of `E` is a value of `L`, and each residue of `E` is a residue of
`L`. The field `L` is algebraic over the henselian field `C_{Γ₀}`, so Proposition 3.1.6
(`Singularity.finrank_eq_one_of_henselian`) gives `E = L`. -/
theorem surjective_of_odd [CharP k 2] [IsAlgClosed k] {E : Type*} [Field E]
    [Algebra (CD k Gamma0) E] [FiniteDimensional (CD k Gamma0) E]
    (hodd : Odd (finrank (CD k Gamma0) E)) {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    (hΔE : valGroup k E (finrank (CD k Gamma0) E) ≤ Δ)
    (σ : CDI k hΔ.1 →ₐ[CD k Gamma0] E) : Function.Surjective σ := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, finrank (CD k Gamma0) E = n := ⟨_, rfl⟩
  rw [hn] at hodd hΔE
  have : CharP (HahnSeries ℝ k) 2 :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ k)).injective 2
  have : CharP (CD k Gamma0) 2 := (CD k Gamma0).subtype.charP Subtype.val_injective 2
  have : CharP E 2 := charP_of_injective_algebraMap (algebraMap (CD k Gamma0) E).injective 2
  have : CharP (AlgebraicClosure E) 2 :=
    charP_of_injective_algebraMap (algebraMap E (AlgebraicClosure E)).injective 2
  have : Algebra.IsSeparable (CD k Gamma0) E := Singularity.isSeparable_of_finrank_cast_ne_zero
    (by rw [hn, natCast_odd_eq_one hodd]; exact one_ne_zero)
  have : Algebra.IsAlgebraic (CD k Gamma0) (AlgebraicClosure E) :=
    Algebra.IsAlgebraic.trans (CD k Gamma0) E (AlgebraicClosure E)
  obtain ⟨V, hV⟩ := Singularity.ValuationSubring.exists_comap_eq (L := AlgebraicClosure E)
    (intVS k)
  have : HenselianLocalRing (V.comap (algebraMap (CD k Gamma0) (AlgebraicClosure E))) := by
    rw [hV]
    infer_instance
  -- The image `L` of `C_Δ` in `E`.
  let L : IntermediateField (CD k Gamma0) E := σ.fieldRange
  have : FiniteDimensional L E := FiniteDimensional.right (CD k Gamma0) L E
  have : Algebra.IsAlgebraic L (AlgebraicClosure E) :=
    Algebra.IsAlgebraic.trans L E (AlgebraicClosure E)
  have hn0 : n ≠ 0 := hodd.pos.ne'
  have hdeg : finrank L E = 1 := by
    refine Singularity.finrank_eq_one_of_henselian V.valuation ?_ ?_ ?_ ?_
    · -- `V` is the only valuation ring of `Ω` over `V ∩ L`.
      intro B hB
      have h1 : (V.valuation.comap (algebraMap L (AlgebraicClosure E))).valuationSubring =
          V.comap (algebraMap L (AlgebraicClosure E)) := by
        ext c
        rw [Valuation.mem_valuationSubring_iff, ValuationSubring.mem_comap,
          Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
      rw [h1] at hB
      have hBF : B.comap (algebraMap (CD k Gamma0) (AlgebraicClosure E)) =
          V.comap (algebraMap (CD k Gamma0) (AlgebraicClosure E)) := by
        rw [IsScalarTower.algebraMap_eq (CD k Gamma0) L (AlgebraicClosure E),
          ← ValuationSubring.comap_comap, hB, ValuationSubring.comap_comap]
      rw [ValuationSubring.valuationSubring_valuation]
      ext x
      exact Singularity.mem_iff_mem_of_comap_eq V B hBF ⊤ ⟨x, trivial⟩
    · -- The degree `[E : L]` is odd.
      have h1 : Odd (finrank L E) := by
        have h2 := Module.finrank_mul_finrank (CD k Gamma0) L E
        rw [hn] at h2
        rw [← h2] at hodd
        exact (Nat.odd_mul.1 hodd).2
      rw [natCast_odd_eq_one h1, map_one]
    · -- The values of `E` are values of `L`.
      intro y
      by_cases hy0 : y = 0
      · exact ⟨0, by simp [hy0]⟩
      obtain ⟨c₀, hc₀⟩ := exists_valuation_eq_pow hV y
      rw [hn] at hc₀
      have hwy : V.valuation (algebraMap E (AlgebraicClosure E) y) ≠ 0 := by simpa using hy0
      have hc₀0 : c₀ ≠ 0 := by
        rintro rfl
        rw [map_zero, map_zero, eq_comm] at hc₀
        exact pow_ne_zero _ hwy hc₀
      have hc₀0' : (c₀ : HahnSeries ℝ k) ≠ 0 := fun h => hc₀0 (Subtype.ext h)
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 (orderTop_ne_top.2 hc₀0')
      have htΓ : t ∈ Gamma0 := mem_HD.1 (CD_le_HD le_rfl c₀.2) (coeff_orderTop_ne ht.symm)
      let s : CD k Gamma0 := ⟨single t 1, single_mem_CD htΓ 1⟩
      have hs0 : s ≠ 0 := by
        intro h0
        have h1 : single t (1 : k) = 0 := congrArg Subtype.val h0
        exact one_ne_zero (single_eq_zero_iff.1 h1)
      have hws : V.valuation (algebraMap (CD k Gamma0) (AlgebraicClosure E) s) =
          V.valuation (algebraMap (CD k Gamma0) (AlgebraicClosure E) c₀) :=
        valuation_eq_of_orderTop_eq hV hc₀0 (by
          change (single t (1 : k)).orderTop = _
          rw [orderTop_single one_ne_zero, ht])
      obtain ⟨y', hy'⟩ := exists_pow_eq hV hodd hy0 hs0 (by rw [hws, hc₀])
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
      have hg : t / n ∈ valGroup k E n := ⟨s, by
        change single t (1 : k) = single ((n : ℝ) * (t / n)) 1
        rw [mul_div_cancel₀ _ hnR], y', hy'⟩
      let m : CDI k hΔ.1 := ⟨single (t / n) 1, single_mem_CD (hΔE hg) 1⟩
      have hm : m ^ n = algebraMap (CD k Gamma0) (CDI k hΔ.1) s := by
        apply Subtype.ext
        rw [SubmonoidClass.coe_pow]
        change single (t / n) (1 : k) ^ n = single t 1
        rw [single_pow, one_pow, nsmul_eq_mul, mul_div_cancel₀ _ hnR]
      refine ⟨⟨σ m, AlgHom.mem_fieldRange.2 ⟨m, rfl⟩⟩, ?_⟩
      rw [IsScalarTower.algebraMap_apply L E (AlgebraicClosure E)]
      change V.valuation (algebraMap E (AlgebraicClosure E) y) =
        V.valuation (algebraMap E (AlgebraicClosure E) (σ m))
      have hσm : σ m ^ n = algebraMap (CD k Gamma0) E s := by
        rw [← map_pow, hm, AlgHom.commutes]
      have h3 : V.valuation (algebraMap E (AlgebraicClosure E) (σ m)) ^ n =
          V.valuation (algebraMap E (AlgebraicClosure E) y) ^ n := by
        rw [← map_pow V.valuation (algebraMap E (AlgebraicClosure E) (σ m)),
          ← map_pow (algebraMap E (AlgebraicClosure E)) (σ m), hσm,
          ← IsScalarTower.algebraMap_apply, hws, hc₀]
      exact ((pow_left_inj₀ zero_le zero_le hn0).1 h3).symm
    · -- The residues of `E` are residues of `L`.
      intro y hy
      have hyalg : IsAlgebraic (CD k Gamma0) (algebraMap E (AlgebraicClosure E) y) :=
        (Algebra.IsIntegral.isIntegral (R := CD k Gamma0) y).algebraMap.isAlgebraic
      obtain ⟨e, he⟩ := exists_valuation_sub_lt_one hV hyalg hy
      refine ⟨algebraMap (CD k Gamma0) L (constF e), ?_⟩
      rw [← IsScalarTower.algebraMap_apply]
      exact he
  intro y
  have h2 : y ∈ (⊥ : Subalgebra L E) := by
    rw [Subalgebra.bot_eq_top_of_finrank_eq_one hdeg]
    trivial
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 h2
  obtain ⟨m, hm⟩ := AlgHom.mem_fieldRange.1 c.2
  exact ⟨m, hm.trans hc⟩

/-- **Proposition 9.21.11 for `C_{Γ₀}`.** Each finite extension `E` of `C_{Γ₀}` of odd degree is
isomorphic over `C_{Γ₀}` to `C_Δ` for a group `Δ` of odd index. We take for `Δ` the group
`valGroup k E n`, where `n = [E : C_{Γ₀}]`. -/
theorem oddDegreeExtension [CharP k 2] [IsAlgClosed k] : OddDegreeExtension k := by
  intro E _ _ _ hodd
  have hΔ : IsOddIndex (valGroup k E (finrank (CD k Gamma0) E)) :=
    isOddIndex_of_mul_mem hodd (gamma0_le_valGroup E _) fun _ hg => mul_mem_of_mem_valGroup hg
  obtain ⟨σ⟩ := nonempty_algHom hodd hΔ le_rfl
  exact ⟨_, hΔ, ⟨(AlgEquiv.ofBijective σ ⟨σ.injective, surjective_of_odd hodd hΔ le_rfl σ⟩).symm⟩⟩

/-- **The Sylow part of Proposition 9.21.12 for `C_Δ`.** `QuadraticReduction k` holds for each
algebraically closed `k` of characteristic `2`. -/
theorem quadraticReduction [CharP k 2] [IsAlgClosed k] :
    Singularity.T5ArtinSchreierStep.QuadraticReduction k :=
  quadraticReduction_of_oddDegreeExtension oddDegreeExtension

/-- **Proposition 9.21.12 for `C_Δ`.** `ArtinSchreierReduction k` holds for each algebraically
closed `k` of characteristic `2`. -/
theorem artinSchreierReduction [CharP k 2] [IsAlgClosed k] : ArtinSchreierReduction k :=
  Singularity.T5ArtinSchreierStep.artinSchreierReduction_of_quadraticReduction
    (quadraticReduction (k := k))

/-- **Corollary 9.31.7.** `AlgMaxStatement` holds. -/
theorem algMaxStatement : AlgMaxStatement :=
  algMaxStatement_of_oddDegreeExtension fun _ _ _ _ => oddDegreeExtension

end Singularity.T5OddDegreeExtension

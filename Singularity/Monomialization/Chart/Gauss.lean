/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Field
import Singularity.Monomialization.Basic.Setting
import Singularity.Monomialization.Chart.Refinement

/-!
# Gauss elements

The first steps of the proof of Proposition 13.2.4 of Volume 10 of the handbook (Gauss extensions). Let `F ⊆ Ω` be a subfield and `a ∈ Ω^×` a Gauss element over `F` of radius `|a|`: `|∑ G_i a^i| = max_i |G_i| |a|^i` for all `G_i ∈ F`. In Lean this is `IsGaussTuple F (fun _ : Unit => a) (fun _ => |a|)`.

* For a polynomial `P` over `F`, every term has `|G_i a^i| ≤ |P(a)|` (`absVal_coeff_mul_le_of_isGaussTuple`), and some term with `G_i ≠ 0` has `|G_i a^i| = |P(a)|` when `P ≠ 0` (`exists_absVal_aeval_eq_of_isGaussTuple`). Conversely these two properties give a Gauss element (`isGaussTuple_of_forall`).
* Step 1 of the proof: `a` is transcendental over `F` (`transcendental_of_isGaussTuple`), `a⁻¹` is a Gauss element of radius `|a⁻¹|` (`isGaussTuple_inv`), and `F(a⁻¹) = F(a)` (`adjoinOne_inv`).
* The values and residues of `F(a)` (Steps 1 and 3): every non-zero element of `F(a)` has the absolute value of some `g a^n` with `g ∈ F^×` and `n ∈ ℤ` (`exists_absVal_eq_of_mem_adjoinOne`), and the residue of every element of `F(a)` of absolute value at most `1` lies in the field generated over `k` by the residues of the elements `g a^n` of absolute value `1` (`residue_mem_of_mem_adjoinOne`).

The proof of the last two follows the book. An element of `F(a)` is `P(a) / Q(a)` with polynomials `P, Q` over `F`. If `G_i a^i` is a term of `P` of largest absolute value, then `P(a) / (G_i a^i)` is a sum of elements `g a^n` of absolute value at most `1`, so it has absolute value `1` by the Gauss property, and its residue is the sum of the residues of the terms of absolute value `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {a : HahnSeries ℝ κ}

/-- The residue of a finite sum is the sum of the residues. -/
theorem residue_sum {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℝ κ) :
    residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, residue_add, ih]

section Polynomial

/-- The term of index `d` of the polynomial `p` read as a polynomial in the variables `Unit`. -/
theorem absVal_coeff_uniqueAlgEquiv_symm (p : F[X]) (c : ℝ≥0) (d : Unit →₀ ℕ) :
    absVal (((MvPolynomial.uniqueAlgEquiv F Unit).symm p).coeff d : HahnSeries ℝ κ) *
      (d.prod fun _ e => c ^ e) = absVal (p.coeff (d ()) : HahnSeries ℝ κ) * c ^ d () := by
  rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
  congr 1
  rw [Finsupp.unique_single d, Finsupp.prod_single_index (by simp)]
  simp

theorem aeval_uniqueAlgEquiv_symm (p : F[X]) :
    MvPolynomial.aeval (fun _ : Unit => a) ((MvPolynomial.uniqueAlgEquiv F Unit).symm p) =
      aeval a p := by
  have h : (MvPolynomial.aeval fun _ : Unit => a) =
      (Polynomial.aeval a).comp (MvPolynomial.uniqueAlgEquiv F Unit).toAlgHom :=
    MvPolynomial.algHom_ext fun _ => by simp
  rw [h, AlgHom.comp_apply]
  exact congrArg (aeval a) ((MvPolynomial.uniqueAlgEquiv F Unit).apply_symm_apply p)

theorem single_mem_support_uniqueAlgEquiv_symm {p : F[X]} {i : ℕ} (hi : p.coeff i ≠ 0) :
    Finsupp.single () i ∈ ((MvPolynomial.uniqueAlgEquiv F Unit).symm p).support := by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_uniqueAlgEquiv_symm]
  simpa using hi

end Polynomial

section Gauss

variable (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a)
include hG

/-- Proposition 13.2.4 of Volume 10: for a Gauss element `a` over `F`, every term `G_i a^i` of a polynomial `P` over `F` has `|G_i a^i| ≤ |P(a)|`. -/
theorem absVal_coeff_mul_le_of_isGaussTuple (p : F[X]) (i : ℕ) :
    absVal (p.coeff i : HahnSeries ℝ κ) * absVal a ^ i ≤ absVal (aeval a p) := by
  by_cases hi : p.coeff i = 0
  · simp [hi]
  have h := hG ((MvPolynomial.uniqueAlgEquiv F Unit).symm p)
  rw [aeval_uniqueAlgEquiv_symm] at h
  rw [h]
  calc absVal (p.coeff i : HahnSeries ℝ κ) * absVal a ^ i
      = absVal (((MvPolynomial.uniqueAlgEquiv F Unit).symm p).coeff (Finsupp.single () i) :
          HahnSeries ℝ κ) * ((Finsupp.single () i).prod fun _ e => absVal a ^ e) := by
        rw [absVal_coeff_uniqueAlgEquiv_symm, Finsupp.single_eq_same]
    _ ≤ _ := Finset.le_sup (f := fun d => absVal (((MvPolynomial.uniqueAlgEquiv F Unit).symm p).coeff
          d : HahnSeries ℝ κ) * d.prod fun _ e => absVal a ^ e)
          (single_mem_support_uniqueAlgEquiv_symm hi)

/-- Proposition 13.2.4 of Volume 10: for a Gauss element `a` over `F` and a non-zero polynomial `P` over `F`, some term `G_i a^i` with `G_i ≠ 0` has `|G_i a^i| = |P(a)|`. -/
theorem exists_absVal_aeval_eq_of_isGaussTuple {p : F[X]} (hp : p ≠ 0) :
    ∃ i, p.coeff i ≠ 0 ∧
      absVal (aeval a p) = absVal (p.coeff i : HahnSeries ℝ κ) * absVal a ^ i := by
  set P := (MvPolynomial.uniqueAlgEquiv F Unit).symm p
  have hP : P ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.uniqueAlgEquiv F Unit).symm.injective).2 hp
  have hne : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨d, hd, hsup⟩ := Finset.exists_mem_eq_sup P.support hne
    fun d => absVal (P.coeff d : HahnSeries ℝ κ) * d.prod fun _ e => absVal a ^ e
  refine ⟨d (), ?_, ?_⟩
  · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_uniqueAlgEquiv_symm] at hd
    exact hd
  · have h := hG P
    rw [aeval_uniqueAlgEquiv_symm] at h
    exact h.trans (hsup.trans (absVal_coeff_uniqueAlgEquiv_symm p (absVal a) d))

/-- Proposition 13.2.4 of Volume 10, Step 1: a non-zero Gauss element over `F` is transcendental over `F`. -/
theorem transcendental_of_isGaussTuple (ha : a ≠ 0) : Transcendental F a := by
  rintro ⟨p, hp, hpa⟩
  obtain ⟨i, hi, h⟩ := exists_absVal_aeval_eq_of_isGaussTuple hG hp
  rw [hpa, map_zero] at h
  have hi' : (p.coeff i : HahnSeries ℝ κ) ≠ 0 := by simpa using hi
  exact mul_ne_zero ((Valuation.ne_zero_iff _).2 hi')
    (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 ha)) h.symm

end Gauss

/-- Proposition 13.2.4 of Volume 10: an element `b` with `|G_i b^i| ≤ |P(b)|` for every term of every polynomial `P` over `F`, and `|P(b)| = |G_i b^i|` for some term when `P ≠ 0`, is a Gauss element over `F` of radius `|b|`. -/
theorem isGaussTuple_of_forall {b : HahnSeries ℝ κ}
    (h1 : ∀ (p : F[X]) (i : ℕ),
      absVal (p.coeff i : HahnSeries ℝ κ) * absVal b ^ i ≤ absVal (aeval b p))
    (h2 : ∀ p : F[X], p ≠ 0 →
      ∃ i, absVal (aeval b p) = absVal (p.coeff i : HahnSeries ℝ κ) * absVal b ^ i) :
    IsGaussTuple F (fun _ : Unit => b) fun _ => absVal b := by
  intro P
  set p := MvPolynomial.uniqueAlgEquiv F Unit P
  have hPp : P = (MvPolynomial.uniqueAlgEquiv F Unit).symm p :=
    ((MvPolynomial.uniqueAlgEquiv F Unit).symm_apply_apply P).symm
  rw [hPp, aeval_uniqueAlgEquiv_symm]
  refine le_antisymm ?_ (Finset.sup_le fun d _ =>
    (absVal_coeff_uniqueAlgEquiv_symm p (absVal b) d).trans_le (h1 p (d ())))
  by_cases hp : p = 0
  · simp [hp]
  obtain ⟨i, hi⟩ := h2 p hp
  rw [hi]
  by_cases hc : p.coeff i = 0
  · simp [hc]
  calc absVal (p.coeff i : HahnSeries ℝ κ) * absVal b ^ i
      = absVal (((MvPolynomial.uniqueAlgEquiv F Unit).symm p).coeff (Finsupp.single () i) :
          HahnSeries ℝ κ) * ((Finsupp.single () i).prod fun _ e => absVal b ^ e) := by
        rw [absVal_coeff_uniqueAlgEquiv_symm, Finsupp.single_eq_same]
    _ ≤ _ := Finset.le_sup (f := fun d => absVal (((MvPolynomial.uniqueAlgEquiv F Unit).symm p).coeff
          d : HahnSeries ℝ κ) * d.prod fun _ e => absVal b ^ e)
          (single_mem_support_uniqueAlgEquiv_symm hc)

/-- `|a^{-1}|^i = |a|^{n - i} |a^{-1}|^n` for `i ≤ n` and `a ≠ 0`. -/
theorem absVal_inv_pow_eq (ha : a ≠ 0) {i n : ℕ} (hin : i ≤ n) :
    absVal a⁻¹ ^ i = absVal a ^ (n - i) * absVal a⁻¹ ^ n := by
  have hA : absVal a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  rw [map_inv₀, inv_pow, inv_pow, pow_sub₀ _ hA hin]
  field_simp

/-- Proposition 13.2.4 of Volume 10, Step 1: if `a ≠ 0` is a Gauss element over `F` of radius `|a|`, then `a⁻¹` is a Gauss element over `F` of radius `|a⁻¹|`, since `∑_{i ≤ n} G_i a^{-i} = a^{-n} ∑_i G_i a^{n - i}`. -/
theorem isGaussTuple_inv (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a)
    (ha : a ≠ 0) : IsGaussTuple F (fun _ : Unit => a⁻¹) fun _ => absVal a⁻¹ := by
  have key : ∀ p : F[X],
      aeval a⁻¹ p = aeval a (p.reflect p.natDegree) * a⁻¹ ^ p.natDegree := by
    intro p
    let : Invertible a⁻¹ := invertibleOfNonzero (inv_ne_zero ha)
    have h := Polynomial.eval₂_reflect_mul_pow (algebraMap F (HahnSeries ℝ κ)) a⁻¹
      p.natDegree p le_rfl
    rw [invOf_eq_inv, inv_inv] at h
    rw [aeval_def, aeval_def, h]
  refine isGaussTuple_of_forall (fun p i => ?_) fun p hp => ?_
  · by_cases hin : i ≤ p.natDegree
    · have hc : (p.reflect p.natDegree).coeff (p.natDegree - i) = p.coeff i := by
        rw [coeff_reflect, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hin]
      have h := absVal_coeff_mul_le_of_isGaussTuple hG (p.reflect p.natDegree) (p.natDegree - i)
      rw [hc] at h
      rw [key, map_mul, map_pow, absVal_inv_pow_eq ha hin, ← mul_assoc]
      exact mul_le_mul_left h _
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hin)]
      simp
  · have hq : p.reflect p.natDegree ≠ 0 := by
      rwa [Ne, reflect_eq_zero_iff]
    obtain ⟨j, hj, h⟩ := exists_absVal_aeval_eq_of_isGaussTuple hG hq
    have hjn : j ≤ p.natDegree := by
      by_contra hjn
      rw [coeff_reflect, revAt_eq_self_of_lt (not_le.1 hjn),
        coeff_eq_zero_of_natDegree_lt (not_le.1 hjn)] at hj
      exact hj rfl
    refine ⟨p.natDegree - j, ?_⟩
    have hc : (p.reflect p.natDegree).coeff j = p.coeff (p.natDegree - j) := by
      rw [coeff_reflect, revAt_le hjn]
    rw [key, map_mul, map_pow, h, hc, absVal_inv_pow_eq ha (Nat.sub_le _ j),
      Nat.sub_sub_self hjn, mul_assoc]

/-- Proposition 13.2.4 of Volume 10, Step 1: `F(a⁻¹) = F(a)`. -/
theorem adjoinOne_inv (F : IntermediateField k (HahnSeries ℝ κ)) (a : HahnSeries ℝ κ) :
    adjoinOne F a⁻¹ = adjoinOne F a := by
  have h : ∀ b : HahnSeries ℝ κ, adjoinOne F b⁻¹ ≤ adjoinOne F b := fun b =>
    IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (fun x hx => IntermediateField.subset_adjoin k _ (Or.inl hx))
      (Set.range_subset_iff.2 fun _ =>
        inv_mem (IntermediateField.subset_adjoin k _ (Or.inr ⟨(), rfl⟩))))
  exact le_antisymm (h a) (by simpa using h a⁻¹)

/-- The field `F(a)` over `k` is the field `F(a)` over `F`, read over `k`. -/
theorem adjoinOne_eq_restrictScalars (F : IntermediateField k (HahnSeries ℝ κ))
    (a : HahnSeries ℝ κ) : adjoinOne F a = (IntermediateField.adjoin F {a}).restrictScalars k := by
  rw [IntermediateField.restrictScalars_adjoin]
  simp [adjoinOne, adjoinTuple, Set.range_const]

/-- Every element of `F(a)` is a quotient `P(a) / Q(a)` of polynomials over `F`. -/
theorem exists_eq_div_of_mem_adjoinOne {f : HahnSeries ℝ κ} (hf : f ∈ adjoinOne F a) :
    ∃ p q : F[X], f = aeval a p / aeval a q := by
  rw [adjoinOne_eq_restrictScalars] at hf
  exact (IntermediateField.mem_adjoin_simple_iff F f).1 hf

/-- `(g a^i) / (h a^j) = (g / h) a^{i - j}` for `g, h ∈ F` and `a ≠ 0`. -/
theorem coe_mul_pow_div_coe_mul_pow (ha : a ≠ 0) (g h : F) (hh : h ≠ 0) (i j : ℕ) :
    ((g : HahnSeries ℝ κ) * a ^ i) / ((h : HahnSeries ℝ κ) * a ^ j) =
      ((g / h : F) : HahnSeries ℝ κ) * a ^ ((i : ℤ) - j) := by
  have hh' : (h : HahnSeries ℝ κ) ≠ 0 := by simpa using hh
  rw [zpow_sub₀ ha, zpow_natCast, zpow_natCast, IntermediateField.coe_div]
  field_simp

section Residue

variable (F a) in
/-- The elements `g a^n` with `g ∈ F` and `n ∈ ℤ` of absolute value `1`, whose residues generate the residue field of `F(a)` for a Gauss element `a` (proof of Proposition 13.2.4). -/
def gaussUnits : Set (HahnSeries ℝ κ) :=
  {m | ∃ g ∈ F, ∃ n : ℤ, m = g * a ^ n ∧ absVal m = 1}

variable (hG : IsGaussTuple F (fun _ : Unit => a) fun _ => absVal a) (ha : a ≠ 0)
include hG ha

omit hG ha in
/-- An element `g a^n` with `g ∈ F` and `|g a^n| ≤ 1` has its residue in the field generated by the residues of `gaussUnits F a`. -/
theorem residue_mem_of_absVal_le_one {g : HahnSeries ℝ κ} (hg : g ∈ F) (n : ℤ)
    (h1 : absVal (g * a ^ n) ≤ 1) :
    residue (g * a ^ n) ∈ IntermediateField.adjoin k (residue '' gaussUnits F a) := by
  rcases h1.lt_or_eq with h1 | h1
  · rw [residue_eq_zero_of_absVal_lt_one h1]
    exact zero_mem _
  · exact IntermediateField.subset_adjoin k _ ⟨_, ⟨g, hg, n, rfl, h1⟩, rfl⟩

/-- Proposition 13.2.4 of Volume 10: for a dominant term `G_i a^i` of a non-zero polynomial `P` over `F`, the quotient `P(a) / (G_i a^i)` has absolute value `1`, and its residue lies in the field generated by the residues of `gaussUnits F a`. -/
theorem residue_aeval_div_mem {p : F[X]} {i : ℕ} (hi : p.coeff i ≠ 0)
    (hmax : absVal (aeval a p) = absVal (p.coeff i : HahnSeries ℝ κ) * absVal a ^ i) :
    absVal (aeval a p / ((p.coeff i : HahnSeries ℝ κ) * a ^ i)) = 1 ∧
      residue (aeval a p / ((p.coeff i : HahnSeries ℝ κ) * a ^ i)) ∈
        IntermediateField.adjoin k (residue '' gaussUnits F a) := by
  have hi' : (p.coeff i : HahnSeries ℝ κ) ≠ 0 := by simpa using hi
  have hT : (p.coeff i : HahnSeries ℝ κ) * a ^ i ≠ 0 := mul_ne_zero hi' (pow_ne_zero _ ha)
  have hTabs : absVal ((p.coeff i : HahnSeries ℝ κ) * a ^ i) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 hT
  refine ⟨by rw [map_div₀, hmax, map_mul, map_pow, div_self (by rwa [map_mul, map_pow] at hTabs)],
    ?_⟩
  rw [aeval_eq_sum_range, Finset.sum_div, residue_sum]
  refine sum_mem fun l _ => ?_
  have hl : p.coeff l • a ^ l / ((p.coeff i : HahnSeries ℝ κ) * a ^ i) =
      ((p.coeff l / p.coeff i : F) : HahnSeries ℝ κ) * a ^ ((l : ℤ) - i) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact coe_mul_pow_div_coe_mul_pow ha _ _ hi l i
  rw [hl]
  refine residue_mem_of_absVal_le_one (SetLike.coe_mem _) _ ?_
  rw [← hl, map_div₀, Algebra.smul_def, IntermediateField.algebraMap_apply]
  simp only [map_mul, map_pow]
  rw [← hmax]
  exact div_le_one_of_le₀ (absVal_coeff_mul_le_of_isGaussTuple hG p l) zero_le

/-- Proposition 13.2.4 of Volume 10, Steps 1 and 3: for a Gauss element `a ≠ 0` over `F`, every non-zero `f ∈ F(a)` is `u (g a^n) / v` with `g ∈ F^×`, `n ∈ ℤ`, `|u| = |v| = 1` and the residues of `u` and `v` in the field generated by the residues of `gaussUnits F a`. -/
theorem exists_decomposition_of_mem_adjoinOne {f : HahnSeries ℝ κ} (hf : f ∈ adjoinOne F a)
    (hf0 : f ≠ 0) :
    ∃ u v g : HahnSeries ℝ κ, ∃ n : ℤ, g ∈ F ∧ g ≠ 0 ∧ f = u * (g * a ^ n) / v ∧
      absVal u = 1 ∧ absVal v = 1 ∧
      residue u ∈ IntermediateField.adjoin k (residue '' gaussUnits F a) ∧
      residue v ∈ IntermediateField.adjoin k (residue '' gaussUnits F a) := by
  obtain ⟨p, q, rfl⟩ := exists_eq_div_of_mem_adjoinOne hf
  have hpa : aeval a p ≠ 0 := fun h => hf0 (by rw [h, zero_div])
  have hqa : aeval a q ≠ 0 := fun h => hf0 (by rw [h, div_zero])
  have hp : p ≠ 0 := fun h => hpa (by rw [h, map_zero])
  have hq : q ≠ 0 := fun h => hqa (by rw [h, map_zero])
  obtain ⟨i, hi, hpi⟩ := exists_absVal_aeval_eq_of_isGaussTuple hG hp
  obtain ⟨j, hj, hqj⟩ := exists_absVal_aeval_eq_of_isGaussTuple hG hq
  obtain ⟨hu1, hu⟩ := residue_aeval_div_mem hG ha hi hpi
  obtain ⟨hv1, hv⟩ := residue_aeval_div_mem hG ha hj hqj
  have hi' : (p.coeff i : HahnSeries ℝ κ) ≠ 0 := by simpa using hi
  have hj' : (q.coeff j : HahnSeries ℝ κ) ≠ 0 := by simpa using hj
  refine ⟨_, _, ((p.coeff i / q.coeff j : F) : HahnSeries ℝ κ), (i : ℤ) - j, SetLike.coe_mem _,
    by simpa using div_ne_zero hi hj, ?_, hu1, hv1, hu, hv⟩
  rw [← coe_mul_pow_div_coe_mul_pow ha _ _ hj i j]
  have ha' : a ^ i ≠ 0 := pow_ne_zero _ ha
  have ha'' : a ^ j ≠ 0 := pow_ne_zero _ ha
  field_simp

/-- Proposition 13.2.4 of Volume 10, Step 1: for a Gauss element `a ≠ 0` over `F`, every non-zero element of `F(a)` has the absolute value of some `g a^n` with `g ∈ F^×` and `n ∈ ℤ`. -/
theorem exists_absVal_eq_of_mem_adjoinOne {f : HahnSeries ℝ κ} (hf : f ∈ adjoinOne F a)
    (hf0 : f ≠ 0) : ∃ g ∈ F, g ≠ 0 ∧ ∃ n : ℤ, absVal f = absVal (g * a ^ n) := by
  obtain ⟨u, v, g, n, hg, hg0, rfl, hu1, hv1, -⟩ :=
    exists_decomposition_of_mem_adjoinOne hG ha hf hf0
  exact ⟨g, hg, hg0, n, by rw [map_div₀, map_mul, hu1, hv1, one_mul, div_one]⟩

/-- Proposition 13.2.4 of Volume 10, Step 3: for a Gauss element `a ≠ 0` over `F`, the residue of every element of `F(a)` of absolute value at most `1` lies in the field generated over `k` by the residues of the elements `g a^n` of absolute value `1`, with `g ∈ F` and `n ∈ ℤ`. -/
theorem residue_mem_of_mem_adjoinOne {f : HahnSeries ℝ κ} (hf : f ∈ adjoinOne F a)
    (hf1 : absVal f ≤ 1) :
    residue f ∈ IntermediateField.adjoin k (residue '' gaussUnits F a) := by
  by_cases hf0 : f = 0
  · rw [hf0, show residue (0 : HahnSeries ℝ κ) = 0 from HahnSeries.coeff_zero]
    exact zero_mem _
  obtain ⟨u, v, g, n, hg, -, rfl, hu1, hv1, hu, hv⟩ :=
    exists_decomposition_of_mem_adjoinOne hG ha hf hf0
  have hw : absVal (g * a ^ n) ≤ 1 := by
    rwa [map_div₀, map_mul, hu1, hv1, one_mul, div_one] at hf1
  have huw : absVal (u * (g * a ^ n)) ≤ 1 := by rwa [map_mul, hu1, one_mul]
  rw [residue_div huw hv1, residue_mul hu1.le hw]
  exact div_mem (mul_mem hu (residue_mem_of_absVal_le_one hg n hw)) hv

end Residue

end Singularity.Monomialization

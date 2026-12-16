/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.LargeModel

/-!
# Algebraically closed subfields of the model

Two facts about an algebraically closed subfield `S` of the model `Ω = κ((t^ℝ))`, used in the proof of Theorem 5.2.5(b) of Volume 10 of the handbook to pass from Steps 1, 2 and 3 to Step 4. After Steps 2 and 3 the field `F₃` has orders spanning `ℝ` over `ℚ` and residues over which `κ` is algebraic, and Step 1 replaces it by its algebraic closure `F₄` in `Ω`. The book then reads off that `F₄` has value group `ℝ` and residue field `κ`.

## Main definitions

* `Charts.residueSubfield S`: the residues of the elements `e ∈ S` with `|e| ≤ 1`, a subfield of `κ`.

## Main results

* `Charts.exists_absVal_eq_of_span`: the value group. If the orders of the non-zero elements of `T ⊆ S` span `ℝ` over `ℚ`, then every non-zero `x ∈ Ω` has `a ∈ S` with `|a| = |x|`.
* `Charts.mem_residueSubfield_of_monic`: a root in `κ` of a monic polynomial with coefficients in the residue field of `S` lies in it.
* `Charts.mem_residueSubfield_of_isAlgebraic`: the residue field of `S` is algebraically closed in `κ`.

## The proof

For the value group, the values `exp(-r)` with `r` a ℚ-combination of orders are reached by products, inverses and roots, and `S` has all roots. For the residue field, lift a monic `P` with `P(c) = 0` to a monic `Q` over `S` with coefficients of absolute value at most `1`. Its roots `r` in `S` have `|r| ≤ 1`, and `Q = ∏ (X - r)`. With `ĉ` the constant series `c`, the residue of `Q(ĉ)` is `P(c) = 0`, so `|∏ (ĉ - r)| < 1`, and some factor has `|ĉ - r| < 1`, that is, `c` is the residue of `r`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

variable {κ : Type u} [Field κ]

/-- The residue field of a subfield `S` of `Ω`: the residues of the elements `e ∈ S` with `|e| ≤ 1`, a subfield of `κ`. -/
def residueSubfield (S : Subfield (HahnSeries ℝ κ)) : Subfield κ where
  carrier := {c | ∃ e ∈ S, absVal e ≤ 1 ∧ residue e = c}
  mul_mem' := by
    rintro _ _ ⟨e, he, he1, rfl⟩ ⟨f, hf, hf1, rfl⟩
    exact ⟨e * f, S.mul_mem he hf, by rw [map_mul]; exact mul_le_one' he1 hf1,
      Monomialization.residue_mul he1 hf1⟩
  one_mem' := ⟨1, S.one_mem, by rw [map_one],
    by simpa using Monomialization.residue_C (1 : κ)⟩
  add_mem' := by
    rintro _ _ ⟨e, he, he1, rfl⟩ ⟨f, hf, hf1, rfl⟩
    exact ⟨e + f, S.add_mem he hf, (absVal.map_add e f).trans (max_le he1 hf1),
      Monomialization.residue_add e f⟩
  zero_mem' := ⟨0, S.zero_mem, by rw [map_zero]; exact zero_le,
    by simpa using Monomialization.residue_C (0 : κ)⟩
  neg_mem' := by
    rintro _ ⟨e, he, he1, rfl⟩
    refine ⟨-e, S.neg_mem he, by rwa [Valuation.map_neg], eq_neg_of_add_eq_zero_right ?_⟩
    rw [← Monomialization.residue_add, add_neg_cancel]
    simpa using Monomialization.residue_C (0 : κ)
  inv_mem' := by
    rintro _ ⟨e, he, he1, rfl⟩
    by_cases h0 : residue e = 0
    · rw [h0, inv_zero]
      exact ⟨0, S.zero_mem, by rw [map_zero]; exact zero_le,
        by simpa using Monomialization.residue_C (0 : κ)⟩
    have h1 : absVal e = 1 := le_antisymm he1 (not_lt.1 fun h => h0
      (Monomialization.residue_eq_zero_of_absVal_lt_one h))
    refine ⟨1 / e, S.div_mem S.one_mem he, by rw [map_div₀, map_one, h1, div_one], ?_⟩
    have hr1 : residue (1 : HahnSeries ℝ κ) = 1 := by simpa using Monomialization.residue_C (1 : κ)
    rw [Monomialization.residue_div (by rw [map_one]) h1, hr1, one_div]

theorem mem_residueSubfield {S : Subfield (HahnSeries ℝ κ)} {c : κ} :
    c ∈ residueSubfield S ↔ ∃ e ∈ S, absVal e ≤ 1 ∧ residue e = c :=
  Iff.rfl

/-- **The value group of an algebraically closed subfield** (Theorem 5.2.5(b) of Volume 10, from Step 3 to Step 4). Let `S` be an algebraically closed subfield of `Ω` and `T ⊆ S` a set whose non-zero elements have orders spanning `ℝ` over `ℚ`. Then every non-zero `x ∈ Ω` has `a ∈ S` with `|a| = |x|`: the value group of `S` is `ℝ`. -/
theorem exists_absVal_eq_of_span {S : Subfield (HahnSeries ℝ κ)} [IsAlgClosed S]
    {T : Set (HahnSeries ℝ κ)} (hT : T ⊆ S)
    (hspan : Submodule.span ℚ ((fun f : HahnSeries ℝ κ => f.order) '' {f | f ∈ T ∧ f ≠ 0}) = ⊤)
    {x : HahnSeries ℝ κ} (hx : x ≠ 0) : ∃ a ∈ S, absVal a = absVal x := by
  have coe_absVal : ∀ {f : HahnSeries ℝ κ}, f ≠ 0 → (absVal f : ℝ) = Real.exp (-f.order) :=
    fun hf => by rw [absVal_of_ne_zero hf, Real.coe_toNNReal _ (Real.exp_pos _).le]
  let G : Set ℝ := {r | ∃ a ∈ S, a ≠ 0 ∧ (absVal a : ℝ) = Real.exp (-r)}
  have hadd : ∀ r s, r ∈ G → s ∈ G → r + s ∈ G := by
    rintro r s ⟨a, ha, ha0, har⟩ ⟨b, hb, hb0, hbs⟩
    refine ⟨a * b, S.mul_mem ha hb, mul_ne_zero ha0 hb0, ?_⟩
    rw [map_mul, NNReal.coe_mul, har, hbs, neg_add, Real.exp_add]
  have hzero : (0 : ℝ) ∈ G := ⟨1, S.one_mem, one_ne_zero, by simp⟩
  have hneg : ∀ r, r ∈ G → -r ∈ G := by
    rintro r ⟨a, ha, ha0, har⟩
    refine ⟨a⁻¹, S.inv_mem ha, inv_ne_zero ha0, ?_⟩
    rw [map_inv₀, NNReal.coe_inv, har, ← Real.exp_neg]
  have hint : ∀ r, r ∈ G → ∀ m : ℤ, (m : ℝ) * r ∈ G := by
    intro r hr m
    induction m using Int.induction_on with
    | zero => simpa using hzero
    | succ i hi =>
      convert hadd _ _ hi hr using 1
      push_cast
      ring
    | pred i hi =>
      convert hadd _ _ hi (hneg r hr) using 1
      push_cast
      ring
  have hdiv : ∀ r, r ∈ G → ∀ d : ℕ, 0 < d → r / d ∈ G := by
    rintro r ⟨a, ha, ha0, har⟩ d hd
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, ha⟩ : S) hd
    have hz' : (z : HahnSeries ℝ κ) ^ d = a := congrArg Subtype.val hz
    have hz0 : (z : HahnSeries ℝ κ) ≠ 0 := fun h => ha0 (by rw [← hz', h, zero_pow hd.ne'])
    refine ⟨z, z.2, hz0, ?_⟩
    have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    refine (pow_left_inj₀ (NNReal.coe_nonneg _) (Real.exp_pos _).le hd.ne').1 ?_
    rw [← NNReal.coe_pow, ← map_pow, hz', har, ← Real.exp_nat_mul]
    congr 1
    field_simp
  have hG : ∀ r ∈ Submodule.span ℚ ((fun f : HahnSeries ℝ κ => f.order) '' {f | f ∈ T ∧ f ≠ 0}),
      r ∈ G := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem r hr =>
      obtain ⟨f, ⟨hfT, hf0⟩, rfl⟩ := hr
      exact ⟨f, hT hfT, hf0, coe_absVal hf0⟩
    | zero => exact hzero
    | add r s _ _ hr hs => exact hadd r s hr hs
    | smul q r _ hr =>
      have h := hdiv _ (hint r hr q.num) q.den q.pos
      rwa [show (q.num : ℝ) * r / q.den = q • r by rw [Rat.smul_def, Rat.cast_def]; ring] at h
  obtain ⟨a, ha, ha0, har⟩ := hG x.order (hspan ▸ Submodule.mem_top)
  exact ⟨a, ha, NNReal.coe_injective (by rw [har, coe_absVal hx])⟩

/-- **The residue field of an algebraically closed subfield** (Theorem 5.2.5(b) of Volume 10, from Step 2 to Step 4). Let `S` be an algebraically closed subfield of `Ω` and `P` a monic polynomial over `κ` whose coefficients are residues of elements of `S`. Then every root `c ∈ κ` of `P` is the residue of an element of `S` of absolute value at most `1`. -/
theorem mem_residueSubfield_of_monic {S : Subfield (HahnSeries ℝ κ)} [IsAlgClosed S]
    {P : κ[X]} (hP : P.Monic) (hcoeff : ∀ i, P.coeff i ∈ residueSubfield S) {c : κ}
    (hc : P.eval c = 0) : c ∈ residueSubfield S := by
  set n := P.natDegree
  choose b hbS hb1 hbr using hcoeff
  let φ : S →+* HahnSeries ℝ κ := S.subtype
  let Q : S[X] := X ^ n + ∑ i : Fin n, C (⟨b i, hbS i⟩ : S) * X ^ (i : ℕ)
  have hQm : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hQ : ∀ y, Q.eval₂ φ y = y ^ n + ∑ i : Fin n, b i * y ^ (i : ℕ) := fun y => by
    simp [Q, φ, eval₂_finsetSum]
  -- the roots of `Q` have absolute value at most `1`
  have hroot : ∀ r ∈ Q.roots, absVal (φ r) ≤ 1 := by
    intro r hr
    have h0 : (φ r) ^ n + ∑ i : Fin n, b i * (φ r) ^ (i : ℕ) = 0 := by
      rw [← hQ, eval₂_hom, (mem_roots hQm.ne_zero).1 hr, map_zero]
    by_contra hlt
    rw [not_le] at hlt
    have hpos : absVal (φ r) ^ n ≠ 0 := pow_ne_zero _ (zero_lt_one.trans hlt).ne'
    have hsum : absVal (∑ i : Fin n, b i * (φ r) ^ (i : ℕ)) < absVal (φ r) ^ n := by
      refine Valuation.map_sum_lt _ hpos fun i _ => ?_
      rw [map_mul, map_pow]
      calc absVal (b i) * absVal (φ r) ^ (i : ℕ) ≤ 1 * absVal (φ r) ^ (i : ℕ) :=
            mul_le_mul_of_nonneg_right (hb1 i) zero_le
        _ = absVal (φ r) ^ (i : ℕ) := one_mul _
        _ < absVal (φ r) ^ n := pow_lt_pow_right₀ hlt i.2
    rw [eq_neg_of_add_eq_zero_right h0, Valuation.map_neg, map_pow] at hsum
    exact (lt_irrefl _ hsum)
  -- the residue of `Q(ĉ)` is `P(c) = 0`
  set ĉ : HahnSeries ℝ κ := HahnSeries.C c
  have hlt : absVal (Q.eval₂ φ ĉ) < 1 := by
    have hPc : HahnSeries.C (P.eval c) = ĉ ^ n + ∑ i : Fin n, HahnSeries.C (P.coeff i) * ĉ ^ (i : ℕ) := by
      rw [show ĉ ^ n + ∑ i : Fin n, HahnSeries.C (P.coeff i) * ĉ ^ (i : ℕ) =
          HahnSeries.C (c ^ n + ∑ i : Fin n, P.coeff i * c ^ (i : ℕ)) by simp only [ĉ, map_add, map_pow, map_mul, map_sum]]
      congr 1
      conv_lhs => rw [hP.as_sum]
      simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
      exact congrArg (c ^ n + ·) (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * c ^ i) n).symm
    have hdiff : Q.eval₂ φ ĉ = Q.eval₂ φ ĉ - HahnSeries.C (P.eval c) := by
      rw [hc, map_zero, sub_zero]
    rw [hdiff, hQ, hPc, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
    rw [← sub_mul, map_mul, map_pow]
    have hbi : absVal (b i - HahnSeries.C (P.coeff i)) < 1 := by
      have hle : absVal (b i - HahnSeries.C (P.coeff i)) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le (hb1 i) (absVal_C_le_one _))
      refine lt_of_le_of_ne hle fun h => Monomialization.residue_ne_zero_of_absVal_eq_one h ?_
      rw [sub_eq_add_neg, Monomialization.residue_add, ← map_neg, Monomialization.residue_C,
        hbr i, add_neg_cancel]
    calc absVal (b i - HahnSeries.C (P.coeff i)) * absVal ĉ ^ (i : ℕ)
        ≤ absVal (b i - HahnSeries.C (P.coeff i)) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ zero_le (absVal_C_le_one c)) zero_le
      _ < 1 := by rwa [mul_one]
  -- so some factor `ĉ - r` has absolute value less than `1`
  have hprod : Q.eval₂ φ ĉ = (Q.roots.map fun r => ĉ - φ r).prod := by
    conv_lhs => rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic hQm]
    rw [eval₂_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  by_contra hcS
  have hone : ∀ r ∈ Q.roots, absVal (ĉ - φ r) = 1 := by
    intro r hr
    have hle : absVal (ĉ - φ r) ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (max_le (absVal_C_le_one c) (hroot r hr))
    refine le_antisymm hle (not_lt.1 fun h => hcS ⟨φ r, (r : S).2, hroot r hr, ?_⟩)
    have := Monomialization.residue_eq_of_absVal_sub_lt_one h
    rw [Monomialization.residue_C] at this
    exact this.symm
  rw [hprod, map_multiset_prod, Multiset.map_map, Multiset.prod_eq_one] at hlt
  · exact lt_irrefl _ hlt
  · intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hy
    exact hone r hr

/-- **The residue field of an algebraically closed subfield is algebraically closed in `κ`** (Theorem 5.2.5(b) of Volume 10, from Step 2 to Step 4). Let `S` be an algebraically closed subfield of `Ω` and `A` a ring mapping injectively into the residue field of `S`. Then every `c ∈ κ` algebraic over `A` is the residue of an element of `S` of absolute value at most `1`. -/
theorem mem_residueSubfield_of_isAlgebraic {S : Subfield (HahnSeries ℝ κ)} [IsAlgClosed S]
    {A : Type*} [CommRing A] [Algebra A κ] (hinj : Function.Injective (algebraMap A κ))
    (hA : ∀ a : A, algebraMap A κ a ∈ residueSubfield S) {c : κ} (hc : IsAlgebraic A c) :
    c ∈ residueSubfield S := by
  obtain ⟨p, hp0, hpc⟩ := hc
  set P₀ := p.map (algebraMap A κ)
  have hP₀ : P₀ ≠ 0 := (Polynomial.map_ne_zero_iff hinj).2 hp0
  have hcoeff₀ : ∀ i, P₀.coeff i ∈ residueSubfield S := fun i => by
    rw [coeff_map]
    exact hA _
  refine mem_residueSubfield_of_monic (P := P₀ * C P₀.leadingCoeff⁻¹)
    (monic_mul_leadingCoeff_inv hP₀) (fun i => ?_) ?_
  · rw [coeff_mul_C]
    exact (residueSubfield S).mul_mem (hcoeff₀ i) ((residueSubfield S).inv_mem (hcoeff₀ _))
  · rw [eval_mul, eval_map, ← aeval_def, hpc, zero_mul]

end Singularity.Charts

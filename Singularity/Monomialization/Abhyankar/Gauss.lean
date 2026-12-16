/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Refinement
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Gauss formulas for independent values and independent residues

Steps 2 and 4 of the proof of Proposition 13.4.2 of Volume 10 of the handbook. Let `x₁, …, x_r` be non-zero elements of `Ω = κ((t^ℝ))` whose orders are linearly independent over `ℤ`, and let `W₁, …, W_s` be elements with `|W_l| ≤ 1` whose residues are algebraically independent over `k`.

* Step 4: the monomials `x^a` have pairwise distinct absolute values, so over a ring of coefficients of absolute value `1` the absolute value of a polynomial in `x` is the largest absolute value of its terms. In particular `x` is algebraically independent over such a ring.
* Step 2: a non-zero polynomial in `W` over `k` has absolute value `1` and residue `P(W̄)`, so the absolute value is trivial on `k(W)`.

Together these give the algebraic independence of the tuple `(x, W)` over `k`, which is the content of Abhyankar's inequality in `Ω`.

## Main results

* `absVal_aeval_eq_sup`: the Gauss formula `|∑ c_a x^a| = max |c_a| |x|^a` for coefficients of absolute value `1`.
* `isGaussTuple_of_linearIndependent`: Proposition 13.4.2(c), `x` is a Gauss tuple over a trivially valued subfield.
* `absVal_eq_one_of_mem_adjoin`: Step 2, the absolute value is trivial on `k(W)`.
* `residue_mem_adjoin`: Step 2, the residues of `k(W)` lie in `k(W̄)`.
* `algebraicIndependent_sumElim`: the tuple `(x, W)` is algebraically independent over `k`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {κ : Type u} [Field κ] {ι : Type*}

section Gauss

/-- In a finite sum whose terms have pairwise distinct absolute values, the absolute value of the sum is the largest absolute value of a term. -/
theorem absVal_sum_eq_sup {α : Type*} (s : Finset α) (f : α → HahnSeries ℝ κ)
    (hf : Set.InjOn (fun a => absVal (f a)) s) :
    absVal (∑ a ∈ s, f a) = s.sup fun a => absVal (f a) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image (fun a => absVal (f a)) hs
  rw [absVal.map_sum_eq_of_lt hj fun i hi => ?_]
  · exact le_antisymm (Finset.le_sup (f := fun a => absVal (f a)) hj) (Finset.sup_le hmax)
  obtain ⟨his, hij⟩ := Finset.mem_sdiff.1 hi
  exact (hmax i his).lt_of_ne fun h => Finset.notMem_singleton.1 hij (hf his hj h)

theorem finsuppProd_ne_zero {x : ι → HahnSeries ℝ κ} (hx : ∀ i, x i ≠ 0) (d : ι →₀ ℕ) :
    (d.prod fun i n => x i ^ n) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)

/-- The order of a monomial `x^d` is `∑ d_i ord(x_i)`. -/
theorem order_finsuppProd {x : ι → HahnSeries ℝ κ} (hx : ∀ i, x i ≠ 0) (d : ι →₀ ℕ) :
    (d.prod fun i n => x i ^ n).order = d.sum fun i n => n • (x i).order := by
  classical
  rw [Finsupp.prod, Finsupp.sum]
  induction d.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, HahnSeries.order_mul (pow_ne_zero _ (hx a))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx i)), HahnSeries.order_pow, ih]

/-- If the orders of `x` are linearly independent over `ℤ`, distinct exponents give distinct orders of monomials. -/
theorem injective_order_finsuppProd {x : ι → HahnSeries ℝ κ}
    (hx : LinearIndependent ℤ fun i => (x i).order) :
    Function.Injective fun d : ι →₀ ℕ => d.sum fun i n => n • (x i).order := by
  have key : ∀ d : ι →₀ ℕ, (d.sum fun i n => n • (x i).order) =
      Finsupp.linearCombination ℤ (fun i => (x i).order) (d.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero) := by
    intro d
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    simp only [natCast_zsmul]
  intro d e h
  simp only [key] at h
  exact Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective (hx h)

/-- The Gauss formula (Step 4 of the proof of Proposition 13.4.2): if the orders of `x` are linearly independent over `ℤ` and every non-zero coefficient has absolute value `1`, then `|P(x)| = max_d |P_d| |x|^d`. -/
theorem absVal_aeval_eq_sup {R : Type*} [CommRing R] [Algebra R (HahnSeries ℝ κ)]
    (hR : ∀ c : R, c ≠ 0 → absVal (algebraMap R (HahnSeries ℝ κ) c) = 1)
    {x : ι → HahnSeries ℝ κ} (hx0 : ∀ i, x i ≠ 0) (hx : LinearIndependent ℤ fun i => (x i).order)
    (P : MvPolynomial ι R) :
    absVal (MvPolynomial.aeval x P) = P.support.sup fun d =>
      absVal (algebraMap R (HahnSeries ℝ κ) (P.coeff d)) * d.prod fun i e => absVal (x i) ^ e := by
  classical
  have hterm : ∀ d, absVal (MvPolynomial.aeval x (MvPolynomial.monomial d (P.coeff d))) =
      absVal (algebraMap R (HahnSeries ℝ κ) (P.coeff d)) * d.prod fun i e => absVal (x i) ^ e := fun d => by
    rw [MvPolynomial.aeval_monomial, map_mul, map_finsuppProd]
    simp only [map_pow]
  conv_lhs => rw [P.as_sum, map_sum]
  rw [absVal_sum_eq_sup]
  · exact Finset.sup_congr rfl fun d _ => hterm d
  intro d hd e he h
  simp only [MvPolynomial.aeval_monomial, map_mul, hR _ (MvPolynomial.mem_support_iff.1 hd),
    hR _ (MvPolynomial.mem_support_iff.1 he), one_mul] at h
  have h := order_eq_of_absVal_eq (finsuppProd_ne_zero hx0 d) (finsuppProd_ne_zero hx0 e) h
  rw [order_finsuppProd hx0, order_finsuppProd hx0] at h
  exact injective_order_finsuppProd hx h

/-- Over a ring of coefficients of absolute value `1`, a tuple with `ℤ`-independent orders is algebraically independent. -/
theorem algebraicIndependent_of_linearIndependent_order {R : Type*} [CommRing R]
    [Algebra R (HahnSeries ℝ κ)]
    (hR : ∀ c : R, c ≠ 0 → absVal (algebraMap R (HahnSeries ℝ κ) c) = 1)
    {x : ι → HahnSeries ℝ κ} (hx0 : ∀ i, x i ≠ 0) (hx : LinearIndependent ℤ fun i => (x i).order) :
    AlgebraicIndependent R x := by
  classical
  refine algebraicIndependent_iff.2 fun P hP => ?_
  by_contra hP0
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hP0)
  have hle := Finset.le_sup (f := fun d => absVal (algebraMap R (HahnSeries ℝ κ) (P.coeff d)) *
    d.prod fun i e => absVal (x i) ^ e) hd
  rw [← absVal_aeval_eq_sup hR hx0 hx, hP, map_zero, hR _ (MvPolynomial.mem_support_iff.1 hd),
    one_mul] at hle
  exact (Finset.prod_pos fun i _ =>
    pow_pos (pos_iff_ne_zero.2 (absVal.ne_zero_iff.2 (hx0 i))) _).not_ge hle

/-- Proposition 13.4.2(c): a tuple with `ℤ`-independent orders is a Gauss tuple, with radii its absolute values, over a subfield on which the absolute value is trivial. -/
theorem isGaussTuple_of_linearIndependent {k : Type u} [Field k] [Algebra k κ]
    {F : IntermediateField k (HahnSeries ℝ κ)} (hF : ∀ c ∈ F, c ≠ 0 → absVal c = 1)
    {x : ι → HahnSeries ℝ κ} (hx0 : ∀ i, x i ≠ 0) (hx : LinearIndependent ℤ fun i => (x i).order) :
    IsGaussTuple F x fun i => absVal (x i) :=
  absVal_aeval_eq_sup (R := F) (fun c hc => hF c c.2 (by simpa using hc)) hx0 hx

end Gauss

section Residue

variable {k : Type u} [Field k] [Algebra k κ] {W : ι → HahnSeries ℝ κ}

/-- A polynomial over `k` in elements of the closed unit ball lies in the closed unit ball, and its residue is the polynomial in the residues. -/
theorem absVal_aeval_le_one_and_residue (hW : ∀ l, absVal (W l) ≤ 1) (P : MvPolynomial ι k) :
    absVal (MvPolynomial.aeval W P) ≤ 1 ∧
      residue (MvPolynomial.aeval W P) = MvPolynomial.aeval (fun l => residue (W l)) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, HahnSeries.algebraMap_apply]
    exact ⟨absVal_C_le_one _, residue_C _⟩
  | add p q hp hq =>
    rw [map_add (MvPolynomial.aeval W), map_add (MvPolynomial.aeval fun l => residue (W l)),
      residue_add, hp.2, hq.2]
    exact ⟨(absVal.map_add _ _).trans (max_le hp.1 hq.1), rfl⟩
  | mul_X p l hp =>
    rw [map_mul (MvPolynomial.aeval W), map_mul (MvPolynomial.aeval fun l => residue (W l)),
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, residue_mul hp.1 (hW l), hp.2, map_mul absVal]
    exact ⟨mul_le_one' hp.1 (hW l), rfl⟩

/-- Step 2 of the proof of Proposition 13.4.2: a non-zero polynomial over `k` in elements `W` of the closed unit ball whose residues are algebraically independent has absolute value `1`. -/
theorem absVal_aeval_eq_one (hW : ∀ l, absVal (W l) ≤ 1)
    (hres : AlgebraicIndependent k fun l => residue (W l)) {P : MvPolynomial ι k} (hP : P ≠ 0) :
    absVal (MvPolynomial.aeval W P) = 1 := by
  obtain ⟨hle, hr⟩ := absVal_aeval_le_one_and_residue hW P
  refine hle.antisymm (not_lt.1 fun hlt => hP (hres.eq_zero_of_aeval_eq_zero P ?_))
  rw [← hr, residue_eq_zero_of_absVal_lt_one hlt]

/-- Step 2 of the proof of Proposition 13.4.2: the absolute value is trivial on `k(W)`. -/
theorem absVal_eq_one_of_mem_adjoin (hW : ∀ l, absVal (W l) ≤ 1)
    (hres : AlgebraicIndependent k fun l => residue (W l)) {c : HahnSeries ℝ κ}
    (hc : c ∈ IntermediateField.adjoin k (Set.range W)) (hc0 : c ≠ 0) : absVal c = 1 := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k W c).1 hc
  have hq : q ≠ 0 := by rintro rfl; simp at hc0
  have hp : p ≠ 0 := by rintro rfl; simp at hc0
  rw [map_div₀, absVal_aeval_eq_one hW hres hp, absVal_aeval_eq_one hW hres hq, div_one]

/-- Step 2 of the proof of Proposition 13.4.2: the residue of an element of `k(W)` lies in `k(W̄)`. -/
theorem residue_mem_adjoin (hW : ∀ l, absVal (W l) ≤ 1)
    (hres : AlgebraicIndependent k fun l => residue (W l)) {c : HahnSeries ℝ κ}
    (hc : c ∈ IntermediateField.adjoin k (Set.range W)) :
    residue c ∈ IntermediateField.adjoin k (Set.range fun l => residue (W l)) := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff k W c).1 hc
  rcases eq_or_ne q 0 with rfl | hq
  · simp [residue]
  obtain ⟨hp1, hp⟩ := absVal_aeval_le_one_and_residue hW p
  rw [residue_div hp1 (absVal_aeval_eq_one hW hres hq), hp,
    (absVal_aeval_le_one_and_residue hW q).2]
  exact (IntermediateField.mem_adjoin_range_iff k _ _).2 ⟨p, q, rfl⟩

/-- The tuple `(x, W)` is algebraically independent over `k` when the orders of `x` are independent over `ℤ` and the residues of `W` are algebraically independent over `k`. -/
theorem algebraicIndependent_sumElim (hW : ∀ l, absVal (W l) ≤ 1)
    (hres : AlgebraicIndependent k fun l => residue (W l)) {ι' : Type*}
    {x : ι' → HahnSeries ℝ κ} (hx0 : ∀ i, x i ≠ 0) (hx : LinearIndependent ℤ fun i => (x i).order) :
    AlgebraicIndependent k (Sum.elim x W) := by
  have hWi : AlgebraicIndependent k W := algebraicIndependent_iff.2 fun P hP => by
    by_contra hP0
    simpa [hP] using absVal_aeval_eq_one hW hres hP0
  refine hWi.sumElim (algebraicIndependent_of_linearIndependent_order (fun c hc => ?_) hx0 hx)
  exact absVal_eq_one_of_mem_adjoin hW hres (IntermediateField.algebra_adjoin_le_adjoin k _ c.2)
    (by simpa using hc)

end Residue

end Singularity.Monomialization

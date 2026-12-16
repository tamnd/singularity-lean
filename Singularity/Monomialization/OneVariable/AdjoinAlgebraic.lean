/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.AlgebraicClosure
import Singularity.Charts.RadiusPos
import Singularity.Monomialization.OneVariable.Disc

/-!
# Adjoining an algebraic element to the base of a state

Proposition 15.1.5(a), (b) and (c) of Volume 10 of the handbook. Each step of the one variable induction replaces the base `l` of a state `(l, U)` by `l(a)` for an element `a` algebraic over `l`, and sometimes `U` by `U - a`. This file shows that the result is again a state under the conditions of the book.

The book reads the invariance of the rational rank and of the residue transcendence degree off the fundamental inequality. Here both are proved directly for any subfields `F ⊆ G` of `Ω` with `G` algebraic over `F`. The order of a non-zero element `g` algebraic over `F` is a rational combination of orders of elements of `F`, because two terms of a polynomial relation for `g` have the same order. The residue of such a `g` with `|g| ≤ 1` is algebraic over the residue field of `F`: dividing the relation by its largest coefficient and taking residues gives a non-zero relation over that residue field.

## Main results

* `valueGroup` and `exists_nsmul_order_mem_valueGroup`: the value group of a subfield of `Ω`, and a positive multiple at most the degree of a relation of the order of an algebraic element lies in it.
* `ratRank_eq_of_isAlgebraic` and `residueTrdeg_eq_of_isAlgebraic`: `rr(G) = rr(F)` and `s(G) = s(F)` when `F ⊆ G` and `G` is algebraic over `F`.
* `fg_adjoinOne`: `l(a)` is finitely generated over `k` if `l` is.
* `isFunctionFieldIn_adjoinOne` and `trdeg_adjoinOne_of_isAlgebraic`: Proposition 15.1.5(a), `l(a)` is a function field in `Ω` with the transcendence degree of `l`.
* `IsState.ratRank_adjoinOne_adjoinOne` and `IsState.residueTrdeg_adjoinOne_adjoinOne`: Proposition 15.1.5(a), `rr(l(a)(U)) = rr(l(a))` and `s(l(a)(U)) = s(l(a))`.
* `IsState.adjoin_algebraic`: Proposition 15.1.5(b), `(l(a), U)` is a state if `|U| < 1` or `dist(U, l(a)) = 1`.
* `exists_isAffineModelIn` and `isAffineModelIn_adjoin_insert`: every function field in `Ω` has an affine model, and `A[U]` is an affine model of `l(U)` when `A` is one of `l` and `|U| ≤ 1` (Step 1 of the proofs of Lemma 15.5.2 and Theorem 17.4.1).
* `IsState.adjoin_algebraic_sub`: Proposition 15.1.5(c), `(l(a), U - a)` is a state if `|U - a| < 1`.
* `adjoinOne_comm`: `l(U)(a) = l(a)(U)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k]

section Algebraic

variable {E : Type*} [Field E] [Algebra k E] {F G : IntermediateField k E}

/-- An element of the subfield generated over `k` by a set `T` is algebraic over `F` when every element of `T` is. -/
theorem isAlgebraic_of_mem_adjoin {T : Set E} (hT : ∀ t ∈ T, IsAlgebraic F t) {x : E}
    (hx : x ∈ IntermediateField.adjoin k T) : IsAlgebraic F x := by
  have hle : IntermediateField.adjoin k T ≤ (algebraicClosure F E).restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 fun t ht =>
      (IntermediateField.mem_restrictScalars k).2 (mem_algebraicClosure_iff.2 (hT t ht))
  exact mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars k).1 (hle hx))

/-- An element algebraic over a subfield `F` is algebraic over every larger subfield. -/
theorem isAlgebraic_of_le (h : F ≤ G) {x : E} (hx : IsAlgebraic F x) : IsAlgebraic G x := by
  let _ : Algebra F G := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower F G E := .of_algebraMap_eq fun _ => rfl
  exact hx.extendScalars (IntermediateField.inclusion h).injective

/-- If `F ⊆ G` and `G` is algebraic over `F`, an element algebraic over `G` is algebraic over `F`. -/
theorem isAlgebraic_trans (h : F ≤ G) (hG : ∀ y ∈ G, IsAlgebraic F y) {x : E}
    (hx : IsAlgebraic G x) : IsAlgebraic F x := by
  let _ : Algebra F G := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower F G E := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F G := ⟨fun y =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F G E) Subtype.val_injective).1 (hG y y.2)⟩
  exact hx.restrictScalars F

/-- If `F ⊆ G` and `G` is algebraic over `F`, then `trdeg_k G = trdeg_k F`. -/
theorem trdeg_eq_of_isAlgebraic (h : F ≤ G) (hG : ∀ y ∈ G, IsAlgebraic F y) :
    Algebra.trdeg k G = Algebra.trdeg k F := by
  let _ : Algebra F G := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower F G E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k F G := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic F G := ⟨fun y =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F G E) Subtype.val_injective).1 (hG y y.2)⟩
  rw [← trdeg_add_eq k F (A := G), trdeg_eq_zero (R := F) (A := G), add_zero]

end Algebraic

variable {κ : Type u} [Field κ] [Algebra k κ]

section Residue

/-- A non-zero `f` with `|f| ≤ 1` has `ord f ≥ 0`. -/
theorem order_nonneg_of_absVal_le_one {f : HahnSeries ℝ κ} (hf : f ≠ 0) (h : absVal f ≤ 1) :
    0 ≤ f.order := by
  rw [absVal_of_ne_zero hf, Real.toNNReal_le_one, Real.exp_le_one_iff] at h
  linarith

/-- Two non-zero elements with the same absolute value have the same order. -/
theorem order_eq_of_absVal_eq {f g : HahnSeries ℝ κ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : absVal f = absVal g) : f.order = g.order := by
  rw [absVal_of_ne_zero hf, absVal_of_ne_zero hg,
    Real.toNNReal_eq_toNNReal_iff (Real.exp_pos _).le (Real.exp_pos _).le] at h
  exact neg_inj.1 (Real.exp_eq_exp.1 h)

/-- The residue map is multiplicative on the closed unit ball `|f| ≤ 1`. -/
theorem residue_mul_of_absVal_le_one {x y : HahnSeries ℝ κ} (hx : absVal x ≤ 1) (hy : absVal y ≤ 1) :
    residue (x * y) = residue x * residue y := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [residue]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [residue]
  have ox := order_nonneg_of_absVal_le_one hx0 hx
  have oy := order_nonneg_of_absVal_le_one hy0 hy
  have oxy := HahnSeries.order_mul hx0 hy0
  unfold residue
  rcases ox.lt_or_eq with ox | ox
  · rw [HahnSeries.coeff_eq_zero_of_lt_order ox, zero_mul,
      HahnSeries.coeff_eq_zero_of_lt_order (by rw [oxy]; linarith)]
  rcases oy.lt_or_eq with oy | oy
  · rw [HahnSeries.coeff_eq_zero_of_lt_order oy, mul_zero,
      HahnSeries.coeff_eq_zero_of_lt_order (by rw [oxy]; linarith)]
  have := HahnSeries.coeff_mul_order_add_order x y
  rwa [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← ox, ← oy, add_zero] at this

/-- The residue map commutes with powers on the closed unit ball `|f| ≤ 1`. -/
theorem residue_pow {x : HahnSeries ℝ κ} (hx : absVal x ≤ 1) (n : ℕ) :
    residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => simp [residue, HahnSeries.coeff_one]
  | succ n ih =>
    rw [pow_succ, residue_mul_of_absVal_le_one ((map_pow absVal x n).trans_le (pow_le_one₀ (by positivity) hx)) hx, ih,
      pow_succ]

/-- The residue of an element `g` with `|g| ≤ 1` algebraic over a subfield `F` is algebraic over the residue field `κ_F`. -/
theorem isAlgebraic_residue_of_isAlgebraic {F : IntermediateField k (HahnSeries ℝ κ)}
    {g : HahnSeries ℝ κ} (hg : absVal g ≤ 1) (ha : IsAlgebraic F g) :
    IsAlgebraic (IntermediateField.adjoin k (residueSet F)) (residue g) := by
  obtain ⟨p, hp, hpg⟩ := ha
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support
    (fun i => absVal (p.coeff i : HahnSeries ℝ κ)) (support_nonempty.2 hp)
  have hu : p.coeff j ≠ 0 := mem_support_iff.1 hj
  have hpos : 0 < absVal (p.coeff j : HahnSeries ℝ κ) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (by simpa using hu))
  set q := C (p.coeff j)⁻¹ * p with hq
  have hqj : q.coeff j = 1 := by rw [hq, coeff_C_mul, inv_mul_cancel₀ hu]
  have hq1 : ∀ i, absVal (q.coeff i : HahnSeries ℝ κ) ≤ 1 := by
    intro i
    rw [hq, coeff_C_mul, IntermediateField.coe_mul, IntermediateField.coe_inv, map_mul, map_inv₀,
      inv_mul_le_one₀ hpos]
    rcases eq_or_ne (p.coeff i) 0 with h0 | h0
    · simp [h0]
    · exact hmax i (mem_support_iff.2 h0)
  have hqg : aeval g q = 0 := by rw [hq, map_mul, hpg, mul_zero]
  have hmem : ∀ i, residue (q.coeff i : HahnSeries ℝ κ) ∈ IntermediateField.adjoin k (residueSet F) :=
    fun i => IntermediateField.subset_adjoin k _ ⟨_, ⟨(q.coeff i).2, hq1 i⟩, rfl⟩
  refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), monomial i ⟨_, hmem i⟩, fun hR => ?_, ?_⟩
  · have hjq : j ∈ Finset.range (q.natDegree + 1) :=
      Finset.mem_range_succ_iff.2 (le_natDegree_of_ne_zero (by rw [hqj]; exact one_ne_zero))
    have := congrArg (fun r => ((r.coeff j : IntermediateField.adjoin k (residueSet F)) : κ)) hR
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hjq, ite_true, coeff_zero,
      IntermediateField.coe_zero, hqj, IntermediateField.coe_one, residue] at this
    simp at this
  · have hterm : ∀ i, residue (q.coeff i • g ^ i) = residue (q.coeff i : HahnSeries ℝ κ) * residue g ^ i :=
      fun i => by
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply,
          residue_mul_of_absVal_le_one (hq1 i) ((map_pow absVal g i).trans_le (pow_le_one₀ (by positivity) hg)),
          residue_pow hg]
    rw [aeval_eq_sum_range] at hqg
    have := congrArg residue hqg
    simp only [residue, HahnSeries.coeff_sum, HahnSeries.coeff_zero] at this
    simp only [map_sum, aeval_monomial, IntermediateField.algebraMap_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => (hterm i).symm

end Residue

section Invariants

variable {F G : IntermediateField k (HahnSeries ℝ κ)}

/-- The order of an inverse. -/
theorem order_inv {f : HahnSeries ℝ κ} (hf : f ≠ 0) : f⁻¹.order = -f.order := by
  have h := HahnSeries.order_mul hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, HahnSeries.order_one] at h
  linarith

variable (F) in
/-- The value group `|F^×|` of the subfield `F`, written additively: the orders of the non-zero elements of `F`, a subgroup of `ℝ`. Its `ℚ`-span has dimension `rr(F)`. -/
def valueGroup : AddSubgroup ℝ where
  carrier := {x | ∃ f ∈ F, f ≠ 0 ∧ f.order = x}
  add_mem' := by
    rintro _ _ ⟨f, hf, hf0, rfl⟩ ⟨g, hg, hg0, rfl⟩
    exact ⟨f * g, F.mul_mem hf hg, mul_ne_zero hf0 hg0, HahnSeries.order_mul hf0 hg0⟩
  zero_mem' := ⟨1, F.one_mem, one_ne_zero, HahnSeries.order_one⟩
  neg_mem' := by
    rintro _ ⟨f, hf, hf0, rfl⟩
    exact ⟨f⁻¹, F.inv_mem hf, inv_ne_zero hf0, order_inv hf0⟩

theorem mem_valueGroup {x : ℝ} : x ∈ valueGroup F ↔ ∃ f ∈ F, f ≠ 0 ∧ f.order = x :=
  Iff.rfl

/-- If `g ≠ 0` is a root of a non-zero polynomial `p` over `F`, then `m ord(g)` lies in the value group of `F` for some `1 ≤ m ≤ deg p`, because two terms of `p(g)` have the same order. -/
theorem exists_nsmul_order_mem_valueGroup {g : HahnSeries ℝ κ} (hg : g ≠ 0) {p : F[X]}
    (hp : p ≠ 0) (hpg : aeval g p = 0) :
    ∃ m : ℕ, 0 < m ∧ m ≤ p.natDegree ∧ m • g.order ∈ valueGroup F := by
  classical
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def] at hpg
  set t : ℕ → HahnSeries ℝ κ := fun i => (p.coeff i : HahnSeries ℝ κ) * g ^ i with ht
  replace hpg : ∑ i ∈ p.support, t i = 0 := hpg
  have hc : ∀ i ∈ p.support, (p.coeff i : HahnSeries ℝ κ) ≠ 0 := fun i hi => by
    simpa using mem_support_iff.1 hi
  have ht0 : ∀ i ∈ p.support, t i ≠ 0 := fun i hi =>
    mul_ne_zero (hc i hi) (pow_ne_zero _ hg)
  have hord : ∀ i ∈ p.support, (t i).order = (p.coeff i : HahnSeries ℝ κ).order + i • g.order :=
    fun i hi => by rw [ht, HahnSeries.order_mul (hc i hi) (pow_ne_zero _ hg), HahnSeries.order_pow]
  obtain ⟨i, hi, j, hj, hij, heq⟩ : ∃ i ∈ p.support, ∃ j ∈ p.support, j < i ∧
      absVal (t i) = absVal (t j) := by
    by_contra hne
    simp only [not_exists, not_and] at hne
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image p.support (fun i => absVal (t i))
      (support_nonempty.2 hp)
    have := Valuation.map_sum_eq_of_lt absVal hj fun i hi => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      refine lt_of_le_of_ne (hmax i hi.1) fun h => ?_
      rcases lt_or_gt_of_ne hi.2 with h' | h'
      · exact hne j hj i hi.1 h' h.symm
      · exact hne i hi.1 j hj h' h
    rw [hpg, map_zero] at this
    exact (Valuation.ne_zero_iff _).2 (ht0 j hj) this.symm
  have key := order_eq_of_absVal_eq (ht0 i hi) (ht0 j hj) heq
  rw [hord i hi, hord j hj] at key
  refine ⟨i - j, Nat.sub_pos_of_lt hij, (Nat.sub_le i j).trans (le_natDegree_of_mem_supp i hi), ?_⟩
  have h : (i - j) • g.order = (p.coeff j : HahnSeries ℝ κ).order -
      (p.coeff i : HahnSeries ℝ κ).order := by
    rw [nsmul_eq_mul, Nat.cast_sub hij.le]
    simp only [nsmul_eq_mul] at key
    linarith
  rw [h]
  exact sub_mem ⟨_, (p.coeff j).2, hc j hj, rfl⟩ ⟨_, (p.coeff i).2, hc i hi, rfl⟩

/-- The order of a non-zero element `g` algebraic over `F` lies in the `ℚ`-span of the value group of `F`. -/
theorem order_mem_span_of_isAlgebraic {g : HahnSeries ℝ κ} (hg : g ≠ 0) (ha : IsAlgebraic F g) :
    g.order ∈ Submodule.span ℚ (valueGroup F : Set ℝ) := by
  obtain ⟨p, hp, hpg⟩ := ha
  obtain ⟨m, hm, -, hmem⟩ := exists_nsmul_order_mem_valueGroup hg hp hpg
  have h : g.order = ((m : ℚ)⁻¹ : ℚ) • (m • g.order) := by
    rw [Rat.smul_def, nsmul_eq_mul]
    push_cast
    field_simp
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)

/-- If `F ⊆ G` and `G` is algebraic over `F`, then `rr(G) = rr(F)`. -/
theorem ratRank_eq_of_isAlgebraic (h : F ≤ G) (hG : ∀ y ∈ G, IsAlgebraic F y) :
    ratRank G = ratRank F := by
  have hspan : Submodule.span ℚ (valueGroup G : Set ℝ) =
      Submodule.span ℚ (valueGroup F : Set ℝ) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨g, hg, hg0, rfl⟩
      exact order_mem_span_of_isAlgebraic hg0 (hG g hg)
    · rintro _ ⟨f, hf, hf0, rfl⟩
      exact ⟨f, h hf, hf0, rfl⟩
  exact congrArg (fun S : Submodule ℚ ℝ => Module.rank ℚ S) hspan

/-- If `F ⊆ G` and `G` is algebraic over `F`, then `s(G) = s(F)`. -/
theorem residueTrdeg_eq_of_isAlgebraic (h : F ≤ G) (hG : ∀ y ∈ G, IsAlgebraic F y) :
    residueTrdeg G = residueTrdeg F := by
  have hle : IntermediateField.adjoin k (residueSet F) ≤ IntermediateField.adjoin k (residueSet G) :=
    IntermediateField.adjoin_le_iff.2 fun _ ⟨f, hf, hr⟩ =>
      IntermediateField.subset_adjoin k _ ⟨f, ⟨h hf.1, hf.2⟩, hr⟩
  refine trdeg_eq_of_isAlgebraic hle fun y hy => isAlgebraic_of_mem_adjoin ?_ hy
  rintro _ ⟨g, ⟨hg, hg1⟩, rfl⟩
  exact isAlgebraic_residue_of_isAlgebraic hg1 (hG g hg)

end Invariants

section AdjoinOne

variable {L l : IntermediateField k (HahnSeries ℝ κ)} {U a : HahnSeries ℝ κ}

/-- The subfield `L` lies in `L(U)`. -/
theorem le_adjoinOne (L : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ) :
    L ≤ adjoinOne L U :=
  fun _ hx => IntermediateField.subset_adjoin k _ (Or.inl hx)

/-- The element `U` lies in `L(U)`. -/
theorem mem_adjoinOne_self : U ∈ adjoinOne L U :=
  IntermediateField.subset_adjoin k _ (Or.inr ⟨(), rfl⟩)

/-- If `L ⊆ M` and `a ∈ M`, then `L(a) ⊆ M`. -/
theorem adjoinOne_le {M : IntermediateField k (HahnSeries ℝ κ)} (hL : L ≤ M) (ha : a ∈ M) :
    adjoinOne L a ≤ M :=
  IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun _ hx => hL hx)
    (Set.range_subset_iff.2 fun _ => ha))

/-- The elements of the `k`-algebra generated by a set of elements of absolute value at most `1` have absolute value at most `1`. -/
theorem absVal_le_one_of_mem_adjoin {S : Set (HahnSeries ℝ κ)} (hS : ∀ x ∈ S, absVal x ≤ 1)
    {a : HahnSeries ℝ κ} (ha : a ∈ Algebra.adjoin k S) : absVal a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c =>
    rw [HahnSeries.algebraMap_apply]
    exact absVal_C_le_one _
  | add x y _ _ hx hy => exact (Valuation.map_add _ x y).trans (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

/-- Step 1 of the proof of Theorem 17.4.1, every function field `l` in `Ω` has an affine model: write `l = k(b_1, ..., b_s)` with `b_i ≠ 0` and replace `b_i` by `b_i⁻¹` when `|b_i| > 1`; then `k[b_1, ..., b_s]` is an affine model of `l`. -/
theorem exists_isAffineModelIn {l : IntermediateField k (HahnSeries ℝ κ)} (hl : l.FG) :
    ∃ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A := by
  classical
  obtain ⟨s, hs⟩ := hl
  let t : Finset (HahnSeries ℝ κ) :=
    (s.filter (· ≠ 0)).image fun b => if absVal b ≤ 1 then b else b⁻¹
  have hsl : ∀ b ∈ s, b ∈ l := fun b hb => hs ▸ IntermediateField.subset_adjoin k _ hb
  have htl : ∀ x ∈ (t : Set (HahnSeries ℝ κ)), x ∈ l := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    have hb' := hsl b (Finset.mem_filter.1 hb).1
    split_ifs
    · exact hb'
    · exact inv_mem hb'
  have hle : l ≤ IntermediateField.adjoin k (t : Set (HahnSeries ℝ κ)) := by
    rw [← hs, IntermediateField.adjoin_le_iff]
    intro b hb
    by_cases hb0 : b = 0
    · rw [hb0]; exact zero_mem _
    have hbt : (if absVal b ≤ 1 then b else b⁻¹) ∈ t :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hb, hb0⟩)
    have hmem := IntermediateField.subset_adjoin k (t : Set (HahnSeries ℝ κ)) hbt
    split_ifs at hmem
    · exact hmem
    · simpa using inv_mem hmem
  refine ⟨Algebra.adjoin k (t : Set (HahnSeries ℝ κ)), Subalgebra.fg_adjoin_finset t,
    fun x hx => (Algebra.adjoin_le (S := l.toSubalgebra) htl) hx,
    fun f hf => exists_div_of_mem_adjoin (hle hf), fun a ha => absVal_le_one_of_mem_adjoin ?_ ha⟩
  intro x hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  split_ifs with h
  · exact h
  · rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le

/-- Step 1 of the proofs of Lemma 15.5.2 and Theorem 17.4.1: if `A` is an affine model of `l` and `|U| ≤ 1`, then `A_0 = A[U]` is an affine model of `l(U)`. -/
theorem isAffineModelIn_adjoin_insert {l : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn l A) {U : HahnSeries ℝ κ}
    (hU : absVal U ≤ 1) :
    IsAffineModelIn (adjoinOne l U) (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))) := by
  classical
  obtain ⟨⟨t, ht⟩, hAl, hdiv, habs⟩ := hA
  refine ⟨⟨insert U t, ?_⟩, ?_, fun f hf => exists_div_of_mem_adjoin ?_,
    fun a ha => absVal_le_one_of_mem_adjoin ?_ ha⟩
  · rw [Finset.coe_insert, ← ht, Algebra.adjoin_insert_adjoin]
  · refine Algebra.adjoin_le (S := (adjoinOne l U).toSubalgebra) ?_
    rintro x (rfl | hx)
    · exact mem_adjoinOne_self
    · exact le_adjoinOne l U (hAl hx)
  · refine (IntermediateField.adjoin_le_iff.2 ?_) hf
    rintro x (hx | ⟨_, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hdiv x hx
      exact div_mem (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ha))
        (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hb))
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  · rintro x (rfl | hx)
    · exact hU
    · exact habs x hx

/-- Every element of `L(a)` is algebraic over `L` when `a` is. -/
theorem isAlgebraic_of_mem_adjoinOne (ha : IsAlgebraic L a) {x : HahnSeries ℝ κ}
    (hx : x ∈ adjoinOne L a) : IsAlgebraic L x := by
  refine isAlgebraic_of_mem_adjoin ?_ hx
  rintro t (ht | ⟨_, rfl⟩)
  · exact isAlgebraic_algebraMap (⟨t, ht⟩ : L)
  · exact ha

/-- Translating by an element `a ∈ L` does not change the field: `L(U - a) = L(U)`. -/
theorem adjoinOne_sub_eq (ha : a ∈ L) : adjoinOne L (U - a) = adjoinOne L U := by
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_)
  · rintro t (ht | ⟨_, rfl⟩)
    · exact le_adjoinOne L U ht
    · exact sub_mem mem_adjoinOne_self (le_adjoinOne L U ha)
  · rintro t (ht | ⟨_, rfl⟩)
    · exact le_adjoinOne L _ ht
    · have := add_mem (mem_adjoinOne_self (L := L) (U := U - a)) (le_adjoinOne L _ ha)
      rwa [sub_add_cancel] at this

/-- The subfield `l(a)` of `Ω` is finitely generated over `k` if `l` is. -/
theorem fg_adjoinOne (hl : l.FG) (a : HahnSeries ℝ κ) : (adjoinOne l a).FG := by
  classical
  obtain ⟨S, hS⟩ := hl
  have hSl : ∀ x ∈ (S : Set (HahnSeries ℝ κ)), x ∈ l := fun x hx =>
    hS ▸ IntermediateField.subset_adjoin k _ hx
  refine ⟨insert a S, le_antisymm (IntermediateField.adjoin_le_iff.2 ?_)
    (IntermediateField.adjoin_le_iff.2 ?_)⟩
  · intro x hx
    rw [Finset.coe_insert] at hx
    rcases hx with rfl | hx
    · exact mem_adjoinOne_self
    · exact le_adjoinOne l a (hSl x hx)
  · have hlS : l ≤ IntermediateField.adjoin k ((insert a S : Finset _) : Set (HahnSeries ℝ κ)) :=
      hS ▸ IntermediateField.adjoin_le_iff.2 fun x hx =>
        IntermediateField.subset_adjoin k _ (by rw [Finset.coe_insert]; exact Set.mem_insert_of_mem _ hx)
    rintro x (hx | ⟨_, rfl⟩)
    · exact hlS hx
    · exact IntermediateField.subset_adjoin k _ (by simp)

/-- Proposition 15.1.5(a), `l(a)` is a function field in `Ω` if `l` is. -/
theorem isFunctionFieldIn_adjoinOne (hl : IsFunctionFieldIn l) (a : HahnSeries ℝ κ) :
    IsFunctionFieldIn (adjoinOne l a) :=
  let ⟨f, hf, hf0, hf1⟩ := hl.2
  ⟨fg_adjoinOne hl.1 a, f, le_adjoinOne l a hf, hf0, hf1⟩

/-- Proposition 15.1.5(a), `trdeg_k l(a) = trdeg_k l` for `a` algebraic over `l`. -/
theorem trdeg_adjoinOne_of_isAlgebraic (ha : IsAlgebraic l a) :
    Algebra.trdeg k (adjoinOne l a) = Algebra.trdeg k l :=
  trdeg_eq_of_isAlgebraic (le_adjoinOne l a) fun _ hy => isAlgebraic_of_mem_adjoinOne ha hy

/-- The rational rank does not change under `l ↦ l(a)` for `a` algebraic over `l`. -/
theorem ratRank_adjoinOne_of_isAlgebraic (ha : IsAlgebraic l a) :
    ratRank (adjoinOne l a) = ratRank l :=
  ratRank_eq_of_isAlgebraic (le_adjoinOne l a) fun _ hy => isAlgebraic_of_mem_adjoinOne ha hy

/-- The residue transcendence degree does not change under `l ↦ l(a)` for `a` algebraic over `l`. -/
theorem residueTrdeg_adjoinOne_of_isAlgebraic (ha : IsAlgebraic l a) :
    residueTrdeg (adjoinOne l a) = residueTrdeg l :=
  residueTrdeg_eq_of_isAlgebraic (le_adjoinOne l a) fun _ hy => isAlgebraic_of_mem_adjoinOne ha hy

/-- The field `l(U)` lies in `l(a)(U)`. -/
theorem adjoinOne_le_adjoinOne_adjoinOne : adjoinOne l U ≤ adjoinOne (adjoinOne l a) U := by
  refine IntermediateField.adjoin_le_iff.2 ?_
  rintro t (ht | ⟨_, rfl⟩)
  · exact le_adjoinOne _ U (le_adjoinOne l a ht)
  · exact mem_adjoinOne_self

/-- Adjoining two elements in either order gives the same field: `l(U)(a) = l(a)(U)`. -/
theorem adjoinOne_comm : adjoinOne (adjoinOne l U) a = adjoinOne (adjoinOne l a) U :=
  le_antisymm (adjoinOne_le adjoinOne_le_adjoinOne_adjoinOne (le_adjoinOne _ U mem_adjoinOne_self))
    (adjoinOne_le adjoinOne_le_adjoinOne_adjoinOne (le_adjoinOne _ a mem_adjoinOne_self))

/-- Every element of `l(a)(U)` is algebraic over `l(U)` when `a` is algebraic over `l`. -/
theorem isAlgebraic_of_mem_adjoinOne_adjoinOne (ha : IsAlgebraic l a) {x : HahnSeries ℝ κ}
    (hx : x ∈ adjoinOne (adjoinOne l a) U) : IsAlgebraic (adjoinOne l U) x := by
  refine isAlgebraic_of_mem_adjoin ?_ hx
  rintro t (ht | ⟨_, rfl⟩)
  · exact isAlgebraic_of_le (le_adjoinOne l U) (isAlgebraic_of_mem_adjoinOne ha ht)
  · exact isAlgebraic_algebraMap (⟨U, mem_adjoinOne_self⟩ : adjoinOne l U)

/-- An element transcendental over `l` stays transcendental over `l(a)` for `a` algebraic over `l`. -/
theorem transcendental_adjoinOne (hU : Transcendental l U) (ha : IsAlgebraic l a) :
    Transcendental (adjoinOne l a) U := fun hU' =>
  hU (isAlgebraic_trans (le_adjoinOne l a) (fun _ hy => isAlgebraic_of_mem_adjoinOne ha hy) hU')

/-- Proposition 15.1.5(a), `rr(l(a)(U)) = rr(l(a))` for a state `(l, U)` and `a` algebraic over `l`. -/
theorem IsState.ratRank_adjoinOne_adjoinOne (h : IsState l U) (ha : IsAlgebraic l a) :
    ratRank (adjoinOne (adjoinOne l a) U) = ratRank (adjoinOne l a) := by
  rw [ratRank_eq_of_isAlgebraic adjoinOne_le_adjoinOne_adjoinOne fun _ hy =>
    isAlgebraic_of_mem_adjoinOne_adjoinOne ha hy, h.ratRank_eq, ratRank_adjoinOne_of_isAlgebraic ha]

/-- Proposition 15.1.5(a), `s(l(a)(U)) = s(l(a))` for a state `(l, U)` and `a` algebraic over `l`. -/
theorem IsState.residueTrdeg_adjoinOne_adjoinOne (h : IsState l U) (ha : IsAlgebraic l a) :
    residueTrdeg (adjoinOne (adjoinOne l a) U) = residueTrdeg (adjoinOne l a) := by
  rw [residueTrdeg_eq_of_isAlgebraic adjoinOne_le_adjoinOne_adjoinOne fun _ hy =>
    isAlgebraic_of_mem_adjoinOne_adjoinOne ha hy, h.residueTrdeg_eq,
    residueTrdeg_adjoinOne_of_isAlgebraic ha]

/-- Proposition 15.1.5(b), `(l(a), U)` is a state if `(l, U)` is one, `a` is algebraic over `l`, and `|U| < 1` or `dist(U, l(a)) = 1`. -/
theorem IsState.adjoin_algebraic (h : IsState l U) (ha : IsAlgebraic l a)
    (hU : absVal U < 1 ∨ distance (adjoinOne l a) U = 1) : IsState (adjoinOne l a) U where
  isFunctionFieldIn := isFunctionFieldIn_adjoinOne h.isFunctionFieldIn a
  transcendental := transcendental_adjoinOne h.transcendental ha
  ratRank_eq := h.ratRank_adjoinOne_adjoinOne ha
  residueTrdeg_eq := h.residueTrdeg_adjoinOne_adjoinOne ha
  absVal_lt_or := hU.imp_right fun (hd : distance (adjoinOne l a) U = 1) =>
    ⟨le_antisymm h.absVal_le_one (hd.symm.le.trans distance_le_absVal),
      fun _ hc => hd.symm.le.trans (distance_le hc)⟩

/-- Proposition 15.1.5(c), `(l(a), U - a)` is a state if `(l, U)` is one, `a` is algebraic over `l`, and `|U - a| < 1`. -/
theorem IsState.adjoin_algebraic_sub (h : IsState l U) (ha : IsAlgebraic l a)
    (hUa : absVal (U - a) < 1) : IsState (adjoinOne l a) (U - a) where
  isFunctionFieldIn := isFunctionFieldIn_adjoinOne h.isFunctionFieldIn a
  transcendental := fun h' => transcendental_adjoinOne h.transcendental ha
    (isAlgebraic_of_mem_adjoinOne h' (by rw [adjoinOne_sub_eq mem_adjoinOne_self]; exact mem_adjoinOne_self))
  ratRank_eq := by
    rw [adjoinOne_sub_eq mem_adjoinOne_self]
    exact h.ratRank_adjoinOne_adjoinOne ha
  residueTrdeg_eq := by
    rw [adjoinOne_sub_eq mem_adjoinOne_self]
    exact h.residueTrdeg_adjoinOne_adjoinOne ha
  absVal_lt_or := Or.inl hUa

end AdjoinOne

end Singularity.Monomialization

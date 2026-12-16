/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Level.SupValue

/-!
# Values on the fibre over a point of the base polydisc

This file is part of step F26-8, part (c-ii), of item F26 of the plan for Statement F (issue #1434). It gives the facts about values on fibres that lemma F2 of that part uses. Let `F` be a bounded series in `n` variables and let `a` be a point of the open unit polydisc in the `j` base variables. The restriction `restrictFibreAt w hj a F` of `F` to the fibre over `a` is a series in the fibre variables. Its value at a point `y` of the open unit polydisc is the value of `F` at the point `(a, y)`, and its sup norm is at most the sup norm of `F`. Over a large valued field its sup norm is the supremum of the absolute values of the values of `F` on the fibre over `a`.

## Main definitions

* `Singularity.Model.fibrePoint hj a y`: the point in `n` variables with base coordinates `a` and fibre coordinates `y`.

## Main results

* `Singularity.Model.HasValueAt.restrictFibreAt`: a value of `F` at `(a, y)` is a value of the restriction of `F` to the fibre over `a` at `y`.
* `Singularity.Model.isUnitBounded_restrictFibreAt`: the restriction of a bounded series to a fibre is bounded, with sup norm at most that of the series.
* `Singularity.Model.unitNorm_restrictFibreAt_le_iff`: over a large valued field, the sup norm of the restriction is at most `N` exactly when every value of `F` on the fibre has absolute value at most `N`.

## Proof

The exponents in `n` variables are the sums `J + I` of an exponent `J` in the base variables and an exponent `I` in the fibre variables, and the term of `F` at `(a, y)` of exponent `J + I` is `c_(J+I) a^J y^I`. These terms tend to `0`, since the coefficients are bounded and the coordinates of `(a, y)` have absolute value less than `1`. Over a spherically complete field the sum of such a family is the sum, over `I`, of its sums over the exponents with fibre part `I`, and the sum over `J` with `I` fixed is the value at `a` of the coefficient series of `I` times `y^I`. The bound on the sup norm follows from the bound of a value by the sup norm, and the converse from `Singularity.Polydisc.unitNorm_le_of_forall_hasValueAt`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Model

open Polydisc

section Fibre

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {n j : ℕ}

/-- The point in `n` variables with base coordinates `a` and fibre coordinates `y`: its coordinate `i` is `a_i` for `i < j` and `y_i` for `i ≥ j`. -/
def fibrePoint (_hj : j ≤ n) (a : Fin j → P) (y : FibreIndex n j → P) : Fin n → P :=
  fun i => if h : (i : ℕ) < j then a ⟨i, h⟩ else y ⟨i, not_lt.1 h⟩

variable (hj : j ≤ n)

omit [Field P] in
/-- The base coordinates of `fibrePoint hj a y` are those of `a`. -/
theorem fibrePoint_castLE (a : Fin j → P) (y : FibreIndex n j → P) (m : Fin j) :
    fibrePoint hj a y (Fin.castLE hj m) = a m :=
  dite_eq_left m.2

omit [Field P] in
/-- The fibre coordinates of `fibrePoint hj a y` are those of `y`. -/
theorem fibrePoint_val (a : Fin j → P) (y : FibreIndex n j → P) (i : FibreIndex n j) :
    fibrePoint hj a y i = y i :=
  dite_eq_right (not_lt.2 i.2)

/-- The point with base coordinates and fibre coordinates in the open unit polydisc lies in the open unit polydisc. -/
theorem inOpenUnitPolydisc_fibrePoint {a : Fin j → P} (ha : InOpenUnitPolydisc w a)
    {y : FibreIndex n j → P} (hy : InOpenUnitPolydisc w y) :
    InOpenUnitPolydisc w (fibrePoint hj a y) := fun i => by
  dsimp only [fibrePoint]
  split_ifs
  · exact ha _
  · exact hy _

/-- The exponent `J + I` with base part `J` and fibre part `I` has the entry `J_m` at a base variable `m`. -/
theorem mapDomain_add_mapDomain_castLE (J : Fin j →₀ ℕ) (I : FibreIndex n j →₀ ℕ) (m : Fin j) :
    (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) (Fin.castLE hj m) =
      J m := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective (Fin.castLE_injective hj),
    Finsupp.mapDomain_of_notMem_range, add_zero]
  rintro ⟨i, hi⟩
  have hle := i.2
  rw [hi] at hle
  exact absurd m.2 (not_lt.2 hle)

/-- The exponent `J + I` with base part `J` and fibre part `I` has the entry `I_i` at a fibre variable `i`. -/
theorem mapDomain_add_mapDomain_val (J : Fin j →₀ ℕ) (I : FibreIndex n j →₀ ℕ)
    (i : FibreIndex n j) :
    (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) i.1 = I i := by
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
    Finsupp.mapDomain_of_notMem_range, zero_add]
  rintro ⟨m, hm⟩
  have hle := i.2
  rw [← hm] at hle
  exact absurd m.2 (not_lt.2 hle)

/-- Every exponent in `n` variables is the sum of its base part and its fibre part. -/
theorem mapDomain_comapDomain_add (u : Fin n →₀ ℕ) :
    Finsupp.mapDomain (Fin.castLE hj)
        (Finsupp.comapDomain (Fin.castLE hj) u (Fin.castLE_injective hj).injOn) +
      Finsupp.mapDomain Subtype.val
        (Finsupp.comapDomain (Subtype.val : FibreIndex n j → Fin n) u Subtype.val_injective.injOn) =
      u := by
  ext i
  by_cases h : (i : ℕ) < j
  · have hi : i = Fin.castLE hj ⟨i, h⟩ := rfl
    rw [hi, mapDomain_add_mapDomain_castLE, Finsupp.comapDomain_apply]
  · have hi : i = (⟨i, not_lt.1 h⟩ : FibreIndex n j).1 := rfl
    rw [hi, mapDomain_add_mapDomain_val, Finsupp.comapDomain_apply]

/-- The fibre part of `J + I` is `I`. -/
theorem comapDomain_mapDomain_add (J : Fin j →₀ ℕ) (I : FibreIndex n j →₀ ℕ) :
    Finsupp.comapDomain Subtype.val
        (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I)
        Subtype.val_injective.injOn = I := by
  ext i
  rw [Finsupp.comapDomain_apply, mapDomain_add_mapDomain_val]

/-- The monomial of exponent `J + I` at `(a, y)` is `a^J y^I`. -/
theorem pointMonomial_fibrePoint (a : Fin j → P) (y : FibreIndex n j → P) (J : Fin j →₀ ℕ)
    (I : FibreIndex n j →₀ ℕ) :
    pointMonomial (fibrePoint hj a y)
        (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I) =
      pointMonomial a J * pointMonomial y I := by
  classical
  rw [pointMonomial_add]
  unfold pointMonomial
  rw [Finsupp.prod_mapDomain_index_inj (Fin.castLE_injective hj),
    Finsupp.prod_mapDomain_index_inj Subtype.val_injective]
  simp only [fibrePoint_castLE, fibrePoint_val]

/-- The coefficient series of a bounded series are bounded, with sup norm at most that of the series. -/
theorem IsUnitBounded.frameCoeff {F : MvPowerSeries (Fin n) P} (hF : IsUnitBounded w F)
    (I : FibreIndex n j →₀ ℕ) :
    IsUnitBounded w (Model.frameCoeff hj F I) ∧
      unitNorm w (Model.frameCoeff hj F I) ≤ unitNorm w F := by
  obtain ⟨C, hC⟩ := hF.exists_le
  exact ⟨isUnitBounded_of_le fun J => hC (Finsupp.mapDomain (Fin.castLE hj) J +
    Finsupp.mapDomain Subtype.val I), unitNorm_le_of_forall_le hF.unitNorm_nonneg fun J =>
    hF.valuation_coeff_le (Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I)⟩

/-- **Values on a fibre.** Over a spherically complete field, a value of a bounded series `F` at the point `(a, y)` of the open unit polydisc is the value at `y` of the restriction of `F` to the fibre over `a`. -/
theorem HasValueAt.restrictFibreAt (hsc : IsSphericallyComplete w) {F : MvPowerSeries (Fin n) P}
    (hF : IsUnitBounded w F) {a : Fin j → P} (ha : InOpenUnitPolydisc w a)
    {y : FibreIndex n j → P} (hy : InOpenUnitPolydisc w y) {z : P}
    (h : HasValueAt w (fibrePoint hj a y) F z) :
    HasValueAt w y (restrictFibreAt w hj a F) z := by
  classical
  have hg := tendsToZero_terms hF (inOpenUnitPolydisc_fibrePoint hj ha hy)
  rw [hasValueAt_iff_hasValuedSum] at h ⊢
  refine h.fibres hg (fun u =>
    Finsupp.comapDomain (Subtype.val : FibreIndex n j → Fin n) u Subtype.val_injective.injOn)
    fun I => ?_
  obtain ⟨v, hv⟩ := exists_hasValueAt hsc (IsUnitBounded.frameCoeff hj hF I).1 ha
  have hval : coeff I (Model.restrictFibreAt w hj a F) = v := hv.valueAt_eq
  rw [hval]
  refine HasValuedSum.of_comp
    (e := fun J => Finsupp.mapDomain (Fin.castLE hj) J + Finsupp.mapDomain Subtype.val I)
    ?_ ?_ ?_
  · intro J J' hJ
    ext m
    simpa only [mapDomain_add_mapDomain_castLE] using
      congrArg (fun u : Fin n →₀ ℕ => u (Fin.castLE hj m)) hJ
  · intro u hu
    rw [ite_eq_right]
    intro hI
    refine hu ⟨Finsupp.comapDomain (Fin.castLE hj) u (Fin.castLE_injective hj).injOn, ?_⟩
    rw [← hI]
    exact mapDomain_comapDomain_add hj u
  · refine ((hasValueAt_iff_hasValuedSum.1 hv).mul_right (pointMonomial y I)).congr fun J => ?_
    simp only [Function.comp_apply]
    rw [ite_eq_left (comapDomain_mapDomain_add hj J I), pointMonomial_fibrePoint]
    exact mul_assoc _ _ _

/-- **Sup norms on a fibre.** Over a spherically complete field, the restriction of a bounded series to the fibre over a point of the open unit polydisc is bounded, with sup norm at most that of the series. -/
theorem isUnitBounded_restrictFibreAt (hsc : IsSphericallyComplete w)
    {F : MvPowerSeries (Fin n) P} (hF : IsUnitBounded w F) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) :
    IsUnitBounded w (restrictFibreAt w hj a F) ∧
      unitNorm w (restrictFibreAt w hj a F) ≤ unitNorm w F := by
  have hle : ∀ I, (w (coeff I (restrictFibreAt w hj a F)) : ℝ) ≤ unitNorm w F := fun I => by
    obtain ⟨hb, hn⟩ := IsUnitBounded.frameCoeff hj hF I
    obtain ⟨v, hv⟩ := exists_hasValueAt hsc hb ha
    have hval : coeff I (restrictFibreAt w hj a F) = v := hv.valueAt_eq
    rw [hval]
    exact (hv.valuation_le_unitNorm hb fun i => (ha i).le).trans hn
  exact ⟨isUnitBounded_of_le (C := ⟨unitNorm w F, hF.unitNorm_nonneg⟩) fun I =>
    NNReal.coe_le_coe.1 (hle I), unitNorm_le_of_forall_le hF.unitNorm_nonneg hle⟩

/-- **The sup norm on a fibre is a sup of values.** Over a large valued field, the sup norm of the restriction of a bounded series `F` to the fibre over a point `a` of the open unit polydisc is at most `N` exactly when every value of `F` at a point `(a, y)` of the open unit polydisc has absolute value at most `N`. -/
theorem unitNorm_restrictFibreAt_le_iff {k : Type*} [Field k] [Algebra k P]
    (hP : IsLargeValuedField k w) {F : MvPowerSeries (Fin n) P} (hF : IsUnitBounded w F)
    {a : Fin j → P} (ha : InOpenUnitPolydisc w a) {N : ℝ} :
    unitNorm w (restrictFibreAt w hj a F) ≤ N ↔ ∀ y, InOpenUnitPolydisc w y →
      ∀ z, HasValueAt w (fibrePoint hj a y) F z → (w z : ℝ) ≤ N := by
  have hsc := hP.isSphericallyComplete
  have hb := (isUnitBounded_restrictFibreAt hj hsc hF ha).1
  constructor
  · intro hN y hy z hz
    exact ((HasValueAt.restrictFibreAt hj hsc hF ha hy hz).valuation_le_unitNorm hb
      fun i => (hy i).le).trans hN
  · intro hN
    refine unitNorm_le_of_forall_hasValueAt hP hb fun y hy z' hz' => ?_
    obtain ⟨z, hz⟩ := exists_hasValueAt hsc hF (inOpenUnitPolydisc_fibrePoint hj ha hy)
    rw [← (HasValueAt.restrictFibreAt hj hsc hF ha hy hz).unique hz']
    exact hN y hy z hz

end Fibre

end Model

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.GaussReduce
import Singularity.Flows.Proof.Wound.LeafFactor

/-!
# Composing leaf discs: units, linear coefficients and the first steps

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. A leaf disc (`Singularity.Model.IsLeafDisc`) along an Artin-Schreier
tower is built one step at a time, and the series `A` of the leaf at the top is a composition
`A_0(A_1(...))` of the series of the steps. This file proves the two coefficient facts that such a
composition needs, and the leaf discs of the two steps that do not move the series: the identity
and a unit polydisc automorphism.

## Main results

* `Singularity.Model.exists_unit_coeff_subst`: if the integral series `A` and `B` without constant
  terms each have a coefficient of absolute value `1`, so has `A(B)`.
* `Singularity.Model.coeff_one_subst`: the linear coefficient of `A(B)` is `A_1 B_1`.
* `Singularity.Model.IsLeafDisc.id`: `(U, T)` is a leaf disc of the identity family over `U`.
* `Singularity.Model.IsLeafDisc.of_inverse`: for an integral family `V` fixing `0` with an
  integral inverse `D`, `(D(u), T)` is a leaf disc of `V` over `u`.

## Proof

For the unit coefficient, reduce modulo the maximal ideal of the valuation ring
(`Singularity.LargeField.gaussReduce`): the reduction of `A(B)` is the composition of the
reductions, which are nonzero and without constant terms. Over the residue field, writing the
reduction of `A` as `T^a A'` with `A'(0) ≠ 0`, the composition is `B̄^a A'(B̄)`, a product of
nonzero series. A coefficient with nonzero residue has absolute value `1`. For the linear
coefficient, `B = T B'`, so only the term `A_1 B` of `∑ A_d B^d` contributes at `T`. In both leaf
discs the solution is `θ = f`: a solution `a` of `V(a) = u(f)` is `D(V(a)) = D(u(f))`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc LargeField

section Coefficients

/-- Over a field, substituting a nonzero series without constant term into a nonzero series gives
a nonzero series. -/
theorem powerSeries_subst_ne_zero {k : Type*} [Field k] {f g : PowerSeries k} (hf : f ≠ 0)
    (hg : g ≠ 0) (hg0 : PowerSeries.constantCoeff g = 0) :
    (PowerSeries.subst g f : PowerSeries k) ≠ 0 := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hc := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hg0 (PowerSeries.divXPowOrder f)
  rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f := f), PowerSeries.subst_mul hs,
    PowerSeries.subst_pow hs, PowerSeries.subst_X hs]
  refine mul_ne_zero (pow_ne_zero _ hg) fun h => hf ?_
  rw [show PowerSeries.subst g (PowerSeries.divXPowOrder f) = 0 from h, map_zero,
    Algebra.algebraMap_self, RingHom.id_apply] at hc
  exact PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.1 hc.symm

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0}

/-- **Unit coefficients of a composition.** If the integral series `A` and `B` without constant
terms each have a coefficient of absolute value `1`, then so has `A(B)`. -/
theorem exists_unit_coeff_subst {A B : PowerSeries P}
    (hA : PowerSeries.constantCoeff A = 0 ∧ HasIntegralCoeffs w A)
    (hB : PowerSeries.constantCoeff B = 0 ∧ HasIntegralCoeffs w B)
    (hAu : ∃ e, w (PowerSeries.coeff e A) = 1) (hBu : ∃ e, w (PowerSeries.coeff e B) = 1) :
    ∃ e, w (PowerSeries.coeff e (PowerSeries.subst B A)) = 1 := by
  have hred : ∀ {F : PowerSeries P}, HasIntegralCoeffs w F →
      (∃ e, w (PowerSeries.coeff e F) = 1) → (gaussReduce w F : PowerSeries _) ≠ 0 := by
    intro F hF ⟨e, he⟩ h
    have h' : LargeField.res w (PowerSeries.coeff e F) = 0 := congrArg (PowerSeries.coeff e) h
    exact (LargeField.res_ne_zero_iff (hF (Finsupp.single () e))).2 he h'
  have hB0 : PowerSeries.constantCoeff (gaussReduce w B : PowerSeries _) = 0 := by
    change constantCoeff (gaussReduce w B) = 0
    rw [constantCoeff_gaussReduce]
    exact (congrArg (LargeField.res w) hB.1).trans LargeField.res_zero
  have hsub := gaussReduce_subst (a := fun _ : Unit => B) (fun _ => hB.2) (fun _ => hB.1) hA.2
  have hne : (gaussReduce w (PowerSeries.subst B A) : PowerSeries _) ≠ 0 := by
    change gaussReduce w (subst (fun _ : Unit => B) A) ≠ 0
    rw [hsub.2]
    exact powerSeries_subst_ne_zero (hred hA.2 hAu) (hred hB.2 hBu) hB0
  obtain ⟨n, hn⟩ := not_forall.1 fun h : ∀ n, PowerSeries.coeff n
      (gaussReduce w (PowerSeries.subst B A) : PowerSeries _) = 0 =>
    hne (PowerSeries.ext fun n => by rw [h n, map_zero])
  exact ⟨n, (LargeField.res_ne_zero_iff (hsub.1 (Finsupp.single () n))).1 hn⟩

/-- **Linear coefficient of a composition.** For `B` without constant term, the coefficient of `T`
in `A(B)` is `A_1 B_1`. -/
theorem coeff_one_subst {A B : PowerSeries P} (hB : PowerSeries.constantCoeff B = 0) :
    PowerSeries.coeff 1 (PowerSeries.subst B A) =
      PowerSeries.coeff 1 A * PowerSeries.coeff 1 B := by
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero' hB
  obtain ⟨B', rfl⟩ : PowerSeries.X ∣ B := PowerSeries.X_dvd_iff.2 hB
  rw [PowerSeries.coeff_subst' hs, finsum_eq_single _ 1]
  · rw [pow_one, smul_eq_mul]
  · intro d hd
    rw [mul_pow, PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · obtain rfl : d = 0 := by omega
      simp
    · rw [smul_zero]

end Coefficients

section Steps

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The series `T` has integral coefficients, no constant term, a coefficient of absolute value `1`
and linear coefficient `1`. -/
theorem powerSeries_X_leaf :
    (PowerSeries.constantCoeff (PowerSeries.X : PowerSeries P) = 0 ∧
      HasIntegralCoeffs w (PowerSeries.X : PowerSeries P)) ∧
      (∃ e, w (PowerSeries.coeff e (PowerSeries.X : PowerSeries P)) = 1) ∧
      PowerSeries.coeff 1 (PowerSeries.X : PowerSeries P) ≠ 0 :=
  ⟨⟨PowerSeries.constantCoeff_X, hasIntegralCoeffs_X w ()⟩, ⟨1, by simp⟩, by simp⟩

/-- **The identity leaf.** For integral series `U` without constant terms, `(U, T)` is a leaf disc
of the identity family `X` over `U`, with `θ = f`. -/
theorem IsLeafDisc.id {U : Fin j → PowerSeries P}
    (hU : ∀ m, PowerSeries.constantCoeff (U m) = 0 ∧ HasIntegralCoeffs w (U m)) :
    IsLeafDisc w X U U PowerSeries.X := by
  obtain ⟨hX, hXu, hX1⟩ := powerSeries_X_leaf (w := w)
  refine ⟨hU, hX, hXu, hX1, fun m => ?_, ?_⟩
  · rw [subst_X (hasSubst_of_constantCoeff_zero fun m => (hU m).1), PowerSeries.X_subst]
  · intro Q _ w' i hi m' a f ha hf0 hfi h
    refine ⟨f, hf0, hfi, ?_, fun m => ?_⟩
    · rw [PowerSeries.map_X, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hf0)]
    · rw [← h m, map_X, subst_X (hasSubst_of_constantCoeff_zero fun m => (ha m).1)]

/-- **The automorphism step.** Let `V` be a family without constant terms with an integral inverse
`D` without constant terms, `D(V) = X = V(D)`. For integral series `u` without constant terms,
`(D(u), T)` is a leaf disc of `V` over `u`, with `θ = f`: a solution of `V(a) = u(f)` is
`a = D(V(a)) = D(u(f))`. -/
theorem IsLeafDisc.of_inverse {V D : Fin j → MvPowerSeries (Fin j) P}
    {u : Fin j → PowerSeries P} (hV0 : ∀ m, constantCoeff (V m) = 0)
    (hDi : ∀ m, HasIntegralCoeffs w (D m)) (hD0 : ∀ m, constantCoeff (D m) = 0)
    (hDV : ∀ m, subst D (V m) = X m) (hVD : ∀ m, subst V (D m) = X m)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ HasIntegralCoeffs w (u m)) :
    IsLeafDisc w V u (fun m => subst u (D m)) PowerSeries.X := by
  have hus : HasSubst u := hasSubst_of_constantCoeff_zero fun m => (hu m).1
  have hVs : HasSubst V := hasSubst_of_constantCoeff_zero hV0
  obtain ⟨hX, hXu, hX1⟩ := powerSeries_X_leaf (w := w)
  refine ⟨fun m => ⟨constantCoeff_subst_eq_zero hus (fun m => (hu m).1) (hD0 m),
    (gaussReduce_subst (fun m => (hu m).2) (fun m => (hu m).1) (hDi m)).1⟩, hX, hXu, hX1,
    fun m => ?_, ?_⟩
  · rw [← subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hD0) hus, hDV m, subst_X hus,
      PowerSeries.X_subst]
  intro Q _ w' i hi m' a f ha hf0 hfi h
  have has : HasSubst a := hasSubst_of_constantCoeff_zero fun m => (ha m).1
  have hfs : HasSubst fun _ : Unit => f := (PowerSeries.HasSubst.of_constantCoeff_zero hf0).const
  have hVs' : HasSubst fun b => MvPowerSeries.map i (V b) :=
    hasSubst_of_constantCoeff_zero fun b => by rw [constantCoeff_map, hV0, map_zero]
  have hus' : HasSubst fun b => PowerSeries.map i (u b) :=
    hasSubst_of_constantCoeff_zero fun b => by
      change constantCoeff (MvPowerSeries.map i (u b)) = 0
      rw [constantCoeff_map]
      exact (congrArg i (hu b).1).trans (map_zero i)
  refine ⟨f, hf0, hfi, ?_, fun m => ?_⟩
  · rw [PowerSeries.map_X, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hf0)]
  calc a m = subst a (MvPowerSeries.map i (subst V (D m))) := by
        rw [hVD, map_X, subst_X has]
    _ = subst (fun b => subst a (MvPowerSeries.map i (V b))) (MvPowerSeries.map i (D m)) := by
        rw [map_subst hVs, subst_comp_subst_apply hVs' has]
    _ = subst (fun b => PowerSeries.subst f (PowerSeries.map i (u b)))
          (MvPowerSeries.map i (D m)) := by simp only [h]
    _ = PowerSeries.subst f (subst (fun b => PowerSeries.map i (u b))
          (MvPowerSeries.map i (D m))) := (subst_comp_subst_apply hus' hfs _).symm
    _ = PowerSeries.subst f (PowerSeries.map i (subst u (D m))) :=
        congrArg (PowerSeries.subst f) (map_subst hus (D m)).symm

end Steps

end Model

end Singularity

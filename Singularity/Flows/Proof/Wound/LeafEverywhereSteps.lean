/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafEverywhere
import Singularity.Flows.Proof.Wound.LeafSteps
import Singularity.Flows.Proof.Wound.RecentreChain

/-!
# Leaves at every point along the steps of a tower

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. The leaf discs of the quotient coordinates are built along the tower one
step at a time, keeping a leaf at every point of the open unit disc
(`Singularity.Model.IsLeafEverywhere`). This file shows that each kind of step keeps it.

## Main results

* `Singularity.Model.IsLeafEverywhere.id`: the identity leaf `(U, T)` of the variables over `U`.
* `Singularity.Model.IsLeafEverywhere.trans`: leaves at every point compose along a substitution
  `Z(S)`.
* `Singularity.Model.IsLeafEverywhere.of_inverse`: an automorphism `V` with inverse `D` has the
  leaf `(D(u), T)` over `u` at every point.
* `Singularity.Model.IsLeafEverywhere.of_artinSchreierLeafAt`: an Artin-Schreier step has a leaf at
  every point when its equation has an Artin-Schreier leaf at every point.

## Proof

At a point `c` each statement is the statement for leaf discs, applied to the translates at the
point. The chain rules for recentring and translating (`recentreTail_subst`,
`recentreTail_powerSeriesSubst`, `shiftTail_subst`) move the translate through each substitution,
and the values at `c` are computed with `valueAt_subst`. The translates of the variables are the
variables, the recentred series of `T` is `T`, and in characteristic `p` the translates of an
Artin-Schreier substitution are the substitution itself.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc

section Steps

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- The translates of the variables at any point are the variables. -/
theorem shiftTail_X (x : Fin j → P) : shiftTail w x (fun m => X m) = fun m => X m := by
  classical
  funext m
  rw [shiftTail, comp_X_apply, pointShift, valueAt_X, add_sub_cancel_right]

/-- The recentred series of `T` at any point is `T`. -/
theorem recentreTail_X (c : P) :
    recentreTail w c (PowerSeries.X : PowerSeries P) = PowerSeries.X := by
  have h : ∀ m, PowerSeries.coeff m (recentre w c PowerSeries.X) =
      if m = 0 then c else if m = 1 then 1 else 0 := fun m => by
    have hs := hasValuedSum_of_support_subset (w := w)
      (g := fun l : ℕ => ((l + m).choose m : P) * PowerSeries.coeff (l + m) PowerSeries.X * c ^ l)
      {1 - m} fun l hl => by
        simp [PowerSeries.coeff_X, show l + m ≠ 1 by simp at hl; omega]
    rw [recentre, PowerSeries.coeff_mk, hs.valuedSum_eq, Finset.sum_singleton]
    rcases m with _ | _ | m
    · simp [PowerSeries.coeff_X]
    · simp [PowerSeries.coeff_X]
    · rw [show 1 - (m + 1 + 1) + (m + 1 + 1) = m + 2 by omega]
      simp [PowerSeries.coeff_X]
  refine PowerSeries.ext fun m => ?_
  rw [recentreTail, map_sub, PowerSeries.coeff_C, h,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h, PowerSeries.coeff_X]
  rcases m with _ | _ | m <;> simp

/-- `T` is integral without constant term. -/
theorem X_integral : PowerSeries.constantCoeff (PowerSeries.X : PowerSeries P) = 0 ∧
    HasIntegralCoeffs w (PowerSeries.X : PowerSeries P) :=
  ⟨PowerSeries.constantCoeff_X, hasIntegralCoeffs_X w ()⟩

/-- **The identity leaf at every point.** For `U` integral without constant terms, `(U, T)` is a
leaf of the variables over `U` at every point. -/
theorem IsLeafEverywhere.id (hsc : IsSphericallyComplete w) {U : Fin j → PowerSeries P}
    (hU : ∀ m, PowerSeries.constantCoeff (U m) = 0 ∧ HasIntegralCoeffs w (U m)) :
    IsLeafEverywhere w X U U PowerSeries.X := by
  refine ⟨hU, X_integral, fun c hc => ?_⟩
  have hX : valueAt w (fun _ : Unit => c) (PowerSeries.X : PowerSeries P) = c := valueAt_X w _ ()
  rw [shiftTail_X, hX, recentreTail_X]
  exact IsLeafDisc.id fun m =>
    ⟨constantCoeff_recentreTail c (U m), hasIntegralCoeffs_recentreTail hsc (hU m).2 hc⟩

variable {p : ℕ} [Fact p.Prime] [CharP P p] [PerfectRing P p]

include p

/-- In characteristic `p` the translates of an Artin-Schreier substitution at any point of the
open unit polydisc are the substitution. -/
theorem shiftTail_artinSchreierSubst (hsc : IsSphericallyComplete w) {x : Fin j → P}
    (hx : InOpenUnitPolydisc w x) (a : Fin j) {π : P} (hπ : w π ≤ 1) :
    shiftTail w x (artinSchreierSubst p a π) = artinSchreierSubst p a π := by
  funext m
  set g : Fin j → unitBoundedSubring (Fin j) w := fun m =>
    ⟨artinSchreierSubst p a π m, (hasIntegralCoeffs_artinSchreierSubst a hπ m).isUnitBounded⟩
  refine (shiftTail_eq_translateFamily (p := p) hsc hx g m).trans ?_
  rw [translateFamily_artinSchreierSubst _ a π g (fun _ => rfl) m]
  congr 1
  exact valueAt_C x π

/-- **Composing leaves at every point.** If `(u, A)` is a leaf of `Z` over `U` and `(v, B)` is a
leaf of `S` over `u` at every point, with `S` integral without constant terms and `Z` integral,
then `(v, A(B))` is a leaf of `Z(S)` over `U` at every point. -/
theorem IsLeafEverywhere.trans (hsc : IsSphericallyComplete w)
    {Z S : Fin j → MvPowerSeries (Fin j) P} {U u v : Fin j → PowerSeries P} {A B : PowerSeries P}
    (hZ : IsLeafEverywhere w Z U u A) (hS : IsLeafEverywhere w S u v B)
    (hSi : ∀ m, HasIntegralCoeffs w (S m) ∧ constantCoeff (S m) = 0)
    (hZi : ∀ m, HasIntegralCoeffs w (Z m)) :
    IsLeafEverywhere w (fun m => subst S (Z m)) U v (PowerSeries.subst B A) := by
  have hv := hS.u_integral
  have hB := hS.A_integral
  have hu := hZ.u_integral
  have hA := hZ.A_integral
  have hSu := (hS.leafDisc (fun m => (hSi m).2) fun m => (hu m).1).subst_eq
  refine ⟨hv, ⟨PowerSeries.constantCoeff_subst_eq_zero hB.1 A hA.1,
    hasIntegralCoeffs_subst (fun _ => ⟨hB.2, hB.1⟩) hA.2⟩, fun c hc => ?_⟩
  have hc' : InOpenUnitPolydisc w fun _ : Unit => c := fun _ => hc
  have hx := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (fun i => (hv i).2)
    (fun i => (hv i).1) hc'
  have hb := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (r := fun _ : Unit => B)
    (fun _ => hB.2) (fun _ => hB.1) hc' ()
  have hval : (fun i => valueAt w (fun i => valueAt w (fun _ : Unit => c) (v i)) (S i)) =
      fun i => valueAt w (fun _ : Unit => valueAt w (fun _ : Unit => c) B) (u i) :=
    funext fun i => by
      rw [← valueAt_subst hsc (fun i => (hv i).2) (fun i => (hv i).1) (hSi i).1.isUnitBounded hc',
        hSu i]
      exact valueAt_subst hsc (r := fun _ : Unit => B) (fun _ => hB.2) (fun _ => hB.1)
        (hu i).2.isUnitBounded hc'
  have hsh : shiftTail w (fun i => valueAt w (fun _ : Unit => c) (v i)) (fun m => subst S (Z m)) =
      fun m => subst (shiftTail w (fun i => valueAt w (fun _ : Unit => c) (v i)) S)
        (shiftTail w (fun i => valueAt w (fun _ : Unit => valueAt w (fun _ : Unit => c) B) (u i))
          Z m) := funext fun m => by
    rw [shiftTail_subst (p := p) hsc hx hSi (fun m => (hZi m).isUnitBounded) m, hval]
  have hAv : valueAt w (fun _ : Unit => c) (PowerSeries.subst B A) =
      valueAt w (fun _ : Unit => valueAt w (fun _ : Unit => c) B) A :=
    valueAt_subst hsc (r := fun _ : Unit => B) (fun _ => hB.2) (fun _ => hB.1) hA.2.isUnitBounded
      hc'
  rw [hsh, hAv, recentreTail_powerSeriesSubst (p := p) hsc ⟨hB.2, hB.1⟩ hA.2 hc]
  exact (hZ.leaf _ hb).trans (hS.leaf c hc) fun m =>
    ⟨hasIntegralCoeffs_shiftTail hsc hx (hSi m).1,
      constantCoeff_shiftTail hsc hx (hSi m).1.isUnitBounded⟩

/-- **An automorphism step at every point.** For `V` integral without constant terms with an
integral inverse `D` without constant terms, and `u` integral without constant terms, `(D(u), T)`
is a leaf of `V` over `u` at every point. -/
theorem IsLeafEverywhere.of_inverse (hsc : IsSphericallyComplete w)
    {V D : Fin j → MvPowerSeries (Fin j) P} {u : Fin j → PowerSeries P}
    (hVi : ∀ m, HasIntegralCoeffs w (V m)) (hV0 : ∀ m, constantCoeff (V m) = 0)
    (hDi : ∀ m, HasIntegralCoeffs w (D m)) (hD0 : ∀ m, constantCoeff (D m) = 0)
    (hDV : ∀ m, subst D (V m) = X m) (hVD : ∀ m, subst V (D m) = X m)
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ HasIntegralCoeffs w (u m)) :
    IsLeafEverywhere w V u (fun m => subst u (D m)) PowerSeries.X := by
  have hus : HasSubst u := hasSubst_of_constantCoeff_zero fun i => (hu i).1
  refine ⟨fun m => ⟨constantCoeff_subst_eq_zero hus (fun i => (hu i).1) (hD0 m),
    hasIntegralCoeffs_subst (fun i => ⟨(hu i).2, (hu i).1⟩) (hDi m)⟩, X_integral, fun c hc => ?_⟩
  have hc' : InOpenUnitPolydisc w fun _ : Unit => c := fun _ => hc
  set y := fun i => valueAt w (fun _ : Unit => c) (u i)
  have hy : InOpenUnitPolydisc w y :=
    inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (fun i => (hu i).2) (fun i => (hu i).1) hc'
  have hx : InOpenUnitPolydisc w fun i => valueAt w y (D i) :=
    inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hDi hD0 hy
  have hxy : (fun m => valueAt w (fun _ : Unit => c) (subst u (D m))) =
      fun i => valueAt w y (D i) := funext fun m =>
    valueAt_subst hsc (fun i => (hu i).2) (fun i => (hu i).1) (hDi m).isUnitBounded hc'
  have hVy : (fun i => valueAt w (fun i => valueAt w y (D i)) (V i)) = y := funext fun i => by
    rw [← valueAt_subst hsc hDi hD0 (hVi i).isUnitBounded hy, hDV i, valueAt_X]
  have hDV' : ∀ m, subst (shiftTail w y D) (shiftTail w (fun i => valueAt w y (D i)) V m) = X m :=
    fun m => by
      rw [← shiftTail_subst (p := p) hsc hy (fun i => ⟨hDi i, hD0 i⟩)
        (fun m => (hVi m).isUnitBounded) m, funext hDV, shiftTail_X]
  have hVD' : ∀ m, subst (shiftTail w (fun i => valueAt w y (D i)) V) (shiftTail w y D m) = X m :=
    fun m => by
      have h := shiftTail_subst (p := p) hsc hx (fun i => ⟨hVi i, hV0 i⟩)
        (fun m => (hDi m).isUnitBounded) m
      rw [hVy, funext hVD, shiftTail_X] at h
      exact h.symm
  have hX : valueAt w (fun _ : Unit => c) (PowerSeries.X : PowerSeries P) = c := valueAt_X w _ ()
  have hrec : (fun m => recentreTail w c (subst u (D m))) =
      fun m => subst (fun i => recentreTail w c (u i)) (shiftTail w y D m) :=
    funext (recentreTail_subst (p := p) hsc (fun i => ⟨(hu i).2, (hu i).1⟩) hDi hc)
  rw [hxy, hX, recentreTail_X, hrec]
  exact IsLeafDisc.of_inverse (fun m => constantCoeff_shiftTail hsc hx (hVi m).isUnitBounded)
    (fun m => hasIntegralCoeffs_shiftTail hsc hy (hDi m))
    (fun m => constantCoeff_shiftTail hsc hy (hDi m).isUnitBounded) hDV' hVD' fun m =>
      ⟨constantCoeff_recentreTail c (u m), hasIntegralCoeffs_recentreTail hsc (hu m).2 hc⟩

/-- **An Artin-Schreier step at every point.** If the equation of the step on the coordinate `a`
has an Artin-Schreier leaf `(e, y)` at every point, then `(u(e)` with `y` in place `a`, `e)` is a
leaf of the step over `u` at every point. -/
theorem IsLeafEverywhere.of_artinSchreierLeafAt (hsc : IsSphericallyComplete w) {π : P}
    (hπ : π ≠ 0) (hπ1 : w π ≤ 1) {a : Fin j} {u : Fin j → PowerSeries P} {e y : PowerSeries P}
    (hu : ∀ m, PowerSeries.constantCoeff (u m) = 0 ∧ HasIntegralCoeffs w (u m))
    (he : PowerSeries.constantCoeff e = 0 ∧ HasIntegralCoeffs w e)
    (hy : PowerSeries.constantCoeff y = 0 ∧ HasIntegralCoeffs w y)
    (h : ∀ c, w c < 1 → IsArtinSchreierLeafAt w p π (u a) e y c) :
    IsLeafEverywhere w (artinSchreierSubst p a π) u
      (Function.update (fun m => PowerSeries.subst e (u m)) a y) e := by
  have hv : ∀ m, PowerSeries.constantCoeff
      (Function.update (fun m => PowerSeries.subst e (u m)) a y m) = 0 ∧
      HasIntegralCoeffs w (Function.update (fun m => PowerSeries.subst e (u m)) a y m) :=
    fun m => by
      rw [Function.update_apply]
      split_ifs
      · exact hy
      · exact ⟨PowerSeries.constantCoeff_subst_eq_zero he.1 _ (hu m).1,
          hasIntegralCoeffs_subst (fun _ => ⟨he.2, he.1⟩) (hu m).2⟩
  refine ⟨hv, he, fun c hc => ?_⟩
  have hc' : InOpenUnitPolydisc w fun _ : Unit => c := fun _ => hc
  have hx := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (fun i => (hv i).2)
    (fun i => (hv i).1) hc'
  have hb := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (r := fun _ : Unit => e)
    (fun _ => he.2) (fun _ => he.1) hc' ()
  have hrec : (fun m => recentreTail w c
      (Function.update (fun m => PowerSeries.subst e (u m)) a y m)) =
      Function.update (fun m => PowerSeries.subst (recentreTail w c e)
        (recentreTail w (valueAt w (fun _ : Unit => c) e) (u m))) a (recentreTail w c y) :=
    funext fun m => by
      rw [Function.update_apply, Function.update_apply]
      split_ifs
      · rfl
      · exact recentreTail_powerSeriesSubst (p := p) hsc ⟨he.2, he.1⟩ (hu m).2 hc
  have hAS := h c hc
  rw [IsArtinSchreierLeafAt, constantCoeff_recentre hsc he.2 hc] at hAS
  rw [shiftTail_artinSchreierSubst hsc hx a hπ1, hrec]
  exact IsLeafDisc.of_artinSchreierLeaf (Fact.out : p.Prime).two_le hπ
    (fun m => ⟨constantCoeff_recentreTail _ (u m), hasIntegralCoeffs_recentreTail hsc (hu m).2 hb⟩)
    hAS

end Steps

end Model

end Singularity

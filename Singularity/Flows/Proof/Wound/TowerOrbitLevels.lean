/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.ArtinSchreierDivision
import Singularity.Flows.Proof.Level.Isometric.BaseDescentRel
import Singularity.Flows.Proof.Level.OrderPDescent
import Singularity.Flows.Proof.Wound.TowerOrbitPairs

/-!
# Translation pairs and the levels of the flat tower

Part of item F41 of the plan for Statement F (issue #1434). This file proves the steps TOP and L
of the input `Singularity.Model.TowerFiniteOrbits` of `Proof/Wound/LeafTower.lean`, for the
translation pairs `(g, c)` of `Proof/Wound/TowerOrbitPairs.lean`, whose pullback sends `f` to
`g⁻¹(f(X + c))`.

## Main results

* `Singularity.Polydisc.pairPullback_subst`: if the pullback of each `Z_m` is a series `t_m(Z)`,
  the pullback of a series `h(Z)` is the series `(t ∘ g⁻¹(h))(Z)`.
* `Singularity.Polydisc.hasIntegralCoeffs_of_pairPullback_eq_subst`: such a family `t` is
  integral with small constant terms, when `Z` is the composite of an admissible tower.
* `Singularity.Polydisc.exists_isUnitPolydiscAutomorphism_of_pairPullback`: (L) if the pullbacks
  by a pair and by its inverse both send each `Z_m` to a series in `Z`, the translation by `c`
  descends through `Z` to a unit polydisc automorphism, the level clause of
  `Singularity.Polydisc.PreservesTower`.
* `Singularity.Model.LevelData.exists_pairPullback_eq_subst`: (TOP) for flat level data, a pair
  whose pullback fixes the base map sends each quotient coordinate to a series in the quotient
  coordinates.

## Proof

For `pairPullback_subst`, composition is associative and commutes with the isometric
automorphism `g⁻¹`, and agrees with substitution into families without constant terms.

For (L), write `x = (g, c)` and `x'` for the inverse pair, with `x*(Z_m) = t_m(Z)` and
`x'*(Z_m) = s_m(Z)`. Substitution into `Z` keeps sup norms, so `t` is integral, and its constant
terms are `g⁻¹(Z_m(c))`, which are small. Then `Z_m = x'*(x*(Z_m)) = (s ∘ g(t_m))(Z)`, so
`s ∘ g(t) = X` by the injectivity of substitution into `Z`. The determinants of the linear parts
of `s` and `g(t)` are integral with product of absolute value `1`, so both have absolute value
`1`. Finally `Z_m(X + c) = g(t_m(Z)) = g(t_m)(g(Z))`.

For (TOP), let `y` and `y'` be points of the open unit polydisc with `W(y) = W(y')`. Since the
quotient coordinates are flat, `y` and `y'` have the same base value `b`. The pullback fixes `b`,
so `b(g(y) + c) = g(b(y))`, and the points `g(y) + c` and `g(y') + c` have the same base value
too, so the same value under `W`. Hence the pullback of `W_m` takes the same value at `y` and `y'`,
and a bounded series constant on the fibres of the Artin-Schreier tower `W` is a series in `W`
(`Singularity.Polydisc.IsArtinSchreierTower.exists_eq_subst`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

variable (hsc : IsSphericallyComplete w)
include hsc

/-- **Pullbacks of series in a family.** If the pullback by `(g, c)` of each member `Z_m` of an
integral family without constant terms is a series `t_m(Z)` with `t` integral with small constant
terms, then the pullback of every bounded series `h(Z)` is the series `(t ∘ g⁻¹(h))(Z)`. -/
theorem pairPullback_subst {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) {Z t : Fin j → MvPowerSeries (Fin j) P}
    (hZ : ∀ m, HasIntegralCoeffs w (Z m)) (hZ0 : ∀ m, constantCoeff (Z m) = 0)
    (ht : ∀ m, HasIntegralCoeffs w (t m)) (ht0 : ∀ m, w (constantCoeff (t m)) < 1)
    (hZt : ∀ m, pairPullback w g c (Z m) = subst Z (t m)) {h : MvPowerSeries (Fin j) P}
    (hh : IsUnitBounded w h) :
    pairPullback w g c (subst Z h) =
      subst Z (comp w t (MvPowerSeries.map (g.symm : P →+* P) h)) := by
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hps := isUnitPolydiscAutomorphism_pointShift hc
  have hZ0' : ∀ m, w (constantCoeff (Z m)) < 1 := fun m => by
    rw [hZ0 m, map_zero]
    exact zero_lt_one
  have hmb : IsUnitBounded w (MvPowerSeries.map (g.symm : P →+* P) h) := by
    obtain ⟨C, hC⟩ := hh.exists_le
    exact isUnitBounded_of_le fun u => by
      rw [coeff_map, RingEquiv.coe_toRingHom, hgs]
      exact hC u
  have hmm : ∀ f : MvPowerSeries (Fin j) P,
      MvPowerSeries.map (g.symm : P →+* P) (MvPowerSeries.map (g : P →+* P) f) = f := fun f => by
    ext u
    simp
  have hfam : compFamily w (pointShift c) Z =
      fun m => MvPowerSeries.map (g : P →+* P) (comp w Z (t m)) := funext fun m => by
    show comp w (pointShift c) (Z m) = _
    rw [comp_eq_subst hZ0]
    exact (pairPullback_eq_iff g c _ _).1 (hZt m)
  simp only [pairPullback]
  rw [← comp_eq_subst hZ0 h, ← comp_compFamily hsc hps.1 hps.2.1 hZ hZ0' hh, hfam,
    ← comp_eq_subst hZ0 (comp w t _), comp_map (g.symm : P →+* P) hgs hsc]
  simp only [hmm]
  exact comp_compFamily hsc hZ hZ0' ht ht0 hmb

/-- **Integrality of the descended family.** Let `Z` be the composite of an admissible tower. If
the pullback by `(g, c)` of each `Z_m` is a series `u_m(Z)` with `u_m` bounded, then `u` has
integral coefficients and constant terms of absolute value `< 1`. -/
theorem hasIntegralCoeffs_of_pairPullback_eq_subst [Fact p.Prime] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) {u : Fin j → MvPowerSeries (Fin j) P}
    (hu : ∀ m, IsUnitBounded w (u m))
    (hZu : ∀ m, pairPullback w g c (towerSubst p l m) = subst (towerSubst p l) (u m)) :
    (∀ m, HasIntegralCoeffs w (u m)) ∧ ∀ m, w (constantCoeff (u m)) < 1 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hZ := hasIntegralCoeffs_towerSubst hp hl
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hps := isUnitPolydiscAutomorphism_pointShift hc
  have h0 : InOpenUnitPolydisc w (0 : Fin j → P) := fun i => by
    show w 0 < 1
    rw [map_zero]
    exact zero_lt_one
  refine ⟨fun m v => ?_, fun m => ?_⟩
  · have hpi : HasIntegralCoeffs w (pairPullback w g c (towerSubst p l m)) := fun v => by
      simp only [pairPullback]
      rw [coeff_map, RingEquiv.coe_toRingHom, hgs]
      exact HasIntegralCoeffs.comp hps.1 (hZ m).1 v
    have h1 : unitNorm w (pairPullback w g c (towerSubst p l m)) ≤ 1 :=
      unitNorm_le_of_forall zero_le_one fun v => by exact_mod_cast hpi v
    rw [hZu m, unitNorm_subst_towerSubst (p := p) hl (hu m)] at h1
    exact_mod_cast ((hu m).coeff_le v).trans h1
  · have hv := valueAt_pairPullback hsc hg hc (hZ m).1.isUnitBounded h0
    rw [hZu m, Model.valueAt_subst hsc (fun i => (hZ i).1) (fun i => (hZ i).2) (hu m) h0] at hv
    have hz0 : (fun i => valueAt w (0 : Fin j → P) (towerSubst p l i)) = 0 := funext fun i => by
      rw [(hasValueAt_zero _).valueAt_eq, (hZ i).2]
      rfl
    rw [hz0, (hasValueAt_zero _).valueAt_eq] at hv
    simp only [Pi.zero_apply, map_zero, zero_add] at hv
    rw [hv, hgs]
    obtain ⟨r, hr1, hr⟩ := hc.exists_le
    exact ((hZ m).1.hasValueAt_valueAt hsc hc).valuation_le_of_constantCoeff_eq_zero (hZ m).1
      (hZ m).2 hr1.le hr |>.trans_lt hr1

/-- **(L) The level clause.** Let `Z` be the composite of an admissible tower, and `(g, c)` a
translation pair. If the pullbacks by `(g, c)` and by its inverse pair send each `Z_m` to a series
in `Z`, there is a unit polydisc automorphism `τ'` with `Z_m(X + c) = τ'_m(g(Z))`. -/
theorem exists_isUnitPolydiscAutomorphism_of_pairPullback [Fact p.Prime]
    {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l) {g : P ≃+* P}
    (hg : ∀ x, w (g x) = w x) {c : Fin j → P} (hc : InOpenUnitPolydisc w c)
    {t s : Fin j → MvPowerSeries (Fin j) P} (ht : ∀ m, IsUnitBounded w (t m))
    (hs : ∀ m, IsUnitBounded w (s m))
    (hZt : ∀ m, pairPullback w g c (towerSubst p l m) = subst (towerSubst p l) (t m))
    (hZs : ∀ m, pairPullback w g.symm (fun i => -g.symm (c i)) (towerSubst p l m) =
      subst (towerSubst p l) (s m)) :
    ∃ τ', IsUnitPolydiscAutomorphism w τ' ∧ ∀ m, comp w (pointShift c) (towerSubst p l m) =
      comp w (fun a => MvPowerSeries.map (g : P →+* P) (towerSubst p l a)) (τ' m) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hZ := hasIntegralCoeffs_towerSubst hp hl
  have hZs' : HasSubst (towerSubst p l) := hasSubst_towerSubst hp hl
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hc' : InOpenUnitPolydisc w fun i => -g.symm (c i) := fun i => by
    show w (-g.symm (c i)) < 1
    rw [Valuation.map_neg, hgs]
    exact hc i
  obtain ⟨hti, ht0⟩ := hasIntegralCoeffs_of_pairPullback_eq_subst hsc hl hg hc ht hZt
  obtain ⟨hsi, hs0⟩ := hasIntegralCoeffs_of_pairPullback_eq_subst hsc hl hgs hc' hs hZs
  -- the family `g(t)`
  have hτi : ∀ m, HasIntegralCoeffs w (MvPowerSeries.map (g : P →+* P) (t m)) := fun m v => by
    rw [coeff_map, RingEquiv.coe_toRingHom, hg]
    exact hti m v
  -- `s ∘ g(t) = X`
  have hcomp : compFamily w s (fun m => MvPowerSeries.map (g : P →+* P) (t m)) =
      fun m => X m := funext fun m => by
    have h := pairPullback_symm_pairPullback hsc hg hc (hZ m).1.isUnitBounded
    rw [hZt m, pairPullback_subst hsc hgs hc' (fun i => (hZ i).1) (fun i => (hZ i).2) hsi hs0
      hZs (ht m), RingEquiv.symm_symm] at h
    show comp w s (MvPowerSeries.map (g : P →+* P) (t m)) = X m
    have hb : IsUnitBounded w (comp w s (MvPowerSeries.map (g : P →+* P) (t m)) - X m) :=
      (unitBounded (Fin j) w).sub_mem ((hτi m).isUnitBounded.comp hsi)
        (hasIntegralCoeffs_X w m).isUnitBounded
    have hn : unitNorm w (comp w s (MvPowerSeries.map (g : P →+* P) (t m)) - X m) = 0 := by
      rw [← unitNorm_subst_towerSubst (p := p) hl hb, subst_sub hZs', h, subst_X hZs', sub_self]
      exact le_antisymm (unitNorm_le_of_forall le_rfl fun v => by simp) (unitNorm_nonneg _)
    refine sub_eq_zero.1 (MvPowerSeries.ext fun v => ?_)
    have hv := hb.coeff_le v
    rw [hn] at hv
    rw [map_zero]
    exact (Valuation.zero_iff w).1 (by exact_mod_cast le_antisymm hv (NNReal.coe_nonneg _))
  -- the linear part of `g(t)` has determinant of absolute value `1`
  have hX := isUnitPolydiscAutomorphism_X (w := w) (j := j)
  have h1 : w (Matrix.of fun a b => coeff (Finsupp.single b 1)
      (compFamily w s (fun m => MvPowerSeries.map (g : P →+* P) (t m)) a)).det = 1 := by
    rw [hcomp]
    exact hX.2.2
  have hprod : w ((Matrix.of fun a b => coeff (Finsupp.single b 1)
      (MvPowerSeries.map (g : P →+* P) (t a))).det *
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (s a)).det) = 1 := by
    refine (Valuation.map_eq_of_sub_lt w ?_).trans h1
    rw [Valuation.map_sub_swap, h1]
    exact valuation_det_linear_compFamily_sub_lt hsc hsi hs0 hτi
  have hd1 := LineFlows.valuation_det_le_one w (A := Matrix.of fun a b =>
    coeff (Finsupp.single b 1) (MvPowerSeries.map (g : P →+* P) (t a))) fun l k => hτi l _
  have hds := LineFlows.valuation_det_le_one w (A := Matrix.of fun a b =>
    coeff (Finsupp.single b 1) (s a)) fun l k => hsi l _
  refine ⟨fun m => MvPowerSeries.map (g : P →+* P) (t m),
    ⟨fun m v => hτi m v, fun m => ?_, le_antisymm hd1 ?_⟩, fun m => ?_⟩
  · rw [constantCoeff_map, RingEquiv.coe_toRingHom, hg]
    exact ht0 m
  · rw [map_mul] at hprod
    calc (1 : ℝ≥0) = _ := hprod.symm
      _ ≤ _ * 1 := mul_le_mul le_rfl hds zero_le zero_le
      _ = _ := mul_one _
  · rw [(pairPullback_eq_iff g c _ _).1 (hZt m), ← comp_eq_subst (fun i => (hZ i).2),
      comp_map (g : P →+* P) hg hsc]

end Polydisc

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n}

namespace LevelData

variable (Y : LevelData p w η t j hj .flat)

/-- **(TOP) The top level.** For flat level data, the pullback by a translation pair `(g, c)` that
fixes the base map sends each quotient coordinate `W_m` to a series `t_m(W)` with `t_m` bounded. -/
theorem exists_pairPullback_eq_subst [Fact p.Prime] [CharP P p] {g : P ≃+* P}
    (hg : ∀ x, w (g x) = w x) {c : Fin j → P} (hc : InOpenUnitPolydisc w c)
    (hb : ∀ m, pairPullback w g c (Y.S.baseMap hj m) = Y.S.baseMap hj m) (m : Fin j) :
    ∃ t, IsUnitBounded w t ∧ pairPullback w g c (Y.W m) = subst Y.W t := by
  have hP := Y.T.isLarge
  have hsc := hP.isSphericallyComplete
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨r, hr⟩ := Y.isQuotientCoordinates.exists_isArtinSchreierTower
  have hWi := hr.hasIntegralCoeffs hp
  have hsep := Y.isQuotientCoordinates.separates
  have hbb : ∀ i, IsUnitBounded w (Y.S.baseMap hj i) := fun i =>
    Y.S.isUnitBounded_baseMap hj i
  -- the point `g(y) + c`
  have hgy : ∀ y : Fin j → P, InOpenUnitPolydisc w y →
      InOpenUnitPolydisc w fun i => g (y i) + c i := fun y hy i => by
    show w (g (y i) + c i) < 1
    exact (w.map_add _ _).trans_lt (max_lt (by rw [hg]; exact hy i) (hc i))
  -- the base value at `g(y) + c` is `g` of the base value at `y`
  have hbv : ∀ y : Fin j → P, InOpenUnitPolydisc w y → ∀ i,
      valueAt w (fun i => g (y i) + c i) (Y.S.baseMap hj i) =
        g (valueAt w y (Y.S.baseMap hj i)) := fun y hy i => by
    have h := valueAt_pairPullback hsc hg hc (hbb i) hy
    rw [hb i] at h
    rw [h, RingEquiv.apply_symm_apply]
  have hpb : IsUnitBounded w (pairPullback w g c (Y.W m)) := by
    have hps := isUnitPolydiscAutomorphism_pointShift hc
    have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
    refine isUnitBounded_of_le (C := 1) fun v => ?_
    simp only [pairPullback]
    rw [coeff_map, RingEquiv.coe_toRingHom, hgs]
    exact HasIntegralCoeffs.comp hps.1 (hWi m) v
  obtain ⟨h, hh, -, hfh⟩ := hr.exists_eq_subst hP hpb fun y y' v hy hy' hv hv' z hz => by
    have hW : ∀ i, valueAt w y (Y.W i) = valueAt w y' (Y.W i) := fun i =>
      (hv i).valueAt_eq.trans (hv' i).valueAt_eq.symm
    have h1 := (hsep y y' hy hy').1 hW
    unfold PowerSeriesModel.QuotientRel PowerSeriesModel.SameBaseValue at h1
    obtain ⟨-, -, hyb⟩ := h1
    have hrel : Y.S.QuotientRel hj .flat (fun i => g (y i) + c i) (fun i => g (y' i) + c i) := by
      unfold PowerSeriesModel.QuotientRel PowerSeriesModel.SameBaseValue
      exact ⟨hgy y hy, hgy y' hy', fun i => by rw [hbv y hy, hbv y' hy', hyb i]⟩
    have hW' := (hsep _ _ (hgy y hy) (hgy y' hy')).2 hrel
    have he : valueAt w y (pairPullback w g c (Y.W m)) =
        valueAt w y' (pairPullback w g c (Y.W m)) := by
      rw [valueAt_pairPullback hsc hg hc (hWi m).isUnitBounded hy,
        valueAt_pairPullback hsc hg hc (hWi m).isUnitBounded hy', hW' m]
    obtain ⟨z', hz'⟩ := exists_hasValueAt hsc hpb hy'
    rwa [← hz.valueAt_eq, he, hz'.valueAt_eq]
  exact ⟨h, hh, hfh⟩

end LevelData

end Model

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.CompMul
import Singularity.Flows.Proof.Level.OrderPOperator
import Singularity.Flows.Proof.Wound.TowerOrbitFields
import Singularity.Flows.Proof.Wound.TowerOrbitLevels

/-!
# Finite orbits of the flat tower

Part of item F41 of the plan for Statement F (issue #1434). This file proves the input
`Singularity.Model.TowerFiniteOrbits` of `Proof/Wound/LeafTower.lean`: the quotient coordinates of
flat level data are the composite of an admissible tower whose Artin-Schreier steps have `π ≠ 0`,
and every set `A` of points of the open unit polydisc has a finite subset `A₀` such that every
point of `A` is the image of a point of `A₀` under a pair `(g, τ)` that preserves the base map and
the tower.

## Main results

* `Singularity.Polydisc.pairPullbackEquiv`: (TP1) the pullback by a translation pair is a ring
  automorphism of the bounded series.
* `Singularity.Polydisc.pairPullbackField`: its extension to the field of fractions.
* `Singularity.Polydisc.preservesTower_of_comap_eq`: two pairs fixing the base map that move the
  fields of the levels in the same way give a pair preserving the tower.
* `Singularity.Model.LevelData.exists_pairPullback_mem_range`: (TOP) a pair fixing the base map
  sends the series in the quotient coordinates to series in them.
* `Singularity.Model.LevelData.exists_finite_orbits`: finitely many points of `A` suffice.
* `Singularity.Model.towerFiniteOrbits`: the input `TowerFiniteOrbits`.

## Proof

For a point `a` of `A`, the homogeneity of the base map gives a pair `(g_a, a)` whose pullback
fixes the base map. Its extension `σ_a` to the field of fractions `K` fixes the field `F` of the
series in the quotient coordinates `W` (TOP). The class of `a` is the family of fields
`σ_a(K(Ω))` over the levels `Ω` of the tower. They contain `F`, and `K` has only finitely many
intermediate fields over `F` (FIN1), so there are finitely many classes. Take one point `a₀` of `A`
in each class. For `a` in the class of `a₀`, the pair `(g, c) = (g_a₀, a₀)⁻¹ (g_a, a)` fixes the
base map, and its extension fixes every `K(Ω)`. By (FIN2), its pullback sends the series in `Ω` to
series in `Ω`, and so does the pullback of its inverse. The level clause (L) then gives the
automorphisms `τ'` of the levels, with `τ = X + c`, and `g(a₀) + c = a`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

section Pullback

/-- The pullback of a bounded series by a translation pair is bounded. -/
theorem isUnitBounded_pairPullback {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    IsUnitBounded w (pairPullback w g c f) := by
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  exact (hf.comp (isUnitPolydiscAutomorphism_pointShift hc).1).map_of_isometry _ hgs

/-- The translation part of the inverse pair is in the open unit polydisc. -/
theorem inOpenUnitPolydisc_neg_symm {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) : InOpenUnitPolydisc w fun i => -g.symm (c i) := fun i => by
  show w (-g.symm (c i)) < 1
  rw [Valuation.map_neg, ← hg, RingEquiv.apply_symm_apply]
  exact hc i

variable (hsc : IsSphericallyComplete w)
include hsc

/-- **(TP1) The pullback as a ring automorphism.** Over a spherically complete field, the pullback
by a translation pair `(g, c)` is a ring automorphism of the bounded series, with inverse the
pullback by `(g⁻¹, -g⁻¹(c))`. -/
noncomputable def pairPullbackEquiv {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) : unitBounded (Fin j) w ≃+* unitBounded (Fin j) w where
  toFun f := ⟨pairPullback w g c f.1, isUnitBounded_pairPullback hg hc f.2⟩
  invFun f := ⟨pairPullback w g.symm (fun i => -g.symm (c i)) f.1,
    isUnitBounded_pairPullback (fun x => by rw [← hg, RingEquiv.apply_symm_apply])
      (inOpenUnitPolydisc_neg_symm hg hc) f.2⟩
  left_inv f := Subtype.ext (pairPullback_symm_pairPullback hsc hg hc f.2)
  right_inv f := Subtype.ext (pairPullback_pairPullback_symm hsc hg hc f.2)
  map_mul' f f' := Subtype.ext (by
    have hps := isUnitPolydiscAutomorphism_pointShift hc
    show pairPullback w g c (f.1 * f'.1) = pairPullback w g c f.1 * pairPullback w g c f'.1
    simp only [pairPullback]
    rw [comp_mul hsc hps.1 hps.2.1 f.2 f'.2, map_mul])
  map_add' f f' := Subtype.ext (by
    have hps := isUnitPolydiscAutomorphism_pointShift hc
    show pairPullback w g c (f.1 + f'.1) = pairPullback w g c f.1 + pairPullback w g c f'.1
    simp only [pairPullback]
    rw [comp_add hsc hps.1 hps.2.1 f.2 f'.2, map_add])

theorem coe_pairPullbackEquiv {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) (f : unitBounded (Fin j) w) :
    (pairPullbackEquiv hsc hg hc f : MvPowerSeries (Fin j) P) = pairPullback w g c f.1 :=
  rfl

theorem coe_pairPullbackEquiv_symm {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) (f : unitBounded (Fin j) w) :
    ((pairPullbackEquiv hsc hg hc).symm f : MvPowerSeries (Fin j) P) =
      pairPullback w g.symm (fun i => -g.symm (c i)) f.1 :=
  rfl

variable (K : Type*) [Field K] [Algebra (unitBounded (Fin j) w) K]
  [IsFractionRing (unitBounded (Fin j) w) K]

/-- The extension of the pullback by a translation pair to the field of fractions `K` of the
bounded series. -/
noncomputable def pairPullbackField {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) : K ≃+* K :=
  IsLocalization.ringEquivOfRingEquiv (M := nonZeroDivisors (unitBounded (Fin j) w))
    (T := nonZeroDivisors (unitBounded (Fin j) w)) K K (pairPullbackEquiv hsc hg hc)
    (by exact MulEquivClass.map_nonZeroDivisors (pairPullbackEquiv hsc hg hc))

theorem pairPullbackField_algebraMap {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {c : Fin j → P}
    (hc : InOpenUnitPolydisc w c) (f : unitBounded (Fin j) w) :
    pairPullbackField hsc K hg hc (algebraMap (unitBounded (Fin j) w) K f) =
      algebraMap (unitBounded (Fin j) w) K (pairPullbackEquiv hsc hg hc f) :=
  IsLocalization.ringEquivOfRingEquiv_eq (S := K) (Q := K) _ f

theorem pairPullbackField_symm_algebraMap {g : P ≃+* P} (hg : ∀ x, w (g x) = w x)
    {c : Fin j → P} (hc : InOpenUnitPolydisc w c) (f : unitBounded (Fin j) w) :
    (pairPullbackField hsc K hg hc).symm (algebraMap (unitBounded (Fin j) w) K f) =
      algebraMap (unitBounded (Fin j) w) K ((pairPullbackEquiv hsc hg hc).symm f) := by
  rw [RingEquiv.symm_apply_eq, pairPullbackField_algebraMap, RingEquiv.apply_symm_apply]

variable [Fact p.Prime]

/-- **Pairs in the same class.** Over a spherically complete field, let `(g₀, c₀)` and `(g₁, c₁)`
be translation pairs whose pullbacks fix the bounded series `b`, and whose extensions `σ₀` and
`σ₁` to the field of fractions move the field `K(Ω)` of every level `Ω` of an admissible tower to
the same field. Then `(g₀, c₀)⁻¹ (g₁, c₁)` preserves `b` and the tower. -/
theorem preservesTower_of_comap_eq {l : List (TowerStep P j)} (hl : IsAdmissibleTower w l)
    {b : Fin j → MvPowerSeries (Fin j) P} (hbb : ∀ m, IsUnitBounded w (b m)) {g₀ g₁ : P ≃+* P}
    (hg₀ : ∀ x, w (g₀ x) = w x) (hg₁ : ∀ x, w (g₁ x) = w x) {c₀ c₁ : Fin j → P}
    (hc₀ : InOpenUnitPolydisc w c₀) (hc₁ : InOpenUnitPolydisc w c₁)
    (hb₀ : ∀ m, pairPullback w g₀ c₀ (b m) = b m) (hb₁ : ∀ m, pairPullback w g₁ c₁ (b m) = b m)
    (h : ∀ l' (hl' : l' ∈ l.tails),
      (substField K (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
        (hl.of_mem_tails hl'))).comap ((pairPullbackField hsc K hg₀ hc₀).symm : K →+* K) =
      (substField K (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero
        (hl.of_mem_tails hl'))).comap ((pairPullbackField hsc K hg₁ hc₁).symm : K →+* K)) :
    PreservesTower w p l b (g₀.symm.trans g₁)
      (pointShift fun i => g₁ (-g₀.symm (c₀ i)) + c₁ i) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hc₀' := inOpenUnitPolydisc_neg_symm hg₀ hc₀
  have hc₁' := inOpenUnitPolydisc_neg_symm hg₁ hc₁
  have hg₀s : ∀ x, w (g₀.symm x) = w x := fun x => by rw [← hg₀, RingEquiv.apply_symm_apply]
  set g := g₀.symm.trans g₁ with hg_def
  set c : Fin j → P := fun i => g₁ (-g₀.symm (c₀ i)) + c₁ i with hc_def
  have hg : ∀ x, w (g x) = w x := fun x => by
    show w (g₁ (g₀.symm x)) = w x
    rw [hg₁, hg₀s]
  have hc : InOpenUnitPolydisc w c := fun i => by
    show w (g₁ (-g₀.symm (c₀ i)) + c₁ i) < 1
    exact (w.map_add _ _).trans_lt (max_lt (by rw [hg₁]; exact hc₀' i) (hc₁ i))
  -- the pullback by `(g, c)` and by its inverse, as composites
  have he : ∀ {f}, IsUnitBounded w f → pairPullback w g c f =
      pairPullback w g₀.symm (fun i => -g₀.symm (c₀ i)) (pairPullback w g₁ c₁ f) := fun hf =>
    (pairPullback_pairPullback hsc hg₁ hc₀' hc₁ hf).symm
  have he' : ∀ {f}, IsUnitBounded w f → pairPullback w g.symm (fun i => -g.symm (c i)) f =
      pairPullback w g₁.symm (fun i => -g₁.symm (c₁ i)) (pairPullback w g₀ c₀ f) := fun hf => by
    rw [pairPullback_pairPullback hsc hg₀ hc₁' hc₀ hf]
    have h1 : g.symm = g₁.symm.trans g₀ := RingEquiv.ext fun _ => rfl
    have h2 : (fun i => -g.symm (c i)) = fun i => g₀ (-g₁.symm (c₁ i)) + c₀ i :=
      funext fun i => by
        rw [h1]
        simp only [hc_def, RingEquiv.trans_apply, map_add, map_neg, RingEquiv.symm_apply_apply,
          RingEquiv.apply_symm_apply]
        abel
    rw [h2, h1]
  -- the series in a level are sent to series in the level
  have hK : ∀ l' (hl' : l' ∈ l.tails) (f : unitBounded (Fin j) w),
      f ∈ (Model.substBounded (hasIntegralCoeffs_towerSubst hp (hl.of_mem_tails hl'))).range →
      (∃ t, IsUnitBounded w t ∧ pairPullback w g c f.1 = subst (towerSubst p l') t) ∧
        ∃ s, IsUnitBounded w s ∧
          pairPullback w g.symm (fun i => -g.symm (c i)) f.1 = subst (towerSubst p l') s := by
    intro l' hl' f hf
    have hfK : algebraMap (unitBounded (Fin j) w) K f ∈
        substField K (hasIntegralCoeffs_towerSubst hp (hl.of_mem_tails hl')) :=
      Subfield.subset_closure ⟨f, hf, rfl⟩
    constructor
    · have hy : pairPullbackField hsc K hg₁ hc₁ (algebraMap (unitBounded (Fin j) w) K f) ∈
          (substField K (hasIntegralCoeffs_towerSubst hp (hl.of_mem_tails hl'))).comap
            ((pairPullbackField hsc K hg₁ hc₁).symm : K →+* K) := by
        rw [Subfield.mem_comap]
        simpa using hfK
      rw [← h l' hl', Subfield.mem_comap] at hy
      have hy' : algebraMap (unitBounded (Fin j) w) K
          ((pairPullbackEquiv hsc hg₀ hc₀).symm (pairPullbackEquiv hsc hg₁ hc₁ f)) ∈
            substField K (hasIntegralCoeffs_towerSubst hp (hl.of_mem_tails hl')) := by
        rwa [← pairPullbackField_symm_algebraMap, ← pairPullbackField_algebraMap]
      obtain ⟨t, ht, hft⟩ :=
        exists_eq_subst_of_algebraMap_mem_substField K hsc (hl.of_mem_tails hl') hy'
      exact ⟨t, ht, (he f.2).trans hft⟩
    · have hy : pairPullbackField hsc K hg₀ hc₀ (algebraMap (unitBounded (Fin j) w) K f) ∈
          (substField K (hasIntegralCoeffs_towerSubst hp (hl.of_mem_tails hl'))).comap
            ((pairPullbackField hsc K hg₀ hc₀).symm : K →+* K) := by
        rw [Subfield.mem_comap]
        simpa using hfK
      rw [h l' hl', Subfield.mem_comap] at hy
      have hy' : algebraMap (unitBounded (Fin j) w) K
          ((pairPullbackEquiv hsc hg₁ hc₁).symm (pairPullbackEquiv hsc hg₀ hc₀ f)) ∈
            substField K (hasIntegralCoeffs_towerSubst hp (hl.of_mem_tails hl')) := by
        rwa [← pairPullbackField_symm_algebraMap, ← pairPullbackField_algebraMap]
      obtain ⟨s, hs, hfs⟩ :=
        exists_eq_subst_of_algebraMap_mem_substField K hsc (hl.of_mem_tails hl') hy'
      exact ⟨s, hs, (he' f.2).trans hfs⟩
  refine ⟨hg, isUnitPolydiscAutomorphism_pointShift hc,
    fun m => (pairPullback_eq_iff g c _ _).1 ?_, fun l' hl' => ?_⟩
  · rw [he (hbb m), hb₁ m]
    have h0 := pairPullback_symm_pairPullback hsc hg₀ hc₀ (hbb m)
    rwa [hb₀ m] at h0
  · have hl'' := hl.of_mem_tails hl'
    have hZ := hasIntegralCoeffs_towerSubst hp hl''
    have hmem : ∀ m, (⟨towerSubst p l' m, (hZ m).1.isUnitBounded⟩ : unitBounded (Fin j) w) ∈
        (Model.substBounded hZ).range := fun m =>
      (mem_range_substBounded hZ).2
        ⟨X m, isUnitBounded_X m, (subst_X (hasSubst_towerSubst hp hl'') m).symm⟩
    choose t ht hZt using fun m => (hK l' hl' _ (hmem m)).1
    choose s hs hZs using fun m => (hK l' hl' _ (hmem m)).2
    exact exists_isUnitPolydiscAutomorphism_of_pairPullback hsc hl'' hg hc ht hs hZt hZs

end Pullback

end Polydisc

namespace Model

open Polydisc

section Levels

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n}

namespace LevelData

variable (Y : LevelData p w η t j hj .flat)

/-- **(TOP) The top level, for all series.** For flat level data whose quotient coordinates are
the composite of an admissible tower, the pullback by a translation pair that fixes the base map
sends every series in the quotient coordinates to a series in them. -/
theorem exists_pairPullback_mem_range [Fact p.Prime] [CharP P p] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) (hlW : towerSubst p l = Y.W) {g : P ≃+* P}
    (hg : ∀ x, w (g x) = w x) {c : Fin j → P} (hc : InOpenUnitPolydisc w c)
    (hb : ∀ m, pairPullback w g c (Y.S.baseMap hj m) = Y.S.baseMap hj m)
    {f : MvPowerSeries (Fin j) P} {h : MvPowerSeries (Fin j) P} (hh : IsUnitBounded w h)
    (hf : f = subst (towerSubst p l) h) :
    ∃ h', IsUnitBounded w h' ∧ pairPullback w g c f = subst (towerSubst p l) h' := by
  have hsc := Y.T.isLarge.isSphericallyComplete
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  choose t ht hZt using Y.exists_pairPullback_eq_subst hg hc hb
  simp only [← hlW] at hZt
  obtain ⟨hti, ht0⟩ := hasIntegralCoeffs_of_pairPullback_eq_subst hsc hl hg hc ht hZt
  have hZ := hasIntegralCoeffs_towerSubst hp hl
  refine ⟨comp w t (MvPowerSeries.map (g.symm : P →+* P) h),
    (hh.map_of_isometry _ hgs).comp hti, ?_⟩
  rw [hf]
  exact pairPullback_subst hsc hg hc (fun m => (hZ m).1) (fun m => (hZ m).2) hti ht0 hZt hh

/-- The field `K(W)` of the quotient coordinates is moved into itself by the inverse of the
extension of the pullback by a pair that fixes the base map. -/
theorem substField_le_comap_pairPullbackField [Fact p.Prime] [CharP P p]
    (K' : Type u) [Field K'] [Algebra (unitBounded (Fin j) w) K']
    [IsFractionRing (unitBounded (Fin j) w) K'] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) (hlW : towerSubst p l = Y.W) {g : P ≃+* P}
    (hg : ∀ x, w (g x) = w x) {c : Fin j → P} (hc : InOpenUnitPolydisc w c)
    (hb : ∀ m, pairPullback w g c (Y.S.baseMap hj m) = Y.S.baseMap hj m) :
    substField K' (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero hl) ≤
      (substField K' (hasIntegralCoeffs_towerSubst (Fact.out : p.Prime).ne_zero hl)).comap
        ((pairPullbackField Y.T.isLarge.isSphericallyComplete K' hg hc).symm : K' →+* K') := by
  have hsc := Y.T.isLarge.isSphericallyComplete
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hc' := inOpenUnitPolydisc_neg_symm hg hc
  have hb' : ∀ m, pairPullback w g.symm (fun i => -g.symm (c i)) (Y.S.baseMap hj m) =
      Y.S.baseMap hj m := fun m => by
    have h0 := pairPullback_symm_pairPullback hsc hg hc (Y.S.isUnitBounded_baseMap hj m)
    rwa [hb m] at h0
  refine Subfield.closure_le.2 ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨h, hh, hfh⟩ := (mem_range_substBounded _).1 hf
  obtain ⟨h', hh', hfh'⟩ := Y.exists_pairPullback_mem_range hl hlW hgs hc' hb' hh hfh
  rw [SetLike.mem_coe, Subfield.mem_comap, RingEquiv.coe_toRingHom,
    pairPullbackField_symm_algebraMap]
  exact algebraMap_mem_substField _ hh' hfh'

/-- **Finitely many classes.** For flat level data whose quotient coordinates are the composite
of an admissible tower whose Artin-Schreier steps have `π ≠ 0`, every set `A` of points of the
open unit polydisc has a finite subset `A₀` such that every point of `A` is the image of a point
of `A₀` under a pair preserving the base map and the tower. -/
theorem exists_finite_orbits [Fact p.Prime] [CharP P p]
    (K' : Type u) [Field K'] [Algebra (unitBounded (Fin j) w) K']
    [IsFractionRing (unitBounded (Fin j) w) K'] {l : List (TowerStep P j)}
    (hl : IsAdmissibleTower w l) (hπ : ∀ a π, TowerStep.artinSchreier a π ∈ l → π ≠ 0)
    (hlW : towerSubst p l = Y.W) (A : Set (Fin j → P)) (hA : ∀ a ∈ A, InOpenUnitPolydisc w a) :
    ∃ A₀ ⊆ A, A₀.Finite ∧ ∀ a ∈ A, ∃ a₀ ∈ A₀, ∃ g τ,
      PreservesTower w p l (Y.S.baseMap hj) g τ ∧
        ∀ m, valueAt w (fun i => g (a₀ i)) (τ m) = a m := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hsc := Y.T.isLarge.isSphericallyComplete
  -- the homogeneity pairs
  choose g hg hgb using fun a : A => Y.exists_pairPullback_baseMap (hA a.1 a.2)
  -- the classes
  let cls : A → {l' // l' ∈ l.tails} → Subfield K' := fun a l' =>
    (substField K' (hasIntegralCoeffs_towerSubst hp (hl.of_mem_tails l'.2))).comap
      ((pairPullbackField hsc K' (hg a) (hA a.1 a.2)).symm : K' →+* K')
  have hF : ∀ a l', substField K' (hasIntegralCoeffs_towerSubst hp hl) ≤ cls a l' :=
    fun a l' x hx => substField_mono (K := K') _ _
      (range_substBounded_le_of_mem_tails (p := p) hl l'.2)
      (Y.substField_le_comap_pairPullbackField K' hl hlW (hg a) (hA a.1 a.2) (hgb a) hx)
  have hfin :
      {E : Subfield K' | substField K' (hasIntegralCoeffs_towerSubst hp hl) ≤ E}.Finite := by
    have : Finite (IntermediateField (substField K' (hasIntegralCoeffs_towerSubst hp hl)) K') :=
      finite_intermediateField_substField_towerSubst K' hsc hl hπ
    refine (Set.finite_range fun E : IntermediateField
      (substField K' (hasIntegralCoeffs_towerSubst hp hl)) K' => E.toSubfield).subset
      fun E (hE : substField K' (hasIntegralCoeffs_towerSubst hp hl) ≤ E) =>
        ⟨E.toIntermediateField fun x => hE x.2, rfl⟩
  have hrange : (Set.range cls).Finite := by
    refine (Set.Finite.pi' fun _ => hfin).subset ?_
    rintro _ ⟨a, rfl⟩
    simp only [Set.mem_ofPred_eq]
    exact fun l' => hF a l'
  have : Finite (Set.range cls) := hrange.to_subtype
  -- one point in each class
  let rep : Set.range cls → A := fun E => E.2.choose
  have hrep : ∀ E : Set.range cls, cls (rep E) = E := fun E => E.2.choose_spec
  refine ⟨Set.range fun E => (rep E).1, ?_, Set.finite_range _, fun a ha => ?_⟩
  · rintro _ ⟨E, rfl⟩
    exact (rep E).2
  obtain ⟨a₀, ha₀, hcls⟩ : ∃ a₀ : A, a₀.1 ∈ Set.range (fun E => (rep E).1) ∧
      cls a₀ = cls ⟨a, ha⟩ :=
    ⟨rep ⟨cls ⟨a, ha⟩, ⟨a, ha⟩, rfl⟩, ⟨_, rfl⟩, hrep _⟩
  refine ⟨a₀.1, ha₀, _, _, preservesTower_of_comap_eq hsc K' hl
    (fun m => Y.S.isUnitBounded_baseMap hj m) (hg a₀) (hg ⟨a, ha⟩) (hA a₀.1 a₀.2) (hA a ha)
    (hgb a₀) (hgb ⟨a, ha⟩) fun l' hl' => congrFun hcls ⟨l', hl'⟩, fun m => ?_⟩
  refine (((hasValueAt_X _ m).add (hasValueAt_C _ _)).valueAt_eq).trans ?_
  show g ⟨a, ha⟩ ((g a₀).symm (a₀.1 m)) + (g ⟨a, ha⟩ (-(g a₀).symm (a₀.1 m)) + a m) = a m
  rw [map_neg, add_neg_cancel_left]

end LevelData

end Levels

variable (k : Type u) [Field k] (p : ℕ)

/-- **Finite orbits of the flat tower.** The input `Singularity.Model.TowerFiniteOrbits`
holds. -/
theorem towerFiniteOrbits : TowerFiniteOrbits k p := by
  intro _ K _ _ _ v n t s j hj _ _ P _ _ _ w η _ Y _
  have : CharP P p := charP_of_injective_ringHom (η : K →+* P).injective p
  have : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one P p).resolve_right (CharP.char_ne_one P p)⟩
  obtain ⟨l, hl, hπ, hlW⟩ := Y.exists_tower (Fact.out : p.Prime).ne_zero
  exact ⟨l, hl, hπ, hlW, Y.exists_finite_orbits (FractionRing (unitBounded (Fin (j + 1)) w)) hl
    hπ hlW⟩

end Model

end Singularity

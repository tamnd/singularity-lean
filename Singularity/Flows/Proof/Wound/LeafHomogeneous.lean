/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.LevelApprox
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre
import Singularity.Flows.Proof.Level.ModelTranslate
import Singularity.Flows.Proof.Wound.LeafTower

/-!
# Homogeneity of the base map at the levels

Part of item F41 of the plan for Statement F (issue #1434). This file proves the input
`Singularity.Model.BaseMapHomogeneousAtLevels` of `Proof/Wound/LeafTower.lean`: for level data
of every kind, the base map is homogeneous everywhere, with no families.

## Main results

* `Singularity.Model.LevelData.map_Φ_comp_pointShift`: (HM) the expansion `Φ(h)` of every member
  of the model, translated by `(a, 0)`, is `g(Φ(h))`.
* `Singularity.Model.LevelData.comp_pointShift_baseMap`: the base map translated by `a` is
  `g` of the base map.
* `Singularity.Model.LevelData.isHomogeneousEverywhere_baseMap`: the base map is homogeneous
  everywhere, with no families.
* `Singularity.Model.baseMapHomogeneousAtLevels`: the input `BaseMapHomogeneousAtLevels`.

## Proof

The expansion `Φ(h)` is `tayj(η(h))` (`Singularity.Model.LevelData.Φ_eq_tayj`), so (HM) is the
translation of `tayj` of `Level/ModelTranslate.lean`. The expansion of a base member `t_m` is
`extendVars` of the base map (`Singularity.Model.PowerSeriesModel.Φ_base_eq_extendVars`), and
translating by `(a, 0)` commutes with `extendVars`, so the base map translated by `a` is `g` of the
base map. Then `(g, X + a)` conjugates the base map to itself, and the clauses on families are
empty.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) (E : BigIsometricExtension k w) {a : Fin j → E.Q}

/-- **(HM)** For a ring map `g` of `E.Q` with `g ∘ i = θ̂_a` on `KKj`, the expansion `Φ(h)` of every
member `h` of the model, pushed to `E.Q` and translated by `(a, 0)`, is `g(i(Φ(h)))`. -/
theorem map_Φ_comp_pointShift [Fact p.Prime] [CharP P p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    (ha : InOpenUnitPolydisc E.val a) {g : E.Q →+* E.Q}
    (hg : ∀ x : Y.KKj, g (E.i x) = Y.translateAtj E ha x) (h : Y.S.M) :
    comp E.val (pointShift (extendPoint n a)) (MvPowerSeries.map (E.i : P →+* E.Q) (Y.S.Φ h)) =
      MvPowerSeries.map g (MvPowerSeries.map (E.i : P →+* E.Q) (Y.S.Φ h)) := by
  rw [Y.Φ_eq_tayj h]
  exact Y.comp_pointShift_tayj E ha hg _

/-- **The base map translated.** For a ring map `g` of `E.Q` with `g ∘ i = θ̂_a` on `KKj`, the base
map pushed to `E.Q` and translated by `a` is `g` of the base map. -/
theorem comp_pointShift_baseMap [Fact p.Prime] [CharP P p] [CharP Y.P₀ p] [PerfectRing Y.P₀ p]
    (ha : InOpenUnitPolydisc E.val a) {g : E.Q →+* E.Q}
    (hg : ∀ x : Y.KKj, g (E.i x) = Y.translateAtj E ha x) (m : Fin j) :
    comp E.val (pointShift a) (MvPowerSeries.map (E.i : P →+* E.Q) (Y.S.baseMap hj m)) =
      MvPowerSeries.map g (MvPowerSeries.map (E.i : P →+* E.Q) (Y.S.baseMap hj m)) := by
  apply extendVars_injective hj
  have h := Y.map_Φ_comp_pointShift E ha hg
    ⟨t (Fin.castLE hj m), Y.S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩
  rw [Y.S.Φ_base_eq_extendVars hj m, map_extendVars, map_extendVars,
    comp_pointShift_extendVars] at h
  exact h

/-- **Homogeneity of the base map.** The base map of level data is homogeneous everywhere, with no
families: over every big extension `E`, every point `a` of the open unit polydisc is the centre
of the translation `X + a`, which with an isometric automorphism of `E` conjugates the base map to
itself. The automorphism is the one of `exists_algEquiv_translateAtj`. -/
theorem isHomogeneousEverywhere_baseMap [Fact p.Prime] [CharP P p] [CharP Y.P₀ p]
    [PerfectRing Y.P₀ p] : PowerSeriesModel.IsHomogeneousEverywhere k w (Y.S.baseMap hj) ∅ := by
  intro E a ha
  obtain ⟨g, hg, hgi⟩ := Y.exists_algEquiv_translateAtj E ha
  refine ⟨(g : E.Q ≃+* E.Q), pointShift a, fun m => ?_, hg,
    isUnitPolydiscAutomorphism_pointShift ha, fun m => ?_, by simp, by simp⟩
  · simp [pointShift]
  · exact Y.comp_pointShift_baseMap E ha (g := (g : E.Q →+* E.Q)) hgi m

end LevelData

variable (k : Type u) [Field k] (p : ℕ)

/-- **Homogeneity of the base map at the levels.** The input
`Singularity.Model.BaseMapHomogeneousAtLevels` holds. -/
theorem baseMapHomogeneousAtLevels : BaseMapHomogeneousAtLevels k p := by
  intro _ K _ _ _ v n t s j hj _ _ P _ _ _ w η _ κ Y _
  have : CharP P p := charP_of_injective_ringHom (η : K →+* P).injective p
  have : Fact p.Prime :=
    ⟨(expChar_is_prime_or_one P p).resolve_right (CharP.char_ne_one P p)⟩
  have : CharP Y.P₀ p := RingHom.charP Y.i₀.toRingHom Y.i₀.toRingHom.injective p
  have : PerfectRing Y.P₀ p := PerfectRing.ofSurjective Y.P₀ p fun c => by
    have hc : Y.i₀ c ∈ Y.T.P₀ := by
      have h : Y.i₀ c ∈ (Y.T.P₀ : Set P) := by
        rw [Y.coe_P₀]
        exact ⟨c, rfl⟩
      exact h
    obtain ⟨y, hy, hyc⟩ := Y.T.exists_pow_eq _ hc
    have hy' : y ∈ (Y.T.P₀ : Set P) := hy
    rw [Y.coe_P₀] at hy'
    obtain ⟨d, rfl⟩ := hy'
    refine ⟨d, Y.i₀.toRingHom.injective ?_⟩
    rw [frobenius_def, map_pow]
    exact hyc
  exact Y.isHomogeneousEverywhere_baseMap

end Model

end Singularity

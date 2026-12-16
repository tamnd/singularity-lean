/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Hull
import Singularity.Flows.Proof.Level.LevelData
import Singularity.Flows.Proof.Level.Isometric.BaseChange
import Singularity.Flows.Proof.Level.Isometric.BaseDescentRel
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective

/-!
# Injectivity of the flat base factor

This file is item FI0 of the plan for Statement F (issue #1434), an input of the descent on levels (subsection "The descent on levels" of Section 19.3). Let `W` and `β` be quotient coordinates of the kind `flat` for a power series model `S` at level `j`, so that the base map of `S` is `β(W)`. Over every big isometric extension `E`, the factor `β` is injective on the open unit polydisc: two points of the open unit polydisc of `E` where all the `β_m` take the same values are equal.

## Main results

* `Singularity.Model.PowerSeriesModel.IsQuotientCoordinates.injOn_flat`: the factor `β` of flat quotient coordinates is injective on the open unit polydisc over every big isometric extension.
* `Singularity.Model.LevelData.injOn_flat`: the same for the factor `β` of flat level data.

## Proof

Let `b` and `b'` be points of the open unit polydisc of `E` with `β(b) = β(b')`. The family `W` is an Artin-Schreier tower, and so is its image over `E`. Over the algebraically closed spherically complete field of `E` it maps the open unit polydisc onto itself (`Singularity.Polydisc.IsArtinSchreierTower.isOpenSurjective`). So `b = W(a)` and `b' = W(a')` for points `a` and `a'` of the open unit polydisc.

The model `S` mapped to `E` is a base change of `S` (`Singularity.Model.PowerSeriesModel.isBaseChange_map`), and its base map is the image of the base map of `S`, which is `β(W)` mapped to `E`. Since `W` has integral coefficients and constant terms `0`, the value of `β(W)` at `a` is the value of `β` at `W(a) = b` (`Singularity.Model.valueAt_subst`). So `a` and `a'` have the same base value for the base change. By the separation property of flat quotient coordinates over `E`, `W(a) = W(a')`, that is, `b = b'`.

The prime `p` is needed for the surjectivity of the tower: for `p = 1` the substitution `X_a ↦ X_a^p - π^(p-1) X_a` is `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Coordinates

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- **Injectivity of the flat base factor.** For quotient coordinates `W` and `β` of the kind
`flat`, over every big isometric extension `E`, two points of the open unit polydisc of `E` where
every `β_m` takes the same value are equal. -/
theorem PowerSeriesModel.IsQuotientCoordinates.injOn_flat [Fact p.Prime]
    {W β : Fin j → MvPowerSeries (Fin j) P} (hW : S.IsQuotientCoordinates hj .flat W β)
    (E : BigIsometricExtension k w) {b b' : Fin j → E.Q}
    (hb : InOpenUnitPolydisc E.val b) (hb' : InOpenUnitPolydisc E.val b')
    (h : ∀ m, valueAt E.val b (MvPowerSeries.map (E.i : P →+* E.Q) (β m)) =
      valueAt E.val b' (MvPowerSeries.map (E.i : P →+* E.Q) (β m))) : b = b' := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := E.isLarge.isAlgClosed
  have hsc := E.isLarge.isSphericallyComplete
  obtain ⟨r, hr⟩ := hW.exists_isArtinSchreierTower
  have hrE := hr.map (E.i : P →+* E.Q) E.val_i hp
  have hWi := hrE.hasIntegralCoeffs hp
  have hW0 := hrE.constantCoeff_eq_zero hp
  obtain ⟨a, ha, hab⟩ := hrE.isOpenSurjective hsc b hb
  obtain ⟨a', ha', hab'⟩ := hrE.isOpenSurjective hsc b' hb'
  have hva : (fun m => valueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (W m))) = b :=
    funext fun m => (hab m).valueAt_eq
  have hva' : (fun m => valueAt E.val a' (MvPowerSeries.map (E.i : P →+* E.Q) (W m))) = b' :=
    funext fun m => (hab' m).valueAt_eq
  have hS' := S.isBaseChange_map E
  have hWs : HasSubst W := hasSubst_of_constantCoeff_zero fun m => (hW.isQuotientPolydisc.1 m).2
  have hbase : ∀ c : Fin j → E.Q, InOpenUnitPolydisc E.val c → ∀ m,
      valueAt E.val c ((S.map E.i E.val_i).baseMap hj m) =
        valueAt E.val (fun l => valueAt E.val c (MvPowerSeries.map (E.i : P →+* E.Q) (W l)))
          (MvPowerSeries.map (E.i : P →+* E.Q) (β m)) := by
    intro c hc m
    rw [hS'.baseMap_eq hj m, (hW.baseMap_eq m).2, map_subst hWs]
    exact valueAt_subst hsc hWi hW0 ((hW.baseMap_eq m).1.map (E.i : P →+* E.Q) E.val_i) hc
  have hrel : (S.map E.i E.val_i).QuotientRel hj .flat a a' := by
    unfold PowerSeriesModel.QuotientRel PowerSeriesModel.SameBaseValue
    refine ⟨ha, ha', fun m => ?_⟩
    rw [hbase a ha m, hbase a' ha' m, hva, hva']
    exact h m
  have heq := (hW.separates_baseChange E _ hS' a a' ha ha').2 hrel
  rw [← hva, ← hva']
  exact funext heq

end Coordinates

section Level

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n}

/-- **Injectivity of the flat base factor of level data.** For level data of the kind `flat`,
over every big isometric extension `E`, two points of the open unit polydisc of `E` where every
`β_m` takes the same value are equal. -/
theorem LevelData.injOn_flat [Fact p.Prime] (Y : LevelData p w η t j hj .flat)
    (E : BigIsometricExtension k w) {b b' : Fin j → E.Q}
    (hb : InOpenUnitPolydisc E.val b) (hb' : InOpenUnitPolydisc E.val b')
    (h : ∀ m, valueAt E.val b (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) =
      valueAt E.val b' (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m))) : b = b' :=
  Y.isQuotientCoordinates.injOn_flat E hb hb' h

end Level

end Model

end Singularity

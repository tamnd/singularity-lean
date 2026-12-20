/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.FibreTranslate
import Singularity.Flows.Proof.Wound.RecentreValue

/-!
# Recentred series as translates

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. Leaf discs are built so that they hold at every point of the open unit
disc. At a point `c`, a series `H` in one variable is replaced by its recentred series `H(c + T)`
(`Singularity.Polydisc.recentre`), and a family `F` in `j` variables at a point `x` by the
translates `F_m(x + X) - F_m(x)`. This file compares the two constructions with the translates of
`Singularity.Polydisc.translate`, which carry the chain rules.

## Main results

* `Singularity.Polydisc.recentreTail_zero`: at `c = 0`, `H(c + T) - H(c)` is `H` when `H` has no
  constant term.
* `Singularity.Polydisc.recentre_eq_translate`: `H(c + T)` is the translate of `H` at the value at
  `c`, for `H` integral and `|c| < 1`.
* `Singularity.Polydisc.shiftTail`: the translates `F_m(x + X) - F_m(x)` of a family, with
  `shiftTail_zero`, `hasIntegralCoeffs_shiftTail` and `constantCoeff_shiftTail`.

## Proof

At `c = 0` only the term `l = 0` of the sums defining the coefficients of `H(c + T)` is nonzero.
For the translate, the coefficient at `T^m` is the value at `c` of the divided derivative of order
`m`, whose value is the sum of the terms `binom(l + m, m) H_(l+m) c^l`, the same sum as for
`H(c + T)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section RecentreTranslate

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- `H(0 + T)` is `H`. -/
theorem recentre_zero (H : PowerSeries P) : recentre w 0 H = H := by
  ext m
  rw [recentre, PowerSeries.coeff_mk]
  have h := hasValuedSum_of_support_subset (w := w)
    (g := fun l : ℕ => ((l + m).choose m : P) * PowerSeries.coeff (l + m) H * 0 ^ l) {0}
    fun l hl => by rw [zero_pow (by simpa using hl), mul_zero]
  rw [h.valuedSum_eq, Finset.sum_singleton]
  simp

/-- For `H` without constant term, `H(0 + T) - H(0)` is `H`. -/
theorem recentreTail_zero {H : PowerSeries P} (hH : PowerSeries.constantCoeff H = 0) :
    recentreTail w 0 H = H := by
  rw [recentreTail, recentre_zero, hH, map_zero, sub_zero]

/-- **Recentring is a translate.** For `H` integral and `|c| < 1`, `H(c + T)` is the translate of
`H` at the value at `c`: its coefficient at `T^m` is the value at `c` of the divided derivative of
order `m`. -/
theorem recentre_eq_translate (hsc : IsSphericallyComplete w) {H : PowerSeries P}
    (hH : HasIntegralCoeffs w H) {c : P} (hc : w c < 1) :
    recentre w c H = translate (valueRingHom hsc (unitBoundedSubring Unit w).subtype
      (fun b => b.2) (z := fun _ : Unit => c) fun _ => hc) ⟨H, hH.isUnitBounded⟩ := by
  refine MvPowerSeries.ext fun u => ?_
  obtain ⟨m, rfl⟩ : ∃ m, u = Finsupp.single () m := ⟨u (), Finsupp.unique_single u⟩
  rw [coeff_translate]
  change PowerSeries.coeff m (recentre w c H) = valueAt w (fun _ : Unit => c) (hasseDeriv _ H)
  refine (hasValueAt_unit_iff.2 ((hasValuedSum_coeff_recentre hsc hH hc m).congr
    fun n => ?_)).valueAt_eq.symm
  change _ = MvPowerSeries.coeff (Finsupp.single () n) (hasseDeriv _ H) * c ^ n
  rw [coeff_hasseDeriv, Fintype.prod_unique, ← Finsupp.single_add, Finsupp.single_eq_same,
    Finsupp.single_eq_same]
  rfl

variable (w) {j : ℕ} {ι : Type*}

/-- The translates `F_m(x + X) - F_m(x)` of a family `F` of series in `j` variables at the point
`x`, without their constant terms.

Not vacuous: at `x = 0` it is `F` for a family without constant terms (`shiftTail_zero`). -/
def shiftTail (x : Fin j → P) (F : ι → MvPowerSeries (Fin j) P) (m : ι) :
    MvPowerSeries (Fin j) P :=
  comp w (pointShift x) (F m) - C (valueAt w x (F m))

variable {w}

/-- At the origin, the translates of a family without constant terms are the family. -/
theorem shiftTail_zero {F : ι → MvPowerSeries (Fin j) P} (hF : ∀ m, constantCoeff (F m) = 0) :
    shiftTail w 0 F = F := by
  funext m
  have h0 : pointShift (0 : Fin j → P) = fun i => X i := funext fun i => by simp [pointShift]
  rw [shiftTail, h0, comp_X, (hasValueAt_zero (F m)).valueAt_eq, hF, map_zero, sub_zero]

/-- The translates of a bounded series have no constant term. -/
theorem constantCoeff_shiftTail (hsc : IsSphericallyComplete w) {x : Fin j → P}
    (hx : InOpenUnitPolydisc w x) {F : ι → MvPowerSeries (Fin j) P} {m : ι}
    (hF : IsUnitBounded w (F m)) : constantCoeff (shiftTail w x F m) = 0 := by
  rw [shiftTail, map_sub, constantCoeff_comp_pointShift hsc hx hF, constantCoeff_C, sub_self]

/-- The translates of an integral series are integral. -/
theorem hasIntegralCoeffs_shiftTail (hsc : IsSphericallyComplete w) {x : Fin j → P}
    (hx : InOpenUnitPolydisc w x) {F : ι → MvPowerSeries (Fin j) P} {m : ι}
    (hF : HasIntegralCoeffs w (F m)) : HasIntegralCoeffs w (shiftTail w x F m) := by
  have hc := hF.comp (isUnitPolydiscAutomorphism_pointShift hx).1
  refine hc.sub (hasIntegralCoeffs_C ?_)
  rw [← constantCoeff_comp_pointShift hsc hx hF.isUnitBounded,
    ← coeff_zero_eq_constantCoeff_apply]
  exact hc 0

end RecentreTranslate

end Polydisc

end Singularity

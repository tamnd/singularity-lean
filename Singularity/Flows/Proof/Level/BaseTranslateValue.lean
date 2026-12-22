/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.BaseTranslate

/-!
# The translated Taylor map is a Taylor map

This file is step 2 of the residue points of item F41 of the plan for Statement F (issue #1434).
Let `F` be a subfield of a valued field `P` with a `p`-basis `x`, and `θ : F → P[[X]]` a ring map
with `θ(x_m) = x_m + X_m` whose coefficients are bounded by the absolute value. Push `θ` to a
spherically complete field `Q` along an isometry `ι` and translate it by a point `b` of the open
unit polydisc. The translated map is the Taylor map of `x` followed by its constant term `θ_b`
on coefficients. Evaluating at a second point `δ` of the open unit polydisc gives

  `Σ_α θ_b(D^α g) δ^α = θ(g)(b + δ)`,

where `D^α` are the Hasse derivatives of the `p`-basis. The first instance is the Taylor map
`tay'` of the base field `K'`, with `Q = P` and `ι` the identity.

## Main definitions

* `Singularity.Model.LevelData.tay'ValueAt`: the value `ρ_b(g) = tay'(g)(b)` at a point `b` of
  the open unit polydisc of `P`.

## Main results

* `Singularity.Polydisc.shiftTaylor_eq_taylorMap`: the translated map is the Taylor map followed
  by `θ_b`.
* `Singularity.Polydisc.valueAt_taylorMap_shiftValue`: the evaluated form.
* `Singularity.Model.LevelData.valueAt_taylorMap_tay'ValueAt`,
  `Singularity.Model.LevelData.hasValueAt_tay'_add`: `Σ_α ρ_b(D^α g) δ^α = tay'(g)(b + δ)`.
* `Singularity.Model.LevelData.valueAt_taylorMap_translateAt`: the same in a big isometric
  extension.

## Proof

The translated map and the Taylor map followed by `θ_b` are ring maps with the same constant
terms, and both send `x_m` to `θ_b(x_m) + X_m`, so they are equal by the uniqueness of Taylor
maps. The value at `δ` of the translate of a bounded series by `b` is its value at `b + δ`, since
the translation `X + b` takes the value `b + δ` at `δ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section ShiftTaylorMap

variable {P Q : Type*} [Field P] [Field Q] {w : Valuation P ℝ≥0} {v : Valuation Q ℝ≥0} {N : ℕ}
  {F : Subfield P} {b : Fin N → Q}
  (hsc : IsSphericallyComplete v) (θ : F →+* MvPowerSeries (Fin N) P)
  (hθ : ∀ x u, w (coeff u (θ x)) ≤ w x) (ι : P →+* Q) (hι : ∀ x, v (ι x) = w x)
  (hb : InOpenUnitPolydisc v b) {p : ℕ} [Fact p.Prime] [CharP F p] [CharP Q p]
  {x : Fin N → F} (hx : IsRingPBasis p x)

/-- **Translated Taylor maps.** If `θ(x_m) = x_m + X_m` for a `p`-basis `x`, the translated map
`g ↦ ι θ(g)(X + b)` is the Taylor map of `x` followed by `θ_b` on coefficients. -/
theorem shiftTaylor_eq_taylorMap (h1 : ∀ m, θ (x m) = C (x m : P) + X m) :
    shiftTaylor hsc θ hθ ι hι hb = hx.taylorMap (shiftValue hsc θ hθ ι hι hb) :=
  hx.eq_taylorMap _ (fun _ => rfl) fun m => by
    rw [shiftTaylor_of_eq hsc θ hθ ι hι hb (h1 m), shiftValue_of_eq hsc θ hθ ι hι hb (h1 m)]

/-- **Evaluated iterativity.** For a point `δ` of the open unit polydisc,
`Σ_α θ_b(D^α g) δ^α = θ(g)(b + δ)`. -/
theorem valueAt_taylorMap_shiftValue (h1 : ∀ m, θ (x m) = C (x m : P) + X m) {δ : Fin N → Q}
    (hδ : InOpenUnitPolydisc v δ) (g : F) :
    valueAt v δ (hx.taylorMap (shiftValue hsc θ hθ ι hι hb) g) =
      valueAt v (fun i => b i + δ i) (map ι (θ g)) := by
  rw [← shiftTaylor_eq_taylorMap hsc θ hθ ι hι hb hx h1, shiftTaylor_apply,
    valueAt_comp hsc (isUnitPolydiscAutomorphism_pointShift hb).1
      (isUnitPolydiscAutomorphism_pointShift hb).2.1 (isUnitBounded_map hθ hι g) hδ]
  congr 1
  funext m
  rw [pointShift, ((hasValueAt_X δ m).add (hasValueAt_C δ (b m))).valueAt_eq, add_comm]

end ShiftTaylorMap

end Polydisc

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind}

namespace LevelData

variable (Y : LevelData p w η t j hj κ) {b δ : Fin j → P}

/-- `ρ_b`: the value `tay'(g)(b)` of the Taylor series of `g` at a point `b` of the open unit
polydisc of `P`. -/
def tay'ValueAt (hb : InOpenUnitPolydisc w b) : Y.T.K' →+* P :=
  shiftValue Y.T.isLarge.isSphericallyComplete Y.tay' Y.valuation_coeff_tay'_le (RingHom.id P)
    (fun _ => rfl) hb

theorem tay'ValueAt_apply (hb : InOpenUnitPolydisc w b) (g : Y.T.K') :
    Y.tay'ValueAt hb g = valueAt w b (Y.tay' g) := by
  rw [tay'ValueAt, shiftValue_apply, MvPowerSeries.map_id, RingHom.id_apply]

/-- **Evaluated iterativity for `tay'`.** For points `b` and `δ` of the open unit polydisc of
`P`, `Σ_α ρ_b(D^α g) δ^α = tay'(g)(b + δ)`. -/
theorem valueAt_taylorMap_tay'ValueAt [Fact p.Prime] [CharP P p] (hb : InOpenUnitPolydisc w b)
    (hδ : InOpenUnitPolydisc w δ) (g : Y.T.K') :
    valueAt w δ (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.taylorMap (Y.tay'ValueAt hb) g) =
      valueAt w (fun i => b i + δ i) (Y.tay' g) := by
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  rw [tay'ValueAt, valueAt_taylorMap_shiftValue Y.T.isLarge.isSphericallyComplete Y.tay'
    Y.valuation_coeff_tay'_le (RingHom.id P) (fun _ => rfl) hb
    Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis Y.tay'_u hδ g, MvPowerSeries.map_id,
    RingHom.id_apply]

/-- The value of `tay'(g)` at `b + δ` is `Σ_α ρ_b(D^α g) δ^α`. -/
theorem hasValueAt_tay'_add [Fact p.Prime] [CharP P p] (hb : InOpenUnitPolydisc w b)
    (hδ : InOpenUnitPolydisc w δ) (g : Y.T.K') :
    HasValueAt w (fun i => b i + δ i) (Y.tay' g)
      (valueAt w δ
        (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.taylorMap (Y.tay'ValueAt hb) g)) := by
  obtain ⟨y, hy⟩ := exists_hasValueAt Y.T.isLarge.isSphericallyComplete
    (isUnitBounded_of_le (Y.valuation_coeff_tay'_le g))
    (fun i => (w.map_add _ _).trans_lt (max_lt (hb i) (hδ i)))
  rwa [Y.valueAt_taylorMap_tay'ValueAt hb hδ, hy.valueAt_eq]

/-- **Evaluated iterativity in a big isometric extension.** For points `a` and `δ` of the open
unit polydisc of `E.Q`, `Σ_α θ_a(D^α g) δ^α = tay'(g)(a + δ)`. -/
theorem valueAt_taylorMap_translateAt [Fact p.Prime] [CharP P p] (E : BigIsometricExtension k w)
    {a δ : Fin j → E.Q} (ha : InOpenUnitPolydisc E.val a) (hδ : InOpenUnitPolydisc E.val δ)
    (g : Y.T.K') :
    valueAt E.val δ (Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.taylorMap (Y.translateAt E ha) g) =
      valueAt E.val (fun i => a i + δ i) (MvPowerSeries.map (E.i : P →+* E.Q) (Y.tay' g)) := by
  have : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  exact valueAt_taylorMap_shiftValue E.isLarge.isSphericallyComplete Y.tay'
    Y.valuation_coeff_tay'_le (E.i : P →+* E.Q) E.val_i ha
    Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis Y.tay'_u hδ g

end LevelData

end Model

end Singularity

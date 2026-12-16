/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Rigidity
import Singularity.Flows.Proof.Level.PointTransport

/-!
# The displacement of a transport and its point on `K'`

This file is part 2 of the proof of the existence of transports, an open step of the re-cut of
item F41 of the plan for Statement F (issue #1434). It builds the displacement of a transport and
the transport on the field `K'` of a curve setting.

* The displacement. Let `σ` be an automorphism of the closed unit polydisc without constant terms,
  over a spherically complete field. Every point `y` of the closed polydisc of radius `c < 1` is
  the value of `σ` at a point `δ'` of the same polydisc
  (`Singularity.Polydisc.IsUnitPolydiscAutomorphism.exists_hasValueAt_eq_le`). For an isometry
  `h` of `P` and a pair `(τ, σ)` induced by `h`, this moves the displacement `δ = x(u) - u` of a
  point `x` bounded and close to the inclusion to a displacement `δ'` with `σ(δ') = h(δ)`
  (`Singularity.Arc.GenericFrameSetting.exists_displacement_transport`).
* The point on `K'`. At a point `δ` of the open unit polydisc the values of the Taylor series of
  `K'` form a ring map `κ ↦ T(κ)(δ)` from `K'` to `P` (`Singularity.Arc.CurveSetting.pointK'`).
  It takes `u_i` to `u_i + δ_i`, and if `|δ_i| ≤ c < 1` it moves each `κ` by at most `c |κ|`, so
  it keeps absolute values. At the displacement of a point `x` bounded and close to the
  inclusion it is `x` on `K'`.

## Main definitions

* `Singularity.Arc.CurveSetting.pointK'`: the values of the Taylor series of `K'` at a point.

## Main results

* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.exists_hasValueAt_eq_le`: small points are
  values at small points.
* `Singularity.Arc.GenericFrameSetting.exists_displacement_transport`: the displacement of a
  transport.
* `Singularity.Arc.CurveSetting.valuation_pointK'_sub_le` and
  `Singularity.Arc.CurveSetting.valuation_pointK'`: the point on `K'` is close to the inclusion
  and keeps absolute values.
* `Singularity.Arc.CurveSetting.pointK'_u`: the point on `K'` at the `p`-basis.
* `Singularity.Arc.CurveSetting.pointK'_displacement`: the point on `K'` at the displacement of a
  point of the curve.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Small points are values at small points.** Over a spherically complete field, let `σ` be an
automorphism of the closed unit polydisc without constant terms. Every point `y` of the closed
polydisc of radius `c < 1` is the value of `σ` at a point `δ` of the same polydisc. -/
theorem IsUnitPolydiscAutomorphism.exists_hasValueAt_eq_le (hsc : IsSphericallyComplete w)
    {σ : Fin j → MvPowerSeries (Fin j) P} (hσ : IsUnitPolydiscAutomorphism w σ)
    (hσ0 : ∀ i, constantCoeff (σ i) = 0) {c : ℝ≥0} (hc : c < 1) {y : Fin j → P}
    (hy : ∀ i, w (y i) ≤ c) :
    ∃ δ : Fin j → P, (∀ i, w (δ i) ≤ c) ∧ ∀ i, HasValueAt w δ (σ i) (y i) := by
  obtain ⟨c₀, hci, hc0, h, -⟩ := hσ.exists_pointInverse hsc
  have hyo : InOpenUnitPolydisc w y := fun i => (hy i).trans_lt hc
  have e : (fun m => y m - constantCoeff (σ m)) = y := funext fun m => by rw [hσ0, sub_zero]
  obtain ⟨ho, he⟩ := h y (by rw [e]; exact hyo)
  rw [e] at ho he
  refine ⟨fun m => valueAt w y (c₀ m), fun m => ?_, fun i => ?_⟩
  · exact HasValueAt.valuation_le_of_constantCoeff_eq_zero (hci m) (hc0 m) hc.le hy
      ((hci m).hasValueAt_valueAt hsc hyo)
  · rw [← he i]
    exact HasIntegralCoeffs.hasValueAt_valueAt hsc (hσ.1 i) ho

end Polydisc

namespace Arc

open Polydisc Hull

namespace CurveSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} (S : CurveSetting k p v)

/-- **The point on `K'`** at a point `δ` of the open unit polydisc: the ring map `K' → P` taking
`κ` to the value of its Taylor series `T(κ)` at `δ`. -/
def pointK' {δ : Fin S.j → S.P} (hδ : InOpenUnitPolydisc S.w δ) : S.K' →+* S.P :=
  valueRingHom S.isLarge.isSphericallyComplete S.taylorK' S.isUnitBounded_taylorK' hδ

/-- The point on `K'` at `δ` takes `κ` to the value of `T(κ)` at `δ`. -/
theorem hasValueAt_pointK' {δ : Fin S.j → S.P} (hδ : InOpenUnitPolydisc S.w δ) (κ : S.K') :
    HasValueAt S.w δ (S.taylorK' κ) (S.pointK' hδ κ) :=
  hasValueAt_valueRingHom _ _ _ hδ κ

/-- **The point on `K'` is close to the inclusion.** If `|δ_i| ≤ c ≤ 1` for every `i`, the point
on `K'` at `δ` moves each `κ` by at most `c |κ|`. -/
theorem valuation_pointK'_sub_le {δ : Fin S.j → S.P} (hδ : InOpenUnitPolydisc S.w δ) {c : ℝ≥0}
    (hc : c ≤ 1) (hδc : ∀ i, S.w (δ i) ≤ c) (κ : S.K') :
    S.w (S.pointK' hδ κ - κ) ≤ c * S.w κ := by
  have h := (S.hasValueAt_pointK' hδ κ).valuation_sub_constantCoeff_le
    (S.valuation_coeff_taylorK'_le κ) hc hδc
  rw [S.constantCoeff_taylorK'] at h
  rwa [mul_comm]

/-- **The point on `K'` keeps absolute values** if `|δ_i| ≤ c < 1` for every `i`. -/
theorem valuation_pointK' {δ : Fin S.j → S.P} (hδ : InOpenUnitPolydisc S.w δ) {c : ℝ≥0}
    (hc : c < 1) (hδc : ∀ i, S.w (δ i) ≤ c) (κ : S.K') :
    S.w (S.pointK' hδ κ) = S.w κ := by
  have h := S.valuation_pointK'_sub_le hδ hc.le hδc κ
  by_cases h0 : S.w (κ : S.P) = 0
  · rw [h0, mul_zero, nonpos_iff_eq_zero, (map_eq_zero S.w).trans sub_eq_zero] at h
    rw [h]
  · have hlt : S.w (S.pointK' hδ κ - κ) < S.w (κ : S.P) :=
      h.trans_lt (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hc)
    have e := Valuation.map_add_eq_of_lt_right S.w hlt
    rwa [sub_add_cancel] at e

/-- **The point on `K'` at the `p`-basis.** The point on `K'` at `δ` takes `u_i` to `u_i + δ_i`. -/
theorem pointK'_u {δ : Fin S.j → S.P} (hδ : InOpenUnitPolydisc S.w δ) (i : Fin S.j) :
    S.pointK' hδ (S.u i) = S.u i + δ i := by
  have h := S.hasValueAt_pointK' hδ (S.u i)
  have e : S.taylorK' (S.u i) = C (S.u i : S.P) + X i :=
    S.isOrthonormalPBasis_u.isRingPBasis.taylorMap_coord S.K'.subtype i
  rw [e] at h
  exact h.unique ((hasValueAt_C δ _).add (hasValueAt_X δ i))

/-- **The point on `K'` at the displacement of a point of the curve.** At the displacement
`x(u) - u` of a point `x` bounded and close to the inclusion, the point on `K'` is `x` on `K'`. -/
theorem pointK'_displacement {x : S.A →+* S.P} (hx : IsBoundedCloseToInclusion S.w S.K' S.A x)
    (κ : S.K') :
    S.pointK' (S.inOpenUnitPolydisc_displacement hx) κ = x ⟨κ, S.mem_A_of_mem_K' κ.2⟩ :=
  (S.hasValueAt_pointK' _ κ).unique (S.hasValueAt_taylorK' hx κ)

end CurveSetting

namespace GenericFrameSetting

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K : Type u} [Field K] [Algebra k K]
  {v : Valuation K ℝ≥0} {S : CurveSetting k p v} (G : GenericFrameSetting S)

/-- **The displacement of a transport.** Let `h` be an isometry of `P`, `(τ, σ)` a pair induced
by `h`, and `x` a point of the curve bounded and close to the inclusion. For some `c < 1` there is
a point `δ'` of the closed polydisc of radius `c` at which `σ` takes the value `h(x(u) - u)`. -/
theorem exists_displacement_transport {h : S.P ≃ₐ[k] S.P} (hh : ∀ z, S.w (h z) = S.w z)
    {τ : Fin G.n → MvPowerSeries (Fin G.n) S.P} {σ : Fin S.j → MvPowerSeries (Fin S.j) S.P}
    (hτσ : IsInducedPair S.w S.η S.mem_A G.taylor G.base h τ σ) {x : S.A →+* S.P}
    (hx : IsBoundedCloseToInclusion S.w S.K' S.A x) :
    ∃ c : ℝ≥0, c < 1 ∧ ∃ δ : Fin S.j → S.P, (∀ i, S.w (δ i) ≤ c) ∧
      ∀ i, HasValueAt S.w δ (σ i) (h (x ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i)) := by
  obtain ⟨c, hc, hδ⟩ := S.exists_displacement_le hx
  obtain ⟨δ, hδc, hv⟩ := hτσ.2.2.1.exists_hasValueAt_eq_le S.isLarge.isSphericallyComplete
    hτσ.2.2.2.1 hc (y := fun i => h (x ⟨S.u i, S.mem_A_of_mem_K' (S.u i).2⟩ - S.u i))
    fun i => (hh _).trans_le (hδ i)
  exact ⟨c, hc, δ, hδc, hv⟩

end GenericFrameSetting

end Arc

end Singularity

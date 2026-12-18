/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.AutomorphismIntegral
import Singularity.Flows.Proof.Level.Isometric.CoordinateChange
import Singularity.Flows.Proof.Level.Terminal

/-!
# Points of the tangent polydisc for maps given by virtual coordinates

This file is part of item F26 of the plan for Statement F (issue #1434). Let `Y` be Taylor data of
a level tower `L`, let `E'` be a big extension of `E` with embedding `i`, and let `Φ₀` be virtual
coordinates over `i ∘ η'` on `K` in `m` variables over `E'`. A ring map `χ : K → E'` whose values
are those of `Φ₀` at a point `a₀` of the open unit polydisc is also given by the Taylor series:
`χ(h)` is the value of `i(taylor(η'(h)))` at a point `a` of the open unit polydisc, and the value
of `i(Φ(h))` at the first `n` coordinates of `a`. Only the model `S'` of the Taylor data enters
through its virtual coordinates; nothing of this kind is asked of the expansion `Φ`.

## The argument

The image under `i` of the expansion `Φ'` of the model `S'` is a system of virtual coordinates over
`i ∘ η'` on `M`. By the uniqueness of virtual coordinates
(`Singularity.Model.IsVirtualCoordinates.exists_subst_eq`) there are integral series `β` with
constant terms `0` such that `Φ₀(h) = i(Φ'(h))(β)` on `M`. The values `b` of `β` at `a₀` lie in
the open unit polydisc, and the coordinate change `c` maps the open unit polydisc onto itself
(`Singularity.Model.LevelTower.TaylorData.isOpenSurjective_c`), so `b` is the value of `i(c)` at a
point `a` of the open unit polydisc. The values at `a` of the series `i(taylor(η'(h)))` form a
ring map `V : K → E'`. For `h ∈ M` the Taylor series is `Φ'(h)(c)`, so by two substitutions
`V(h)` is the value of `i(Φ'(h))` at `b`, which is the value of `Φ₀(h)` at `a₀`, that is `χ(h)`.
For `h ∈ K` the power `h^(p^a)` lies in `M`, so `V(h)` and `χ(h)` have the same `p^a`-th power,
and they agree since the Frobenius map of `E'` is injective. Finally `taylor(η'(h))` is `Φ(h)` in
the first `n` variables, so its value at `a` is the value of `Φ(h)` at the first `n` coordinates.

## Main results

* `Singularity.Model.LevelTower.TaylorData.exists_hasValueAt_taylorK`: `χ(h)` is the value of
  `i(taylor(η'(h)))` at a point of the open unit polydisc.
* `Singularity.Model.LevelTower.TaylorData.exists_hasValueAt_Φ`: `χ(h)` is the value of `i(Φ(h))`
  at a point of the open unit polydisc.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData) [Fact p.Prime] [CharP K p] [CharP P p] [PerfectRing P p]
  {v : Valuation K ℝ≥0} {s : ℕ} {E' : BigIsometricExtension k E.val} [CharP E'.Q p]

/-- **Values of the Taylor series.** Let `Φ₀` be virtual coordinates over `i ∘ η'` on `K` over a
big extension `E'`, and `χ : K → E'` a ring map whose values are those of `Φ₀` at a point `a₀` of
the open unit polydisc. Then for one point `a` of the open unit polydisc, `χ(h)` is the value of
`i(taylor(η'(h)))` at `a` for every `h ∈ K`. -/
theorem exists_hasValueAt_taylorK (hS : StateFrame k p v t s) {m : ℕ}
    {Φ₀ : K →ₐ[k] MvPowerSeries (Fin m) E'.Q}
    (hΦ₀ : IsVirtualCoordinates p E'.val (E'.i.comp L.η') Φ₀) (χ : K →+* E'.Q)
    {a₀ : Fin m → E'.Q} (ha₀ : InOpenUnitPolydisc E'.val a₀)
    (hχ : ∀ h, HasValueAt E'.val a₀ (Φ₀ h) (χ h)) :
    ∃ a : Fin n ⊕ Fin 0 → E'.Q, InOpenUnitPolydisc E'.val a ∧
      ∀ h, HasValueAt E'.val a (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylorK h)) (χ h) := by
  classical
  have hφ : ∀ x, E'.val ((E'.i : E.Q →+* E'.Q) x) = E.val x := fun x => E'.val_i x
  have hsc := E'.isLarge.isSphericallyComplete
  have : ExpChar E'.Q p := ExpChar.prime Fact.out
  -- On `M`, `Φ₀` is a substitution of integral series `β` into the image of `Φ'`.
  obtain ⟨β, hβ0, hβ1, hβ⟩ := (Y.S'.isVirtualCoordinates.map E'.i E'.val_i).exists_subst_eq
    (Y.S'.pDegreeLE hS) (Φ₀.comp Y.S'.M.val) (fun h => hΦ₀.constantCoeff_eq h) (ρ := 1)
    (fun h u _ => by
      rw [one_mul]
      exact hΦ₀.valuation_coeff_le h u)
  have hβΦ : ∀ h : Y.S'.M,
      subst β (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.S'.Φ h)) = Φ₀ h := hβ
  have hβi : ∀ l, HasIntegralCoeffs E'.val (β l) := hβ1
  -- The values `b` of `β` at `a₀` lie in the open unit polydisc.
  choose b hb using fun l => exists_hasValueAt hsc (hβi l).isUnitBounded ha₀
  obtain ⟨r, hr, har⟩ := ha₀.exists_le
  have hbo : InOpenUnitPolydisc E'.val b := fun l =>
    (HasValueAt.valuation_le_of_constantCoeff_eq_zero (hβi l) (hβ0 l) hr.le har (hb l)).trans_lt hr
  -- A point `a` of the open unit polydisc where `i(c)` takes the values `b`.
  obtain ⟨a, ha, hca⟩ := Y.isOpenSurjective_c E' b hbo
  -- The values of the Taylor series at `a` form a ring map `V`.
  have hT : ∀ h, IsUnitBounded E'.val
      (((MvPowerSeries.map (E'.i : E.Q →+* E'.Q)).comp Y.taylorK) h) := fun h =>
    isUnitBounded_of_le (C := E.val (L.η' h)) fun u => by
      rw [RingHom.comp_apply, coeff_map, hφ, Y.taylorK_apply]
      exact Y.valuation_coeff_taylor_le _ u
  have hV : ∀ h, HasValueAt E'.val a (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.taylorK h))
      (valueRingHom hsc _ hT ha h) :=
    hasValueAt_valueRingHom hsc _ hT ha
  -- On `M` the ring map `V` agrees with `χ`.
  have hc0 : ∀ l, constantCoeff (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c l)) = 0 :=
    fun l => by rw [constantCoeff_map, Y.constantCoeff_c, map_zero]
  have hci : ∀ l, HasIntegralCoeffs E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.c l)) :=
    fun l u => by
      rw [coeff_map, hφ]
      exact Y.valuation_coeff_c_le l u
  have hM : ∀ h : Y.S'.M, valueRingHom hsc _ hT ha h = χ h := fun h => by
    have hΦb : IsUnitBounded E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.S'.Φ h)) :=
      isUnitBounded_of_le fun u => by
        rw [coeff_map, hφ]
        exact Y.S'.valuation_coeff_Φ_le h u
    obtain ⟨y, hy⟩ := exists_hasValueAt hsc hΦb hbo
    have hy₀ := HasValueAt.subst hsc hβi hβ0 hΦb ha₀ hb hy
    rw [hβΦ h] at hy₀
    rw [← (hχ h).unique hy₀] at hy
    have hya := HasValueAt.subst hsc hci hc0 hΦb ha hca hy
    rw [← map_subst (hasSubst_of_constantCoeff_zero Y.constantCoeff_c),
      ← Y.taylorK_eq_subst_c h] at hya
    exact (hV h).unique hya
  -- On `K` they agree, because `h^(p^a) ∈ M` and the Frobenius map of `E'` is injective.
  have hK : ∀ h, valueRingHom hsc _ hT ha h = χ h := fun h => by
    apply iterateFrobenius_inj E'.Q p Y.S'.a
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow]
    exact hM ⟨_, Y.S'.pow_mem h⟩
  refine ⟨a, ha, fun h => ?_⟩
  rw [← hK h]
  exact hV h

/-- **Values of the expansion.** In the situation of `exists_hasValueAt_taylorK`, for one point `a`
of the open unit polydisc in `n` variables, `χ(h)` is the value of `i(Φ(h))` at `a` for every
`h ∈ K`. -/
theorem exists_hasValueAt_Φ (hS : StateFrame k p v t s) {m : ℕ}
    {Φ₀ : K →ₐ[k] MvPowerSeries (Fin m) E'.Q}
    (hΦ₀ : IsVirtualCoordinates p E'.val (E'.i.comp L.η') Φ₀) (χ : K →+* E'.Q)
    {a₀ : Fin m → E'.Q} (ha₀ : InOpenUnitPolydisc E'.val a₀)
    (hχ : ∀ h, HasValueAt E'.val a₀ (Φ₀ h) (χ h)) :
    ∃ a : Fin n → E'.Q, InOpenUnitPolydisc E'.val a ∧
      ∀ h, HasValueAt E'.val a (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.Φ h)) (χ h) := by
  classical
  obtain ⟨a, ha, hχa⟩ := Y.exists_hasValueAt_taylorK hS hΦ₀ χ ha₀ hχ
  have hφ : ∀ x, E'.val ((E'.i : E.Q →+* E'.Q) x) = E.val x := fun x => E'.val_i x
  have hsc := E'.isLarge.isSphericallyComplete
  have hs : HasSubst fun l : Fin n => (X (Sum.inl l) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q) :=
    hasSubst_of_constantCoeff_zero fun l => constantCoeff_X _
  refine ⟨fun l => a (Sum.inl l), fun l => ha _, fun h => ?_⟩
  have hΦb : IsUnitBounded E'.val (MvPowerSeries.map (E'.i : E.Q →+* E'.Q) (Y.Φ h)) :=
    isUnitBounded_of_le fun u => by
      rw [coeff_map, hφ]
      exact Y.valuation_coeff_Φ_le h u
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc hΦb (z := fun l => a (Sum.inl l)) fun l => ha _
  have hya := HasValueAt.subst hsc (fun l => hasIntegralCoeffs_X (w := E'.val) (Sum.inl l))
    (fun l => constantCoeff_X _) hΦb ha (fun l => hasValueAt_X a (Sum.inl l)) hy
  have hχh := hχa h
  rw [Y.taylorK_apply, Y.taylor_map, map_subst hs] at hχh
  simp only [map_X] at hχh
  rw [hχh.unique hya]
  exact hy

end TaylorData

end LevelTower

end Model

end Singularity

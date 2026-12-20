/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.RecentreValue

/-!
# Transport of the orbit of a line flow

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. Let `L` be a line flow of flat level data `Y` at level `j + 1`, with
speed `λ`, and let `U` be the orbit of the origin, a family of series in one variable `T`. Take an
isometric automorphism `g` of `P` and an automorphism `τ` of the closed unit polydisc with
`β ∘ τ = g(β)`. If `τ(g(U(s₀))) = U(s)`, then `τ(g(U(s₀ + z))) = U(s + ε g(z))` for all `|z| < 1`,
where `ε = g(λ) / λ`. In terms of series: `τ` recentred at `g(U(s₀))`, applied to `g` of `U`
recentred at `s₀`, is `U` recentred at `s` with `T` replaced by `ε T`.

## Main results

* `Singularity.Model.LineFlow.valueAt_β_orbitPoint`: along the orbit, `β_m(U(s))` is
  `β_m(0) + λ s` for the last `m` and `β_m(0)` otherwise.
* `Singularity.Model.LineFlow.orbit_transport_point`: the transport of the orbit on points.
* `Singularity.Model.LineFlow.orbit_transport`: the transport of the recentred orbit as series.

## Proof

On points, both `τ(g(U(s₀ + z)))` and `U(s + ε g(z))` lie in the open unit polydisc, and `β` is
injective there for flat level data (`Singularity.Model.LevelData.injOn_flat`). Their values under
`β` agree: `β(τ(g(x))) = g(β(x))` (`Singularity.Polydisc.valueAt_comp_eq_map`), `β` along the orbit
is affine in the parameter, and the hypothesis at `z = 0` fixes the constant. The series statement
follows from the point statement and the values of recentred series, since integral series with
the same values on the open unit disc are equal (`Singularity.Polydisc.eq_of_forall_valueAt_eq`).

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

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}

namespace LineFlow

/-- The point `U(s)` of the orbit of the origin under the line flow `L`. -/
def orbitPoint (L : LineFlow Y) (s : P) : Fin (j + 1) → P :=
  fun k => valueAt w (fun _ : Unit => s) (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) k)

/-- The orbit of the origin has integral coefficients. -/
theorem hasIntegralCoeffs_orbit (L : LineFlow Y) (k : Fin (j + 1)) :
    HasIntegralCoeffs w (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) k) :=
  L.isLineFlow.valuation_coeff_orbit_le (MvPowerSeries.constantCoeff_X ()) (fun u => by
    show w (coeff u (X () : MvPowerSeries Unit P)) ≤ 1
    rw [coeff_X]
    split_ifs <;> simp) k

/-- The orbit of the origin has no constant terms. -/
theorem constantCoeff_orbit (L : LineFlow Y) (k : Fin (j + 1)) :
    constantCoeff (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) k) = 0 :=
  L.isLineFlow.constantCoeff_orbit (MvPowerSeries.constantCoeff_X ()) k

/-- The points of the orbit with parameter in the open unit disc lie in the open unit polydisc. -/
theorem inOpenUnitPolydisc_orbitPoint (L : LineFlow Y) {s : P} (hs : w s < 1) :
    InOpenUnitPolydisc w (L.orbitPoint s) :=
  inOpenUnitPolydisc_valueAt_of_constantCoeff Y.T.isLarge.isSphericallyComplete
    L.hasIntegralCoeffs_orbit L.constantCoeff_orbit fun _ => hs

/-- **The factor of the base map along the orbit.** At `U(s)`, `β_m` is `β_m(0) + λ s` for the
last `m` and `β_m(0)` otherwise. -/
theorem valueAt_β_orbitPoint (L : LineFlow Y) {s : P} (hs : w s < 1) (m : Fin (j + 1)) :
    valueAt w (L.orbitPoint s) (Y.β m) =
      constantCoeff (Y.β m) + if m = Fin.last j then L.lam * s else 0 := by
  have e := Model.valueAt_subst Y.T.isLarge.isSphericallyComplete
    (r := LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) L.hasIntegralCoeffs_orbit
    L.constantCoeff_orbit (Y.isQuotientCoordinates.baseMap_eq m).1 (a := fun _ : Unit => s)
    fun _ => hs
  refine e.symm.trans ?_
  rw [← baseSeries_eq_β Y m, L.isLineFlow.subst_orbit (T := (PowerSeries.X : PowerSeries P))
    (MvPowerSeries.constantCoeff_X ()) m]
  split_ifs
  · exact ((hasValueAt_C _ _).add ((hasValueAt_X _ ()).C_mul L.lam)).valueAt_eq
  · rw [add_zero, add_zero]
    exact (hasValueAt_C _ _).valueAt_eq

/-- **Transport of the orbit on points.** Let `g` be an isometric automorphism of `P` and `τ` a
family with integral coefficients and constant terms in the open unit disc with `β ∘ τ = g(β)`.
If `τ(g(U(s₀))) = U(s)`, then `τ(g(U(s₀ + z))) = U(s + ε g(z))` with `ε = g(λ) / λ`. -/
theorem orbit_transport_point [Fact p.Prime] (L : LineFlow Y) (g : P ≃+* P)
    (hg : ∀ x, w (g x) = w x) {τ : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) P}
    (hτ : ∀ a, HasIntegralCoeffs w (τ a)) (hτ0 : ∀ a, w (constantCoeff (τ a)) < 1)
    (hτβ : ∀ m, comp w τ (Y.β m) = MvPowerSeries.map (g : P →+* P) (Y.β m)) {s₀ s : P}
    (hs₀ : w s₀ < 1) (hs : w s < 1)
    (h : ∀ a, valueAt w (fun i => g (L.orbitPoint s₀ i)) (τ a) = L.orbitPoint s a) {z : P}
    (hz : w z < 1) :
    (fun a => valueAt w (fun i => g (L.orbitPoint (s₀ + z) i)) (τ a)) =
      L.orbitPoint (s + g L.lam / L.lam * g z) := by
  have hsc := Y.T.isLarge.isSphericallyComplete
  have hs₀z : w (s₀ + z) < 1 := w.map_add_lt hs₀ hz
  have hε : w (s + g L.lam / L.lam * g z) < 1 := by
    refine w.map_add_lt hs ?_
    rw [map_mul, map_div₀, hg, hg, div_self ((Valuation.ne_zero_iff w).2 L.lam_ne), one_mul]
    exact hz
  have hU := L.inOpenUnitPolydisc_orbitPoint hs₀z
  have hgU : InOpenUnitPolydisc w fun i => g (L.orbitPoint (s₀ + z) i) := fun i => by
    rw [hg]
    exact hU i
  have hβ := fun m => (Y.isQuotientCoordinates.baseMap_eq m).1
  have hmap : ∀ f : MvPowerSeries (Fin (j + 1)) P,
      MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := fun f => by
    ext u
    simp
  refine Y.injOn_flat (BigIsometricExtension.self Y.T.isLarge)
    (inOpenUnitPolydisc_valueAt hsc hτ hτ0 hgU) (L.inOpenUnitPolydisc_orbitPoint hε) fun m => ?_
  change valueAt w _ (MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) (Y.β m)) =
    valueAt w _ (MvPowerSeries.map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) (Y.β m))
  rw [hmap, valueAt_comp_eq_map hsc g hg hτ hτ0 (hβ m) (hτβ m) hU, L.valueAt_β_orbitPoint hs₀z,
    L.valueAt_β_orbitPoint hε]
  have h0 := congrArg (fun b => valueAt w b (Y.β m)) (funext h)
  rw [valueAt_comp_eq_map hsc g hg hτ hτ0 (hβ m) (hτβ m) (L.inOpenUnitPolydisc_orbitPoint hs₀),
    L.valueAt_β_orbitPoint hs₀, L.valueAt_β_orbitPoint hs] at h0
  split_ifs at h0 ⊢
  · have hl : L.lam * (g L.lam / L.lam * g z) = g L.lam * g z := by
      field_simp [L.lam_ne]
    simp only [map_add, map_mul] at h0 ⊢
    rw [mul_add L.lam s, hl]
    linear_combination h0
  · exact h0

/-- **Transport of the recentred orbit.** In the setting of `orbit_transport_point`, let `y` be
`g(U(s₀))` and let `D` be integral with `D_l(b) = τ_l(b + y) - τ_l(y)` on the open unit polydisc.
Then substituting `g` of `U` recentred at `s₀` into `D_l` gives `U_l` recentred at `s`, with `T`
replaced by `ε T` for `ε = g(λ) / λ`. -/
theorem orbit_transport [Fact p.Prime] (L : LineFlow Y) (g : P ≃+* P)
    (hg : ∀ x, w (g x) = w x) {τ : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) P}
    (hτ : ∀ a, HasIntegralCoeffs w (τ a)) (hτ0 : ∀ a, w (constantCoeff (τ a)) < 1)
    (hτβ : ∀ m, comp w τ (Y.β m) = MvPowerSeries.map (g : P →+* P) (Y.β m)) {s₀ s : P}
    (hs₀ : w s₀ < 1) (hs : w s < 1)
    (h : ∀ a, valueAt w (fun i => g (L.orbitPoint s₀ i)) (τ a) = L.orbitPoint s a)
    {D : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) P} (hD : ∀ l, HasIntegralCoeffs w (D l))
    (hDv : ∀ l b, InOpenUnitPolydisc w b → valueAt w b (D l) =
      valueAt w (fun i => b i + g (L.orbitPoint s₀ i)) (τ l) -
        valueAt w (fun i => g (L.orbitPoint s₀ i)) (τ l)) (l : Fin (j + 1)) :
    subst (fun i => MvPowerSeries.map (g : P →+* P)
        (recentreTail w s₀ (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) i))) (D l) =
      PowerSeries.subst (PowerSeries.C (g L.lam / L.lam) * PowerSeries.X)
        (recentreTail w s (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) l)) := by
  have hsc := Y.T.isLarge.isSphericallyComplete
  have hε1 : w (g L.lam / L.lam) = 1 := by
    rw [map_div₀, hg, div_self ((Valuation.ne_zero_iff w).2 L.lam_ne)]
  have hR : ∀ i, HasIntegralCoeffs w (MvPowerSeries.map (g : P →+* P)
      (recentreTail w s₀ (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) i))) :=
    fun i u => by
      rw [coeff_map]
      exact (hg _).trans_le (hasIntegralCoeffs_recentreTail hsc (L.hasIntegralCoeffs_orbit i) hs₀ u)
  have hR0 : ∀ i, constantCoeff (MvPowerSeries.map (g : P →+* P)
      (recentreTail w s₀ (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) i))) = 0 :=
    fun i => by
      rw [constantCoeff_map]
      exact (congrArg g (constantCoeff_recentreTail s₀ _)).trans (map_zero g)
  set a : MvPowerSeries Unit P := C (g L.lam / L.lam) * X () with ha_def
  have ha0 : constantCoeff a = 0 := by simp [ha_def]
  have ha : ∀ u, w (coeff u a) ≤ 1 := fun u => by
    rw [ha_def, coeff_C_mul, map_mul, hε1, one_mul, coeff_X]
    split_ifs <;> simp
  have hF := hasIntegralCoeffs_recentreTail hsc (L.hasIntegralCoeffs_orbit l) hs
  show subst _ (D l) = subst (fun _ : Unit => a) _
  refine eq_of_forall_valueAt_eq Y.T.isLarge
    (fun u => LineFlows.coeff_subst_le w hR0 hR (hD l) u)
    (fun u => LineFlows.coeff_subst_le w (fun _ => ha0) (fun _ => ha) hF u) fun z hz => ?_
  have hz' : w (g.symm (z ())) < 1 := by
    rw [← hg, RingEquiv.apply_symm_apply]
    exact hz ()
  have hRv : ∀ i, valueAt w z (MvPowerSeries.map (g : P →+* P)
      (recentreTail w s₀ (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) i))) =
      g (L.orbitPoint (s₀ + g.symm (z ())) i) - g (L.orbitPoint s₀ i) := fun i => by
    rw [(valueAt_map_ringEquiv hsc g hg
      (hasIntegralCoeffs_recentreTail hsc (L.hasIntegralCoeffs_orbit i) hs₀) hz).2,
      valueAt_recentreTail hsc (L.hasIntegralCoeffs_orbit i) hs₀ hz', map_sub]
    rfl
  have hb : InOpenUnitPolydisc w fun i => g (L.orbitPoint (s₀ + g.symm (z ())) i) -
      g (L.orbitPoint s₀ i) := fun i => by
    refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [hg]
    · exact L.inOpenUnitPolydisc_orbitPoint (w.map_add_lt hs₀ hz') i
    · exact L.inOpenUnitPolydisc_orbitPoint hs₀ i
  have hza : w (g L.lam / L.lam * z ()) < 1 := by
    rw [map_mul, hε1, one_mul]
    exact hz ()
  rw [Model.valueAt_subst hsc hR hR0 (hD l).isUnitBounded hz, funext hRv, hDv l _ hb,
    Model.valueAt_subst hsc (fun _ => ha) (fun _ => ha0) hF.isUnitBounded hz]
  simp only [sub_add_cancel]
  rw [congrFun (L.orbit_transport_point g hg hτ hτ0 hτβ hs₀ hs h hz') l, h l,
    RingEquiv.apply_symm_apply, ((hasValueAt_X z ()).C_mul (g L.lam / L.lam)).valueAt_eq,
    valueAt_recentreTail hsc (L.hasIntegralCoeffs_orbit l) hs hza]
  rfl

end LineFlow

end Model

end Singularity


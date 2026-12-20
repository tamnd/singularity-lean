/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LeafEverywhere
import Singularity.Flows.Proof.Wound.LevelInverse
import Singularity.Flows.Proof.Wound.OrbitTransport

/-!
# Transport of a leaf between two points

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. Let `L` be a line flow of flat level data `Y`, `U` the orbit of the
origin, and `(u, A)` a leaf of a family `Z` over `U` at every point. An isometric automorphism `g`
of `P` with automorphisms `τ₀`, `τᵢ` of the closed unit polydisc that conjugate `Z` and fix `β` up
to `g` moves the leaf at `c₀` to the leaf at `c`, when `τᵢ(g(u(c₀))) = u(c)`. This file writes the
moved disc `τᵢ(g(u(c₀ + g⁻¹(z)))) - u(c)` as a reparametrisation of `u` recentred at `c`.

## Main results

* `Singularity.Polydisc.valueAt_of_comp_eq_comp`: if `F ∘ τ' = g(G) ∘ τ`, then
  `F(τ'(g(x))) = τ(g(G(x)))` at every point `x` of the open unit polydisc.
* `Singularity.Model.LineFlow.exists_transport_reparam`: the moved disc is a family `d` of
  integral series without constant terms with `d = u_c(θ)` for an integral series `θ` without
  constant term, where `u_c` is `u` recentred at `c`.

## Proof

Write `x` for `g(u(c₀))` and let `d` be `τᵢ` translated at `x`, applied to `g` of `u` recentred
at `c₀`, so that `u(c) + d(z) = τᵢ(g(u(c₀ + g⁻¹(z))))`. At the origin the leaf gives
`Z(u(c')) = U(A(c'))` for every `|c'| < 1`. The conjugation turns `Z(τᵢ(g(u(c'))))` into
`τ₀(g(U(A(c'))))`, and the transport of the orbit (`orbit_transport_point`) turns this into
`U(A(c) + ε g(A(c') - A(c₀)))` with `ε = g(λ) / λ`. So `Z` translated at `u(c)` and applied to `d`
equals `U` recentred at `A(c)` and applied to `f = ε g(A recentred at c₀)`, since both sides are
integral with the same values on the open unit disc. The factor clause of the leaf at `c` gives
`θ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Conjugate

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} (hsc : IsSphericallyComplete w) {j : ℕ}
include hsc

/-- **Values under a conjugation of families.** If `F ∘ τ' = g(G) ∘ τ` for an isometric
automorphism `g`, integral `τ`, `τ'` and `G`, and `τ'`, `G` with constant terms in the open unit
disc, then `F(τ'(g(x))) = τ(g(G(x)))` at every point `x` of the open unit polydisc. -/
theorem valueAt_of_comp_eq_comp (g : P ≃+* P) (hg : ∀ x, w (g x) = w x)
    {τ τ' F G : Fin j → MvPowerSeries (Fin j) P} (hτ : ∀ a, HasIntegralCoeffs w (τ a))
    (hτ' : ∀ a, HasIntegralCoeffs w (τ' a)) (hτ'0 : ∀ a, w (constantCoeff (τ' a)) < 1)
    (hF : ∀ m, IsUnitBounded w (F m)) (hG : ∀ m, HasIntegralCoeffs w (G m))
    (hG0 : ∀ m, w (constantCoeff (G m)) < 1)
    (h : ∀ m, comp w τ' (F m) = comp w (fun b => MvPowerSeries.map (g : P →+* P) (G b)) (τ m))
    {x : Fin j → P} (hx : InOpenUnitPolydisc w x) (m : Fin j) :
    valueAt w (fun b => valueAt w (fun i => g (x i)) (τ' b)) (F m) =
      valueAt w (fun b => g (valueAt w x (G b))) (τ m) := by
  have hgx : InOpenUnitPolydisc w fun i => g (x i) := fun i => by
    rw [hg]
    exact hx i
  have hgG : ∀ b, HasIntegralCoeffs w (MvPowerSeries.map (g : P →+* P) (G b)) := fun b v => by
    rw [coeff_map]
    exact (hg _).trans_le (hG b v)
  have hgG0 : ∀ b, w (constantCoeff (MvPowerSeries.map (g : P →+* P) (G b))) < 1 := fun b => by
    rw [constantCoeff_map]
    exact (hg _).trans_lt (hG0 b)
  rw [← valueAt_comp hsc hτ' hτ'0 (hF m) hgx, h m,
    valueAt_comp hsc hgG hgG0 (isUnitBounded_of_le (hτ m)) hgx]
  congr 1
  funext b
  rw [(valueAt_map_ringEquiv hsc g hg (hG b) hgx).2]
  simp only [RingEquiv.symm_apply_apply]

end Conjugate

end Polydisc

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}

namespace LineFlow

/-- **The moved disc is a reparametrisation.** Let `(u, A)` be a leaf of `Z` over the orbit `U`
at every point, and let `g`, `τ₀`, `τᵢ` conjugate `Z` and fix `β` up to `g`, with
`τᵢ(g(u(c₀))) = u(c)`. Then there are integral series `d` without constant terms with
`u(c) + d(z) = τᵢ(g(u(c₀ + g⁻¹(z))))` for `|z| < 1`, and an integral series `θ` without constant
term with `d = u_c(θ)`, where `u_c` is `u` recentred at `c`. -/
theorem exists_transport_reparam [Fact p.Prime] (L : LineFlow Y)
    {Z : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) P}
    (hZ : ∀ m, HasIntegralCoeffs w (Z m) ∧ constantCoeff (Z m) = 0)
    {u : Fin (j + 1) → PowerSeries P} {A : PowerSeries P}
    (hu : IsLeafEverywhere w Z (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A)
    {g : P ≃+* P} (hg : ∀ x, w (g x) = w x) {τ0 τi : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) P}
    (hτ0 : IsUnitPolydiscAutomorphism w τ0) (hτi : IsUnitPolydiscAutomorphism w τi)
    (htake : ∀ m, comp w τi (Z m) = comp w (fun b => MvPowerSeries.map (g : P →+* P) (Z b)) (τ0 m))
    (hβ : ∀ m, comp w τ0 (Y.β m) = MvPowerSeries.map (g : P →+* P) (Y.β m))
    {c₀ c : P} (hc₀ : w c₀ < 1) (hc : w c < 1)
    (hpt : ∀ m, valueAt w (fun b => g (valueAt w (fun _ : Unit => c₀) (u b))) (τi m) =
      valueAt w (fun _ : Unit => c) (u m)) :
    ∃ (d : Fin (j + 1) → PowerSeries P) (θ : PowerSeries P),
      (∀ m, PowerSeries.constantCoeff (d m) = 0 ∧ HasIntegralCoeffs w (d m)) ∧
      (PowerSeries.constantCoeff θ = 0 ∧ HasIntegralCoeffs w θ) ∧
      (∀ m, d m = PowerSeries.subst θ (recentreTail w c (u m))) ∧
      ∀ z : P, w z < 1 → ∀ m, valueAt w (fun _ : Unit => c) (u m) +
        valueAt w (fun _ : Unit => z) (d m) =
          valueAt w (fun b => g (valueAt w (fun _ : Unit => c₀ + g.symm z) (u b))) (τi m) := by
  have hsc := Y.T.isLarge.isSphericallyComplete
  have hui : ∀ b, HasIntegralCoeffs w (u b) := fun b => (hu.u_integral b).2
  have hu0 : ∀ b, constantCoeff (u b) = 0 := fun b => (hu.u_integral b).1
  have hpu : ∀ c', w c' < 1 → InOpenUnitPolydisc w fun b => valueAt w (fun _ : Unit => c') (u b) :=
    fun c' hc' => inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hui hu0 fun _ => hc'
  have hAv : ∀ c', w c' < 1 → w (valueAt w (fun _ : Unit => c') A) < 1 := fun c' hc' =>
    inOpenUnitPolydisc_valueAt_of_constantCoeff hsc (r := fun _ : Unit => A)
      (fun _ => hu.A_integral.2) (fun _ => hu.A_integral.1) (a := fun _ : Unit => c')
      (fun _ => hc') ()
  have hs₀ := hAv c₀ hc₀
  have hs := hAv c hc
  -- at the origin the leaf gives `Z(u(c')) = U(A(c'))`
  have hl0 := hu.leafDisc (fun m => (hZ m).2) fun m => L.constantCoeff_orbit m
  have hZv : ∀ c', w c' < 1 → ∀ m, valueAt w (fun b => valueAt w (fun _ : Unit => c') (u b)) (Z m) =
      L.orbitPoint (valueAt w (fun _ : Unit => c') A) m := fun c' hc' m => by
    rw [← Model.valueAt_subst hsc hui hu0 (hZ m).1.isUnitBounded fun _ => hc', hl0.subst_eq m]
    exact Model.valueAt_subst hsc (r := fun _ : Unit => A) (fun _ => hu.A_integral.2)
      (fun _ => hu.A_integral.1) (L.hasIntegralCoeffs_orbit m).isUnitBounded fun _ => hc'
  have hconj : ∀ c', w c' < 1 → ∀ m,
      valueAt w (fun b => valueAt w (fun i => g (valueAt w (fun _ : Unit => c') (u i))) (τi b))
        (Z m) = valueAt w (fun i => g (L.orbitPoint (valueAt w (fun _ : Unit => c') A) i)) (τ0 m) :=
    fun c' hc' m => by
      rw [valueAt_of_comp_eq_comp hsc g hg hτ0.1 hτi.1 hτi.2.1 (fun b => (hZ b).1.isUnitBounded)
        (fun b => (hZ b).1) (fun b => by rw [(hZ b).2, map_zero]; exact zero_lt_one) htake
        (hpu c' hc') m]
      congr 1
      funext b
      rw [hZv c' hc' b]
  -- the level-`0` point: `τ₀(g(U(A(c₀)))) = U(A(c))`
  have hlev : ∀ m, valueAt w (fun i => g (L.orbitPoint (valueAt w (fun _ : Unit => c₀) A) i))
      (τ0 m) = L.orbitPoint (valueAt w (fun _ : Unit => c) A) m := fun m => by
    rw [← hconj c₀ hc₀ m, ← hZv c hc m]
    congr 1
    exact funext hpt
  -- the moved disc `d`
  have hx₀ : InOpenUnitPolydisc w fun b => g (valueAt w (fun _ : Unit => c₀) (u b)) := fun b => by
    rw [hg]
    exact hpu c₀ hc₀ b
  have hR : ∀ b, HasIntegralCoeffs w (MvPowerSeries.map (g : P →+* P) (recentreTail w c₀ (u b))) :=
    fun b v => by
      rw [coeff_map]
      exact (hg _).trans_le (hasIntegralCoeffs_recentreTail hsc (hui b) hc₀ v)
  have hR0 : ∀ b, constantCoeff (MvPowerSeries.map (g : P →+* P) (recentreTail w c₀ (u b))) = 0 :=
    fun b => by
      rw [constantCoeff_map]
      exact (congrArg g (constantCoeff_recentreTail c₀ _)).trans (map_zero g)
  have hD : ∀ m, HasIntegralCoeffs w
      (shiftTail w (fun b => g (valueAt w (fun _ : Unit => c₀) (u b))) τi m) := fun m =>
    hasIntegralCoeffs_shiftTail hsc hx₀ (F := τi) (hτi.1 m)
  have hD0 : ∀ m, constantCoeff
      (shiftTail w (fun b => g (valueAt w (fun _ : Unit => c₀) (u b))) τi m) = 0 := fun m =>
    constantCoeff_shiftTail hsc hx₀ (F := τi) (isUnitBounded_of_le (hτi.1 m))
  set d : Fin (j + 1) → PowerSeries P := fun m =>
    subst (fun b => MvPowerSeries.map (g : P →+* P) (recentreTail w c₀ (u b)))
      (shiftTail w (fun b => g (valueAt w (fun _ : Unit => c₀) (u b))) τi m) with hd_def
  have hd : ∀ m, HasIntegralCoeffs w (d m) := fun m v =>
    LineFlows.coeff_subst_le w hR0 hR (hD m) v
  have hd0 : ∀ m, constantCoeff (d m) = 0 := fun m =>
    MvPowerSeries.constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hR0) hR0 (hD0 m)
  have hgs : ∀ z, w z < 1 → w (g.symm z) < 1 := fun z hz => by
    rw [← hg, RingEquiv.apply_symm_apply]
    exact hz
  have hRv : ∀ z, w z < 1 → ∀ b,
      valueAt w (fun _ : Unit => z) (MvPowerSeries.map (g : P →+* P) (recentreTail w c₀ (u b))) =
        g (valueAt w (fun _ : Unit => c₀ + g.symm z) (u b)) -
          g (valueAt w (fun _ : Unit => c₀) (u b)) := fun z hz b => by
    rw [(valueAt_map_ringEquiv hsc g hg (hasIntegralCoeffs_recentreTail hsc (hui b) hc₀)
      (fun _ => hz)).2, valueAt_recentreTail hsc (hui b) hc₀ (hgs z hz), map_sub]
  have key : ∀ z : P, w z < 1 → ∀ m, valueAt w (fun _ : Unit => c) (u m) +
      valueAt w (fun _ : Unit => z) (d m) =
        valueAt w (fun b => g (valueAt w (fun _ : Unit => c₀ + g.symm z) (u b))) (τi m) := by
    intro z hz m
    have hz1 : InOpenUnitPolydisc w fun _ : Unit => z := fun _ => hz
    have hv := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hR hR0 hz1
    have e : (fun i => g (valueAt w (fun _ : Unit => c₀) (u i)) + valueAt w (fun _ : Unit => z)
        (MvPowerSeries.map (g : P →+* P) (recentreTail w c₀ (u i)))) =
          fun i => g (valueAt w (fun _ : Unit => c₀ + g.symm z) (u i)) := funext fun i => by
      rw [hRv z hz i]
      ring
    rw [hd_def, Model.valueAt_subst hsc hR hR0 (hD m).isUnitBounded hz1,
      valueAt_shiftTail hsc hx₀ hv (F := τi) (hτi.1 m), hpt m, e]
    ring
  -- the reparametrisation `f = ε g(A recentred at c₀)`
  have hε : w (g L.lam / L.lam) = 1 := by
    rw [map_div₀, hg, div_self ((Valuation.ne_zero_iff w).2 L.lam_ne)]
  have hRA : HasIntegralCoeffs w (MvPowerSeries.map (g : P →+* P) (recentreTail w c₀ A)) :=
    fun v => by
      rw [coeff_map]
      exact (hg _).trans_le (hasIntegralCoeffs_recentreTail hsc hu.A_integral.2 hc₀ v)
  set f : MvPowerSeries Unit P := C (g L.lam / L.lam) * MvPowerSeries.map (g : P →+* P)
    (recentreTail w c₀ A) with hf_def
  have hf0 : PowerSeries.constantCoeff f = 0 := by
    show constantCoeff (C (g L.lam / L.lam) * _) = 0
    rw [map_mul, constantCoeff_map]
    exact mul_eq_zero_of_right _
      ((congrArg g (constantCoeff_recentreTail c₀ A)).trans (map_zero g))
  have hfi : HasIntegralCoeffs w f := fun v => by
    rw [hf_def, coeff_C_mul, map_mul, hε, one_mul]
    exact hRA v
  have hfv : ∀ z, w z < 1 → valueAt w (fun _ : Unit => z) f = g L.lam / L.lam *
      g (valueAt w (fun _ : Unit => c₀ + g.symm z) A - valueAt w (fun _ : Unit => c₀) A) :=
    fun z hz => by
      rw [hf_def, ((hRA.hasValueAt_valueAt hsc fun _ => hz).C_mul (g L.lam / L.lam)).valueAt_eq,
        (valueAt_map_ringEquiv hsc g hg (hasIntegralCoeffs_recentreTail hsc hu.A_integral.2 hc₀)
          (fun _ => hz)).2, valueAt_recentreTail hsc hu.A_integral.2 hc₀ (hgs z hz)]
  -- `Z` translated at `u(c)`, applied to `d`, is `U` recentred at `A(c)`, applied to `f`
  have hWU : ∀ m, subst d (shiftTail w (fun b => valueAt w (fun _ : Unit => c) (u b)) Z m) =
      PowerSeries.subst f (recentreTail w (valueAt w (fun _ : Unit => c) A)
        (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P) m)) := fun m => by
    have hW := hasIntegralCoeffs_shiftTail hsc (hpu c hc) (F := Z) (hZ m).1
    have hT := hasIntegralCoeffs_recentreTail hsc (L.hasIntegralCoeffs_orbit m) hs
    show subst _ _ = subst (fun _ : Unit => f) _
    refine eq_of_forall_valueAt_eq Y.T.isLarge (fun v => LineFlows.coeff_subst_le w hd0 hd hW v)
      (fun v => LineFlows.coeff_subst_le w (fun _ => hf0) (fun _ => hfi) hT v) fun z hz => ?_
    obtain ⟨z₁, rfl⟩ : ∃ z₁ : P, z = fun _ => z₁ := ⟨z (), funext fun _ => rfl⟩
    have hz₁ : w z₁ < 1 := hz ()
    have hc' : w (c₀ + g.symm z₁) < 1 := w.map_add_lt hc₀ (hgs z₁ hz₁)
    have hA' : w (valueAt w (fun _ : Unit => c₀ + g.symm z₁) A -
        valueAt w (fun _ : Unit => c₀) A) < 1 := w.map_sub_lt (hAv _ hc') hs₀
    have hO : valueAt w (fun i => g (L.orbitPoint (valueAt w (fun _ : Unit => c₀ + g.symm z₁) A)
        i)) (τ0 m) = L.orbitPoint (valueAt w (fun _ : Unit => c) A + g L.lam / L.lam *
          g (valueAt w (fun _ : Unit => c₀ + g.symm z₁) A - valueAt w (fun _ : Unit => c₀) A))
            m := by
      simpa only [add_sub_cancel] using
        congrFun (L.orbit_transport_point g hg hτ0.1 hτ0.2.1 hβ hs₀ hs hlev hA') m
    have hfz : w (valueAt w (fun _ : Unit => z₁) f) < 1 := by
      rw [hfv z₁ hz₁, map_mul, hε, one_mul, hg]
      exact hA'
    rw [Model.valueAt_subst hsc hd hd0 hW.isUnitBounded hz,
      valueAt_shiftTail hsc (hpu c hc) (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hd hd0 hz)
        (F := Z) (hZ m).1, funext (key z₁ hz₁), hconj _ hc' m, hO, hZv c hc m,
      Model.valueAt_subst hsc (r := fun _ : Unit => f) (fun _ => hfi) (fun _ => hf0)
        hT.isUnitBounded hz, valueAt_recentreTail hsc (L.hasIntegralCoeffs_orbit m) hs hfz,
      hfv z₁ hz₁]
    rfl
  obtain ⟨θ, hθ0, hθi, -, hθ⟩ := (hu.leaf c hc).factor_powerSeries P w (RingHom.id P)
    (fun _ => rfl) d f (fun m => ⟨hd0 m, hd m⟩) hf0 hfi fun m => by
      rw [MvPowerSeries.map_id, PowerSeries.map_id]
      exact hWU m
  exact ⟨d, θ, fun m => ⟨hd0 m, hd m⟩, ⟨hθ0, hθi⟩,
    fun m => (hθ m).trans (by rw [PowerSeries.map_id, id]), key⟩

end LineFlow

end Model

end Singularity

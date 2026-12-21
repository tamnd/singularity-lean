/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.RadiusTransfer

/-!
# Lifting a splitting radius along a tower step

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. Let `l` be an admissible tower whose `i`-th step is the Artin-Schreier
substitution `F` in the coordinate `a` with parameter `π`, and let `(u, A)` be a leaf of the
first `i` steps over the orbit of the origin at every point. If an isometric automorphism `g` of
`P` and automorphisms `τ₀`, `τᵢ`, `τₛ` of the closed unit polydisc conjugate the steps, fix `β` up
to `g` and send `g(u(c₀))` to `u(c)`, every splitting radius of `u_a` at `c` is one at `c₀`.

## Main results

* `Singularity.Polydisc.valuation_lt_one_of_artinSchreier`: a root of `y^p - π^(p-1) y = x` with
  `|π| < 1` and `|x| < 1` has `|y| < 1`.
* `Singularity.Model.LineFlow.splittingRadii_subset`: the splitting radii of `u_a` at `c` are
  splitting radii of `u_a` at `c₀`.

## Proof

The transport writes `u(c) + d(z)` as `τᵢ(g(u(c₀ + g⁻¹(z))))` with `d = u_c(θ)`. Splitting
`y(θ)` into its constant term `y₀` and a tail `Ŷ`, the pointed inverse of `τₛ` at the point `u(c)`
with `y₀` in the coordinate `a` turns `Ŷ` into a series `G` which, after rescaling by `ρ` with
`|ρ| = r`, solves the equation of `g(u_a)` at `g(c₀)`, by injectivity of `τᵢ`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal Filter Topology

noncomputable section

universe u

namespace Singularity

namespace Polydisc

/-- A root `y` of `y^p - π^(p-1) y = x` with `p ≥ 2`, `|π| < 1` and `|x| < 1` has `|y| < 1`, since
otherwise `|y^p|` would exceed `|π^(p-1) y|` and both `|x|` and `1`. -/
theorem valuation_lt_one_of_artinSchreier {P : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ}
    (hp : 1 < p) {π y x : P} (hπ : w π < 1) (h : y ^ p - π ^ (p - 1) * y = x) (hx : w x < 1) :
    w y < 1 := by
  by_contra! h1
  have hlt : w (π ^ (p - 1) * y) < w (y ^ p) := by
    rw [map_mul, map_pow, map_pow]
    exact (mul_lt_of_lt_one_left (one_pos.trans_le h1) (pow_lt_one₀ zero_le hπ (by omega))).trans_le
      (le_self_pow₀ h1 (by omega))
  have e := Valuation.map_sub_eq_of_lt_left w hlt
  rw [h, map_pow] at e
  exact (not_lt.2 (one_le_pow₀ h1 : (1 : ℝ≥0) ≤ w y ^ p)) (e ▸ hx)

end Polydisc

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}

namespace LineFlow

/-- **Splitting radii move down along the conjugation.** For a leaf `(u, A)` of the first `i`
steps of an admissible tower whose `i`-th step is Artin-Schreier in the coordinate `a` with
parameter `π`, if `g`, `τ₀`, `τᵢ`, `τₛ` conjugate the steps, fix `β` up to `g` and send `g(u(c₀))`
to `u(c)`, every splitting radius of `u_a` at `c` is a splitting radius of `u_a` at `c₀`. -/
theorem splittingRadii_subset [Fact p.Prime] [CharP P p] (L : LineFlow Y)
    {l : List (TowerStep P (j + 1))} (hl : IsAdmissibleTower w l) {i : ℕ} (hi : i < l.length)
    {a : Fin (j + 1)} {π : P} (hs : l[i] = TowerStep.artinSchreier a π)
    {u : Fin (j + 1) → PowerSeries P} {A : PowerSeries P}
    (hu : IsLeafEverywhere w (towerSubst p (l.take i))
      (LineFlows.orbit L.φ (PowerSeries.X : PowerSeries P)) u A)
    {g : P ≃+* P} (hg : ∀ x, w (g x) = w x)
    {τ0 τi τs : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) P}
    (hτ0 : IsUnitPolydiscAutomorphism w τ0) (hτi : IsUnitPolydiscAutomorphism w τi)
    (hτs : IsUnitPolydiscAutomorphism w τs)
    (hstep : ∀ m, comp w τs (l[i].family p m) =
      comp w (fun b => MvPowerSeries.map (g : P →+* P) (l[i].family p b)) (τi m))
    (htake : ∀ m, comp w τi (towerSubst p (l.take i) m) =
      comp w (fun b => MvPowerSeries.map (g : P →+* P) (towerSubst p (l.take i) b)) (τ0 m))
    (hβ : ∀ m, comp w τ0 (Y.β m) = MvPowerSeries.map (g : P →+* P) (Y.β m))
    {c₀ c : P} (hc₀ : w c₀ < 1) (hc : w c < 1)
    (hpt : ∀ m, valueAt w (fun b => g (valueAt w (fun _ : Unit => c₀) (u b))) (τi m) =
      valueAt w (fun _ : Unit => c) (u m)) :
    splittingRadii w p π c (u a) ⊆ splittingRadii w p π c₀ (u a) := by
  rintro r ⟨hr0, hr1, y, hy, hyr⟩
  have hP := Y.T.isLarge
  have hsc := hP.isSphericallyComplete
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have : CharP (PowerSeries P) p := charP_of_injective_ringHom (PowerSeries.C_injective (R := P)) p
  have hπ : w π < 1 := by have h := hl _ (List.getElem_mem hi); rw [hs] at h; exact h
  have hF : ∀ m, comp w τs (artinSchreierSubst p a π m) =
      comp w (fun b => MvPowerSeries.map (g : P →+* P) (artinSchreierSubst p a π b)) (τi m) :=
    fun m => by have h := hstep m; rw [hs] at h; exact h
  have hFi : ∀ m, HasIntegralCoeffs w (artinSchreierSubst p a π m) := fun m =>
    hasIntegralCoeffs_artinSchreierSubst a hπ.le m
  have hF0 : ∀ m, constantCoeff (artinSchreierSubst p a π m) = 0 := fun m =>
    constantCoeff_artinSchreierSubst hp0 a π m
  have hui : ∀ b, HasIntegralCoeffs w (u b) := fun b => (hu.u_integral b).2
  have hu0 : ∀ b, constantCoeff (u b) = 0 := fun b => (hu.u_integral b).1
  have hgs : ∀ z, w (g.symm z) = w z := fun z => by rw [← hg, RingEquiv.apply_symm_apply]
  have hpc : InOpenUnitPolydisc w fun b => valueAt w (fun _ : Unit => c) (u b) :=
    inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hui hu0 fun _ => hc
  obtain ⟨d, θ, hd, hθ, hdθ, key⟩ := L.exists_transport_reparam
    (fun m => hasIntegralCoeffs_towerSubst hp0 (fun s hs' => hl s (List.mem_of_mem_take hs')) m)
    hu hg hτ0 hτi htake hβ hc₀ hc hpt
  -- `y(θ)` solves the equation with right side `u_a(c) + d_a`
  have hθs : PowerSeries.HasSubst θ := PowerSeries.HasSubst.of_constantCoeff_zero' hθ.1
  have hrec : recentre w c (u a) =
      recentreTail w c (u a) + PowerSeries.C (valueAt w (fun _ : Unit => c) (u a)) := by
    rw [recentreTail, constantCoeff_recentre hsc (hui a) hc, sub_add_cancel]
  obtain ⟨Yθ, hYθd⟩ : ∃ Y' : PowerSeries P, PowerSeries.subst θ y = Y' := ⟨_, rfl⟩
  have hYθ : Yθ ^ p - PowerSeries.C (π ^ (p - 1)) * Yθ =
      d a + PowerSeries.C (valueAt w (fun _ : Unit => c) (u a)) := by
    have e := congrArg (PowerSeries.subst θ) hy
    rw [hrec, PowerSeries.subst_add hθs, PowerSeries.subst_sub hθs, PowerSeries.subst_mul hθs,
      PowerSeries.subst_pow hθs, PowerSeries.subst_C, PowerSeries.subst_C, hYθd, ← hdθ a] at e
    exact e
  -- its constant term `y₀` and the rest `Ŷ`
  obtain ⟨y0, hy0d⟩ : ∃ y0 : P, PowerSeries.constantCoeff Yθ = y0 := ⟨_, rfl⟩
  have hy0 : y0 ^ p - π ^ (p - 1) * y0 = valueAt w (fun _ : Unit => c) (u a) := by
    have e := congrArg PowerSeries.constantCoeff hYθ
    rwa [map_add, map_sub, map_mul, map_pow, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_C, (hd a).1, zero_add, hy0d] at e
  have hy0' : w y0 < 1 := valuation_lt_one_of_artinSchreier hp1 hπ hy0 (hpc a)
  obtain ⟨Ŷ, hŶd⟩ : ∃ Y' : PowerSeries P, Yθ - PowerSeries.C y0 = Y' := ⟨_, rfl⟩
  have hŶ : Ŷ ^ p - PowerSeries.C (π ^ (p - 1)) * Ŷ = d a := by
    have e := congrArg PowerSeries.C hy0
    rw [← hŶd, sub_pow_char]
    simp only [map_sub, map_mul, map_pow] at e hYθ ⊢
    linear_combination hYθ - e
  have hŶ0 : PowerSeries.constantCoeff Ŷ = 0 := by
    rw [← hŶd, map_sub, hy0d, PowerSeries.constantCoeff_C, sub_self]
  have hŶr : Tendsto (fun m => w (PowerSeries.coeff m Ŷ) * r ^ m) atTop (𝓝 0) := by
    refine (tendsto_coeff_powerSeriesSubst hθ.2 hθ.1 hr0 hr1 hyr).congr' ?_
    filter_upwards [eventually_ne_atTop 0] with m hm
    rw [hYθd, ← hŶd, map_sub, PowerSeries.coeff_C, ite_eq_right hm, sub_zero]
  have hgŶ := gaussNorm_lt_one_of_artinSchreier hp1 hπ (hd a).2 (hd a).1 hŶ hr0 hr1 hŶr
  -- rescaling by `ρ` with `|ρ| = r`
  obtain ⟨ρ, hρ0, hρr⟩ := hP.exists_ne_zero_valuation_eq hr0.ne'
  have hρ1 : w ρ ≤ 1 := hρr ▸ hr1.le
  have hρz : ∀ z, w z < 1 → w (ρ * z) < 1 := fun z hz => by
    rw [map_mul]; exact (mul_le_of_le_one_left zero_le hρ1).trans_lt hz
  have hz' : ∀ z : P, w z < 1 → InOpenUnitPolydisc w fun _ : Unit => z := fun z hz _ => hz
  have hŶ'i : HasIntegralCoeffs w (PowerSeries.rescale ρ Ŷ) :=
    hasIntegralCoeffs_rescale_of_gaussNorm_le hρ0
      (by rw [hρr]; exact (Arc.isGaussRestricted_unit_iff w).2 hŶr) (by rw [hρr]; exact hgŶ.le)
  -- the family `Δ = d` with `Ŷ` in the coordinate `a`
  obtain ⟨Δ, hΔd⟩ : ∃ Δ : Fin (j + 1) → PowerSeries P, Δ = Function.update d a Ŷ := ⟨_, rfl⟩
  have hΔa : Δ a = Ŷ := by rw [hΔd, Function.update_self]
  have hΔb : ∀ b, b ≠ a → Δ b = d b := fun b hb => by rw [hΔd, Function.update_of_ne hb]
  have hΔ0 : ∀ b, PowerSeries.constantCoeff (Δ b) = 0 := fun b => by
    rcases eq_or_ne b a with rfl | hb
    · rw [hΔa]; exact hŶ0
    · rw [hΔb b hb]; exact (hd b).1
  have hΔ'i : ∀ b, HasIntegralCoeffs w (PowerSeries.rescale ρ (Δ b)) := fun b => by
    rcases eq_or_ne b a with rfl | hb
    · rw [hΔa]; exact hŶ'i
    · rw [hΔb b hb]; exact (hd b).2.rescale hρ1
  have hΔ'0 : ∀ b, PowerSeries.constantCoeff (PowerSeries.rescale ρ (Δ b)) = 0 := fun b => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hΔ0 b]
  set tt : P → Fin (j + 1) → P :=
    fun z b => valueAt w (fun _ : Unit => z) (PowerSeries.rescale ρ (Δ b)) with htt
  have ht : ∀ z, w z < 1 → InOpenUnitPolydisc w (tt z) := fun z hz =>
    inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hΔ'i hΔ'0 (hz' z hz)
  -- the point `q` over `u(c)` and the pointed inverse of `τₛ` at `q`
  set q : Fin (j + 1) → P :=
    Function.update (fun b => valueAt w (fun _ : Unit => c) (u b)) a y0 with hqd
  have hq : InOpenUnitPolydisc w q := fun b => by
    rcases eq_or_ne b a with rfl | hb
    · rw [hqd, Function.update_self]; exact hy0'
    · rw [hqd, Function.update_of_ne hb]; exact hpc b
  obtain ⟨x, hx, -, E, hEi, -, hEv⟩ := hτs.exists_pointedInverse hsc hq
  -- `F(q + Δ(ρz)) = u(c) + d(ρz)`
  have hFq : ∀ z, w z < 1 → ∀ m, valueAt w (fun b => q b + tt z b) (artinSchreierSubst p a π m) =
      valueAt w (fun _ : Unit => c) (u m) + valueAt w (fun _ : Unit => ρ * z) (d m) := by
    intro z hz m
    rw [(hasValueAt_artinSchreierSubst (p := p) hsc a π (inOpenUnitPolydisc_add hq (ht z hz))
      m).valueAt_eq]
    split_ifs with hm
    · rw [hm]
      have hV := hŶ'i.hasValueAt_valueAt hsc (hz' z hz)
      have e : PowerSeries.rescale ρ Ŷ ^ p = PowerSeries.rescale ρ (d a) +
          PowerSeries.C (π ^ (p - 1)) * PowerSeries.rescale ρ Ŷ := by
        rw [← map_pow, ← rescale_C ρ (π ^ (p - 1)), ← map_mul, ← map_add, ← hŶ, sub_add_cancel]
      have hVp := (HasValueAt.pow hsc hŶ'i (hz' z hz) hV p).valueAt_eq.symm.trans
        ((congrArg (valueAt w fun _ : Unit => z) e).trans
          ((((hd a).2.rescale hρ1).hasValueAt_valueAt hsc (hz' z hz)).add (hV.C_mul _)).valueAt_eq)
      simp only [hqd, htt, Function.update_self, hΔa]
      rw [← valueAt_powerSeriesRescale hsc (hd a).2 hρ1 hz, add_pow_char]
      linear_combination hVp + hy0
    · simp only [hqd, htt, Function.update_of_ne hm, hΔb m hm]
      rw [valueAt_powerSeriesRescale hsc (hd m).2 hρ1 hz]
  -- the conjugation of `F` and injectivity of `τᵢ` give the equation at `ρz`
  have hroot : ∀ z, w z < 1 →
      (x a + valueAt w (tt z) (E a)) ^ p - g π ^ (p - 1) * (x a + valueAt w (tt z) (E a)) =
        g (valueAt w (fun _ : Unit => c₀ + g.symm (ρ * z)) (u a)) := by
    intro z hz
    obtain ⟨hxo, hxτ⟩ := hEv (tt z) (ht z hz)
    set X' : Fin (j + 1) → P := fun m => x m + valueAt w (tt z) (E m) with hX'
    have hxg : InOpenUnitPolydisc w fun m => g.symm (X' m) := fun m => (hgs _).trans_lt (hxo m)
    have hc' : w (c₀ + g.symm (ρ * z)) < 1 := w.map_add_lt hc₀ (by rw [hgs]; exact hρz z hz)
    have hinj := hτi.point_eq_of_valueAt_eq hsc
      (x := fun b => g (valueAt w (fun m => g.symm (X' m)) (artinSchreierSubst p a π b)))
      (x' := fun b => g (valueAt w (fun _ : Unit => c₀ + g.symm (ρ * z)) (u b)))
      (fun b => (hg _).trans_lt (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hFi hF0 hxg b))
      (fun b => (hg _).trans_lt
        (inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hui hu0 (fun _ => hc') b)) fun m => by
        rw [← valueAt_of_comp_eq_comp hsc g hg hτi.1 hτs.1 hτs.2.1
          (fun b => (hFi b).isUnitBounded) hFi (fun b => by rw [hF0 b, map_zero]; exact zero_lt_one)
          hF hxg m, ← key (ρ * z) (hρz z hz) m, ← hFq z hz m]
        congr 1; funext b; simp only [RingEquiv.apply_symm_apply]; exact hxτ b
    have e := congrFun hinj a
    rw [(hasValueAt_artinSchreierSubst (p := p) hsc a π hxg a).valueAt_eq, ite_eq_left rfl] at e
    simp only [map_sub, map_mul, map_pow, RingEquiv.apply_symm_apply] at e
    rw [← map_mul g.symm] at e
    exact e
  -- the solution `G = (x + E(Δ))_a` at `g(c₀)`
  have hCE : HasIntegralCoeffs w (C (x a) + E a) := (hasIntegralCoeffs_C (hx a).le).add (hEi a)
  obtain ⟨G, hGd⟩ : ∃ G : PowerSeries P, subst Δ (C (x a) + E a) = G := ⟨_, rfl⟩
  have hGr : PowerSeries.rescale ρ G =
      subst (fun b => PowerSeries.rescale ρ (Δ b)) (C (x a) + E a) := hGd ▸ rescale_subst hΔ0 ρ _
  have hS : HasIntegralCoeffs w (subst (fun b => PowerSeries.rescale ρ (Δ b)) (C (x a) + E a)) :=
    fun v => LineFlows.coeff_subst_le w hΔ'0 hΔ'i hCE v
  have hR : HasIntegralCoeffs w (PowerSeries.map (g : P →+* P) (recentre w c₀ (u a))) :=
    fun v => (hg _).trans_le (hasIntegralCoeffs_recentre hsc (hui a) hc₀ v)
  have hgπ : w (g π ^ (p - 1)) ≤ 1 := by rw [map_pow, hg]; exact pow_le_one₀ zero_le hπ.le
  have hGid : G ^ p = PowerSeries.C (g π ^ (p - 1)) * G +
      PowerSeries.map (g : P →+* P) (recentre w c₀ (u a)) := by
    apply PowerSeries.rescale_injective hρ0
    rw [map_add, map_pow, map_mul, rescale_C, hGr]
    refine eq_of_forall_valueAt_eq hP (hS.pow p)
      (((hasIntegralCoeffs_C hgπ).mul hS).add (hR.rescale hρ1)) fun z hz => ?_
    obtain ⟨z₁, rfl⟩ : ∃ z₁ : P, z = fun _ => z₁ := ⟨z (), funext fun _ => rfl⟩
    have hz₁ : w z₁ < 1 := hz ()
    have hgz : w (g.symm (ρ * z₁)) < 1 := (hgs _).trans_lt (hρz z₁ hz₁)
    have hSv := hS.hasValueAt_valueAt hsc hz
    have hSz : valueAt w (fun _ : Unit => z₁)
        (subst (fun b => PowerSeries.rescale ρ (Δ b)) (C (x a) + E a)) =
          x a + valueAt w (tt z₁) (E a) := by
      rw [Model.valueAt_subst hsc hΔ'i hΔ'0 hCE.isUnitBounded hz]
      exact ((hasValueAt_C _ (x a)).add ((hEi a).hasValueAt_valueAt hsc (ht z₁ hz₁))).valueAt_eq
    have hRz : valueAt w (fun _ : Unit => z₁)
        (PowerSeries.rescale ρ (PowerSeries.map (g : P →+* P) (recentre w c₀ (u a)))) =
          g (valueAt w (fun _ : Unit => c₀ + g.symm (ρ * z₁)) (u a)) := by
      rw [valueAt_powerSeriesRescale hsc hR hρ1 hz₁]
      refine (valueAt_map_ringEquiv hsc g hg (hasIntegralCoeffs_recentre hsc (hui a) hc₀)
        (hz' _ (hρz z₁ hz₁))).2.trans ?_
      show g (valueAt w (fun _ : Unit => g.symm (ρ * z₁)) (recentre w c₀ (u a))) = _
      rw [valueAt_recentre (z := g.symm (ρ * z₁)) hsc (hui a) hc₀ hgz]
    refine (HasValueAt.pow hsc hS hz hSv p).valueAt_eq.trans (Eq.trans ?_ ((hSv.C_mul _).add
      ((hR.rescale hρ1).hasValueAt_valueAt hsc hz)).valueAt_eq.symm)
    rw [hSz, hRz]
    linear_combination hroot z₁ hz₁
  -- `G` converges on the disc of radius `r`
  have hr' : (0 : ℝ) < r := NNReal.coe_pos.2 hr0
  have hrr : (r : ℝ) < 1 := NNReal.coe_lt_one.2 hr1
  have hΔr : ∀ b, IsGaussRestricted (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ))
      (Δ b) := fun b => by
    rcases eq_or_ne b a with rfl | hb
    · rw [hΔa]; exact (Arc.isGaussRestricted_unit_iff w).2 hŶr
    · rw [hΔb b hb]; exact (hd b).2.isGaussRestricted r.coe_nonneg hrr
  have hΔn : ∀ b, gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) (Δ b) ≤
      max (r : ℝ) (gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) Ŷ) :=
    fun b => by
      rcases eq_or_ne b a with rfl | hb
      · rw [hΔa]; exact le_max_right _ _
      · rw [hΔb b hb]
        exact ((hd b).2.gaussNorm_le (hd b).1 r.coe_nonneg hrr.le).trans (le_max_left _ _)
  have hGt : Tendsto (fun m => w (PowerSeries.coeff m G) * r ^ m) atTop (𝓝 0) := by
    rw [← hGd]
    exact (Arc.isGaussRestricted_unit_iff w).1 (isGaussRestricted_subst_of_integral
      (fun _ => hr') (hasSubst_of_constantCoeff_zero hΔ0) hΔr (le_max_of_le_left r.coe_nonneg)
      (max_lt hrr hgŶ) hΔn hCE)
  -- `g` moves the splitting radius back to `c₀`
  rw [← splittingRadii_map hsc g hg p π c₀ (u a)]
  refine ⟨hr0, hr1, G, ?_, hGt⟩
  rw [hGid, add_sub_cancel_left]
  exact (recentre_map hsc (g := (g : P →+* P)) hg c₀ (u a)).symm

end LineFlow

end Model

end Singularity

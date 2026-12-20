/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.TaylorArc
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange
import Singularity.Flows.Proof.Wound.LeafTower

/-!
# Convergence on discs under substitution

Part of item F41 of the plan for Statement F (issue #1434). The splitting radii of
`y^p - π^(p-1) y = H(c + T)` (`Singularity.Polydisc.splittingRadii`) are radii of convergence of
solutions. To compare them at two points one substitutes integral series into a solution and maps
it by an isometric automorphism of the field. This file shows that both operations keep the
radius of convergence.

All norms are the sup norms `|f|_r = sup_t |a_t| r^t` of `Singularity/Flows/Proof/Polydisc` for
the absolute value `w`.

* A series with integral coefficients in finitely many variables converges on every polydisc of
  radius `s < 1`. Without constant term its norm there is at most `s`, since every term has
  degree at least `1`.
* If the `g_i` converge on a polydisc, have zero constant terms and norms at most `s < 1`, then
  `f(g)` converges on that polydisc for every integral `f`. If `θ` is integral without constant
  term and `y` converges on the disc of radius `r < 1`, then so does `y(θ)`, with
  `|y(θ)|_r ≤ |y|_r`. Both follow from the substitution bound
  `Singularity.Polydisc.IsGaussRestricted.subst`.
* If `|π| < 1`, `G` is integral without constant term, `y^p - π^(p-1) y = G` and `y` converges on
  the disc of radius `r < 1`, then `|y|_r < 1`. Otherwise `|y|_r ≥ 1`, and the Gauss lemma
  `|y^p|_r = |y|_r^p` together with `|G|_r ≤ r < 1` and `|π^(p-1) y|_r < |y|_r` gives
  `|y|_r^p < |y|_r`, which is impossible.
* An isometric ring map `g` of a spherically complete field commutes with recentring, so the
  equation for `g(H)` at `g(c)` splits on every disc on which the equation for `H` at `c` splits.
  For an isometric automorphism the splitting radii agree.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal Filter Topology

noncomputable section

namespace Singularity.Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0}

section Integral

variable {σ τ : Type*}

/-- A series with integral coefficients in finitely many variables converges on the polydisc of
constant radius `s`, for every `0 ≤ s < 1`. -/
theorem HasIntegralCoeffs.isGaussRestricted [Finite σ] {f : MvPowerSeries σ P}
    (hf : HasIntegralCoeffs w f) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    IsGaussRestricted (seminormOfValuation w (RingHom.id P)) (fun _ => s) f := by
  simpa using IsGaussBounded.isGaussRestricted_mul_radius hs0 hs1 hf.isUnitBounded

/-- A series with integral coefficients and no constant term has norm at most `s` on the polydisc
of constant radius `s`, for every `0 ≤ s ≤ 1`. -/
theorem HasIntegralCoeffs.gaussNorm_le {f : MvPowerSeries σ P} (hf : HasIntegralCoeffs w f)
    (h0 : constantCoeff f = 0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => s) f ≤ s := by
  refine gaussNorm_le_of_forall_le hs0 fun t => ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [gaussTerm, coeff_zero_eq_constantCoeff_apply, h0, map_zero, zero_mul]
    exact hs0
  · have hdeg : t.degree ≠ 0 := fun h => ht ((Finsupp.degree_eq_zero_iff t).1 h)
    have hpow : (t.prod fun _ e => s ^ e) = s ^ t.degree := by
      rw [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]
    have hc : (w (coeff t f) : ℝ) ≤ 1 := by exact_mod_cast hf t
    show seminormOfValuation w (RingHom.id P) (coeff t f) * (t.prod fun _ e => s ^ e) ≤ s
    rw [hpow, seminormOfValuation_apply, RingHom.id_apply]
    exact (mul_le_of_le_one_left (pow_nonneg hs0 _) hc).trans (pow_le_of_le_one hs0 hs1 hdeg)

variable [Finite σ] {ρ : τ → ℝ} {g : σ → MvPowerSeries τ P} {s : ℝ} {f : MvPowerSeries σ P}

/-- **Substitution into an integral series.** If the `g_i` have zero constant terms, converge on
the polydisc of radii `ρ` and have norms at most `s < 1` there, then `f(g)` converges on that
polydisc for every integral `f`. -/
theorem isGaussRestricted_subst_of_integral (hρ : ∀ j, 0 < ρ j) (hs : HasSubst g)
    (hg : ∀ i, IsGaussRestricted (seminormOfValuation w (RingHom.id P)) ρ (g i)) (hs0 : 0 ≤ s)
    (hs1 : s < 1) (hle : ∀ i, gaussNorm (seminormOfValuation w (RingHom.id P)) ρ (g i) ≤ s)
    (hf : HasIntegralCoeffs w f) :
    IsGaussRestricted (seminormOfValuation w (RingHom.id P)) ρ (subst g f) :=
  IsGaussRestricted.subst (isNonarchimedean_seminormOfValuation w) hρ hs hg hle
    (hf.isGaussRestricted hs0 hs1)

/-- Under the hypotheses of `Singularity.Polydisc.isGaussRestricted_subst_of_integral`, if `f`
has no constant term then `|f(g)|_ρ ≤ s`. -/
theorem gaussNorm_subst_le_of_integral (hρ : ∀ j, 0 < ρ j) (hs : HasSubst g)
    (hg : ∀ i, IsGaussRestricted (seminormOfValuation w (RingHom.id P)) ρ (g i)) (hs0 : 0 < s)
    (hs1 : s < 1) (hle : ∀ i, gaussNorm (seminormOfValuation w (RingHom.id P)) ρ (g i) ≤ s)
    (hf : HasIntegralCoeffs w f) (h0 : constantCoeff f = 0) :
    gaussNorm (seminormOfValuation w (RingHom.id P)) ρ (subst g f) ≤ s :=
  (gaussNorm_subst_le (isNonarchimedean_seminormOfValuation w) hρ hs
    (fun i => (hg i).isGaussBounded hρ) hle
    ((hf.isGaussRestricted hs0.le hs1).isGaussBounded fun _ => hs0)).trans
    (hf.gaussNorm_le h0 hs0.le hs1.le)

end Integral

section OneVariable

variable {θ y : PowerSeries P} {r : ℝ≥0}

/-- **Reparametrising a solution.** If `θ` is integral without constant term and `y` converges on
the disc of radius `0 < r < 1`, then `y(θ)` converges on that disc and `|y(θ)|_r ≤ |y|_r`. -/
theorem isGaussRestricted_powerSeriesSubst (hθ : HasIntegralCoeffs w θ)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hr0 : 0 < r) (hr1 : r < 1)
    (hy : IsGaussRestricted (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) y) :
    IsGaussRestricted (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ))
        (PowerSeries.subst θ y) ∧
      gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) (PowerSeries.subst θ y) ≤
        gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) y := by
  have hρ : ∀ _ : Unit, (0 : ℝ) < r := fun _ => hr0
  have hs : HasSubst fun _ : Unit => θ := hasSubst_of_constantCoeff_zero fun _ => hθ0
  have hθr := hθ.isGaussRestricted r.coe_nonneg (NNReal.coe_lt_one.2 hr1)
  have hle : ∀ _ : Unit,
      gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) θ ≤ r := fun _ =>
    hθ.gaussNorm_le hθ0 r.coe_nonneg (NNReal.coe_le_one.2 hr1.le)
  exact ⟨IsGaussRestricted.subst (isNonarchimedean_seminormOfValuation w) hρ hs (fun _ => hθr)
      hle hy,
    gaussNorm_subst_le (isNonarchimedean_seminormOfValuation w) hρ hs
      (fun _ => hθr.isGaussBounded hρ) hle (hy.isGaussBounded hρ)⟩

/-- If `θ` is integral without constant term and `|y_m| r^m → 0` for some `0 < r < 1`, then
`|y(θ)_m| r^m → 0`. -/
theorem tendsto_coeff_powerSeriesSubst (hθ : HasIntegralCoeffs w θ)
    (hθ0 : PowerSeries.constantCoeff θ = 0) (hr0 : 0 < r) (hr1 : r < 1)
    (hy : Tendsto (fun m => w (PowerSeries.coeff m y) * r ^ m) atTop (𝓝 0)) :
    Tendsto (fun m => w (PowerSeries.coeff m (PowerSeries.subst θ y)) * r ^ m) atTop (𝓝 0) :=
  (Arc.isGaussRestricted_unit_iff w).1
    (isGaussRestricted_powerSeriesSubst hθ hθ0 hr0 hr1 ((Arc.isGaussRestricted_unit_iff w).2 hy)).1

/-- **Artin-Schreier solutions are small on small discs.** If `|π| < 1`, `G` is integral without
constant term, `y^p - π^(p-1) y = G` with `p ≥ 2`, and `|y_m| r^m → 0` for some `0 < r < 1`,
then `|y|_r < 1`. -/
theorem gaussNorm_lt_one_of_artinSchreier {p : ℕ} (hp : 1 < p) {π : P} (hπ : w π < 1)
    {G : PowerSeries P} (hG : HasIntegralCoeffs w G) (hG0 : PowerSeries.constantCoeff G = 0)
    (hy : y ^ p - PowerSeries.C (π ^ (p - 1)) * y = G) (hr0 : 0 < r) (hr1 : r < 1)
    (hyr : Tendsto (fun m => w (PowerSeries.coeff m y) * r ^ m) atTop (𝓝 0)) :
    gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) y < 1 := by
  have hv := isNonarchimedean_seminormOfValuation w
  have hρ : ∀ _ : Unit, (0 : ℝ) < r := fun _ => hr0
  have hr1' : (r : ℝ) < 1 := NNReal.coe_lt_one.2 hr1
  have hyb := ((Arc.isGaussRestricted_unit_iff w).2 hyr).isGaussBounded hρ
  have hGb := (hG.isGaussRestricted r.coe_nonneg hr1').isGaussBounded hρ
  have hM : gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) y ^ p ≤
      max (r : ℝ) ((w π : ℝ) ^ (p - 1) *
        gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) y) := by
    rw [← gaussNorm_pow_of_isGaussBounded hv hρ hyb p, sub_eq_iff_eq_add.1 hy]
    refine (gaussNorm_add_le_of_isGaussBounded hv hρ hGb (hyb.C_mul _)).trans
      (max_le_max (hG.gaussNorm_le hG0 r.coe_nonneg hr1'.le) ?_)
    rw [gaussNorm_C_mul]
    simp
  generalize gaussNorm (seminormOfValuation w (RingHom.id P)) (fun _ => (r : ℝ)) y = M at hM ⊢
  by_contra h1
  have h1 : 1 ≤ M := not_lt.1 h1
  have hπp : (w π : ℝ) ^ (p - 1) < 1 :=
    pow_lt_one₀ (NNReal.coe_nonneg _) (NNReal.coe_lt_one.2 hπ) (by omega)
  have h2 : (w π : ℝ) ^ (p - 1) * M < M := mul_lt_of_lt_one_left (one_pos.trans_le h1) hπp
  have h3 : M ≤ M ^ p := le_self_pow₀ h1 (by omega)
  rcases le_max_iff.1 (h3.trans hM) with h | h <;> linarith

end OneVariable

section Map

variable (hP : IsSphericallyComplete w) {g : P →+* P} (hg : ∀ x, w (g x) = w x)
include hP hg

/-- An isometric ring map commutes with recentring: `g(H)(g(c) + T) = g(H(c + T))`. -/
theorem recentre_map (c : P) (H : PowerSeries P) :
    recentre w (g c) (PowerSeries.map g H) = PowerSeries.map g (recentre w c H) := by
  ext m
  rw [PowerSeries.coeff_map, recentre, recentre, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← valuedSum_map g hg hP]
  simp only [map_mul, map_pow, map_natCast, PowerSeries.coeff_map]

/-- If the equation for `H` at `c` splits on the disc of radius `r`, so does the equation for
`g(H)` at `g(c)`, with `π` replaced by `g(π)`. -/
theorem ArtinSchreierSplitsAt.map {p : ℕ} {π c : P} {H : PowerSeries P} {r : ℝ≥0}
    (h : ArtinSchreierSplitsAt w p π c H r) :
    ArtinSchreierSplitsAt w p (g π) (g c) (PowerSeries.map g H) r := by
  obtain ⟨y, hy, ht⟩ := h
  refine ⟨PowerSeries.map g y, ?_, ?_⟩
  · rw [recentre_map hP hg, ← hy]
    simp only [map_sub, map_mul, map_pow, PowerSeries.map_C]
  · simpa only [PowerSeries.coeff_map, hg] using ht

omit hg in
/-- An isometric automorphism `g` keeps the splitting radii: those of `g(H)` at `g(c)` for `g(π)`
are those of `H` at `c` for `π`. -/
theorem splittingRadii_map (g : P ≃+* P) (hg : ∀ x, w (g x) = w x) (p : ℕ) (π c : P)
    (H : PowerSeries P) :
    splittingRadii w p (g π) (g c) (PowerSeries.map (g : P →+* P) H) = splittingRadii w p π c H := by
  have hg' : ∀ x, w ((g.symm : P →+* P) x) = w x := fun x => by
    show w (g.symm x) = w x
    rw [← hg (g.symm x), RingEquiv.apply_symm_apply]
  ext r
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have e : PowerSeries.map (g.symm : P →+* P) (PowerSeries.map (g : P →+* P) H) = H := by
      ext n
      simp
    simpa [e] using ArtinSchreierSplitsAt.map hP (g := (g.symm : P →+* P)) hg' h
  · exact ArtinSchreierSplitsAt.map hP (g := (g : P →+* P)) (fun x => hg x) h

end Map

end Singularity.Polydisc

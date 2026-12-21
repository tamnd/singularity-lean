/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Large.Norm
import Singularity.Flows.Proof.Tate.ArcBound
import Singularity.Flows.Proof.Wound.ArcLine

/-!
# Overconvergence of a line flow from a moving arc

Part of item R-W of the plan for Statement F (issue #1434), toward the hypothesis `hIM` of
`existsFibreSystem_of_leafDisc`. Let `Y` be flat level data at level `j + 1` with a line flow `L`
of speed `λ`, `E` a big isometric extension of `P`, and `a` integral series over `E` without
constant terms with `β_m(a) = η(t_m)` for `m < j`, while `g = β_j(a) - η(t_j)` has a coefficient
larger than `|λ|`. Given fibre descent over large complete fields, `ψ` overconverges on the `u_l`:
on a suitable line `γ Z`, equal values of `g` give equal values of `a`, and small values of `g`
put `a` on the orbit of the origin, so `Singularity.Tate.exists_coeff_bound_of_fibreConst` bounds
the coefficients `ψ_e(u_l)` of that orbit.

## Main results

* `Singularity.Model.LevelData.exists_overconvergent_of_line`: there are `r > 1` and `ρ < 1` with
  `|ψ_e(u_l)| r^e ≤ ρ` for every `l` and every `e > 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity.Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n}

/-- **Overconvergence from a moving arc.** If `a` fixes `β_m` for `m < j` and a coefficient of
`β_j(a) - η(t_j)` exceeds `|λ|`, then `|ψ_e(u_l)| r^e ≤ ρ` for some `r > 1` and `ρ < 1`. -/
theorem LevelData.exists_overconvergent_of_line [Fact p.Prime]
    (Y : LevelData p w η t (j + 1) hj .flat) (L : LineFlow Y) (E : BigIsometricExtension k w)
    (hD : ∀ (F : Type u) [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [Algebra k F]
      [CharP F p], IsLargeValuedField k (NormedField.valuation (K := F)) → Tate.FibreDescent p F)
    {m' : ℕ} {a : Fin (j + 1) → MvPowerSeries (Fin m') E.Q}
    (ha : ∀ l, constantCoeff (a l) = 0 ∧ ∀ u, E.val (coeff u (a l)) ≤ 1)
    (hfix : ∀ m, m ≠ Fin.last j → subst a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β m)) =
      C (E.i (η (t (Fin.castLE hj m)))))
    (hmove : ∃ u, E.val (E.i L.lam) < E.val (coeff u (subst a (MvPowerSeries.map
      (E.i : P →+* E.Q) (Y.β (Fin.last j))) - C (E.i (η (lastBase t hj)))))) :
    ∃ r ρ : ℝ≥0, 1 < r ∧ ρ < 1 ∧ ∀ l e, 0 < e →
      w ((PowerSeries.coeff e (L.ψ (Y.T.u l)) : Y.T.K') : P) * r ^ e ≤ ρ := by
  have hsc := E.isLarge.isSphericallyComplete
  have hlam : E.i L.lam ≠ 0 := (map_ne_zero E.i).2 L.lam_ne
  have : CharP P p := (expChar_prime_iff (R := P) Fact.out).1 inferInstance
  have hQ : CharP E.Q p := charP_of_injective_ringHom (E.i : P →+* E.Q).injective p
  set c := E.i (η (lastBase t hj))
  set B := subst a (MvPowerSeries.map (E.i : P →+* E.Q) (Y.β (Fin.last j))) with hB
  set O : Fin (j + 1) → MvPowerSeries (Fin 1) E.Q := fun l => MvPowerSeries.map
    (E.i : P →+* E.Q) (LineFlows.orbit L.φ (X 0 : MvPowerSeries (Fin 1) P) l) with hO
  obtain ⟨γ, hγ, d, hd⟩ := Y.exists_line_of_coeff_gt L E hmove
  have hW : ∀ i, HasIntegralCoeffs E.val (C (γ i) * X 0 : MvPowerSeries (Fin 1) E.Q) ∧
      constantCoeff (C (γ i) * X 0 : MvPowerSeries (Fin 1) E.Q) = 0 := fun i =>
    ⟨fun u => by rw [coeff_C_mul, map_mul, coeff_X]; split_ifs <;> simp [hγ i], by simp⟩
  have hline : ∀ {z : Fin 1 → E.Q}, InOpenUnitPolydisc E.val z →
      InOpenUnitPolydisc E.val fun i => γ i * z 0 := fun hz i => by
    rw [map_mul]; exact (mul_le_of_le_one_left zero_le (hγ i)).trans_lt (hz 0)
  have hal : ∀ l, IsUnitBounded E.val (a l) := fun l => isUnitBounded_of_le (ha l).2
  have hBb : IsUnitBounded E.val B := (unitNorm_subst_le (W := a) (fun l => ⟨(ha l).2, (ha l).1⟩)
    ((Y.isQuotientCoordinates.baseMap_eq (Fin.last j)).1.map (E.i : P →+* E.Q) E.val_i)).1
  have hgb : IsUnitBounded E.val (B - C c) := by
    rw [sub_eq_add_neg]; exact IsGaussBounded.add (isNonarchimedean_seminormOfValuation E.val)
      one_radius_pos hBb (IsGaussBounded.neg (isUnitBounded_C c))
  have hval : ∀ {z : Fin 1 → E.Q}, InOpenUnitPolydisc E.val z →
      valueAt E.val (fun i => γ i * z 0) (B - C c) = valueAt E.val (fun i => γ i * z 0) B - c :=
    fun hz => (exists_hasValueAt hsc hBb (hline hz)).elim fun y hy => by
      rw [(hy.sub_C c).valueAt_eq, hy.valueAt_eq]
  have hF1 : ∀ z z', InOpenUnitPolydisc E.val z → InOpenUnitPolydisc E.val z' →
      valueAt E.val z (lineSeries γ (B - C c)) = valueAt E.val z' (lineSeries γ (B - C c)) →
      ∀ l, valueAt E.val z (lineSeries γ (a l)) = valueAt E.val z' (lineSeries γ (a l)) := by
    intro z z' hz hz' h l
    rw [valueAt_lineSeries hsc hγ (hal l) hz, valueAt_lineSeries hsc hγ (hal l) hz']
    refine Y.fibreConst_of_injOn_flat E ha hfix (hline hz) (hline hz') ?_ l
    rwa [valueAt_lineSeries hsc hγ hgb hz, valueAt_lineSeries hsc hγ hgb hz', hval hz, hval hz',
      sub_left_inj] at h
  have hF2 : ∀ z : Fin 1 → E.Q, InOpenUnitPolydisc E.val z → ∀ s : E.Q, E.val s < 1 →
      valueAt E.val z (lineSeries γ (B - C c)) = E.i L.lam * s →
      ∀ l, valueAt E.val z (lineSeries γ (a l)) = valueAt E.val (fun _ => s) (O l) := by
    intro z hz s hs h l
    rw [valueAt_lineSeries hsc hγ (hal l) hz]
    refine Y.eq_orbit_of_injOn_flat L E ha hfix (hline hz) hs ?_ l
    rwa [valueAt_lineSeries hsc hγ hgb hz, hval hz, sub_eq_iff_eq_add'] at h
  have hAi : ∀ l u, E.val (coeff u (lineSeries γ (a l))) ≤ 1 := fun l u => by
    obtain ⟨h1, h2⟩ := unitNorm_subst_le hW (hal l)
    exact_mod_cast (h1.coeff_le u).trans (h2.trans (HasIntegralCoeffs.unitNorm_le_one (ha l).2))
  have hc0 : ∀ f : MvPowerSeries (Fin m') E.Q,
      constantCoeff (lineSeries γ f) = constantCoeff f :=
    constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero fun i => (hW i).2)
      fun i => (hW i).2
  have hB0 : constantCoeff B = c := by
    rw [hB, constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero
      fun l => (ha l).1) fun l => (ha l).1, constantCoeff_map, ← baseSeries_eq_β Y (Fin.last j),
      baseSeries, Y.constantCoeff_tay']
    rfl
  have hOi : ∀ l u, E.val (coeff u (O l)) ≤ 1 := fun l =>
    (L.hasIntegralCoeffs_orbit_X l).map (E.i : P →+* E.Q) E.val_i
  have hOc : ∀ l e, 0 < e → E.val (coeff (Finsupp.single 0 e) (O l)) =
      w ((PowerSeries.coeff e (L.ψ (Y.T.u l)) : Y.T.K') : P) := fun l e he => by
    simp only [hO, coeff_map, L.coeff_orbit_X l he]; exact E.val_i _
  have hdiv : ∀ x : E.Q, E.val x < E.val (E.i L.lam) → E.val (x / E.i L.lam) < 1 := fun x hx =>
    (map_div₀ E.val x _).symm ▸ (div_lt_one (E.val.pos_iff.2 hlam)).2 hx
  obtain ⟨M, hM⟩ := (unitNorm_subst_le hW hgb).1.exists_le
  let := E.isLarge.normedField
  have : IsUltrametricDist E.Q := E.isLarge.isUltrametricDist
  have : CompleteSpace E.Q := E.isLarge.completeSpace
  let : Algebra k E.Q := E.instAlgebra
  have : CharP E.Q p := hQ
  have hn : ∀ x : E.Q, ‖x‖ = (E.val x : ℝ) := E.isLarge.norm_eq
  have hv : NormedField.valuation (K := E.Q) = E.val := Valuation.ext E.isLarge.valuation_eq
  have hL : IsLargeValuedField k (NormedField.valuation (K := E.Q)) := hv ▸ E.isLarge
  have hev : ∀ (z : Fin 1 → E.Q) f, eval z f = valueAt E.val z f := fun z f => by
    rw [← valueAt_valuation, hv]
  have hpt : ∀ {z : Fin 1 → E.Q}, ‖z 0‖ < 1 → InOpenUnitPolydisc E.val z := fun hz i => by
    rwa [Subsingleton.elim i 0, ← NNReal.coe_lt_coe, NNReal.coe_one, ← hn]
  obtain ⟨r, ρ, hr, hρ, hb⟩ := Tate.exists_coeff_bound_of_fibreConst hL (hD E.Q hL) hlam
    (G := lineSeries γ (B - C c)) (A := fun l => lineSeries γ (a l)) (O := O)
    (isBoundedSeries_iff.2 ⟨M, fun t => by rw [hn]; exact_mod_cast hM t⟩)
    (by rw [hc0, map_sub, hB0, constantCoeff_C, sub_self])
    ⟨d, by rw [hn, hn]; exact_mod_cast hd⟩ (fun l u => by rw [hn]; exact_mod_cast hAi l u)
    (fun l => (hc0 (a l)).trans (ha l).1) (fun l u => by rw [hn]; exact_mod_cast hOi l u)
    (fun z z' hz hz' h l => (hev z _).trans ((hF1 z z' (hpt hz) (hpt hz')
      ((hev z _).symm.trans (h.trans (hev z' _))) l).trans (hev z' _).symm))
    (fun z hz h l => (hev z _).trans ((hF2 z (hpt hz) _
      (hdiv _ (by rw [← NNReal.coe_lt_coe, ← hn, ← hn]; exact h))
      ((hev z _).symm.trans (mul_div_cancel₀ _ hlam).symm) l).trans (hev _ _).symm))
  refine ⟨r, ρ, hr, hρ, fun l e he => ?_⟩
  have h := hb l e he; rw [hn, hOc l e he] at h; exact_mod_cast h

end Singularity.Model

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.TowerQuotient
import Singularity.Flows.Proof.Level.Isometric.TowerDivision

/-!
# An Artin-Schreier tower is a quotient polydisc

Step Q6d of Lemma Q of the plan for Statement F (issue #1434): over a spherically complete field of characteristic `p`, an Artin-Schreier tower `W` is a quotient polydisc. The clauses on integrality and on the Jacobian are proved in `Level/TowerQuotient.lean` and before. This file proves the other two clauses.

* Freeness. The bounded series are a free module over the bounded series in `W`, with the monomials of the tower as an orthonormal basis (`Singularity.Polydisc.exists_eq_sum_towerMonomial` and `Singularity.Polydisc.unitNorm_le_unitNorm_sum_towerMonomial`).
* Frobenius. For a tower of height `r` and an integral series `f`, the power `f^(p^r)` is close to a series in `W`. In characteristic `p`, `g^p` is `g` with its coefficients raised to the power `p`, evaluated at the `X_m^p`. The Artin-Schreier substitution `X_a ↦ X_a^p - π^(p-1) X_a` differs from `X_a^p` by `π^(p-1) X_a`, so `g^p` is within `|π|^(p-1)` of a series in the substitution. An automorphism fixing the origin has an integral inverse.

## Main results

* `Singularity.Polydisc.IsArtinSchreierTower.exists_basis_towerMonomial`: the freeness clause.
* `Singularity.Polydisc.exists_pow_sub_subst_artinSchreierSubst`: `g^p` is within `|π|^(p-1)` of a series in the Artin-Schreier substitution.
* `Singularity.Polydisc.IsArtinSchreierTower.exists_pow_sub_subst`: the Frobenius clause, with `e = r`.
* `Singularity.Polydisc.IsArtinSchreierTower.isQuotientPolydisc`: an Artin-Schreier tower is a quotient polydisc.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

open TowerStep

/-- **Freeness of an Artin-Schreier tower.** Over a spherically complete field, the bounded series are a free module over the bounded series in an Artin-Schreier tower `W`, with an orthonormal basis of integral series: the monomials of the tower. -/
theorem IsArtinSchreierTower.exists_basis_towerMonomial [Fact p.Prime]
    (hsc : IsSphericallyComplete w) {r : ℕ} {W : Fin j → MvPowerSeries (Fin j) P}
    (h : IsArtinSchreierTower w p r W) :
    ∃ (d : ℕ) (b : Fin d → MvPowerSeries (Fin j) P), (∀ i, HasIntegralCoeffs w (b i)) ∧
      (∀ f, IsUnitBounded w f → ∃ c : Fin d → MvPowerSeries (Fin j) P,
        (∀ i, IsUnitBounded w (c i)) ∧ f = ∑ i, subst W (c i) * b i) ∧
      ∀ c : Fin d → MvPowerSeries (Fin j) P, (∀ i, IsUnitBounded w (c i)) →
        ∀ i, unitNorm w (c i) ≤ unitNorm w (∑ i', subst W (c i') * b i') := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨l, hl, -, rfl⟩ := IsArtinSchreierTower.exists_towerSubst hp h
  set e := Fintype.equivFin (Fin (towerDegree l) → Fin p)
  refine ⟨Fintype.card (Fin (towerDegree l) → Fin p), fun i => towerMonomial p l (e.symm i),
    fun i => hasIntegralCoeffs_towerMonomial hp hl _, fun f hf => ?_, fun c hc i => ?_⟩
  · obtain ⟨g, hg, hfg⟩ := exists_eq_sum_towerMonomial (p := p) hsc hl hf
    refine ⟨fun i => g (e.symm i), fun i => hg _, ?_⟩
    rw [hfg]
    exact (e.symm.sum_comp fun ρ => subst (towerSubst p l) (g ρ) * towerMonomial p l ρ).symm
  · have h1 := unitNorm_le_unitNorm_sum_towerMonomial (p := p) hl (g := fun ρ => c (e ρ))
      (fun ρ => hc _) (e.symm i)
    simp only [Equiv.apply_symm_apply] at h1
    refine h1.trans_eq ?_
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]

/-- In characteristic `p` the series ring has characteristic `p`. -/
theorem charP_mvPowerSeries [CharP P p] : CharP (MvPowerSeries (Fin j) P) p :=
  charP_of_injective_algebraMap (algebraMap P (MvPowerSeries (Fin j) P)).injective p

/-- **A `p`-th power near an Artin-Schreier substitution.** In characteristic `p`, for `|π| < 1` and an integral series `g`, there is an integral series `k` such that `g^p - k(AS)` has coefficients of absolute value at most `|π|^(p-1)`, where `AS` is the substitution `X_a ↦ X_a^p - π^(p-1) X_a` fixing the other variables. -/
theorem exists_pow_sub_subst_artinSchreierSubst [Fact p.Prime] [CharP P p] {π : P}
    (hπ : w π < 1) (a : Fin j) {g : MvPowerSeries (Fin j) P} (hg : HasIntegralCoeffs w g) :
    ∃ k, HasIntegralCoeffs w k ∧
      ∀ u, w (coeff u (g ^ p - subst (artinSchreierSubst p a π) k)) ≤ w π ^ (p - 1) := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hX : ∀ m, HasIntegralCoeffs w (X m : MvPowerSeries (Fin j) P) := fun m u =>
    LineFlows.valuation_coeff_X_le_one w m u
  have hA0 := constantCoeff_artinSchreierSubst hp0 a π
  have hAs := hasSubst_of_constantCoeff_zero hA0
  have hAi : ∀ m, HasIntegralCoeffs w (artinSchreierSubst p a π m) :=
    hasIntegralCoeffs_artinSchreierSubst a hπ.le
  -- the family `Y`: `X_a` at `a` and `X_m^p` elsewhere
  set Y : Fin j → MvPowerSeries (Fin j) P := fun m => if m = a then X m else X m ^ p with hY
  have hY0 : ∀ m, constantCoeff (Y m) = 0 := fun m => by
    simp only [hY]
    split_ifs <;> simp [hp0]
  have hYi : ∀ m, HasIntegralCoeffs w (Y m) := fun m => by
    simp only [hY]
    split_ifs
    · exact hX m
    · exact (hX m).pow p
  have hYs := hasSubst_of_constantCoeff_zero hY0
  -- the coefficients raised to the power `p`
  set h := MvPowerSeries.map (frobenius P p) g with hh
  have hhi : HasIntegralCoeffs w h := fun u => by
    rw [hh, coeff_map, frobenius_def, map_pow]
    exact pow_le_one₀ zero_le (hg u)
  have hgp : g ^ p = subst (fun m => X m ^ p) h := by
    rw [← map_frobenius_expand p hp0, map_expand, expand, coe_substAlgHom]
  -- the two families `X^p` and `Y(AS)`
  have hU0 : ∀ m, constantCoeff ((X m : MvPowerSeries (Fin j) P) ^ p) = 0 := fun m => by
    simp [hp0]
  have hV0 : ∀ m, constantCoeff (subst (artinSchreierSubst p a π) (Y m)) = 0 := fun m => by
    rw [constantCoeff_subst_of_constantCoeff_zero hAs hA0, hY0]
  have hVi : ∀ m, HasIntegralCoeffs w (subst (artinSchreierSubst p a π) (Y m)) := fun m u =>
    LineFlows.coeff_subst_le w hA0 (fun l => hAi l) (hYi m) u
  have hUV : ∀ m u, w (coeff u ((X m : MvPowerSeries (Fin j) P) ^ p -
      subst (artinSchreierSubst p a π) (Y m))) ≤ w π ^ (p - 1) := fun m u => by
    by_cases hm : m = a
    · have e : (X m : MvPowerSeries (Fin j) P) ^ p - subst (artinSchreierSubst p a π) (Y m) =
          C (π ^ (p - 1)) * X m := by
        simp only [hY, hm, ite_true, subst_X hAs, artinSchreierSubst]
        ring
      rw [e, coeff_C_mul, coeff_X, map_mul, map_pow]
      split_ifs <;> simp
    · have e : (X m : MvPowerSeries (Fin j) P) ^ p - subst (artinSchreierSubst p a π) (Y m) = 0 := by
        simp only [hY, hm, ite_false, subst_pow hAs, subst_X hAs, artinSchreierSubst, sub_self]
      rw [e, map_zero, map_zero]
      exact zero_le
  refine ⟨subst Y h, fun u => LineFlows.coeff_subst_le w hY0 (fun l => hYi l) hhi u, fun u => ?_⟩
  rw [hgp, subst_comp_subst_apply hYs hAs]
  simpa using valuation_coeff_subst_sub_le hU0 hV0 (fun m => (hX m).pow p) hVi hUV hhi u

/-- **The Frobenius clause for an Artin-Schreier tower.** In characteristic `p`, for an Artin-Schreier tower `W` of height `r`, there is `c < 1` such that for every integral series `f` the power `f^(p^r)` is within `c` of `g(W)` for an integral series `g`. -/
theorem IsArtinSchreierTower.exists_pow_sub_subst [Fact p.Prime] [CharP P p] {r : ℕ}
    {W : Fin j → MvPowerSeries (Fin j) P} (h : IsArtinSchreierTower w p r W) :
    ∃ c : ℝ≥0, c < 1 ∧ ∀ f, HasIntegralCoeffs w f → ∃ g, HasIntegralCoeffs w g ∧
      ∀ u, w (coeff u (f ^ p ^ r - subst W g)) ≤ c := by
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have := charP_mvPowerSeries (P := P) (j := j) (p := p)
  induction h with
  | base V hV hV0 =>
    obtain ⟨c, hci, hc0, -, hVc⟩ := IsUnitPolydiscAutomorphism.exists_inverse hV hV0
    refine ⟨0, zero_lt_one, fun f hf => ⟨subst c f,
      fun u => LineFlows.coeff_subst_le w hc0 (fun l => hci l) hf u, fun u => ?_⟩⟩
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hc0)
      (hasSubst_of_constantCoeff_zero hV0), show (fun m => subst V (c m)) = X from funext hVc,
      subst_self, id_eq, pow_zero, pow_one, sub_self, map_zero, map_zero]
  | step r W a π V hW hπ0 hπ hV hV0 ih =>
    obtain ⟨c, hc1, hc⟩ := ih
    have hW0 := IsArtinSchreierTower.constantCoeff_eq_zero hp0 hW
    have hWi := IsArtinSchreierTower.hasIntegralCoeffs hp0 hW
    have hWs := hasSubst_of_constantCoeff_zero hW0
    have hA0 := constantCoeff_artinSchreierSubst hp0 a π
    have hAs := hasSubst_of_constantCoeff_zero hA0
    have hVs := hasSubst_of_constantCoeff_zero hV0
    have hAVs : HasSubst fun m => subst (artinSchreierSubst p a π) (V m) :=
      hasSubst_of_constantCoeff_zero fun m => by
        rw [constantCoeff_subst_of_constantCoeff_zero hAs hA0, hV0 m]
    obtain ⟨vi, hvii, hvi0, -, hVvi⟩ := IsUnitPolydiscAutomorphism.exists_inverse hV hV0
    refine ⟨max c (w π ^ (p - 1)), max_lt hc1 (pow_lt_one₀ zero_le hπ
      (Nat.sub_ne_zero_of_lt hp.one_lt)), fun f hf => ?_⟩
    obtain ⟨g₁, hg₁, hfg₁⟩ := hc f hf
    obtain ⟨k, hk, hgk⟩ := exists_pow_sub_subst_artinSchreierSubst hπ a hg₁
    refine ⟨subst vi k, fun u => LineFlows.coeff_subst_le w hvi0 (fun l => hvii l) hk u,
      fun u => ?_⟩
    have hk' : subst V (subst vi k) = k := by
      rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hvi0) hVs,
        show (fun m => subst V (vi m)) = X from funext hVvi, subst_self, id_eq]
    have e1 : subst (fun m => subst W (subst (artinSchreierSubst p a π) (V m))) (subst vi k) =
        subst W (subst (artinSchreierSubst p a π) k) := by
      conv_rhs => rw [← hk']
      rw [subst_comp_subst_apply hVs hAs, subst_comp_subst_apply hAVs hWs]
    have hs : subst W (g₁ ^ p - subst (artinSchreierSubst p a π) k) =
        subst W g₁ ^ p - subst W (subst (artinSchreierSubst p a π) k) := by
      rw [← coe_substAlgHom (R := P) hWs, map_sub, map_pow]
    have e2 : f ^ p ^ (r + 1) - subst W (subst (artinSchreierSubst p a π) k) =
        (f ^ p ^ r - subst W g₁) ^ p + subst W (g₁ ^ p - subst (artinSchreierSubst p a π) k) := by
      rw [hs, sub_pow_char, pow_succ, pow_mul]
      ring
    have hE : HasIntegralCoeffs w (f ^ p ^ r - subst W g₁) :=
      fun u => by
        rw [map_sub]
        exact (w.map_sub _ _).trans (max_le (HasIntegralCoeffs.pow hf _ u)
          (LineFlows.coeff_subst_le w hW0 (fun l => hWi l) hg₁ u))
    have hEp : ∀ u, w (coeff u ((f ^ p ^ r - subst W g₁) ^ p)) ≤ c := fun u => by
      have hpp : (f ^ p ^ r - subst W g₁) ^ p =
          (f ^ p ^ r - subst W g₁) * (f ^ p ^ r - subst W g₁) ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp.one_le]
      rw [hpp]
      simpa using valuation_coeff_mul_le hfg₁ (hE.pow (p - 1)) u
    have hD : ∀ u, w (coeff u (subst W (g₁ ^ p - subst (artinSchreierSubst p a π) k))) ≤
        w π ^ (p - 1) := fun u => LineFlows.coeff_subst_le w hW0 (fun l => hWi l) hgk u
    rw [e1, e2, map_add]
    exact (w.map_add _ _).trans (max_le_max (hEp u) (hD u))

/-- **An Artin-Schreier tower is a quotient polydisc** (step Q6d of Lemma Q). Over a spherically complete field of characteristic `p`, an Artin-Schreier tower is a quotient polydisc. -/
theorem IsArtinSchreierTower.isQuotientPolydisc [Fact p.Prime] [CharP P p]
    (hsc : IsSphericallyComplete w) {r : ℕ} {W : Fin j → MvPowerSeries (Fin j) P}
    (h : IsArtinSchreierTower w p r W) : IsQuotientPolydisc w p W := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨c, hc1, hc⟩ := IsArtinSchreierTower.exists_pow_sub_subst h
  refine ⟨fun m => ⟨IsArtinSchreierTower.hasIntegralCoeffs hp0 h m,
    IsArtinSchreierTower.constantCoeff_eq_zero hp0 h m⟩,
    IsArtinSchreierTower.hasConstantNorm_jacobian hp0 h,
    IsArtinSchreierTower.exists_basis_towerMonomial hsc h, r, c, by exact_mod_cast hc1,
    fun f hf => ?_⟩
  obtain ⟨g, hg, hfg⟩ := hc f hf
  exact ⟨g, hg, unitNorm_le_of_forall c.coe_nonneg fun t => by exact_mod_cast hfg t⟩

end Polydisc

end Singularity

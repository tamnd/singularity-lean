/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Rename
import Singularity.Flows.Proof.Level.HullDefs

/-!
# Renaming the variables of power series by a bijection

This file is step 5a of item F41 of the plan for Statement F (issue #1434). Step 5 builds the
generic frame setting of a level from its tangent setting, whose Taylor map has the variables
`Fin n ⊕ Fin n'`, while a generic frame setting has the variables `Fin (n + n')`. The two are
matched by renaming the variables along `finSumFinEquiv` (Mathlib's `MvPowerSeries.rename`). This
file shows that renaming along a bijection `e` keeps everything that step 5 uses.

## Main results

* `Singularity.Polydisc.coeff_rename_equiv`: the coefficient of `u` in the renamed series is the
  coefficient of `u` renamed back.
* `Singularity.Polydisc.unitNorm_rename_equiv` and
  `Singularity.Polydisc.IsUnitBounded.rename_equiv`: renaming keeps the sup norm on the closed unit
  polydisc and boundedness.
* `Singularity.Polydisc.hasSubst_comp_equiv_symm` and `Singularity.Polydisc.subst_rename_equiv`:
  substituting `a ∘ e⁻¹` into the renamed series is substituting `a` into the series.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.rename_equiv`: renaming the variables and the
  index of a unit polydisc automorphism gives a unit polydisc automorphism. The linear part is
  reindexed, so its determinant does not change.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity.Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {σ τ : Type*} (e : σ ≃ τ)

/-- The coefficient of `u` in the series renamed along a bijection `e` is the coefficient of `u`
renamed back along `e⁻¹`. -/
theorem coeff_rename_equiv (f : MvPowerSeries σ P) (u : τ →₀ ℕ) :
    coeff u (MvPowerSeries.rename e f) = coeff (u.equivMapDomain e.symm) f := by
  have hu : Finsupp.embDomain e.toEmbedding (u.equivMapDomain e.symm) = u := by
    ext b
    conv_lhs => rw [← e.apply_symm_apply b]
    exact (Finsupp.embDomain_apply_self e.toEmbedding _ (e.symm b)).trans (by simp)
  have h := coeff_embDomain_rename (R := P) e.toEmbedding f (u.equivMapDomain e.symm)
  rw [hu] at h
  exact h

/-- Renaming the variables along a bijection keeps the sup norm on the closed unit polydisc. -/
theorem unitNorm_rename_equiv (f : MvPowerSeries σ P) :
    unitNorm w (MvPowerSeries.rename e f) = unitNorm w f := by
  unfold unitNorm MvPowerSeries.gaussNorm
  refine Equiv.iSup_congr (Finsupp.domCongr e.symm).toEquiv fun t => ?_
  simp only [AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv, Finsupp.domCongr_apply]
  rw [coeff_rename_equiv]
  simp [Finsupp.prod]

/-- Renaming the variables along a bijection keeps boundedness on the closed unit polydisc. -/
theorem IsUnitBounded.rename_equiv {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) :
    IsUnitBounded w (MvPowerSeries.rename e f) := by
  unfold IsUnitBounded IsGaussBounded at *
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, fun t => ?_⟩
  have h := hM (t.equivMapDomain e.symm)
  simp only [gaussTerm, Pi.one_apply, one_pow, Finsupp.prod, Finset.prod_const_one,
    mul_one] at h ⊢
  rwa [coeff_rename_equiv]

/-- A family of series that can be substituted can still be substituted after its index is
renamed along a bijection. -/
theorem hasSubst_comp_equiv_symm {ι : Type*} {a : σ → MvPowerSeries ι P} (ha : HasSubst a) :
    HasSubst (a ∘ e.symm) where
  const_coeff t := ha.const_coeff (e.symm t)
  coeff_zero d := (ha.coeff_zero d).preimage fun _ _ _ _ h => e.symm.injective h

/-- Substituting `a ∘ e⁻¹` into the series renamed along a bijection `e` is substituting `a` into
the series. -/
theorem subst_rename_equiv {ι : Type*} {a : σ → MvPowerSeries ι P} (ha : HasSubst a)
    (f : MvPowerSeries σ P) :
    subst (a ∘ e.symm) (MvPowerSeries.rename e f) = subst a f := by
  have hb := hasSubst_comp_equiv_symm e ha
  rw [rename_eq_subst, subst_comp_subst_apply (HasSubst.X_comp _) hb]
  congr 1
  funext s
  simp [subst_X hb]

/-- Renaming the variables and the index of a unit polydisc automorphism along a bijection gives a
unit polydisc automorphism. The coefficients and constant terms are those of the old series, and
the linear part is the old one reindexed along `e`, with the same determinant. -/
theorem IsUnitPolydiscAutomorphism.rename_equiv [Fintype σ] [Fintype τ] [DecidableEq σ]
    [DecidableEq τ] {V : σ → MvPowerSeries σ P} (hV : IsUnitPolydiscAutomorphism w V) :
    IsUnitPolydiscAutomorphism w (fun m => MvPowerSeries.rename e (V (e.symm m))) := by
  obtain ⟨h1, h2, h3⟩ := hV
  refine ⟨fun m u => ?_, fun m => ?_, ?_⟩
  · simpa only [coeff_rename_equiv] using h1 (e.symm m) (u.equivMapDomain e.symm)
  · simpa only [constantCoeff_rename] using h2 (e.symm m)
  · have hM : (Matrix.of fun a b =>
        coeff (Finsupp.single b 1) (MvPowerSeries.rename e (V (e.symm a)))) =
        Matrix.reindex e e (Matrix.of fun a b => coeff (Finsupp.single b 1) (V a)) := by
      ext a b
      simp [coeff_rename_equiv, Finsupp.equivMapDomain_single]
    simpa only [hM, Matrix.det_reindex_self] using h3

end Singularity.Polydisc

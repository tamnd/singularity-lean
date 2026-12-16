/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.SeriesChainRule
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective
import Singularity.Flows.Proof.Polydisc.SubringNewton

/-!
# The Jacobian of an Artin-Schreier tower

Step Q6d of Lemma Q of the plan for Statement F (issue #1434) shows that an Artin-Schreier tower is a quotient polydisc. This file proves the clause on the Jacobian: the Jacobian determinant of an Artin-Schreier tower has constant absolute value on the closed unit polydisc.

The chain rule `pderiv_subst` turns the Jacobian of a substitution `F(a)` into the product `J_F(a) J_a`. In characteristic `p` the Jacobian of the Artin-Schreier substitution `X_a ↦ X_a^p - π^(p-1) X_a` is the constant `-π^(p-1)`, the Jacobian of an automorphism of the closed unit polydisc has constant absolute value `1`, and series of constant absolute value are kept by products and by substitutions of integral series without constant terms.

## Main results

* `Singularity.Polydisc.jacobian_subst`: the chain rule `J_(F(a)) = J_F(a) J_a` for series `a_l` without constant terms.
* `Singularity.Polydisc.HasConstantNorm.mul`, `Singularity.Polydisc.HasConstantNorm.subst`: series of constant absolute value are kept by products and by substitutions.
* `Singularity.Polydisc.jacobian_artinSchreierSubst`: in characteristic `p` the Artin-Schreier substitution has Jacobian `-π^(p-1)`.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.hasConstantNorm_jacobian`: the Jacobian of an automorphism of the closed unit polydisc has constant absolute value.
* `Singularity.Polydisc.IsArtinSchreierTower.hasConstantNorm_jacobian`: the Jacobian of an Artin-Schreier tower has constant absolute value.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **The chain rule for the Jacobian.** For series `a_l` without constant terms, the Jacobian of the substitution `F(a)` is `J_F(a) J_a`. -/
theorem jacobian_subst {a : Fin j → MvPowerSeries (Fin j) P} (ha : ∀ l, constantCoeff (a l) = 0)
    (F : Fin j → MvPowerSeries (Fin j) P) :
    jacobian (fun m => subst a (F m)) = subst a (jacobian F) * jacobian a := by
  have hs := hasSubst_of_constantCoeff_zero ha
  have e : (Matrix.of fun m b => pderiv b (subst a (F m))) =
      (Matrix.of fun m l => pderiv l (F m)).map (substAlgHom (R := P) hs) *
        Matrix.of fun l b => pderiv b (a l) := by
    refine Matrix.ext fun m b => ?_
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, coe_substAlgHom]
    exact pderiv_subst ha b (F m)
  have h2 : subst a (jacobian F) =
      ((Matrix.of fun m l => pderiv l (F m)).map (substAlgHom (R := P) hs)).det := by
    rw [jacobian, ← coe_substAlgHom hs, AlgHom.map_det]
    rfl
  rw [jacobian, e, Matrix.det_mul, h2, jacobian]

/-- The constant term of the Jacobian is the determinant of the linear part. -/
theorem constantCoeff_jacobian (V : Fin j → MvPowerSeries (Fin j) P) :
    constantCoeff (jacobian V) =
      Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (V a)) := by
  rw [jacobian, RingHom.map_det]
  congr 1
  ext a b
  simp [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]

/-- A product of series of constant absolute value has constant absolute value. -/
theorem HasConstantNorm.mul {f g : MvPowerSeries (Fin j) P} (hf : HasConstantNorm w f)
    (hg : HasConstantNorm w g) : HasConstantNorm w (f * g) := by
  classical
  refine ⟨by rw [map_mul]; exact mul_ne_zero hf.1 hg.1, fun u => ?_⟩
  rw [coeff_mul, map_mul constantCoeff f g, map_mul w]
  exact w.map_sum_le fun x _ => by rw [map_mul]; exact mul_le_mul' (hf.2 _) (hg.2 _)

/-- Substituting integral series without constant terms keeps constant absolute value. -/
theorem HasConstantNorm.subst {a : Fin j → MvPowerSeries (Fin j) P}
    (ha0 : ∀ l, constantCoeff (a l) = 0) (ha : ∀ l, HasIntegralCoeffs w (a l))
    {f : MvPowerSeries (Fin j) P} (hf : HasConstantNorm w f) : HasConstantNorm w (subst a f) := by
  have hc : constantCoeff (MvPowerSeries.subst a f) = constantCoeff f :=
    constantCoeff_subst_of_constantCoeff_zero (hasSubst_of_constantCoeff_zero ha0) ha0 f
  refine ⟨by rw [hc]; exact hf.1, fun u => ?_⟩
  rw [hc]
  exact LineFlows.coeff_subst_le w ha0 (fun l => ha l) hf.2 u

/-- A nonzero constant has constant absolute value. -/
theorem hasConstantNorm_C {c : P} (hc : c ≠ 0) :
    HasConstantNorm w (C c : MvPowerSeries (Fin j) P) := by
  refine ⟨by rwa [constantCoeff_C], fun u => ?_⟩
  rw [constantCoeff_C, coeff_C]
  split_ifs <;> simp

/-- In characteristic `p` the Artin-Schreier substitution `artinSchreierSubst p a π`, which sends `X_a` to `X_a^p - π^(p-1) X_a` and fixes `X_m` for `m ≠ a`, has Jacobian `-π^(p-1)`. -/
theorem jacobian_artinSchreierSubst {p : ℕ} [CharP P p] (a : Fin j) (π : P) :
    jacobian (artinSchreierSubst p a π) = C (-π ^ (p - 1)) := by
  classical
  have hpz : (p : MvPowerSeries (Fin j) P) = 0 := by
    rw [← map_natCast (C : P →+* MvPowerSeries (Fin j) P), CharP.cast_eq_zero, map_zero]
  have e : (Matrix.of fun m b => pderiv b (artinSchreierSubst p a π m)) =
      Matrix.diagonal fun m => if m = a then C (-π ^ (p - 1)) else 1 := by
    ext m b
    rw [Matrix.of_apply, Matrix.diagonal_apply, artinSchreierSubst]
    by_cases hm : m = a
    · subst hm
      by_cases hb : m = b
      · subst hb
        simp [hpz, Derivation.leibniz, pderiv_X_self]
      · simp [hb, Derivation.leibniz, pderiv_X_of_ne hb]
    · by_cases hb : m = b
      · subst hb
        simp [hm, pderiv_X_self]
      · simp [hm, hb, pderiv_X_of_ne hb]
  rw [jacobian, e, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ a]
  simp

/-- The Jacobian of an automorphism of the closed unit polydisc has constant absolute value. -/
theorem IsUnitPolydiscAutomorphism.hasConstantNorm_jacobian {V : Fin j → MvPowerSeries (Fin j) P}
    (hV : IsUnitPolydiscAutomorphism w V) : HasConstantNorm w (jacobian V) := by
  have h1 : w (constantCoeff (jacobian V)) = 1 := by
    rw [constantCoeff_jacobian]
    exact hV.2.2
  refine ⟨fun h => by simp [h] at h1, fun u => ?_⟩
  rw [h1]
  exact hasIntegralCoeffs_det (fun a b => valuation_coeff_pderiv_le (hV.1 a) b) u

/-- **The Jacobian of an Artin-Schreier tower** (step Q6d of Lemma Q). In characteristic `p` the Jacobian of an Artin-Schreier tower has constant absolute value on the closed unit polydisc. -/
theorem IsArtinSchreierTower.hasConstantNorm_jacobian {p : ℕ} [CharP P p] (hp : p ≠ 0) {r : ℕ}
    {W : Fin j → MvPowerSeries (Fin j) P} (h : IsArtinSchreierTower w p r W) :
    HasConstantNorm w (jacobian W) := by
  induction h with
  | base V hV _ => exact hV.hasConstantNorm_jacobian
  | step r W a π V hW hπ0 hπ hV hV0 ih =>
    have hW0 := IsArtinSchreierTower.constantCoeff_eq_zero hp hW
    have hWi := IsArtinSchreierTower.hasIntegralCoeffs hp hW
    have hA0 := constantCoeff_artinSchreierSubst hp a π
    have hAi : ∀ m, HasIntegralCoeffs w (artinSchreierSubst p a π m) :=
      hasIntegralCoeffs_artinSchreierSubst a hπ.le
    have e1 : jacobian (fun m => subst W (subst (artinSchreierSubst p a π) (V m))) =
        subst W (jacobian fun m => subst (artinSchreierSubst p a π) (V m)) * jacobian W :=
      jacobian_subst hW0 _
    rw [e1, jacobian_subst hA0, jacobian_artinSchreierSubst]
    refine HasConstantNorm.mul (HasConstantNorm.subst hW0 hWi (HasConstantNorm.mul
      (HasConstantNorm.subst hA0 hAi hV.hasConstantNorm_jacobian) ?_)) ih
    exact hasConstantNorm_C (neg_ne_zero.mpr (pow_ne_zero _ hπ0))

end Polydisc

end Singularity

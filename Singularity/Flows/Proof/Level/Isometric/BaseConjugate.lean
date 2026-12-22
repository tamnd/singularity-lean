/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.BaseDescentRel
import Singularity.Flows.Proof.Model.PDegree

/-!
# Two models on the same subfield have conjugate base maps

This file is part of item F26 of the plan for Statement F (issue #1434), for the flat part of the
step `Singularity.Model.TaylorDataPreservesState`. Let `S₁` and `S₂` be power series models over a
state frame, with the same subfield `M` and over embeddings `η₁`, `η₂` into `Q` that agree on `M`.
Then a base change of variables carries the base map of `S₁` to that of `S₂`.

## Main results

* `Singularity.Model.PowerSeriesModel.exists_subst_Φ_eq`: an integral substitution without constant
  terms turns `S₁.Φ(h)` into `S₂.Φ(h)` for every `h ∈ M`.
* `Singularity.Model.PowerSeriesModel.exists_baseConjugate`: an automorphism `σ` of the closed unit
  polydisc in the base variables turns the base map of `S₁` into that of `S₂`, and `σ` is
  injective on the open unit polydisc.
* `Singularity.Model.PowerSeriesModel.valueAt_baseMap_of_subst`: then the base values of `S₂` at `a`
  are the base values of `S₁` at `σ(a)`.
* `Singularity.Model.PowerSeriesModel.exists_baseConjugate_map`: the same for `S₁ = S.map χ`.

## Proof

Both `S₁.Φ` and `S₂.Φ` are virtual coordinates over `η₁ = η₂` on `M`, and `M` has `p`-degree at
most `n` over a state frame. By uniqueness of virtual coordinates
(`Singularity.Model.IsVirtualCoordinates.exists_subst_eq`) there are integral series `τ`, `τ'`
without constant terms with `S₁.Φ(h) ∘ τ = S₂.Φ(h)` and `S₂.Φ(h) ∘ τ' = S₁.Φ(h)`. Then
`τ' ∘ τ` fixes the virtual coordinates `S₂.Φ`, so it is the variables
(`Singularity.Model.IsVirtualCoordinates.subst_injective`). For `b < j` the series `S₁.Φ(t_b)`
and `S₂.Φ(t_b)` involve only the base variables, and the linear part of the base map of `S₁` is
the transpose of its base Jacobian, which is invertible. So the base components of `τ` involve only
the base variables (`Singularity.Model.extendVars_frameCoeff_of_subst`), and their parts `σ` in
the base variables turn the base map of `S₁` into that of `S₂`. The same holds for `τ'` with parts
`σ'`, and `σ' ∘ σ = X` is the base part of `τ' ∘ τ = X`. So `σ` is a unit polydisc automorphism,
and `σ'(σ(a)) = a` on the open unit polydisc.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

open scoped Matrix

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull

/-- **A substitution with a left inverse is injective on points.** If `σ` and `σ'` have integral
coefficients and constant terms `0` and `σ' ∘ σ = X`, then `a ↦ σ(a)` is injective on the open
unit polydisc. -/
theorem eq_of_valueAt_subst_eq_X {Q : Type*} [Field Q] {w : Valuation Q ℝ≥0} {j : ℕ}
    (hsc : IsSphericallyComplete w) {σ σ' : Fin j → MvPowerSeries (Fin j) Q}
    (hσ : ∀ m, HasIntegralCoeffs w (σ m)) (hσ0 : ∀ m, constantCoeff (σ m) = 0)
    (hσ' : ∀ m, HasIntegralCoeffs w (σ' m)) (h : ∀ m, subst σ (σ' m) = X m) {a a' : Fin j → Q}
    (ha : InOpenUnitPolydisc w a) (ha' : InOpenUnitPolydisc w a')
    (he : ∀ m, valueAt w a (σ m) = valueAt w a' (σ m)) : a = a' := by
  have key : ∀ z, InOpenUnitPolydisc w z → ∀ m,
      valueAt w (fun i => valueAt w z (σ i)) (σ' m) = z m := fun z hz m => by
    rw [← valueAt_subst hsc hσ hσ0 (hσ' m).isUnitBounded hz, h m, valueAt_X]
  funext m
  rw [← key a ha m, ← key a' ha' m]
  exact congrArg (fun z => valueAt w z (σ' m)) (funext he)

namespace PowerSeriesModel

variable {k K Q : Type u} [Field k] [Field K] [Field Q] [Algebra k K] [Algebra k Q] {p : ℕ}
  {v : Valuation K ℝ≥0} {w : Valuation Q ℝ≥0} {η η₁ η₂ : K →ₐ[k] Q} {n s j : ℕ}
  {t : Fin n → K}

/-- The base components of a substitution from `S₁.Φ` to `S₂.Φ` turn the base map of `S₁` into
`extendVars` of the base map of `S₂`. -/
theorem subst_castLE_baseMap (S₁ : PowerSeriesModel p w η₁ t j)
    (S₂ : PowerSeriesModel p w η₂ t j) (hj : j ≤ n) {τ : Fin n → MvPowerSeries (Fin n) Q}
    (hτ0 : ∀ l, constantCoeff (τ l) = 0)
    (hτ : ∀ (h : K) (h₁ : h ∈ S₁.M) (h₂ : h ∈ S₂.M), subst τ (S₁.Φ ⟨h, h₁⟩) = S₂.Φ ⟨h, h₂⟩)
    (b : Fin j) :
    subst (fun m => τ (Fin.castLE hj m)) (S₁.baseMap hj b) = extendVars hj (S₂.baseMap hj b) := by
  have h := hτ (t (Fin.castLE hj b)) (S₁.base_mem ⟨Fin.castLE hj b, b.2⟩)
    (S₂.base_mem ⟨Fin.castLE hj b, b.2⟩)
  rwa [Φ_base_eq_extendVars, Φ_base_eq_extendVars,
    subst_extendVars hj (hasSubst_of_constantCoeff_zero hτ0)] at h

/-- The base parts of series without constant terms have no constant terms. -/
private theorem constantCoeff_frameCoeff_castLE (hj : j ≤ n)
    {τ : Fin n → MvPowerSeries (Fin n) Q} (hτ0 : ∀ l, constantCoeff (τ l) = 0) (m : Fin j) :
    constantCoeff (frameCoeff hj (τ (Fin.castLE hj m)) 0) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_frameCoeff, Finsupp.mapDomain_zero,
    Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply, hτ0]

/-- **Base values along a base substitution.** If `σ` has integral coefficients and constant terms
`0` and turns the base map of `S₁` into that of `S₂`, then the base values of `S₂` at `a` are the
base values of `S₁` at `σ(a)`. -/
theorem valueAt_baseMap_of_subst (S₁ : PowerSeriesModel p w η₁ t j)
    (S₂ : PowerSeriesModel p w η₂ t j) (hj : j ≤ n) (hsc : IsSphericallyComplete w)
    {σ : Fin j → MvPowerSeries (Fin j) Q} (hσ : ∀ m, HasIntegralCoeffs w (σ m))
    (hσ0 : ∀ m, constantCoeff (σ m) = 0) (hσS : ∀ b, subst σ (S₁.baseMap hj b) = S₂.baseMap hj b)
    {a : Fin j → Q} (ha : InOpenUnitPolydisc w a) (b : Fin j) :
    valueAt w a (S₂.baseMap hj b) = valueAt w (fun m => valueAt w a (σ m)) (S₁.baseMap hj b) := by
  rw [← hσS b, valueAt_subst hsc hσ hσ0 (show IsUnitBounded w (S₁.baseMap hj b) from
    (IsUnitBounded.frameCoeff hj (isUnitBounded_of_le (S₁.valuation_coeff_Φ_le _)) 0).1) ha]

variable [Fact p.Prime] [CharP Q p]

/-- **The two substitutions are inverse.** If `τ` turns `S₁.Φ` into `S₂.Φ` and `τ'` turns `S₂.Φ`
into `S₁.Φ`, then `τ' ∘ τ = X`, since it fixes the virtual coordinates `S₂.Φ`. -/
theorem subst_subst_eq_X (S₁ : PowerSeriesModel p w η₁ t j) (S₂ : PowerSeriesModel p w η₂ t j)
    (hM : S₂.M ≤ S₁.M) {τ τ' : Fin n → MvPowerSeries (Fin n) Q}
    (hτ0 : ∀ l, constantCoeff (τ l) = 0) (hτ'0 : ∀ l, constantCoeff (τ' l) = 0)
    (hτ : ∀ (h : K) (h₁ : h ∈ S₁.M) (h₂ : h ∈ S₂.M), subst τ (S₁.Φ ⟨h, h₁⟩) = S₂.Φ ⟨h, h₂⟩)
    (hτ' : ∀ (h : K) (h₂ : h ∈ S₂.M) (h₁ : h ∈ S₁.M), subst τ' (S₂.Φ ⟨h, h₂⟩) = S₁.Φ ⟨h, h₁⟩)
    (l : Fin n) : subst τ (τ' l) = X l := by
  have hs := hasSubst_of_constantCoeff_zero hτ0
  have hs' := hasSubst_of_constantCoeff_zero hτ'0
  refine congrFun (S₂.isVirtualCoordinates.subst_injective
    (fun l => constantCoeff_subst_eq_zero hs hτ0 (hτ'0 l)) (fun l => constantCoeff_X l)
    fun ⟨h, h₂⟩ => ?_) l
  rw [← subst_comp_subst_apply hs' hs, hτ' h h₂ (hM h₂), hτ h (hM h₂) h₂, subst_self]
  rfl

variable [CharP K p]

/-- **Uniqueness of virtual coordinates for two models.** Over a state frame, if `S₁.M ≤ S₂.M` and
`η₁ = η₂` on `S₁.M`, there are integral series `τ` without constant terms with
`S₁.Φ(h) ∘ τ = S₂.Φ(h)` for every `h ∈ S₁.M`. -/
theorem exists_subst_Φ_eq (S₁ : PowerSeriesModel p w η₁ t j) (S₂ : PowerSeriesModel p w η₂ t j)
    (hS : StateFrame k p v t s) (hM : S₁.M ≤ S₂.M) (hη : ∀ h ∈ S₁.M, η₁ h = η₂ h) :
    ∃ τ : Fin n → MvPowerSeries (Fin n) Q, (∀ l, constantCoeff (τ l) = 0) ∧
      (∀ l u, w (coeff u (τ l)) ≤ 1) ∧
      ∀ (h : K) (h₁ : h ∈ S₁.M) (h₂ : h ∈ S₂.M), subst τ (S₁.Φ ⟨h, h₁⟩) = S₂.Φ ⟨h, h₂⟩ := by
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := S₁.isVirtualCoordinates.exists_subst_eq (S₁.pDegreeLE hS)
    (S₂.Φ.comp (IntermediateField.inclusion hM))
    (fun h => (S₂.constantCoeff_Φ (IntermediateField.inclusion hM h)).trans (hη h h.2).symm)
    (ρ := 1) fun h u _ => by
      rw [one_mul]
      exact (S₂.valuation_coeff_Φ_le (IntermediateField.inclusion hM h) u).trans_eq
        (congrArg w (hη h h.2).symm)
  exact ⟨τ, hτ0, hτ1, fun h h₁ _ => hτ ⟨h, h₁⟩⟩

/-- The base indices are the `j` base variables. -/
private def finBaseIndexEquiv (hj : j ≤ n) : Fin j ≃ BaseIndex n j where
  toFun m := ⟨Fin.castLE hj m, m.2⟩
  invFun b := ⟨b.1, b.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The linear part of the base map is invertible over a state frame: it is the transpose of the
base Jacobian. -/
private theorem isUnit_linear_baseMap (hS : StateFrame k p v t s)
    (S : PowerSeriesModel p w η t j) (hj : j ≤ n) :
    IsUnit (Matrix.of fun b m : Fin j => coeff (Finsupp.single m 1) (S.baseMap hj b)) := by
  obtain ⟨C, hC⟩ := exists_mul_baseJacobian_eq_one hS S
  have e : (Matrix.of fun b m : Fin j => coeff (Finsupp.single m 1) (S.baseMap hj b)) =
      S.baseJacobianᵀ.submatrix (finBaseIndexEquiv hj) (finBaseIndexEquiv hj) := by
    ext b m
    rw [Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply, baseMap, coeff_frameCoeff,
      Finsupp.mapDomain_single, Finsupp.mapDomain_zero, add_zero]
    rfl
  rw [Matrix.isUnit_iff_isUnit_det, e, Matrix.det_submatrix_equiv_self, Matrix.det_transpose]
  exact Matrix.isUnit_det_of_left_inverse hC

/-- **Triangularity.** The base components of a substitution from `S₁.Φ` to `S₂.Φ` involve only
the base variables. -/
private theorem castLE_eq_extendVars (hS : StateFrame k p v t s)
    (S₁ : PowerSeriesModel p w η₁ t j) (S₂ : PowerSeriesModel p w η₂ t j) (hj : j ≤ n)
    {τ : Fin n → MvPowerSeries (Fin n) Q} (hτ0 : ∀ l, constantCoeff (τ l) = 0)
    (hτ : ∀ (h : K) (h₁ : h ∈ S₁.M) (h₂ : h ∈ S₂.M), subst τ (S₁.Φ ⟨h, h₁⟩) = S₂.Φ ⟨h, h₂⟩)
    (m : Fin j) : τ (Fin.castLE hj m) = extendVars hj (frameCoeff hj (τ (Fin.castLE hj m)) 0) :=
  extendVars_frameCoeff_of_subst hj (S₁.baseMap hj) (isUnit_linear_baseMap hS S₁ hj)
    (fun m => τ (Fin.castLE hj m)) (fun _ => hτ0 _)
    (fun b => ⟨_, subst_castLE_baseMap S₁ S₂ hj hτ0 hτ b⟩) m

/-- **The base conjugation.** Over a state frame, let `S₁` and `S₂` have the same subfield `M`,
over embeddings that agree on `M`. Then an automorphism `σ` of the closed unit polydisc in the base
variables, without constant terms, turns the base map of `S₁` into that of `S₂`, and `σ` is
injective on the open unit polydisc. -/
theorem exists_baseConjugate (hS : StateFrame k p v t s) (S₁ : PowerSeriesModel p w η₁ t j)
    (S₂ : PowerSeriesModel p w η₂ t j) (hj : j ≤ n) (hsc : IsSphericallyComplete w)
    (hM : S₁.M = S₂.M) (hη : ∀ h ∈ S₁.M, η₁ h = η₂ h) :
    ∃ σ : Fin j → MvPowerSeries (Fin j) Q, (∀ m, constantCoeff (σ m) = 0) ∧
      (∀ b, subst σ (S₁.baseMap hj b) = S₂.baseMap hj b) ∧ IsUnitPolydiscAutomorphism w σ ∧
      ∀ a a' : Fin j → Q, InOpenUnitPolydisc w a → InOpenUnitPolydisc w a' →
        (∀ m, valueAt w a (σ m) = valueAt w a' (σ m)) → a = a' := by
  obtain ⟨τ, hτ0, hτ1, hτ⟩ := exists_subst_Φ_eq S₁ S₂ hS hM.le hη
  obtain ⟨τ', hτ'0, hτ'1, hτ'⟩ :=
    exists_subst_Φ_eq S₂ S₁ hS hM.ge fun h h₂ => (hη h (hM.ge h₂)).symm
  obtain ⟨σ, hσdef⟩ : ∃ σ : Fin j → MvPowerSeries (Fin j) Q,
      σ = fun m => frameCoeff hj (τ (Fin.castLE hj m)) 0 := ⟨_, rfl⟩
  obtain ⟨σ', hσ'def⟩ : ∃ σ' : Fin j → MvPowerSeries (Fin j) Q,
      σ' = fun m => frameCoeff hj (τ' (Fin.castLE hj m)) 0 := ⟨_, rfl⟩
  have hσ0 : ∀ m, constantCoeff (σ m) = 0 := fun m => by
    rw [hσdef]
    exact constantCoeff_frameCoeff_castLE hj hτ0 m
  have hσ : ∀ m, HasIntegralCoeffs w (σ m) := fun m u => by rw [hσdef]; exact hτ1 _ _
  have hσ' : ∀ m, HasIntegralCoeffs w (σ' m) := fun m u => by rw [hσ'def]; exact hτ'1 _ _
  have hsσ := hasSubst_of_constantCoeff_zero hσ0
  have hext : (fun m => extendVars hj (σ m)) = fun m => τ (Fin.castLE hj m) := funext fun m => by
    rw [hσdef]
    exact (castLE_eq_extendVars hS S₁ S₂ hj hτ0 hτ m).symm
  have hext' : ∀ m, extendVars hj (σ' m) = τ' (Fin.castLE hj m) := fun m => by
    rw [hσ'def]
    exact (castLE_eq_extendVars hS S₂ S₁ hj hτ'0 hτ' m).symm
  have hX : HasSubst fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) Q) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hσσ' : ∀ m, subst σ (σ' m) = X m := fun m => by
    refine extendVars_injective hj ?_
    rw [extendVars_subst hj hsσ, hext, ← subst_extendVars hj (hasSubst_of_constantCoeff_zero hτ0),
      hext' m, subst_subst_eq_X S₁ S₂ hM.ge hτ0 hτ'0 hτ hτ', extendVars, subst_X hX]
  refine ⟨σ, hσ0, fun b => extendVars_injective hj ?_,
    IsUnitPolydiscAutomorphism.of_subst_eq_X hσ hσ0 hσ' hσσ',
    fun a a' ha ha' => eq_of_valueAt_subst_eq_X hsc hσ hσ0 hσ' hσσ' ha ha'⟩
  rw [extendVars_subst hj hsσ, hext]
  exact subst_castLE_baseMap S₁ S₂ hj hτ0 hτ b

/-- **The base conjugation for a mapped model.** Over a state frame, let `S` be a model over
`η : K → P`, let `χ : P → Q` be isometric, and let `S'` over `η'` have the same subfield, with
`χ ∘ η = η'` on it. Then an automorphism `σ` of the closed unit polydisc in the base variables
turns `χ` of the base map of `S` into the base map of `S'`, and `σ` is injective on the open unit
polydisc. -/
theorem exists_baseConjugate_map {P : Type u} [Field P] [Algebra k P] {w₀ : Valuation P ℝ≥0}
    {η₀ : K →ₐ[k] P} (hS : StateFrame k p v t s) (S : PowerSeriesModel p w₀ η₀ t j)
    (S' : PowerSeriesModel p w η t j) (hj : j ≤ n) (hsc : IsSphericallyComplete w)
    (χ : P →ₐ[k] Q) (hχ : ∀ x, w (χ x) = w₀ x) (hM : S.M = S'.M)
    (hη : ∀ h ∈ S.M, χ (η₀ h) = η h) :
    ∃ σ : Fin j → MvPowerSeries (Fin j) Q, (∀ m, constantCoeff (σ m) = 0) ∧
      (∀ b, subst σ (MvPowerSeries.map (χ : P →+* Q) (S.baseMap hj b)) = S'.baseMap hj b) ∧
      IsUnitPolydiscAutomorphism w σ ∧
      ∀ a a' : Fin j → Q, InOpenUnitPolydisc w a → InOpenUnitPolydisc w a' →
        (∀ m, valueAt w a (σ m) = valueAt w a' (σ m)) → a = a' :=
  exists_baseConjugate hS (S.map χ hχ) S' hj hsc hM hη

end PowerSeriesModel

end Model

end Singularity

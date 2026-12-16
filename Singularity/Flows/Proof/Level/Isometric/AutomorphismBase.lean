/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.AutomorphismIntegral
import Singularity.Flows.Proof.Level.Isometric.Finite

/-!
# The automorphism lifts on the base series

This file is part (c) of step F26-8 of item F26 of the plan for Statement F (issue #1434), the step
`Singularity.Model.TaylorDataAutomorphismLift` (paragraph *The inputs at one level.* of the
subsection "The descent on levels" of Section 19.3). It reduces the action of the automorphism
lifts on the base series to a descent through the quotient coordinates `W'` of the model `S'`.

Let `φ` and `ψ` be isometric embeddings of the big extension `E` into a big extension `E'` which
agree on `η'(K)`. Integral series `ρ` without constant terms turn `φ(Φ'(h))` into `ψ(Φ'(h))`, where
`Φ'` is the expansion of `S'`. The descent `BaseDescent` asks for integral series `σ` without
constant terms in the base variables with `φ(W') ∘ ρ = ψ(W') ∘ σ`.

## Main results

* `Singularity.Model.LevelTower.TaylorData.BaseDescent`: the descent of the automorphisms of the
  model `S'` through its quotient coordinates.
* `Singularity.Model.LevelTower.TaylorData.subst_lift_base_eq`: a descent `σ` of `ρ` is the action
  of the lift on the base series.
* `Singularity.Model.LevelTower.TaylorData.exists_base_automorphism`: under the descent, the lift
  acts on the base series by a unit polydisc automorphism fixing the origin.
* `Singularity.Model.LevelTower.TaylorData.automorphismLift_of_baseDescent`: the descent gives the
  automorphism lifts of the Taylor data.

## Proof

The base series are `base = c ∘ W'` in the base variables, and substituting the lift into `φ(c)` is
substituting `ψ(c)` into `ρ`. So `φ(base) ∘ τ = ψ(c) ∘ φ(W') ∘ ρ = ψ(c) ∘ ψ(W') ∘ σ = ψ(base) ∘ σ`.
The coordinate change `c` is never inverted.

Exchanging `φ` and `ψ` gives `ρ'` and `σ'`. The families `ρ ∘ ρ'` and the variables agree on the
virtual coordinates `ψ(Φ')`, so `ρ ∘ ρ' = X`. Then `ψ(W') ∘ (σ ∘ σ') = ψ(W')`, and substitution into
the quotient polydisc `ψ(W')` keeps sup norms, so `σ ∘ σ' = X`. The linear parts multiply, so
`det L(σ') det L(σ) = 1`, and both determinants have absolute value `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal Singularity.Algebra

open scoped Matrix

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull PowerSeriesModel

section Generic

variable {P Q : Type*} [Field P] [Field Q] {n j : ℕ} (hj : j ≤ n)

/-- Mapping the coefficients commutes with `extendVars`. -/
theorem map_extendVars (χ : P →+* Q) (f : MvPowerSeries (Fin j) P) :
    MvPowerSeries.map χ (extendVars hj f) = extendVars hj (MvPowerSeries.map χ f) := by
  have hs : HasSubst fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) P) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
  rw [extendVars, map_subst hs]
  simp only [map_X]
  rfl

/-- `extendVars` of a substitution is the substitution of the extended family. -/
theorem extendVars_subst {A : Fin j → MvPowerSeries (Fin j) P} (hA : HasSubst A)
    (f : MvPowerSeries (Fin j) P) :
    extendVars hj (subst A f) = subst (fun i => extendVars hj (A i)) f :=
  subst_comp_subst_apply hA (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _) f

/-- `extendVars` is injective. -/
theorem extendVars_injective : Function.Injective (extendVars (P := P) hj) := by
  intro f g h
  ext d
  rw [← coeff_extendVars hj f d, ← coeff_extendVars hj g d, h]

variable {w : Valuation P ℝ≥0} {p : ℕ}

/-- Substitution into a quotient polydisc is injective on integral series, since it keeps sup
norms. -/
theorem subst_injective_of_isQuotientPolydisc {W : Fin j → MvPowerSeries (Fin j) P}
    (hW : IsQuotientPolydisc w p W) {f g : MvPowerSeries (Fin j) P} (hf : HasIntegralCoeffs w f)
    (hg : HasIntegralCoeffs w g) (h : subst W f = subst W g) : f = g := by
  have hs : HasSubst W := hasSubst_of_constantCoeff_zero fun m => (hW.1 m).2
  have hd : HasIntegralCoeffs w (f - g) := fun u => by
    rw [map_sub]
    exact (Valuation.map_sub _ _ _).trans (max_le (hf u) (hg u))
  have h0 : subst W (f - g) = 0 := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, h, sub_self]
  have hn := (unitNorm_subst_of_isQuotientPolydisc hW (isUnitBounded_of_integral hd).1).2
  rw [h0, show unitNorm w (0 : MvPowerSeries (Fin j) P) = 0 from le_antisymm
    (unitNorm_le_of_forall le_rfl fun u => by simp) (unitNorm_nonneg _)] at hn
  refine sub_eq_zero.1 (ext fun u => ?_)
  have hc := (isUnitBounded_of_integral hd).1.coeff_le u
  rw [← hn] at hc
  rw [map_zero]
  exact (map_eq_zero w).1 (le_antisymm (by exact_mod_cast hc) zero_le)

end Generic

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

namespace LevelTower

variable {S : PowerSeriesModel p w η t j} {hj : j ≤ n} {W : Fin j → MvPowerSeries (Fin j) P}
  {E : BigIsometricExtension k w} [ExpChar E.Q p] {L : LevelTower S hj W E}

namespace TaylorData

variable (Y : L.TaylorData)

/-- **The descent through `W'`.** Let `φ` and `ψ` be isometric embeddings of `E` into a big
extension `E'` agreeing on `η'(K)`, and let integral series `ρ` without constant terms turn
`φ(Φ'(h))` into `ψ(Φ'(h))`. Then there are integral series `σ` without constant terms in the base
variables with `φ(W') ∘ ρ = ψ(W') ∘ σ`. -/
def BaseDescent : Prop :=
  ∀ (E' : BigIsometricExtension k E.val) (φ ψ : E.Q →ₐ[k] E'.Q), (∀ x, E'.val (φ x) = E.val x) →
    (∀ x, E'.val (ψ x) = E.val x) → (∀ h, φ (L.η' h) = ψ (L.η' h)) →
    ∀ ρ : Fin n → MvPowerSeries (Fin n) E'.Q, (∀ l, constantCoeff (ρ l) = 0) →
      (∀ l u, E'.val (coeff u (ρ l)) ≤ 1) →
      (∀ h, subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.S'.Φ h)) =
        MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.S'.Φ h)) →
      ∃ σ : Fin j → MvPowerSeries (Fin j) E'.Q, (∀ i, constantCoeff (σ i) = 0) ∧
        (∀ i u, E'.val (coeff u (σ i)) ≤ 1) ∧ ∀ i,
          subst ρ (extendVars hj (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.W' i))) =
            extendVars hj (subst (fun i' => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i')) (σ i))

variable [hp : Fact p.Prime] [CharP K p] [CharP P p] [PerfectRing P p] {v : Valuation K ℝ≥0}
  {s : ℕ} {E' : BigIsometricExtension k E.val} (φ ψ : E.Q →ₐ[k] E'.Q)

omit hp [CharP K p] [CharP P p] [PerfectRing P p] in
/-- **The lift on the base series.** If `ρ` turns `φ(c)` substituted with the lift into `ψ(c)`
substituted with `ρ`, then a descent `σ` of `ρ` through `W'` is the action of the lift on the base
series. -/
theorem subst_lift_base_eq (hW0 : ∀ i, constantCoeff (Y.W' i) = 0)
    {τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) E'.Q} {ρ : Fin n → MvPowerSeries (Fin n) E'.Q}
    (hρc : ∀ f : MvPowerSeries (Fin n) E.Q,
      subst τ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (subst Y.c f)) =
        subst (fun l => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.c l))
          (subst ρ (MvPowerSeries.map (φ : E.Q →+* E'.Q) f)))
    {σ : Fin j → MvPowerSeries (Fin j) E'.Q}
    (hσ : ∀ i, subst ρ (extendVars hj (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.W' i))) =
      extendVars hj (subst (fun i' => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i')) (σ i)))
    (i : Fin j) :
    subst τ (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.base i)) =
      subst (fun i' => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.base i')) (σ i) := by
  have hsc := hasSubst_of_constantCoeff_zero Y.constantCoeff_c
  have hsψc : HasSubst fun l => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.c l) :=
    hasSubst_of_constantCoeff_zero fun l => by rw [constantCoeff_map, Y.constantCoeff_c, map_zero]
  have hW0ψ : ∀ i', constantCoeff (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i')) = 0 :=
    fun i' => by rw [constantCoeff_map, hW0, map_zero]
  have hsW := hasSubst_of_constantCoeff_zero hW0ψ
  have hsXW : HasSubst fun i' => extendVars hj (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i')) :=
    hasSubst_of_constantCoeff_zero fun i' => by
      rw [extendVars, constantCoeff_subst_eq_zero
        (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) (fun m => constantCoeff_X _)
        (hW0ψ i')]
  rw [Y.base_eq_subst i, hρc, map_extendVars, hσ i, extendVars_subst hj hsW,
    subst_comp_subst_apply hsXW hsψc]
  congr 1
  funext i'
  rw [Y.base_eq_subst i', map_subst hsc, map_extendVars]

/-- **The automorphism of the base.** If the descent `BaseDescent` holds and `ψ(W')` is a quotient
polydisc, then the lift acts on the base series by a unit polydisc automorphism fixing the
origin. -/
theorem exists_base_automorphism [CharP E'.Q p] (hS : StateFrame k p v t s) (hD : Y.BaseDescent)
    (hW0 : ∀ i, constantCoeff (Y.W' i) = 0)
    (hWψ : IsQuotientPolydisc E'.val p fun m => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' m))
    (hφ : ∀ x, E'.val (φ x) = E.val x) (hψ : ∀ x, E'.val (ψ x) = E.val x)
    (hφψ : ∀ h, φ (L.η' h) = ψ (L.η' h)) :
    ∃ σ : Fin j → MvPowerSeries (Fin j) E'.Q, IsUnitPolydiscAutomorphism E'.val σ ∧
      (∀ i, constantCoeff (σ i) = 0) ∧ ∀ i,
        subst (Y.lift (φ : E.Q →+* E'.Q) ψ) (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.base i)) =
          subst (fun i' => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.base i')) (σ i) := by
  classical
  obtain ⟨ρ, hρ0, hρ, hρΦ, hρc⟩ := Y.exists_subst_lift_rho φ ψ hS hφ hψ hφψ
  obtain ⟨ρ', hρ'0, hρ', hρ'Φ, -⟩ :=
    Y.exists_subst_lift_rho ψ φ hS hψ hφ fun h => (hφψ h).symm
  obtain ⟨σ, hσ0, hσ, hσW⟩ := hD E' φ ψ hφ hψ hφψ ρ hρ0 hρ hρΦ
  obtain ⟨σ', -, hσ', hσ'W⟩ := hD E' ψ φ hψ hφ (fun h => (hφψ h).symm) ρ' hρ'0 hρ' hρ'Φ
  have hsρ := hasSubst_of_constantCoeff_zero hρ0
  have hsρ' := hasSubst_of_constantCoeff_zero hρ'0
  have hsσ := hasSubst_of_constantCoeff_zero hσ0
  have hsX : HasSubst fun m : Fin j => (X (Fin.castLE hj m) : MvPowerSeries (Fin n) E'.Q) :=
    hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _
  have hW0' : ∀ (χ : E.Q →ₐ[k] E'.Q) i',
      constantCoeff (MvPowerSeries.map (χ : E.Q →+* E'.Q) (Y.W' i')) = 0 :=
    fun χ i' => by rw [constantCoeff_map, hW0, map_zero]
  have hsW := fun χ => hasSubst_of_constantCoeff_zero (hW0' χ)
  have hsXW : ∀ χ : E.Q →ₐ[k] E'.Q,
      HasSubst fun i' => extendVars hj (MvPowerSeries.map (χ : E.Q →+* E'.Q) (Y.W' i')) :=
    fun χ => hasSubst_of_constantCoeff_zero fun i' => by
      rw [extendVars, constantCoeff_subst_eq_zero hsX (fun m => constantCoeff_X _) (hW0' χ i')]
  -- `ρ ∘ ρ'` is the identity, since it fixes the virtual coordinates `ψ(Φ')`.
  have hρρ' : (fun l => subst ρ (ρ' l)) = X := by
    refine (Y.S'.isVirtualCoordinates.map ψ hψ).subst_injective
      (fun l => constantCoeff_subst_eq_zero hsρ hρ0 (hρ'0 l)) (fun l => constantCoeff_X l)
      fun h => ?_
    rw [AlgHom.comp_apply, mapAlgHom_apply, ← subst_comp_subst_apply hsρ' hsρ, hρ'Φ, hρΦ,
      subst_self]
    rfl
  -- Hence `ψ(W') ∘ (σ ∘ σ') = ψ(W')`.
  have key : ∀ i, subst (fun i' => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i'))
      (subst σ (σ' i)) = subst (fun i' => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i'))
        (X i : MvPowerSeries (Fin j) E'.Q) := by
    intro i
    apply extendVars_injective hj
    rw [subst_X (hsW ψ)]
    symm
    calc extendVars hj (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i))
        = subst (fun l => subst ρ (ρ' l))
            (extendVars hj (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i))) := by
          rw [hρρ', subst_self]
          rfl
      _ = subst ρ (subst ρ' (extendVars hj (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i)))) :=
          (subst_comp_subst_apply hsρ' hsρ _).symm
      _ = subst (fun i' => subst ρ (extendVars hj (MvPowerSeries.map (φ : E.Q →+* E'.Q) (Y.W' i'))))
            (σ' i) := by
          rw [hσ'W i, extendVars_subst hj (hsW φ), subst_comp_subst_apply (hsXW φ) hsρ]
      _ = subst (fun i' => subst (fun i'' => extendVars hj
            (MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i''))) (σ i')) (σ' i) := by
          congr 1
          funext i'
          rw [hσW i', extendVars_subst hj (hsW ψ)]
      _ = extendVars hj (subst (fun i' => MvPowerSeries.map (ψ : E.Q →+* E'.Q) (Y.W' i'))
            (subst σ (σ' i))) := by
          rw [extendVars_subst hj (hsW ψ), subst_comp_subst_apply hsσ (hsXW ψ)]
  have hσσ' : ∀ i, subst σ (σ' i) = X i := fun i =>
    subst_injective_of_isQuotientPolydisc hWψ (fun u => LineFlows.coeff_subst_le E'.val hσ0 hσ (hσ' i) u)
      (fun u => by rw [coeff_X]; split_ifs <;> simp) (key i)
  -- The linear parts multiply to `1`.
  have hmul : (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ' a)) *
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)) = 1 := by
    ext a b
    have h := Polydisc.coeff_single_subst hσ0 (σ' a) b
    rw [hσσ' a] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    rw [← h, coeff_X]
    by_cases hab : a = b
    · rw [hab, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right hab,
        ite_eq_right fun h' => hab ((Finsupp.single_left_inj one_ne_zero).1 h').symm]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  have h1 := LineFlows.valuation_det_le_one E'.val
    (A := Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)) fun a b => hσ a _
  have h1' := LineFlows.valuation_det_le_one E'.val
    (A := Matrix.of fun a b => coeff (Finsupp.single b 1) (σ' a)) fun a b => hσ' a _
  refine ⟨σ, ⟨hσ, fun a => by rw [hσ0 a, map_zero]; exact zero_lt_one, le_antisymm h1 ?_⟩, hσ0,
    Y.subst_lift_base_eq φ ψ hW0 hρc hσW⟩
  calc (1 : ℝ≥0) = E'.val (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ' a)).det *
        E'.val (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)).det := by
        rw [← map_mul, hdet, map_one]
    _ ≤ 1 * E'.val (Matrix.of fun a b => coeff (Finsupp.single b 1) (σ a)).det :=
        mul_le_mul_of_nonneg_right h1' zero_le
    _ = _ := one_mul _

/-- **Automorphism lifts from the descent** (part (c) of step F26-8). If `W', β'` are quotient
coordinates of `S'` and the descent `BaseDescent` holds, then the Taylor data have automorphism
lifts. -/
theorem automorphismLift_of_baseDescent (hS : StateFrame k p v t s) {κ : QuotientKind}
    (hq : Y.S'.IsQuotientCoordinates hj κ Y.W' Y.β') (hD : Y.BaseDescent) : Y.AutomorphismLift := by
  refine ⟨fun E' g hg => ?_⟩
  have : CharP E.Q p := (expChar_prime_iff (R := E.Q) hp.out).mp inferInstance
  have : CharP E'.Q p := charP_of_injective_ringHom (E'.i : E.Q →+* E'.Q).injective p
  have hδ := Y.det_linδ_ne_zero hS
  let φ : E.Q →ₐ[k] E'.Q := (g : E'.Q →ₐ[k] E'.Q).comp E'.i
  have hφψ : ∀ h, φ (L.η' h) = E'.i (L.η' h) := fun h => hg.2 _ ⟨h, rfl⟩
  have hφ : ∀ x, E'.val (φ x) = E.val x := fun x => (hg.1 _).trans (E'.val_i x)
  have hφg : ((φ : E.Q →ₐ[k] E'.Q) : E.Q →+* E'.Q) =
      (g : E'.Q →+* E'.Q).comp (E'.i : E.Q →+* E'.Q) := RingHom.ext fun _ => rfl
  obtain ⟨σ, hσ, hσ0, hσb⟩ := Y.exists_base_automorphism φ E'.i hS hD
    (fun i => (hq.isQuotientPolydisc.1 i).2) (hq.isQuotientPolydisc_baseChange E') hφ E'.val_i hφψ
  rw [← hφg]
  exact ⟨Y.lift (φ : E.Q →+* E'.Q) E'.i, σ,
    Y.isUnitPolydiscAutomorphism_lift φ E'.i hS hφ E'.val_i hφψ,
    Y.constantCoeff_lift (φ : E.Q →+* E'.Q) _ hδ, hσ, hσ0,
    Y.subst_lift_taylorK (φ : E.Q →+* E'.Q) _ hS hδ hφψ, hσb⟩

end TaylorData

end LevelTower

end Model

end Singularity

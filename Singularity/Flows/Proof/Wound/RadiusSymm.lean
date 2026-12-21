/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.LevelPrefix
import Singularity.Flows.Proof.Wound.RadiusLift

/-!
# Equal splitting radii along a conjugation

Part of item R-W of the plan for Statement F (issue #1434, Handbook Section 19.3), toward
`existsLeafDisc_of_tower`. In the setting of `splittingRadii_subset`, the automorphisms `τ₀`,
`τᵢ`, `τₛ` of the closed unit polydisc and the isometric automorphism `g` of `P` conjugate the
steps of the tower, fix `β` up to `g` and send `g(u(c₀))` to `u(c)`. The inverses `ρ` of the
twisted families `g⁻¹(τ)` do the same for `g⁻¹`, with `c` and `c₀` exchanged, so the splitting
radii of `u_a` at `c` and at `c₀` agree.

## Main results

* `Singularity.Polydisc.compFamily_eq_X_of_valueAt`: over a large valued field, a composite of
  two families that is the identity on the values at every point of the open unit polydisc is
  `X`.
* `Singularity.Polydisc.comp_eq_comp_of_inverse`: a conjugation `F ∘ τ' = τ ∘ g(F)` gives
  `F ∘ ρ' = ρ ∘ g⁻¹(F)` for the inverses `ρ`, `ρ'` of `g⁻¹(τ)`, `g⁻¹(τ')`.
* `Singularity.Polydisc.comp_eq_map_of_inverse`: `β ∘ τ = g(β)` gives `β ∘ ρ = g⁻¹(β)` for the
  inverse `ρ` of `g⁻¹(τ)`.
* `Singularity.Model.LineFlow.splittingRadii_eq`: the splitting radii of `u_a` at `c` and at
  `c₀` are equal.

## Proof

Applying `g⁻¹` to the coefficients of `F ∘ τ' = τ ∘ g(F)` gives `g⁻¹(F) ∘ g⁻¹(τ') =
g⁻¹(τ) ∘ F`. Composing with `ρ'` on the inside and `ρ` on the outside, and using
`g⁻¹(τ') ∘ ρ' = X` and `ρ ∘ g⁻¹(τ) = X`, gives `F ∘ ρ' = ρ ∘ g⁻¹(F)`. These identities of
families hold because both sides take the same values on the open unit polydisc. The point
`g⁻¹(u(c))` is `g⁻¹(τᵢ)(u(c₀))`, so `ρᵢ` sends it to `u(c₀)`. Then `splittingRadii_subset` for
`g⁻¹` and the families `ρ` gives the other inclusion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026).
See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Polydisc

section Inverse

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Identity from values.** Over a large valued field, if `δ'` after `δ` is the identity on the
values at every point of the open unit polydisc, then the composite family is `X`. -/
theorem compFamily_eq_X_of_valueAt {k : Type*} [Field k] [Algebra k P]
    (hP : IsLargeValuedField k w) {δ δ' : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    (hδ' : ∀ m, HasIntegralCoeffs w (δ' m))
    (h : ∀ y, InOpenUnitPolydisc w y → ∀ m,
      valueAt w (fun b => valueAt w y (δ b)) (δ' m) = y m) :
    compFamily w δ δ' = fun m => X m := by
  funext m
  refine eq_of_forall_valueAt_eq hP (HasIntegralCoeffs.comp hδ (hδ' m)) (hasIntegralCoeffs_X w m)
    fun y hy => ?_
  rw [valueAt_X]
  exact (valueAt_comp hP.isSphericallyComplete hδ hδ0 (hδ' m).isUnitBounded hy).trans (h y hy m)

variable (hsc : IsSphericallyComplete w) (g : P ≃+* P) (hg : ∀ x, w (g x) = w x)
include hsc hg

/-- **Inverting a conjugation.** Let `F` be integral with constant terms in the open unit disc and
`F ∘ τ' = τ ∘ g(F)` for automorphisms `τ`, `τ'` of the closed unit polydisc. If `ρ'` is a right
inverse of `g⁻¹(τ')` and `ρ` a left inverse of `g⁻¹(τ)`, then `F ∘ ρ' = ρ ∘ g⁻¹(F)`. -/
theorem comp_eq_comp_of_inverse {τ τ' ρ ρ' F : Fin j → MvPowerSeries (Fin j) P}
    (hF : ∀ m, HasIntegralCoeffs w (F m)) (hF0 : ∀ m, w (constantCoeff (F m)) < 1)
    (hτ : IsUnitPolydiscAutomorphism w τ) (hτ' : IsUnitPolydiscAutomorphism w τ')
    (hρ : IsUnitPolydiscAutomorphism w ρ) (hρ' : IsUnitPolydiscAutomorphism w ρ')
    (h : ∀ m, comp w τ' (F m) = comp w (fun b => map (g : P →+* P) (F b)) (τ m))
    (hρ'τ' : compFamily w ρ' (fun b => map (g.symm : P →+* P) (τ' b)) = fun m => X m)
    (hτρ : compFamily w (fun b => map (g.symm : P →+* P) (τ b)) ρ = fun m => X m) (m : Fin j) :
    comp w ρ' (F m) = comp w (fun b => map (g.symm : P →+* P) (F b)) (ρ m) := by
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hmm : ∀ f : MvPowerSeries (Fin j) P,
      map (g.symm : P →+* P) (map (g : P →+* P) f) = f := fun f => by
    ext u
    simp
  set T := fun b => map (g.symm : P →+* P) (τ b) with hT_def
  set T' := fun b => map (g.symm : P →+* P) (τ' b) with hT'_def
  set F' := fun b => map (g.symm : P →+* P) (F b) with hF'_def
  have hT := hτ.map (g.symm : P →+* P) hgs
  have hT' := hτ'.map (g.symm : P →+* P) hgs
  have hF'i : ∀ b, HasIntegralCoeffs w (F' b) := fun b => (hF b).map (g.symm : P →+* P) hgs
  have hF'0 : ∀ b, w (constantCoeff (F' b)) < 1 := fun b => by
    show w (constantCoeff (map (g.symm : P →+* P) (F b))) < 1
    rw [constantCoeff_map]
    exact (hgs _).trans_lt (hF0 b)
  -- `g⁻¹(F) ∘ g⁻¹(τ') = g⁻¹(τ) ∘ F`
  have e : compFamily w F T = compFamily w T' F' := funext fun b => by
    have e := congrArg (map (g.symm : P →+* P)) (h b)
    rw [comp_map (g.symm : P →+* P) hgs hsc, comp_map (g.symm : P →+* P) hgs hsc] at e
    simp only [hmm] at e
    exact e.symm
  have hρb := HasIntegralCoeffs.isUnitBounded (hρ.1 m)
  calc comp w ρ' (F m) = comp w ρ' (comp w F (compFamily w T ρ m)) := by
        rw [hτρ, comp_X_apply]
    _ = comp w ρ' (comp w (compFamily w T' F') (ρ m)) := by
        rw [← e]
        exact congrArg _ (comp_compFamily (δ := F) (δ' := T) hsc hF hF0 hT.1 hT.2.1 hρb).symm
    _ = comp w (compFamily w ρ' T') (comp w F' (ρ m)) := by
        rw [comp_compFamily (δ := T') (δ' := F') hsc hT'.1 hT'.2.1 hF'i hF'0 hρb]
        exact (comp_compFamily (δ := ρ') (δ' := T') hsc hρ'.1 hρ'.2.1 hT'.1 hT'.2.1
          (IsUnitBounded.comp hF'i hρb)).symm
    _ = comp w F' (ρ m) := by rw [hρ'τ', comp_X]

/-- **Inverting a fixed base map.** If `β ∘ τ = g(β)` for a bounded `β` and an automorphism `τ`
of the closed unit polydisc, and `ρ` is a right inverse of `g⁻¹(τ)`, then `β ∘ ρ = g⁻¹(β)`. -/
theorem comp_eq_map_of_inverse {τ ρ : Fin j → MvPowerSeries (Fin j) P}
    {β : MvPowerSeries (Fin j) P} (hβ : IsUnitBounded w β) (hτ : IsUnitPolydiscAutomorphism w τ)
    (hρ : IsUnitPolydiscAutomorphism w ρ) (h : comp w τ β = map (g : P →+* P) β)
    (hρτ : compFamily w ρ (fun b => map (g.symm : P →+* P) (τ b)) = fun m => X m) :
    comp w ρ β = map (g.symm : P →+* P) β := by
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  have hT := hτ.map (g.symm : P →+* P) hgs
  have e : comp w (fun b => map (g.symm : P →+* P) (τ b)) (map (g.symm : P →+* P) β) = β := by
    have e := congrArg (map (g.symm : P →+* P)) h
    rw [comp_map (g.symm : P →+* P) hgs hsc] at e
    rw [e]
    ext u
    simp
  calc comp w ρ β
      = comp w ρ (comp w (fun b => map (g.symm : P →+* P) (τ b)) (map (g.symm : P →+* P) β)) := by
        rw [e]
    _ = comp w (compFamily w ρ fun b => map (g.symm : P →+* P) (τ b))
          (map (g.symm : P →+* P) β) :=
        (comp_compFamily hsc hρ.1 hρ.2.1 hT.1 hT.2.1 (hβ.map (g.symm : P →+* P) hgs)).symm
    _ = map (g.symm : P →+* P) β := by rw [hρτ, comp_X]

end Inverse

end Polydisc

namespace Model

open Polydisc Hull

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}

namespace LineFlow

/-- **Splitting radii are equal along a conjugation.** For a leaf `(u, A)` of the first `i` steps
of an admissible tower whose `i`-th step is Artin-Schreier in the coordinate `a` with parameter
`π`, if `g`, `τ₀`, `τᵢ`, `τₛ` conjugate the steps, fix `β` up to `g` and send `g(u(c₀))` to
`u(c)`, the splitting radii of `u_a` at `c` and at `c₀` are equal. -/
theorem splittingRadii_eq [Fact p.Prime] [CharP P p] (L : LineFlow Y)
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
    splittingRadii w p π c (u a) = splittingRadii w p π c₀ (u a) := by
  refine subset_antisymm
    (L.splittingRadii_subset hl hi hs hu hg hτ0 hτi hτs hstep htake hβ hc₀ hc hpt) ?_
  have hP := Y.T.isLarge
  have hsc := hP.isSphericallyComplete
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hgs : ∀ x, w (g.symm x) = w x := fun x => by rw [← hg, RingEquiv.apply_symm_apply]
  -- the inverses of the twisted families `g⁻¹(τ)`
  have hinv : ∀ {τ : Fin (j + 1) → MvPowerSeries (Fin (j + 1)) P},
      IsUnitPolydiscAutomorphism w τ → ∃ ρ, IsUnitPolydiscAutomorphism w ρ ∧
        compFamily w ρ (fun b => MvPowerSeries.map (g.symm : P →+* P) (τ b)) = (fun m => X m) ∧
        compFamily w (fun b => MvPowerSeries.map (g.symm : P →+* P) (τ b)) ρ = (fun m => X m) ∧
        ∀ v, InOpenUnitPolydisc w v → ∀ m, valueAt w
          (fun b => valueAt w v (MvPowerSeries.map (g.symm : P →+* P) (τ b))) (ρ m) = v m := by
    intro τ hτ
    have hT := hτ.map (g.symm : P →+* P) hgs
    obtain ⟨ρ, hρ, h1, h2⟩ := hT.exists_inverseFamily hsc
    exact ⟨ρ, hρ, compFamily_eq_X_of_valueAt hP hρ.1 hρ.2.1 hT.1 fun y hy => (h1 y hy).2,
      compFamily_eq_X_of_valueAt hP hT.1 hT.2.1 hρ.1 h2, h2⟩
  obtain ⟨ρ0, hρ0, h0l, h0r, -⟩ := hinv hτ0
  obtain ⟨ρi, hρi, hil, hir, hiv⟩ := hinv hτi
  obtain ⟨ρs, hρs, hsl, -, -⟩ := hinv hτs
  have hFi := TowerStep.hasIntegralCoeffs_family hp0 (hl _ (List.getElem_mem hi))
  have hZi := hasIntegralCoeffs_towerSubst hp0 (hl.take i)
  have hlt : ∀ x : P, x = 0 → w x < 1 := fun x hx => by rw [hx, map_zero]; exact zero_lt_one
  have hui : ∀ b, HasIntegralCoeffs w (u b) := fun b => (hu.u_integral b).2
  have hu0 : ∀ b, constantCoeff (u b) = 0 := fun b => (hu.u_integral b).1
  refine L.splittingRadii_subset hl hi hs hu hgs hρ0 hρi hρs
    (comp_eq_comp_of_inverse hsc g hg (fun b => (hFi b).1) (fun b => hlt _ (hFi b).2) hτi hτs
      hρi hρs hstep hsl hir)
    (comp_eq_comp_of_inverse hsc g hg (fun b => (hZi b).1) (fun b => hlt _ (hZi b).2) hτ0 hτi
      hρ0 hρi htake hil h0r)
    (fun m => comp_eq_map_of_inverse hsc g hg (Y.isQuotientCoordinates.baseMap_eq m).1 hτ0 hρ0
      (hβ m) h0l) hc hc₀ fun m => ?_
  -- `ρᵢ` sends `g⁻¹(u(c)) = g⁻¹(τᵢ)(u(c₀))` to `u(c₀)`
  have hv := inOpenUnitPolydisc_valueAt_of_constantCoeff hsc hui hu0 fun _ => hc₀
  refine Eq.trans ?_ (hiv _ hv m)
  congr 1
  funext b
  rw [(valueAt_map_ringEquiv hsc g.symm hgs (hτi.1 b) hv).2, ← hpt b]
  simp only [RingEquiv.symm_symm]

end LineFlow

end Model

end Singularity

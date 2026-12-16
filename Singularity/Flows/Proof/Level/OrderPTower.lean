/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.OrderPInvariants
import Singularity.Flows.Proof.Level.DeckComp
import Singularity.Flows.Proof.Level.Isometric.DeckBaseChange
import Singularity.Flows.Proof.Level.Isometric.BaseChange

/-!
# Towers of invariants of deck transformations

This file starts step Q6c of Lemma Q of the plan for Statement F (issue #1434). The quotient of the open unit polydisc by the finite group of deck transformations of a power series model is built one central subgroup of order `p` at a time. Each stage is recorded by `Singularity.Model.PowerSeriesModel.IsInvariantTower`: a set `H` of deck transformations whose invariants are the bounded series in an Artin-Schreier tower `W`, where every deck transformation descends to the coordinates `W`, and two points have the same value under `W` exactly when they lie in the same `H`-orbit, over every big extension.

## Main results

* `Singularity.Polydisc.IsArtinSchreierTower.subst_aut`: an automorphism of the closed unit polydisc fixing the origin can be absorbed into the last step of an Artin-Schreier tower.
* `Singularity.Model.PowerSeriesModel.IsInvariantTower`: the data of a stage of the quotient.
* `Singularity.Model.PowerSeriesModel.isInvariantTower_X`: the first stage, with `H = {X}` and `W = X`.

## Proof

For `subst_aut`, the last step of the tower is `W(AS(V₁))`, and `W(AS(V₁))(V) = W(AS(V₁(V)))` by associativity of substitution. The family `V₁(V)` is again an automorphism of the closed unit polydisc fixing the origin, since over a spherically complete field automorphisms compose and composition agrees with substitution for families without constant terms. For the first stage, the identity family fixes every series, every series is a series in `X`, and two points have the same coordinates exactly when they are equal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j p : ℕ}

/-- **Absorbing an automorphism into a tower.** Over a spherically complete field, if `W` is an Artin-Schreier tower of height `r` and `V` is an automorphism of the closed unit polydisc fixing the origin, then `W(V)` is again an Artin-Schreier tower of height `r`. -/
theorem IsArtinSchreierTower.subst_aut (hsc : IsSphericallyComplete w) (hp : p ≠ 0) {r : ℕ}
    {W V : Fin j → MvPowerSeries (Fin j) P} (h : IsArtinSchreierTower w p r W)
    (hV : IsUnitPolydiscAutomorphism w V) (hV0 : ∀ m, constantCoeff (V m) = 0) :
    IsArtinSchreierTower w p r fun m => subst W (V m) := by
  have hVs : HasSubst V := hasSubst_of_constantCoeff_zero hV0
  -- the composition `V₁(V)` of two automorphisms fixing the origin
  have hcomp : ∀ V₁ : Fin j → MvPowerSeries (Fin j) P, IsUnitPolydiscAutomorphism w V₁ →
      (∀ m, constantCoeff (V₁ m) = 0) →
      IsUnitPolydiscAutomorphism w (fun m => subst V₁ (V m)) ∧
        ∀ m, constantCoeff (subst V₁ (V m)) = 0 := fun V₁ hV₁ hV₁0 => by
    have he : compFamily w V₁ V = fun m => subst V₁ (V m) :=
      funext fun m => comp_eq_subst hV₁0 (V m)
    exact ⟨he ▸ hV₁.compFamily hsc hV,
      fun m => constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hV₁0) hV₁0 (hV0 m)⟩
  cases h with
  | base _ hV₁ hV₁0 =>
    obtain ⟨h1, h2⟩ := hcomp _ hV₁ hV₁0
    exact .base _ h1 h2
  | step r W a π V₁ hW hπ hπ1 hV₁ hV₁0 =>
    obtain ⟨h1, h2⟩ := hcomp V₁ hV₁ hV₁0
    have hWs : HasSubst W := hasSubst_of_constantCoeff_zero (hW.constantCoeff_eq_zero hp)
    have hAs : HasSubst (artinSchreierSubst p a π) :=
      hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst hp a π)
    have hV₁s : HasSubst V₁ := hasSubst_of_constantCoeff_zero hV₁0
    have hAV : HasSubst fun s => subst (artinSchreierSubst p a π) (V₁ s) :=
      hasSubst_of_constantCoeff_zero fun s => constantCoeff_subst_eq_zero hAs
        (constantCoeff_artinSchreierSubst hp a π) (hV₁0 s)
    have he : (fun m => subst (fun m => subst W (subst (artinSchreierSubst p a π) (V₁ m))) (V m)) =
        fun m => subst W (subst (artinSchreierSubst p a π) (subst V₁ (V m))) := by
      funext m
      rw [subst_comp_subst_apply hV₁s hAs, subst_comp_subst_apply hAV hWs]
    rw [he]
    exact .step r W a π _ hW hπ hπ1 h1 h2

end Polydisc

namespace Model

open Polydisc Hull

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  (S : PowerSeriesModel p w η t j) (hj : j ≤ n)

/-- **A stage of the quotient by the deck transformations** (step Q6c of Lemma Q). The set `H` of families and the Artin-Schreier tower `W` of height `r` form a stage:

* the bounded series fixed by every member of `H` are the series `g(W)` with `g` bounded, and then `g` has the sup norm of the series;
* every deck transformation `δ` descends to the coordinates `W`: `W ∘ δ = δ̄(W)` for an automorphism `δ̄` of the closed unit polydisc. Since this asks for all deck transformations, not only those in `H`, it says that `H` is normal in the deck group;
* two points of the open unit polydisc of a big extension `E` have the same value under `W` exactly when a member of `H` maps the first to the second. -/
structure IsInvariantTower (H : Set (Fin j → MvPowerSeries (Fin j) P)) (r : ℕ)
    (W : Fin j → MvPowerSeries (Fin j) P) : Prop where
  tower : IsArtinSchreierTower w p r W
  invariant : ∀ f, IsUnitBounded w f → ((∀ δ ∈ H, comp w δ f = f) ↔
    ∃ g, IsUnitBounded w g ∧ f = subst W g ∧ unitNorm w g = unitNorm w f)
  descend : ∀ δ, S.IsDeckTransformation hj δ → ∃ δ' : Fin j → MvPowerSeries (Fin j) P,
    IsUnitPolydiscAutomorphism w δ' ∧ ∀ m, comp w δ (W m) = subst W (δ' m)
  fibre : ∀ (E : BigIsometricExtension k w) (a a' : Fin j → E.Q), InOpenUnitPolydisc E.val a →
    InOpenUnitPolydisc E.val a' →
      ((∀ m, valueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (W m)) =
          valueAt E.val a' (MvPowerSeries.map (E.i : P →+* E.Q) (W m))) ↔
        ∃ δ ∈ H, a' = fun m => valueAt E.val a (MvPowerSeries.map (E.i : P →+* E.Q) (δ m)))

/-- **The first stage** (step Q6c of Lemma Q). The identity family alone, with the tower `X` of height `0`, is a stage of the quotient by the deck transformations. -/
theorem isInvariantTower_X : S.IsInvariantTower hj {fun m => X m} 0 fun m => X m where
  tower := .base _ (isUnitPolydiscAutomorphism_X w) fun m => constantCoeff_X m
  invariant f hf := by
    refine ⟨fun _ => ⟨f, hf, ?_, rfl⟩, fun _ δ hδ => ?_⟩
    · exact (congrFun (subst_self (R := P) (σ := Fin j)) f).symm
    · rw [Set.mem_singleton_iff.1 hδ]
      exact comp_X f
  descend δ hδ := ⟨δ, hδ.1, fun m => by
    rw [comp_X_apply]
    exact (congrFun (subst_self (R := P) (σ := Fin j)) (δ m)).symm⟩
  fibre E a a' _ _ := by
    simp only [map_X, valueAt_X, Set.mem_singleton_iff, exists_eq_left]
    exact ⟨fun h => (funext h).symm, fun h m => by rw [h]⟩

end PowerSeriesModel

end Model

end Singularity

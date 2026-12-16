/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Inputs
import Singularity.Flows.Proof.Action.CurveFlow
import Singularity.Flows.Proof.Wound.LineFlow

/-!
# The split of the wound dichotomy

This file states the three parts of item F36 of the plan for Statement F (issue #1434) and
assembles `Singularity.Model.WoundDichotomy` from them.

Throughout, `Y` is level data of the kind `flat` at level `j + 1`, so that the base field `K'` of
its tangent setting is spherically complete with the orthonormal `p`-basis `u_0, ..., u_j`.

## The line flow

A line flow of `Y` (`Singularity.Model.LineFlow`) is an exact flow `ψ : K' → K'[[X]]` of the base
field.

* `ψ` is a ring map, its constant term is the identity, and the coefficients of `ψ(x)` have
  absolute value at most `|x|`.
* `ψ` is iterative: `ψ_l(ψ_m(x)) = C(l + m, l) ψ_(l+m)(x)`.
* `ψ` fixes the perfect field `P₀` and the images of `t_m`, `m < j`, and moves the image of the
  last base member `t_j` along the line `x + λ X` with `λ ∈ P₀` nonzero.
* The radius of `ψ` is maximal: there are no `r > 1` and `ρ < 1` with
  `|ψ_m(u_i)| r^m ≤ ρ` for all `i` and all `m > 0`.
* The flow `φ` on the base polydisc induced by `ψ` through the Taylor map `tay'` of `Y` is a line
  flow of the Taylor series `tay'(η(t_m))`, `m ≤ j`, of the base members in the last direction
  (`Singularity.LineFlows.IsLineFlow`).

The flow is visible (`Singularity.Model.LineFlow.IsVisible`) when some `ψ_m(u_i)`, `m > 0`, has
absolute value `1`.

## The three parts

* (LF) `Singularity.Model.ExistsLineFlow`: every such `Y` has a line flow.
* (Vis) `Singularity.Model.ModelOfVisible`: a visible line flow and a wound frame give a model at
  level `j` with fibre coordinates.
* (Inv) `Singularity.Model.FlowOfInvisible`: a line flow that is not visible and a wound frame give
  a separating flow.

## Finer statements

* `Singularity.Model.FibreSystem`: a separating basis `y` of `K` over the base field at level
  `j`, a universal polydisc fibre `Ψ` (`Singularity.Model.IsUniversalFibre`), and unit
  displacement of the last base member, normalised by `λ`.
* `Singularity.Model.StartData`: the field of bounded series in one variable over the tangent
  field, the start point `b₀`, the base field `κ(K')` moved back along the flow to time `-b₀`, and
  a Taylor map in `n + 1` variables.
* (Vis) splits into `ModelOfVisibleFlow` (a visible line flow gives a model at level `j`),
  `ExistsStartData`, `ExistsFibreSystem`, and `FibreCoordinatesOfWound` (a wound frame, start data
  and a fibre system give fibre coordinates).
* (Inv) splits into `ExistsStartData`, `ExistsFibreSystem`, and `CurveOfInvisible`: a line flow
  that is not visible, with start data and a fibre system, gives a valued curve setting
  (`Singularity.Arc.CurveSetting`) with a restricted series lift that is not uniformly small, and
  `Singularity.Arc.hasSeparatingFlow_of_curveSetting` finishes. `CurveOfInvisible` is an open
  hypothesis of the proof, and `Singularity.Model.woundDichotomy_of_curveOfInvisible` in
  `Proof/Wound/StartDataExists.lean` gives the wound dichotomy from it.
* (Inv) also splits by the level: `FlowOfInvisibleAtTop` is the case `n = j + 1` and
  `FlowOfInvisibleBelowTop` the case `j + 1 < n`, each with start data and a fibre system given.

## Main results

* `Singularity.Model.woundDichotomy_of_split`: (LF), (Vis) and (Inv) give the wound dichotomy.
* `Singularity.Model.modelOfVisible_of_split`: the finer statements give (Vis).
* `Singularity.Model.flowOfInvisible_of_split`: the finer statements give (Inv).
* `Singularity.Model.flowOfInvisible_of_top`: (Inv) at the top level `n = j + 1` and below it give (Inv).
* `Singularity.Model.flowOfInvisibleBelowTop_of_curve`: a curve from a flow that is not visible gives (Inv) below the top level.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Defs

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}

/-- The last base member `t_j` at level `j + 1`. -/
def lastBase (t : Fin n → K) (hj : j + 1 ≤ n) : K :=
  t (Fin.castLE hj (Fin.last j))

/-- At level `j + 1`, the image `η(t_m)` of a base member, `m ≤ j`, lies in the base field `K'`. -/
theorem map_base_mem_K' {hj : j + 1 ≤ n} (Y : LevelData p w η t (j + 1) hj .flat)
    (m : Fin (j + 1)) : η (t (Fin.castLE hj m)) ∈ Y.T.K' :=
  Y.T.map_mem_K' _ (by
    rw [Y.B₀_eq]
    exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.isLt, rfl⟩)

/-- The Taylor series `tay'(η(t_m))`, `m ≤ j`, of the base members at level `j + 1` in the base
variables. -/
noncomputable def baseSeries {hj : j + 1 ≤ n} (Y : LevelData p w η t (j + 1) hj .flat)
    (m : Fin (j + 1)) : MvPowerSeries (Fin (j + 1)) P :=
  Y.tay' ⟨η (t (Fin.castLE hj m)), map_base_mem_K' Y m⟩

/-- The base series of a level are the factorisation `β` of its base map, so a statement about
`β` on the open unit polydisc is one about the Taylor series `tay'(η(t_m))` at the generic point. -/
theorem baseSeries_eq_β {hj : j + 1 ≤ n} (Y : LevelData p w η t (j + 1) hj .flat)
    (m : Fin (j + 1)) : baseSeries Y m = Y.β m :=
  (Y.β_eq m (map_base_mem_K' Y m)).symm

/-- A line flow of level data `Y` of the kind `flat` at level `j + 1`: an exact flow
`ψ : K' → K'[[X]]` of the base field, iterative, with coefficients bounded by the absolute value,
fixing `P₀` and the images of `t_m`, `m < j`, moving the image of `t_j` along `x + λ X`, of
maximal radius, and inducing a line flow `φ` of the Taylor series `tay'(η(t_m))` of the base
members in the last direction. -/
structure LineFlow {hj : j + 1 ≤ n} (Y : LevelData p w η t (j + 1) hj .flat) where
  /-- The speed. -/
  lam : P
  lam_mem : lam ∈ Y.T.P₀
  lam_ne : lam ≠ 0
  /-- The flow. -/
  ψ : Y.T.K' →+* PowerSeries Y.T.K'
  constantCoeff_ψ : ∀ x, PowerSeries.constantCoeff (ψ x) = x
  valuation_coeff_ψ_le : ∀ x m, w ((PowerSeries.coeff m (ψ x) : Y.T.K') : P) ≤ w x
  ψ_P₀ : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → ψ x = PowerSeries.C x
  ψ_base : ∀ h ∈ baseField k t j, ∀ x : Y.T.K', (x : P) = η h → ψ x = PowerSeries.C x
  ψ_last : ∀ x : Y.T.K', (x : P) = η (lastBase t hj) →
    ψ x = PowerSeries.C x + PowerSeries.C ⟨lam, Y.T.P₀_le lam_mem⟩ * PowerSeries.X
  iterate : ∀ x l m, PowerSeries.coeff l (ψ (PowerSeries.coeff m (ψ x))) =
    ((l + m).choose l : Y.T.K') * PowerSeries.coeff (l + m) (ψ x)
  not_overconvergent : ¬ ∃ r ρ : ℝ≥0, 1 < r ∧ ρ < 1 ∧
    ∀ i m, 0 < m → w ((PowerSeries.coeff m (ψ (Y.T.u i)) : Y.T.K') : P) * r ^ m ≤ ρ
  /-- The flow on the base polydisc. -/
  φ : Fin (j + 1) → MvPowerSeries (Option (Fin (j + 1))) P
  isLineFlow : LineFlows.IsLineFlow w (baseSeries Y) (Fin.last j) lam φ
  coeff_φ : ∀ i m (u : Fin (j + 1) →₀ ℕ), 0 < m →
    coeff (Finsupp.single none m + Finsupp.mapDomain some u) (φ i) =
      coeff u (Y.tay' (PowerSeries.coeff m (ψ (Y.T.u i))))

/-- A line flow is visible when some coefficient `ψ_m(u_i)`, `m > 0`, has absolute value `1`. -/
def LineFlow.IsVisible {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}
    (L : LineFlow Y) : Prop :=
  ∃ i m, 0 < m ∧ w ((PowerSeries.coeff m (L.ψ (Y.T.u i)) : Y.T.K') : P) = 1

/-- A contractive fibre over `B`: a `k`-algebra map `Ψ : K → Q[[X]]` with constant terms
`ι(h)`, coefficients of absolute value at most `|ι(h)|`, and constant on `B`. -/
structure IsContractiveFibre {Q : Type u} [Field Q] [Algebra k Q] (w' : Valuation Q ℝ≥0)
    {σ : Type*} (B : IntermediateField k K) (ι : K →ₐ[k] Q) (Ψ : K →ₐ[k] MvPowerSeries σ Q) :
    Prop where
  constantCoeff_eq : ∀ h, constantCoeff (Ψ h) = ι h
  valuation_coeff_le : ∀ h u, w' (coeff u (Ψ h)) ≤ w' (ι h)
  eq_C : ∀ h ∈ B, Ψ h = C (ι h)

/-- A universal fibre over `B` for the family `y`: a contractive fibre `Ψ` whose linear part on
`y` is invertible, and through which every contractive fibre over `B`, in any isometric extension
and any number of variables, factors by a substitution of integral series without constant
terms. -/
structure IsUniversalFibre (w : Valuation P ℝ≥0) {m : ℕ} (B : IntermediateField k K)
    (η : K →ₐ[k] P) (y : Fin m → K) (Ψ : K →ₐ[k] MvPowerSeries (Fin m) P) : Prop where
  isContractiveFibre : IsContractiveFibre w B η Ψ
  det_ne_zero : Matrix.det (Matrix.of fun a b => coeff (Finsupp.single b 1) (Ψ (y a))) ≠ 0
  factor : ∀ (Q : Type u) [Field Q] [Algebra k Q] (w' : Valuation Q ℝ≥0) (i : P →ₐ[k] Q),
    (∀ x, w' (i x) = w x) → ∀ (m' : ℕ) (Ψ' : K →ₐ[k] MvPowerSeries (Fin m') Q),
      IsContractiveFibre w' B (i.comp η) Ψ' →
      ∃ τ : Fin m → MvPowerSeries (Fin m') Q,
        (∀ l, constantCoeff (τ l) = 0 ∧ ∀ u, w' (coeff u (τ l)) ≤ 1) ∧
          ∀ h, Ψ' h = subst τ (MvPowerSeries.map (i : P →+* Q) (Ψ h))

/-- A fibre system for the line flow `L`: a separating transcendence basis `y` of `K` over the
base field at level `j`, a universal fibre `Ψ` over that field for `y`, and unit displacement:
some coefficient of `λ⁻¹ (Ψ(t_j) - η(t_j))` has absolute value `1`. -/
structure FibreSystem {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}
    (L : LineFlow Y) where
  /-- The separating basis over the base field. -/
  y : Fin (n - j) → K
  algebraicIndependent : AlgebraicIndependent (baseField k t j) y
  isSeparable : Algebra.IsSeparable (IntermediateField.adjoin (baseField k t j) (Set.range y)) K
  /-- The universal fibre. -/
  Ψ : K →ₐ[k] MvPowerSeries (Fin (n - j)) P
  isUniversalFibre : IsUniversalFibre w (baseField k t j) η y Ψ
  exists_unit : ∃ u, w (L.lam⁻¹ * coeff u (Ψ (lastBase t hj) - C (η (lastBase t hj)))) = 1

/-- Start data for the line flow `L`.

* `E` is a big isometric extension of `(P, w)`, and `ζ` is an isometric ring map from the bounded
  series in one variable with coefficients in the tangent field `KK` to `E`, the identity on
  constants, with values in the closed small field `N` in which its quotients are dense.
* `b₀ = ζ(X)` is the start point, and `κ : K' → E` sends `x` to the flow at time `-b₀`, that is
  `ζ(∑_m (-1)^m ψ_m(x) X^m)`. It is isometric.
* `ε` is an orthonormal `p`-basis of `N` in `n + 1` members, and `taylor` is a Taylor map of `N`
  in `n + 1` variables for `ε`, extending the Taylor map of the tangent setting of `Y` and sending
  the start point `b₀` to `b₀ + X`, where `X` is the last variable. -/
structure StartData {hj : j + 1 ≤ n} {Y : LevelData p w η t (j + 1) hj .flat}
    (L : LineFlow Y) where
  E : BigIsometricExtension k w
  /-- The bounded series field. -/
  ζ : {f : PowerSeries P // (∀ m, PowerSeries.coeff m f ∈ Y.T.KK) ∧ IsUnitBounded w f} → E.Q
  ζ_C : ∀ f x, f.1 = PowerSeries.C x → ζ f = E.i x
  ζ_add : ∀ f g h, h.1 = f.1 + g.1 → ζ h = ζ f + ζ g
  ζ_mul : ∀ f g h, h.1 = f.1 * g.1 → ζ h = ζ f * ζ g
  val_ζ : ∀ f, (E.val (ζ f) : ℝ) = unitNorm w f.1
  /-- The start field. -/
  N : Subfield E.Q
  ζ_mem : ∀ f, ζ f ∈ N
  exists_div : ∀ x ∈ N, ∀ ε : ℝ≥0, 0 < ε → ∃ f g, ζ g ≠ 0 ∧ E.val (x - ζ f / ζ g) < ε
  isValuedClosed_N : IsValuedClosed E.val (N : Set E.Q)
  isSmallSet_N : IsSmallSet E.val (N : Set E.Q)
  /-- The start point. -/
  b₀ : E.Q
  ζ_X : ∀ f, f.1 = PowerSeries.X → ζ f = b₀
  /-- The base field moved back to time `-b₀`. -/
  κ : Y.T.K' →+* E.Q
  κ_eq : ∀ x f,
    f.1 = PowerSeries.mk (fun m => (-1) ^ m * ((PowerSeries.coeff m (L.ψ x) : Y.T.K') : P)) →
      κ x = ζ f
  val_κ : ∀ x, E.val (κ x) = w x
  /-- The orthonormal `p`-basis of the start field. -/
  ε : Fin n ⊕ Fin 1 → N
  isOrthonormalPBasis_ε : haveI : ExpChar E.Q p :=
    expChar_of_injective_ringHom (E.i : P →+* E.Q).injective p
    IsOrthonormalPBasis p (E.val.comap N.subtype) ε
  /-- The Taylor map of the start field. -/
  taylor : N →+* MvPowerSeries (Fin n ⊕ Fin 1) E.Q
  constantCoeff_taylor : ∀ x, constantCoeff (taylor x) = x
  taylor_ε : ∀ m, taylor (ε m) = C (ε m : E.Q) + X m
  valuation_coeff_taylor_le : ∀ x u, E.val (coeff u (taylor x)) ≤ E.val x
  taylor_KK : ∀ (x : Y.T.KK) (hx : E.i (x : P) ∈ N), taylor ⟨E.i x, hx⟩ =
    subst (fun m : Fin n ⊕ Fin 0 => X (Sum.elim Sum.inl (fun i => i.elim0) m))
      (MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.taylor x))
  /-- The Taylor map moves the start point along the last variable. -/
  taylor_b₀ : ∀ h : b₀ ∈ N, taylor ⟨b₀, h⟩ = C b₀ + X (Sum.inr 0)

end Defs

variable (k : Type u) [Field k] (p : ℕ)

/-- **(LF) Line flows.** Every level data of the kind `flat` at level `j + 1` whose tangent
setting preserves orthonormality has a line flow. -/
def ExistsLineFlow : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → Nonempty (LineFlow Y)

/-- **(Vis) Visible flows.** A visible line flow and a wound orthonormal flag frame give a model
at level `j` with fibre coordinates, unless `(K, v)` has a separating flow. -/
def ModelOfVisible : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
        ∀ L : LineFlow Y, L.IsVisible → HasSeparatingFlow k v ∨ ExistsPowerSeriesModel k p v t j

/-- **(Inv) Flows that are not visible.** A line flow that is not visible and a wound
orthonormal flag frame give a separating flow. -/
def FlowOfInvisible : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
        ∀ L : LineFlow Y, ¬ L.IsVisible → HasSeparatingFlow k v

/-- **Fibre systems** (part of (Vis) and (Inv)). Every line flow has a fibre system, unless
`(K, v)` has a separating flow. -/
def ExistsFibreSystem : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y,
          HasSeparatingFlow k v ∨ Nonempty (FibreSystem L)

/-- **A model from a visible flow** (part of (Vis)). A visible line flow gives a power series
model at level `j` over `η`, unless `(K, v)` has a separating flow. -/
def ModelOfVisibleFlow : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y, L.IsVisible →
        HasSeparatingFlow k v ∨ Nonempty (PowerSeriesModel p w η t j)

/-- **Fibre coordinates from a wound frame** (part of (Vis)). A wound orthonormal flag frame, start
data and a fibre system turn a model at level `j` over `η` into one with fibre coordinates, unless
`(K, v)` has a separating flow. -/
def FibreCoordinatesOfWound : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
        ∀ (L : LineFlow Y), StartData L → FibreSystem L → PowerSeriesModel p w η t j →
          HasSeparatingFlow k v ∨ ∃ S : PowerSeriesModel p w η t j, S.HasFibreCoordinates

/-- **Start data** (part of (Vis) and (Inv)). Every line flow has start data. -/
def ExistsStartData : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ Y : LevelData p w η t (j + 1) hj .flat,
        Y.T.toTangentSetting.OrthonormalPreserved → ∀ L : LineFlow Y, Nonempty (StartData L)

/-- **A curve from a flow that is not visible** (part of (Inv)); an **open hypothesis** of the proof of Statement F. A line flow that is not visible, with start data, a fibre system and a wound orthonormal flag frame, gives a valued curve setting of `(K, v)` with a restricted series lift that is not uniformly small, and whose arc is moved by less than `1` by every isometry fixing `η(K)`, unless `(K, v)` has a separating flow.

This statement is not proved. At a wound frame the line flow gives only a formal one-parameter group, while a lift of an additive action on the residue ring needs a polynomial one, so no derivation can be built on the level's own ring. The known route goes through start data. It builds a formal flow in one more variable, passes to the subring of its constants with re-embedded constants, and unwinds the formal group by additive polynomials to reach a frame that is not wound. That route rests on the overconvergence input `ArcOverconvergent`, and it is long and uncertain. It is not formalized.

Everything else in the invisible case is proved: `existsStartData`, `Arc.hasSeparatingFlow_of_curveSetting` and `flowOfInvisible_of_split`. The only other input is `ExistsFibreSystem`, which the visible case also uses. -/
def CurveOfInvisible [Fact p.Prime] : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), StateFrame k p v t s → s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
        ∀ L : LineFlow Y, ¬ L.IsVisible → StartData L → FibreSystem L →
          HasSeparatingFlow k v ∨ ∃ (S : Arc.CurveSetting k p v) (φ₀ : S.A →+* PowerSeries S.P)
            (hφ₀ : Arc.IsRestrictedSeriesLift S.w S.K' S.N S.A S.D φ₀),
            S.LiftNotUniformlySmall φ₀ ∧ S.LiftArcMovedLe hφ₀

/-- **(Inv) at the top level.** For `n = j + 1`: a line flow that is not visible, with start
data, a fibre system and a wound orthonormal flag frame, gives a separating flow. Route B of the
plan proves this case through the tame translation at distance `ρ`. -/
def FlowOfInvisibleAtTop : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), n = j + 1 → StateFrame k p v t s →
    s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
        ∀ L : LineFlow Y, ¬ L.IsVisible → StartData L → FibreSystem L → HasSeparatingFlow k v

/-- **(Inv) below the top level.** The same conclusion as `FlowOfInvisibleAtTop`, for
`j + 1 < n` in place of `n = j + 1`. -/
def FlowOfInvisibleBelowTop : Prop :=
  ∀ [PerfectField k] (K : Type u) [Field K] [CharP K p] [Algebra k K] (v : Valuation K ℝ≥0)
    {n : ℕ} (t : Fin n → K) (s j : ℕ) (hj : j + 1 ≤ n), j + 1 < n → StateFrame k p v t s →
    s ≤ j →
    ∀ (P : Type u) [Field P] [Algebra k P] [ExpChar P p] (w : Valuation P ℝ≥0) (η : K →ₐ[k] P),
      (∀ g, w (η g) = v g) → ∀ (Y : LevelData p w η t (j + 1) hj .flat)
        (F : OrthonormalFlagFrame Y.T.toTangentSetting),
        Y.T.toTangentSetting.OrthonormalPreserved → F.IsWound →
        ∀ L : LineFlow Y, ¬ L.IsVisible → StartData L → FibreSystem L → HasSeparatingFlow k v

variable {k p}

/-- **The wound dichotomy from its three parts.** -/
theorem woundDichotomy_of_split (hLF : ExistsLineFlow k p) (hVis : ModelOfVisible k p)
    (hInv : FlowOfInvisible k p) : WoundDichotomy k p := by
  intro _ K _ _ _ v n t s j hj hs hsj P _ _ _ w η hη Y F hO hW
  obtain ⟨L⟩ := hLF K v t s j hj hs hsj P w η hη Y hO
  by_cases hL : L.IsVisible
  · exact hVis K v t s j hj hs hsj P w η hη Y F hO hW L hL
  · exact Or.inl (hInv K v t s j hj hs hsj P w η hη Y F hO hW L hL)

/-- **(Vis) from its parts.** -/
theorem modelOfVisible_of_split (hM : ModelOfVisibleFlow k p) (hZ : ExistsStartData k p)
    (hFS : ExistsFibreSystem k p) (hFC : FibreCoordinatesOfWound k p) : ModelOfVisible k p := by
  intro _ K _ _ _ v n t s j hj hs hsj P _ _ _ w η hη Y F hO hW L hL
  obtain hf | ⟨⟨S₁⟩⟩ := hM K v t s j hj hs hsj P w η hη Y hO L hL
  · exact Or.inl hf
  obtain ⟨Z⟩ := hZ K v t s j hj hs hsj P w η hη Y hO L
  obtain hf | ⟨⟨Φ⟩⟩ := hFS K v t s j hj hs hsj P w η hη Y hO L
  · exact Or.inl hf
  obtain hf | ⟨S, hS⟩ := hFC K v t s j hj hs hsj P w η hη Y F hO hW L Z Φ S₁
  · exact Or.inl hf
  exact Or.inr ⟨P, inferInstance, inferInstance, w, η, Y.T.isLarge, hη, S, hS⟩

/-- In characteristic `p`, with a field of exponential characteristic `p`, `p` is prime. -/
theorem prime_of_charP_expChar (K P : Type*) [Field K] [CharP K p] [Field P] [ExpChar P p] :
    p.Prime := by
  rcases expChar_is_prime_or_one P p with h | rfl
  · exact h
  · have h1 : (1 : K) = 0 := by
      rw [← Nat.cast_one]
      exact CharP.cast_eq_zero K 1
    exact absurd h1 one_ne_zero

/-- **(Inv) from its parts.** -/
theorem flowOfInvisible_of_split (hZ : ExistsStartData k p) (hFS : ExistsFibreSystem k p)
    (hC : ∀ _ : Fact p.Prime, CurveOfInvisible k p) : FlowOfInvisible k p := by
  intro _ K _ _ _ v n t s j hj hs hsj P _ _ _ w η hη Y F hO hW L hL
  have : Fact p.Prime := ⟨prime_of_charP_expChar K P⟩
  obtain ⟨Z⟩ := hZ K v t s j hj hs hsj P w η hη Y hO L
  obtain hf | ⟨⟨Φ⟩⟩ := hFS K v t s j hj hs hsj P w η hη Y hO L
  · exact hf
  obtain hf | ⟨S, φ₀, hφ₀, hnu, hmv⟩ :=
    hC inferInstance K v t s j hj hs hsj P w η hη Y F hO hW L hL Z Φ
  · exact hf
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hs.isFunctionField
  exact Arc.hasSeparatingFlow_of_curveSetting hs.isThick S hφ₀ hnu hmv

/-- **(Inv) from the two cases of the level.** Start data and fibre systems, with (Inv) at the
top level `n = j + 1` and below it `j + 1 < n`, give (Inv). -/
theorem flowOfInvisible_of_top (hZ : ExistsStartData k p) (hFS : ExistsFibreSystem k p)
    (hT : FlowOfInvisibleAtTop k p) (hB : FlowOfInvisibleBelowTop k p) : FlowOfInvisible k p := by
  intro _ K _ _ _ v n t s j hj hs hsj P _ _ _ w η hη Y F hO hW L hL
  obtain ⟨Z⟩ := hZ K v t s j hj hs hsj P w η hη Y hO L
  obtain hf | ⟨⟨Φ⟩⟩ := hFS K v t s j hj hs hsj P w η hη Y hO L
  · exact hf
  rcases hj.eq_or_lt with h | h
  · exact hT K v t s j hj h.symm hs hsj P w η hη Y F hO hW L hL Z Φ
  · exact hB K v t s j hj h hs hsj P w η hη Y F hO hW L hL Z Φ

/-- **(Inv) below the top level from a curve.** A curve from a flow that is not visible gives
(Inv) for `j + 1 < n`, through `hasSeparatingFlow_of_curveSetting`. -/
theorem flowOfInvisibleBelowTop_of_curve (hC : ∀ _ : Fact p.Prime, CurveOfInvisible k p) :
    FlowOfInvisibleBelowTop k p := by
  intro _ K _ _ _ v n t s j hj _ hs hsj P _ _ _ w η hη Y F hO hW L hL Z Φ
  have : Fact p.Prime := ⟨prime_of_charP_expChar K P⟩
  obtain hf | ⟨S, φ₀, hφ₀, hnu, hmv⟩ :=
    hC inferInstance K v t s j hj hs hsj P w η hη Y F hO hW L hL Z Φ
  · exact hf
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hs.isFunctionField
  exact Arc.hasSeparatingFlow_of_curveSetting hs.isThick S hφ₀ hnu hmv

end Model

end Singularity

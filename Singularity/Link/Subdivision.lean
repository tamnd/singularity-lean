/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Singularity.Link.Divisorial
import Singularity.Link.Skeleton

/-!
# Blowing up a stratum subdivides the skeleton

This file states Proposition 7.6.5 of Volume 10. Let `(X, π)` be an snc pair, `S` a stratum with at least two components through it, and `ρ : W ⟶ X` the blowup of `S`, with exceptional divisor `E = ρ⁻¹(S)`. Then `(W, π 𝒪_W)` is an snc pair whose components are `E` and the strict transforms of the components of `X`, with `m_E = ∑_{i ∈ T(S)} m_i`; the retractions of `W` and `X` agree under the identification of links, so the skeleta agree; and the divisorial point `w_E` is the monomial point `Φ_S(b)` with `b_i = 1 / m_E`. The cells of `W` give the star subdivision of the cells of `X` through `S` at `b`: for a stratum `S'' ⊆ S` and a component `D_{i_0}` through `S`, the cone `C_{i_0} = {α ∈ Δ_{S''} : α_{i_0} = min_{i ∈ T(S)} α_i}` is a cell of `W`, and the cells of the strata not contained in `S` are cells of `W`.

## Formalization choices

* The stratum is given by its generic point `η`, and `S` is the closure of `η` with the ideal `componentIdeal {η}` of its reduced structure.
* The multiplicity of a component is read at its generic point (`Singularity.boundaryMultiplicity`).
* The cell `Φ_S(Δ_S)` of a stratum is the set `Singularity.stratumCell π η` of the monomial points at its generic point `η` with weights in `Δ_S`. The cells of `W` are compared with subsets of the cells of `X` under the identification of links, and the identification of the weights is the formula `α_D(ρ(v)) = α_{D'}(v) + [D ∋ η] α_E(v)`.

## Main definitions

* `Singularity.stratumCell`: the cell `Φ_S(Δ_S)` of a stratum.
* `Singularity.StratumBlowupSubdivides`: Proposition 7.6.5.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- The cell `Φ_S(Δ_S)` of the stratum `S` with generic point `η`: the points of the link that are monomial points at `η` with weights in the simplex `Δ_S`, in local equations at `η` of the components through `S`. -/
def stratumCell {X : Scheme.{u}} (π : X.IdealSheafData) (η : X) : Set (LinkPoint X π) :=
  {u | ∃ (T : Finset (Set X)) (z : T → X.presheaf.stalk η), IsLocalEquations π η T z ∧
    ∃ α ∈ stratumSimplex π η T, u.IsMonomialAt η z α}

/-- Proposition 7.6.5 (blowing up a stratum subdivides the skeleton). Let `(X, π)` be an snc pair with `X` separated and of finite type over a field `k`, `η` the generic point of a stratum `S` with at least two components of the boundary through it, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional divisor `E = ρ⁻¹(S)`.

1. `(W, π 𝒪_W)` is an snc pair. `E` is a component of its boundary, and the other components are the strict transforms `D'` of the components `D` of the boundary of `X`, the closures of `ρ⁻¹(D) \ E`. At their generic points, `m_E = ∑_{D ∋ η} m_D` and `m_{D'} = m_D`.
2. Under the identification of links, the retractions of `W` and of `X` agree, and the skeleton of `W` is the skeleton of `X`.
3. The divisorial point `w_E`, the point of the link centred at the generic point of `E` that is divisorial on `W`, is the monomial point at `η` with all weights `1 / m_E`. Under the identification of links, the weights are related by `α_D(ρ(v)) = α_{D'}(v) + α_E(v)` if `D ∋ η` and `α_D(ρ(v)) = α_{D'}(v)` otherwise. For the generic point `η''` of a stratum `S'' ⊆ S` and a component `D_0` through `S`, there is a stratum of `W` over `S''`, with components `E` and the strict transforms of the components through `S''` other than `D_0`, whose cell is the cone `C_{D_0} = {α ∈ Δ_{S''} : α_{D_0} = min_{D ∋ η} α_D}`. For the generic point `η''` of a stratum not contained in `S`, there is a stratum of `W` over it, with components the strict transforms of the components through `η''`, whose cell is the cell of `η''`. So `W` gives the star subdivision of the cells through `S` at `w_E`. -/
def StratumBlowupSubdivides : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] (π : X.IdealSheafData), IsSncPair π →
    ∀ η : X, IsStratumPoint π η → 2 ≤ (componentsThrough π η).ncard →
    ∀ (W : Scheme.{u}) (ρ : W ⟶ X), IsBlowup ρ (componentIdeal {η}) →
    let E : Set W := ρ.base ⁻¹' closure {η}
    let mE : ℕ := ∑ᶠ D ∈ componentsThrough π η, boundaryMultiplicity π η D
    (IsSncPair (π.comap ρ) ∧ E ∈ boundaryComponents (π.comap ρ) ∧
      boundaryComponents (π.comap ρ) =
        insert E ((fun D => closure (ρ.base ⁻¹' D \ E)) '' boundaryComponents π) ∧
      (∀ ξ, IsGenericPoint ξ E → boundaryMultiplicity (π.comap ρ) ξ E = mE) ∧
      ∀ D ∈ boundaryComponents π, ∀ ξ, IsGenericPoint ξ (closure (ρ.base ⁻¹' D \ E)) →
        boundaryMultiplicity (π.comap ρ) ξ (closure (ρ.base ⁻¹' D \ E)) =
          boundaryMultiplicity π (ρ.base ξ) D) ∧
    (∀ w u : LinkPoint W (π.comap ρ),
      w.IsRetraction u ↔ (LinkPoint.comap ρ w).IsRetraction (LinkPoint.comap ρ u)) ∧
    LinkPoint.comap ρ '' skeleton (π.comap ρ) = skeleton π ∧
    (∀ v : LinkPoint W (π.comap ρ), v.IsDivisorialPoint → IsGenericPoint v.centre E →
      ∀ (T : Finset (Set X)) (z : T → X.presheaf.stalk η), IsLocalEquations π η T z →
        (LinkPoint.comap ρ v).IsMonomialAt η z fun _ => 1 / (mE : ℝ)) ∧
    (∀ v : LinkPoint W (π.comap ρ), ∀ D ∈ boundaryComponents π,
      (LinkPoint.comap ρ v).componentWeight D = v.componentWeight (closure (ρ.base ⁻¹' D \ E)) +
        (componentsThrough π η).indicator (fun _ => v.componentWeight E) D) ∧
    (∀ η'' : X, IsStratumPoint π η'' → η ⤳ η'' → ∀ D₀ ∈ componentsThrough π η,
      ∃ η' : W, IsStratumPoint (π.comap ρ) η' ∧ ρ.base η' = η'' ∧
        componentsThrough (π.comap ρ) η' =
          insert E ((fun D => closure (ρ.base ⁻¹' D \ E)) '' (componentsThrough π η'' \ {D₀})) ∧
        LinkPoint.comap ρ '' stratumCell (π.comap ρ) η' =
          {u ∈ stratumCell π η'' |
            ∀ D ∈ componentsThrough π η, u.componentWeight D₀ ≤ u.componentWeight D}) ∧
    ∀ η'' : X, IsStratumPoint π η'' → ¬η ⤳ η'' →
      ∃ η' : W, IsStratumPoint (π.comap ρ) η' ∧ ρ.base η' = η'' ∧
        componentsThrough (π.comap ρ) η' =
          (fun D => closure (ρ.base ⁻¹' D \ E)) '' componentsThrough π η'' ∧
        LinkPoint.comap ρ '' stratumCell (π.comap ρ) η' = stratumCell π η''

end Singularity

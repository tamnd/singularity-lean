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

This file states Proposition 7.6.5 of Volume 10. Let `(X, π)` be an snc pair, `S` a stratum with at least two components through it, and `ρ : W ⟶ X` the blowup of `S`, with exceptional divisor `E = ρ⁻¹(S)`. Then `(W, π 𝒪_W)` is an snc pair whose components are `E` and the strict transforms of the components of `X`, with `m_E = ∑_{i ∈ T(S)} m_i`; the retractions of `W` and `X` agree under the identification of links, so the skeleta agree; and the divisorial point `w_E` is the monomial point `Φ_S(b)` with `b_i = 1 / m_E`.

## Formalization choices

* The stratum is given by its generic point `η`, and `S` is the closure of `η` with the ideal `componentIdeal {η}` of its reduced structure.
* The multiplicity of a component is read at its generic point (`Singularity.boundaryMultiplicity`).
* The last claim of Proposition 7.6.5(3), that the cells of `W` are the cones with vertex `b` over the faces of the cells of `X` through `S`, so that `W` gives the star subdivision at `w_E`, is not stated: the cell decomposition of the skeleton is not a structure in the package.

## Main definitions

* `Singularity.StratumBlowupSubdivides`: Proposition 7.6.5 without the star subdivision of the cells.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- Proposition 7.6.5 (blowing up a stratum subdivides the skeleton). Let `(X, π)` be an snc pair with `X` separated and of finite type over a field `k`, `η` the generic point of a stratum `S` with at least two components of the boundary through it, and `ρ : W ⟶ X` the blowup of `X` along `S`, with exceptional divisor `E = ρ⁻¹(S)`.

1. `(W, π 𝒪_W)` is an snc pair. `E` is a component of its boundary, and the other components are the strict transforms `D'` of the components `D` of the boundary of `X`, the closures of `ρ⁻¹(D) \ E`. At their generic points, `m_E = ∑_{D ∋ η} m_D` and `m_{D'} = m_D`.
2. Under the identification of links, the retractions of `W` and of `X` agree, and the skeleton of `W` is the skeleton of `X`.
3. The divisorial point `w_E`, the point of the link centred at the generic point of `E` that is divisorial on `W`, is the monomial point at `η` with all weights `1 / m_E`. -/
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
    ∀ v : LinkPoint W (π.comap ρ), v.IsDivisorialPoint → IsGenericPoint v.centre E →
      ∀ (T : Finset (Set X)) (z : T → X.presheaf.stalk η), IsLocalEquations π η T z →
        (LinkPoint.comap ρ v).IsMonomialAt η z fun _ => 1 / (mE : ℝ)

end Singularity

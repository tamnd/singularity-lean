/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Models
import Singularity.Link.Skeleton
import Singularity.Link.ToricMorphism

/-!
# Links of toric pairs through a regular subdivision

This file states Proposition 7.5.4(3) of Volume 10 (`Singularity.ToricResolution`). Let `σ` be a cone of dimension `r`, `m_0` in the interior of `σ^∨`, and `π = (χ^{m_0})` on `U_σ`. For a regular fan `Σ` with support `σ`, the toric morphism `p : X_Σ → U_σ` is a model of `(U_σ, π)`, the pair `(X_Σ, π 𝒪_{X_Σ})` is an snc pair whose components correspond to the rays of `Σ`, and under the identification of links of Theorem 7.3.5 its skeleton, its cells and its retraction are the polytope `P_σ`, the polytopes `τ ∩ P_σ` and the retraction `r_σ` of Proposition 7.5.4(1) and (2) (`Singularity.ToricLink`).

## Formalization choices

* The points of the link of `U_σ` are compared through their values on `A = k[σ^∨ ∩ M]`, as in `Singularity.ToricLink`: the point `j(n)` is the point with `|f| = |f|_n` on `A`, and `r_σ(w)` is the point with `|f| = |f|_{n(w)}` on `A`, where `n(w)` is the vector with `⟨m, n(w)⟩ = -log |χ^m|_w` for `m ∈ σ^∨ ∩ M`.
* The rays of `Σ` are the cones `cone {v}` of `Σ` with `v` primitive, so they are given by their primitive vectors. The correspondence with the components is a map `v` from the components to these vectors, and the cone of a stratum is the cone spanned by the vectors of the components through it.
-/

open AlgebraicGeometry

universe u

namespace Singularity

open Toric

namespace RegularFan

variable {r : ℕ} (F : RegularFan r)

/-- If the support of `Σ` is `σ`, every cone of `Σ` lies in `σ`. -/
theorem le_of_support_eq {σ : PointedCone ℝ (Fin r → ℝ)} (h : support F.cones = σ) :
    ∀ τ ∈ F.cones, τ ≤ σ := fun τ hτ u hu => by
  rw [← SetLike.mem_coe, ← h]
  exact Set.mem_biUnion hτ hu

end RegularFan

/-- Proposition 7.5.4(3) (links of toric pairs). Let `σ ⊆ ℝ^r` be a cone of dimension `r`, `m_0 ∈ σ^∨ ∩ M` in the interior of `σ^∨`, and `π = (χ^{m_0})` on `U_σ = Spec A`, `A = k[σ^∨ ∩ M]`. Let `Σ` be a regular fan with support `σ` and `p : X_Σ → U_σ` the toric morphism. Then `p` is a model of `(U_σ, π)`, and `(X_Σ, π 𝒪_{X_Σ})` is an snc pair. There is a map `v` from the components `D` of its boundary onto the primitive vectors of the rays of `Σ`, injective on the components, with multiplicity `m_D = ⟨m_0, v_D⟩`. The cone spanned by the `v_D` with `D` through the generic point of a stratum is a cone of `Σ`, and this is a bijection from the strata onto the nonzero cones of `Σ`. Under the identification of links of Theorem 7.3.5:

1. the cell `Φ_S(Δ_S)` of the stratum of a cone `τ` is `j(τ ∩ P_σ)`: `α ↦ ∑ α_D v_D` maps `Δ_S` onto `τ ∩ P_σ`, and `Φ_S(α)` is the point `j(∑ α_D v_D)`;
2. the skeleton is `j(P_σ)`;
3. the retraction is `r_σ`: `r(w)` is the point `j(n(w))`. -/
def ToricResolution : Prop :=
  ∀ (k : Type u) [Field k] (r : ℕ) (σ : PointedCone ℝ (Fin r → ℝ)), IsToricCone σ →
    Submodule.span ℝ (σ : Set (Fin r → ℝ)) = ⊤ → ∀ m₀ : monoid σ,
    toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ)) →
    ∀ (F : RegularFan r) (hF : support F.cones = σ),
    let p := F.toricMorphism k σ (F.le_of_support_eq hF)
    let π := (toricBoundary k σ m₀).comap p
    let value := fun (w : LinkPoint (F.toricVariety k) π) (f : toricRing k σ) =>
      BethPoint.sectionValue ⊤ (LinkPoint.comap p w).toBethPoint (toricSection k σ f)
    IsModel p (toricBoundary k σ m₀) ∧ IsSncPair π ∧
    ∃ v : Set (F.toricVariety k) → Fin r → ℤ,
      Set.InjOn v (boundaryComponents π) ∧
      v '' boundaryComponents π = {u | IsPrimitive u ∧ cone {u} ∈ F.cones} ∧
      (∀ Z ∈ boundaryComponents π, ∀ x ∈ Z,
        (boundaryMultiplicity π x Z : ℤ) = (m₀ : Fin r → ℤ) ⬝ᵥ v Z) ∧
      Set.BijOn (fun η => PointedCone.hull ℝ ((fun Z => toReal (v Z)) '' componentsThrough π η))
        {η | IsStratumPoint π η} (F.cones \ {⊥}) ∧
      (∀ η, IsStratumPoint π η → ∀ (T : Finset (Set (F.toricVariety k)))
        (z : T → (F.toricVariety k).presheaf.stalk η), IsLocalEquations π η T z →
        (fun α => ∑ i, α i • toReal (v i.1)) '' stratumSimplex π η T =
          (PointedCone.hull ℝ ((fun Z => toReal (v Z)) '' componentsThrough π η) :
            Set (Fin r → ℝ)) ∩ toricPolytope σ m₀ ∧
        ∀ α ∈ stratumSimplex π η T, ∀ u : LinkPoint (F.toricVariety k) π,
          u.IsMonomialAt η z α ↔ ∀ f, value u f = toricNorm (∑ i, α i • toReal (v i.1)) f) ∧
      (∀ u, u ∈ skeleton π ↔ ∃ n ∈ toricPolytope σ m₀, ∀ f, value u f = toricNorm n f) ∧
      ∀ (w u : LinkPoint (F.toricVariety k) π) (n : Fin r → ℝ),
        (∀ m : monoid σ, toReal (m : Fin r → ℤ) ⬝ᵥ n =
          -Real.log (value w (AddMonoidAlgebra.single m 1))) →
        (w.IsRetraction u ↔ ∀ f, value u f = toricNorm n f)

end Singularity

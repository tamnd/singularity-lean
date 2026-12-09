/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricResolution
import Singularity.Link.ToricResolutionModel
import Singularity.Link.ToricResolutionRetraction

/-!
# Proof of Proposition 7.5.4(3)

This file proves Proposition 7.5.4(3) of Volume 10 (`Singularity.ToricResolution`), the links of toric pairs through a regular subdivision. Let `σ` be a cone of dimension `r`, `m_0` in the interior of `σ^∨`, `π = (χ^{m_0})` on `U_σ`, `Σ` a regular fan with support `σ` and `p : X_Σ → U_σ` the toric morphism. Each part is proved in its own file:

* `p` is a model of `(U_σ, π)` (`Singularity.Fan.isModel_toricMorphism`), and `(X_Σ, p^* π)` is an snc pair (`Singularity.Fan.isSncPair_comap_toricBoundary`);
* the components are the `V(⟨v⟩)` for the rays `⟨v⟩` of `Σ`, with multiplicity `⟨m_0, v⟩` (`Singularity.Fan.boundaryComponents_comap_toricBoundary`, `Singularity.Fan.boundaryMultiplicity_orbitClosure`);
* the strata correspond to the nonzero cones of `Σ` (`Singularity.Fan.bijOn_hull_componentsThrough`);
* the cells are `j(τ ∩ P_σ)` (`Singularity.Fan.image_stratumSimplex`, `Singularity.Fan.isMonomialAt_iff_toricNorm`);
* the skeleton is `j(P_σ)` (`Singularity.Fan.mem_skeleton_iff`);
* the retraction is `r_σ` (`Singularity.Fan.isRetraction_iff_toricNorm`).

## Main results

* `Singularity.toricResolution`: Proposition 7.5.4(3).
-/

open AlgebraicGeometry

universe u

namespace Singularity

open Toric

/-- **Proposition 7.5.4(3)** (links of toric pairs). For a cone `σ` of dimension `r`, `m_0` in the interior of `σ^∨` and a regular fan `Σ` with support `σ`, the toric morphism `p : X_Σ → U_σ` is a model of `(U_σ, (χ^{m_0}))`, `(X_Σ, p^* π)` is an snc pair whose components correspond to the rays of `Σ` with multiplicities `⟨m_0, v⟩`, its strata correspond to the nonzero cones of `Σ`, and its cells, skeleton and retraction are `j(τ ∩ P_σ)`, `j(P_σ)` and `r_σ`. -/
theorem toricResolution : ToricResolution.{u} := by
  intro k _ r σ hσ _ m₀ hm₀ F hF
  have hF' := F.le_of_support_eq hF
  have hreg : IsRegularFan F.cones := F.isRegular
  obtain ⟨τ, hτ, -⟩ : ∃ τ ∈ F.cones, (0 : Fin r → ℝ) ∈ (τ : Set (Fin r → ℝ)) := by
    have h0 : (0 : Fin r → ℝ) ∈ support F.cones := by
      rw [hF]
      exact σ.zero_mem
    simpa only [support, Set.mem_iUnion₂, exists_prop] using h0
  have hp := Fan.isModel_toricMorphism k hσ hF' hτ m₀ hm₀ hF
  dsimp only
  refine ⟨hp, Fan.isSncPair_comap_toricBoundary hσ hF' hτ m₀ hm₀ hreg, F.rayVector k, ?_, ?_, ?_,
    Fan.bijOn_hull_componentsThrough hσ hF' hτ m₀ hm₀ hreg,
    fun η hη T z hz => ⟨Fan.image_stratumSimplex hσ hF' hτ m₀ hm₀ hreg hz.1,
      fun α hα u => Fan.isMonomialAt_iff_toricNorm hσ hF' hτ m₀ hm₀ hreg hp hη hz hα u⟩,
    fun u => Fan.mem_skeleton_iff hσ hF' hτ m₀ hm₀ hreg hF hp u,
    fun w u n hn => Fan.isRetraction_iff_toricNorm hσ hF' hτ m₀ hm₀ hreg hp w u n hn⟩
  · rw [Fan.boundaryComponents_comap_toricBoundary hσ hF' hτ m₀ hm₀ hreg]
    rintro _ ⟨u, rfl⟩ _ ⟨u', rfl⟩ h
    have e : (u : Fin r → ℤ) = u' := by
      simpa only [Fan.rayVector_orbitClosure u.2, Fan.rayVector_orbitClosure u'.2] using h
    rw [Subtype.ext e]
  · rw [Fan.boundaryComponents_comap_toricBoundary hσ hF' hτ m₀ hm₀ hreg]
    ext u
    constructor
    · rintro ⟨_, ⟨u', rfl⟩, rfl⟩
      rw [Fan.rayVector_orbitClosure u'.2]
      exact u'.2
    · intro h
      exact ⟨_, ⟨⟨u, h⟩, rfl⟩, Fan.rayVector_orbitClosure h⟩
  · intro Z hZ x hx
    have hZx : Z ∈ componentsThrough
        ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF')) x := ⟨hZ, hx⟩
    exact Fan.boundaryMultiplicity_eq_dotProduct_rayVector hσ hF' hτ m₀ hm₀ hreg hZx

end Singularity

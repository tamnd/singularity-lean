/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.ToricResolutionComponents

/-!
# Proposition 7.5.4(3): the strata and the cones of the fan

Let `σ` be a cone, `m_0` a lattice point in the interior of `σ^∨`, `π = (χ^{m_0})` on `U_σ`, and `Σ` a regular fan whose cones lie in `σ`, with toric morphism `p : X_Σ → U_σ`. Proposition 7.5.4(3) of Volume 10 of the handbook says that the cone spanned by the vectors `v_D` of the components `D` through the generic point of a stratum of `(X_Σ, p^* π)` is a cone of `Σ`, and that this is a bijection from the strata onto the nonzero cones of `Σ`. This file proves this part (`Singularity.Fan.bijOn_hull_componentsThrough`).

## The proof

* A regular cone `τ ∈ Σ` is spanned by the primitive vectors of the rays of `Σ` inside it (`Singularity.Fan.hull_rays_eq`).
* The components through a point `x` are the `V(ρ)` for the rays `ρ ⊆ τ_x` (`Singularity.Fan.mem_componentsThrough_iff`), so the cone spanned by their vectors is `τ_x` (`Singularity.Fan.hull_image_rayVector_componentsThrough`) and their intersection is `V(τ_x)` (`Singularity.Fan.sInter_componentsThrough`).
* `V(τ_x)` is the closure of the generic point of the orbit of `τ_x`, so it is connected, and `x` is the generic point of a stratum exactly when `τ_x ≠ 0` and `x` is the generic point of the orbit of `τ_x` (`Singularity.Fan.isStratumPoint_iff`).

## Main results

* `Singularity.Fan.isStratumPoint_iff`: the generic points of the strata are the generic points of the orbits of the nonzero cones.
* `Singularity.Fan.bijOn_hull_componentsThrough`: the bijection from the strata onto the nonzero cones of `Σ`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace Fan

open Toric

variable {r : ℕ} {F : Fan r} {k : Type u} [Field k]

/-- For a regular fan `Σ`, a cone `τ ∈ Σ` is spanned by the primitive vectors of the rays of `Σ` inside it. -/
theorem hull_rays_eq (hreg : IsRegularFan F.cones) (τ : F.cones) :
    PointedCone.hull ℝ (toReal '' {u : Fin r → ℤ | IsPrimitive u ∧ cone {u} ∈ F.cones ∧
      cone {u} ≤ (τ : PointedCone ℝ (Fin r → ℝ))}) = τ := by
  classical
  obtain ⟨b, t, hbt⟩ := hreg τ τ.2
  have hτ : PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) ∈ F.cones := hbt ▸ τ.2
  have hτ' : cone (t.image b) ∈ F.cones := by
    rw [← hull_basis_eq_cone]
    exact hτ
  have e : {u : Fin r → ℤ | IsPrimitive u ∧ cone {u} ∈ F.cones ∧
      cone {u} ≤ (τ : PointedCone ℝ (Fin r → ℝ))} = b '' (t : Set (Fin r)) := by
    ext u
    constructor
    · rintro ⟨hu, hρ, hle⟩
      obtain ⟨i, hi, rfl⟩ := exists_eq_basis_of_cone_le F.isFan hτ hu hρ (by rw [← hbt]; exact hle)
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hface := isFace_cone_of_subset (linearIndepOn_image_basis b t)
        (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem b hi))
      exact ⟨isPrimitive_basis b i, F.isFan.2.2.1 _ hτ' _ hface, cone_basis_le hbt hi⟩
  rw [e]
  exact hbt.symm

variable {σ : PointedCone ℝ (Fin r → ℝ)} (hσ : IsToricCone σ) (hF : ∀ τ ∈ F.cones, τ ≤ σ)
  {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) (m₀ : monoid σ)
  (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ)))

include hσ hτ hm₀ in
/-- The components of the boundary of `(X_Σ, p^* π)` through `x` are the `V(⟨u⟩)` for the rays `⟨u⟩ ⊆ τ_x` of `Σ`, `u` primitive. -/
theorem mem_componentsThrough_iff (hreg : IsRegularFan F.cones) {x : F.toricVariety k}
    {τx : F.cones} (hx : F.IsOrbitCone k x τx) {Z : Set (F.toricVariety k)} :
    Z ∈ componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x ↔
      ∃ u : Fin r → ℤ, ∃ hu : IsPrimitive u ∧ cone {u} ∈ F.cones,
        cone {u} ≤ (τx : PointedCone ℝ (Fin r → ℝ)) ∧ Z = F.orbitClosure k ⟨cone {u}, hu.2⟩ := by
  change Z ∈ boundaryComponents _ ∧ x ∈ Z ↔ _
  rw [boundaryComponents_comap_toricBoundary hσ hF hτ m₀ hm₀ hreg]
  constructor
  · rintro ⟨⟨u, rfl⟩, hxZ⟩
    exact ⟨u.1, u.2, (hx.mem_orbitClosure_iff _).1 hxZ, rfl⟩
  · rintro ⟨u, hu, hle, rfl⟩
    exact ⟨⟨⟨u, hu⟩, rfl⟩, (hx.mem_orbitClosure_iff _).2 hle⟩

include hσ hτ hm₀ in
/-- The vectors of the components through `x` are the primitive vectors of the rays of `Σ` inside `τ_x`. -/
theorem image_rayVector_componentsThrough (hreg : IsRegularFan F.cones) {x : F.toricVariety k}
    {τx : F.cones} (hx : F.IsOrbitCone k x τx) :
    (fun Z => toReal (F.rayVector k Z)) ''
        componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x =
      toReal '' {u : Fin r → ℤ | IsPrimitive u ∧ cone {u} ∈ F.cones ∧
        cone {u} ≤ (τx : PointedCone ℝ (Fin r → ℝ))} := by
  ext w
  constructor
  · rintro ⟨Z, hZ, rfl⟩
    obtain ⟨u, hu, hle, rfl⟩ := (mem_componentsThrough_iff hσ hF hτ m₀ hm₀ hreg hx).1 hZ
    exact ⟨u, ⟨hu.1, hu.2, hle⟩, by dsimp only; rw [rayVector_orbitClosure hu]⟩
  · rintro ⟨u, ⟨hu₁, hu₂, hle⟩, rfl⟩
    refine ⟨_, (mem_componentsThrough_iff hσ hF hτ m₀ hm₀ hreg hx).2
      ⟨u, ⟨hu₁, hu₂⟩, hle, rfl⟩, ?_⟩
    dsimp only
    rw [rayVector_orbitClosure ⟨hu₁, hu₂⟩]

include hσ hτ hm₀ in
/-- The cone spanned by the vectors of the components through `x` is `τ_x`. -/
theorem hull_image_rayVector_componentsThrough (hreg : IsRegularFan F.cones)
    {x : F.toricVariety k} {τx : F.cones} (hx : F.IsOrbitCone k x τx) :
    PointedCone.hull ℝ ((fun Z => toReal (F.rayVector k Z)) ''
        componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x) = τx := by
  rw [image_rayVector_componentsThrough hσ hF hτ m₀ hm₀ hreg hx, hull_rays_eq hreg]

include hσ hτ hm₀ in
/-- The intersection of the components through `x` is `V(τ_x)`. -/
theorem sInter_componentsThrough (hreg : IsRegularFan F.cones) {x : F.toricVariety k}
    {τx : F.cones} (hx : F.IsOrbitCone k x τx) :
    ⋂₀ componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x =
      F.orbitClosure k τx := by
  ext y
  obtain ⟨τy, hy⟩ := F.exists_isOrbitCone k y
  rw [Set.mem_sInter, hy.mem_orbitClosure_iff]
  constructor
  · intro h
    change (τx : PointedCone ℝ (Fin r → ℝ)) ≤ τy
    rw [← hull_rays_eq hreg τx]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨u, ⟨hu₁, hu₂, hle⟩, rfl⟩
    have hyu := h _ ((mem_componentsThrough_iff hσ hF hτ m₀ hm₀ hreg hx).2
      ⟨u, ⟨hu₁, hu₂⟩, hle, rfl⟩)
    rw [hy.mem_orbitClosure_iff] at hyu
    exact (show cone {u} ≤ (τy : PointedCone ℝ (Fin r → ℝ)) from hyu)
      (subset_cone (Finset.mem_singleton_self u))
  · intro h Z hZ
    obtain ⟨u, hu, hle, rfl⟩ := (mem_componentsThrough_iff hσ hF hτ m₀ hm₀ hreg hx).1 hZ
    have h' : (τx : PointedCone ℝ (Fin r → ℝ)) ≤ τy := h
    exact (hy.mem_orbitClosure_iff _).2 (show cone {u} ≤ (τy : PointedCone ℝ (Fin r → ℝ)) from
      hle.trans h')

include hσ hτ hm₀ in
/-- **Proposition 7.5.4(3)**, the strata. A point `x` is the generic point of a stratum of `(X_Σ, p^* π)` exactly when its cone `τ_x` is nonzero and `x` is the generic point of the orbit of `τ_x`. -/
theorem isStratumPoint_iff (hreg : IsRegularFan F.cones) {x : F.toricVariety k}
    {τx : F.cones} (hx : F.IsOrbitCone k x τx) :
    IsStratumPoint ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x ↔
      (τx : PointedCone ℝ (Fin r → ℝ)) ≠ ⊥ ∧ x = F.orbitPoint k τx := by
  have hmem : x ∈ closure {F.orbitPoint k τx} := by
    rw [closure_orbitPoint]
    exact hx.mem_orbitClosure_self
  have hcl : connectedComponentIn (⋂₀ componentsThrough
      ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x) x =
        closure {F.orbitPoint k τx} := by
    rw [sInter_componentsThrough hσ hF hτ m₀ hm₀ hreg hx, ← closure_orbitPoint]
    exact isPreconnected_singleton.closure.connectedComponentIn hmem
  rw [IsStratumPoint, hcl, ← inseparable_iff_closure_eq]
  refine and_congr ⟨?_, fun hne => ?_⟩ ⟨Inseparable.eq, fun h => h ▸ Inseparable.refl _⟩
  · rintro ⟨Z, hZ⟩ h0
    obtain ⟨u, hu, hle, -⟩ := (mem_componentsThrough_iff hσ hF hτ m₀ hm₀ hreg hx).1 hZ
    rw [h0] at hle
    exact toReal_ne_zero hu.1
      ((Submodule.mem_bot _).1 (hle (subset_cone (Finset.mem_singleton_self u))))
  · obtain ⟨b, t, hbt⟩ := hreg τx τx.2
    have hτx : PointedCone.hull ℝ (toReal '' (b '' (t : Set (Fin r)))) ∈ F.cones := hbt ▸ τx.2
    obtain ⟨i, -, hi, hle⟩ := exists_cone_basis_le F.isFan hτx (by rw [← hbt]; exact hne)
    exact ⟨_, (mem_componentsThrough_iff hσ hF hτ m₀ hm₀ hreg hx).2
      ⟨b i, ⟨isPrimitive_basis b i, hi⟩, by rw [hbt]; exact hle, rfl⟩⟩

include hσ hτ hm₀ in
/-- **Proposition 7.5.4(3)**, the strata and the cones. For a regular fan `Σ` whose cones lie in `σ`, the cone spanned by the vectors `v_D` of the components `D` of the boundary of `(X_Σ, p^* π)` through the generic point of a stratum is a nonzero cone of `Σ`, and this is a bijection from the generic points of the strata onto the nonzero cones of `Σ`. -/
theorem bijOn_hull_componentsThrough (hreg : IsRegularFan F.cones) :
    Set.BijOn (fun η => PointedCone.hull ℝ ((fun Z => toReal (F.rayVector k Z)) ''
        componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η))
      {η | IsStratumPoint ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η}
      (F.cones \ {⊥}) := by
  refine ⟨fun η hη => ?_, fun η hη η' hη' h => ?_, fun τ' hτ' => ?_⟩
  · obtain ⟨τx, hx⟩ := F.exists_isOrbitCone k η
    have hs := (isStratumPoint_iff hσ hF hτ m₀ hm₀ hreg hx).1 hη
    dsimp only
    rw [hull_image_rayVector_componentsThrough hσ hF hτ m₀ hm₀ hreg hx]
    exact ⟨τx.2, hs.1⟩
  · obtain ⟨τx, hx⟩ := F.exists_isOrbitCone k η
    obtain ⟨τy, hy⟩ := F.exists_isOrbitCone k η'
    dsimp only at h
    rw [hull_image_rayVector_componentsThrough hσ hF hτ m₀ hm₀ hreg hx,
      hull_image_rayVector_componentsThrough hσ hF hτ m₀ hm₀ hreg hy] at h
    rw [((isStratumPoint_iff hσ hF hτ m₀ hm₀ hreg hx).1 hη).2,
      ((isStratumPoint_iff hσ hF hτ m₀ hm₀ hreg hy).1 hη').2, Subtype.ext h]
  · obtain ⟨hτ'₁, hτ'₂⟩ := hτ'
    have ho := isOrbitCone_orbitPoint (k := k) (⟨τ', hτ'₁⟩ : F.cones)
    refine ⟨F.orbitPoint k ⟨τ', hτ'₁⟩,
      (isStratumPoint_iff hσ hF hτ m₀ hm₀ hreg ho).2 ⟨hτ'₂, rfl⟩, ?_⟩
    dsimp only
    rw [hull_image_rayVector_componentsThrough hσ hF hτ m₀ hm₀ hreg ho]

end Fan

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.SkeletonCover
import Singularity.Link.ToricResolutionCells

/-!
# Proposition 7.5.4(3): the cells and the skeleton

Let `Σ` be a regular fan whose cones lie in `σ`, `p : X_Σ → U_σ` the toric morphism and `π = (χ^{m_0})`. This file proves two parts of Proposition 7.5.4(3) of Volume 10 for the snc pair `(X_Σ, p^* π)`.

* The cells as polytopes (`Singularity.Fan.image_stratumSimplex`): for the generic point `η` of a stratum, the map `α ↦ ∑ α_D v_D` sends the simplex `Δ_S` onto `τ ∩ P_σ`, with `τ` the cone spanned by the `v_D` with `D` through `η`.
* The skeleton (`Singularity.Fan.mem_skeleton_iff`): a point of the link of `(X_Σ, p^* π)` lies in the skeleton exactly when its values on `A = k[σ^∨ ∩ M]` are those of the toric seminorm `|·|_n` for some `n ∈ P_σ`.

## The proof

* The multiplicity of `p^* π` along a component `D` through `η` is `m_D = ⟨m_0, v_D⟩` (`Singularity.Fan.boundaryMultiplicity_eq_dotProduct_rayVector`), so `∑ m_D α_D = ⟨m_0, ∑ α_D v_D⟩`, and the condition `∑ m_D α_D = 1` of `Δ_S` is `⟨m_0, n⟩ = 1` for `n = ∑ α_D v_D`. The vectors `∑ α_D v_D`, `α ≥ 0`, are the cone `τ`, and `τ ⊆ σ`.
* A point of the skeleton is a monomial point `Φ_S(α)`, `α ∈ Δ_S`, whose values on `A` are those of `|·|_n` at `n = ∑ α_D v_D ∈ P_σ` (`Singularity.Fan.isMonomialAt_iff_toricNorm`). Conversely, for `n ∈ P_σ`, `n ≠ 0` lies in a nonzero cone `τ` of `Σ`, the generic point of the orbit of `τ` is the generic point of a stratum, and `n = ∑ α_D v_D` for some `α ∈ Δ_S`.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace Fan

open Toric

variable {r : ℕ} {F : Fan r} {k : Type u} [Field k] {σ : PointedCone ℝ (Fin r → ℝ)}
  (hσ : IsToricCone σ) (hF : ∀ τ ∈ F.cones, τ ≤ σ)
  {τ : PointedCone ℝ (Fin r → ℝ)} (hτ : τ ∈ F.cones) (m₀ : monoid σ)
  (hm₀ : toReal (m₀ : Fin r → ℤ) ∈ interior (dual σ : Set (Fin r → ℝ)))

include hσ hτ hm₀ in
/-- The multiplicity of `p^* π` along a component `D` through `x` is `⟨m_0, v_D⟩`. -/
theorem boundaryMultiplicity_eq_dotProduct_rayVector (hreg : IsRegularFan F.cones)
    {x : F.toricVariety k} {Z : Set (F.toricVariety k)}
    (hZ : Z ∈ componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x) :
    (boundaryMultiplicity ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) x Z : ℤ) =
      (m₀ : Fin r → ℤ) ⬝ᵥ F.rayVector k Z := by
  have hZ' : Z ∈ boundaryComponents ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) ∧
      x ∈ Z := hZ
  obtain ⟨hZb, hxZ⟩ := hZ'
  rw [boundaryComponents_comap_toricBoundary hσ hF hτ m₀ hm₀ hreg] at hZb
  obtain ⟨u, rfl⟩ := hZb
  rw [rayVector_orbitClosure u.2]
  exact boundaryMultiplicity_orbitClosure hF m₀ hreg u.2 hxZ

include hσ hτ hm₀ in
/-- **Proposition 7.5.4(3)**, the cells as polytopes. For the generic point `η` of a stratum of `(X_Σ, p^* π)`, with `T` the components through `η`, the map `α ↦ ∑ α_D v_D` sends the simplex `Δ_S` onto `τ ∩ P_σ`, where `τ` is the cone spanned by the `v_D`, `D ∈ T`. -/
theorem image_stratumSimplex (hreg : IsRegularFan F.cones) {η : F.toricVariety k}
    {T : Finset (Set (F.toricVariety k))}
    (hT : (T : Set (Set (F.toricVariety k))) =
      componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η) :
    (fun α => ∑ i, α i • toReal (F.rayVector k i.1)) ''
        stratumSimplex ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η T =
      (PointedCone.hull ℝ ((fun Z => toReal (F.rayVector k Z)) ''
        componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η) :
          Set (Fin r → ℝ)) ∩ toricPolytope σ m₀ := by
  obtain ⟨τx, hx⟩ := F.exists_isOrbitCone k η
  have hTη : ∀ i : T,
      i.1 ∈ componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η :=
    fun i => by
      rw [← hT]
      exact i.2
  have key : ∀ α : T → ℝ, ∑ i, (boundaryMultiplicity
      ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η i.1 : ℝ) * α i =
        toReal (m₀ : Fin r → ℤ) ⬝ᵥ ∑ i, α i • toReal (F.rayVector k i.1) := fun α => by
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dotProduct_smul, smul_eq_mul, toReal_dotProduct, mul_comm,
      ← boundaryMultiplicity_eq_dotProduct_rayVector hσ hF hτ m₀ hm₀ hreg (hTη i)]
    push_cast
    rfl
  have hrange : (fun Z => toReal (F.rayVector k Z)) ''
      componentsThrough ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) η =
        Set.range fun i : T => toReal (F.rayVector k i.1) := by
    rw [← hT]
    exact Set.image_eq_range _ _
  have hτx := hull_image_rayVector_componentsThrough hσ hF hτ m₀ hm₀ hreg hx
  rw [hrange] at hτx ⊢
  ext n
  constructor
  · rintro ⟨α, ⟨h0, h1⟩, rfl⟩
    have hmem : ∑ i, α i • toReal (F.rayVector k i.1) ∈
        PointedCone.hull ℝ (Set.range fun i : T => toReal (F.rayVector k i.1)) :=
      (Submodule.mem_span_range_iff_exists_fun _).2
        ⟨fun i => ⟨α i, h0 i⟩, Finset.sum_congr rfl fun i _ => rfl⟩
    refine ⟨hmem, ?_, ?_⟩
    · rw [hτx] at hmem
      exact hF τx τx.2 hmem
    · rw [← key]
      exact h1
  · rintro ⟨hn, -, h1⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hn
    have hc : ∑ i, c i • toReal (F.rayVector k i.1) =
        ∑ i, (c i).1 • toReal (F.rayVector k i.1) :=
      Finset.sum_congr rfl fun i _ => rfl
    refine ⟨fun i => (c i).1, ⟨fun i => (c i).2, ?_⟩, hc.symm⟩
    rw [key, ← hc]
    exact h1

include hσ hτ hm₀ in
/-- **Proposition 7.5.4(3)**, the skeleton. Let `Σ` be a regular fan with support `σ`, with `p` a model. A point `u` of the link of `(X_Σ, p^* π)` lies in the skeleton exactly when its values on `A = k[σ^∨ ∩ M]` are those of the toric seminorm `|·|_n` for some `n ∈ P_σ`. -/
theorem mem_skeleton_iff (hreg : IsRegularFan F.cones)
    (hs : support F.cones = (σ : Set (Fin r → ℝ)))
    (hp : IsModel (F.toricMorphism k σ hF) (toricBoundary k σ m₀))
    (u : LinkPoint (F.toricVariety k) ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF))) :
    u ∈ skeleton ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF)) ↔
      ∃ n ∈ toricPolytope σ m₀, ∀ f, BethPoint.sectionValue ⊤
        (LinkPoint.comap (F.toricMorphism k σ hF) u).toBethPoint (toricSection k σ f) =
          toricNorm n f := by
  constructor
  · rintro ⟨η, hη, T, z, hz, α, hα, hu⟩
    refine ⟨∑ i, α i • toReal (F.rayVector k i.1), ?_,
      (isMonomialAt_iff_toricNorm hσ hF hτ m₀ hm₀ hreg hp hη hz hα u).1 hu⟩
    have h := Set.mem_image_of_mem (fun α => ∑ i, α i • toReal (F.rayVector k i.1)) hα
    rw [image_stratumSimplex hσ hF hτ m₀ hm₀ hreg hz.1] at h
    exact h.2
  · rintro ⟨n, ⟨hnσ, hn1⟩, hu⟩
    have hnσ' : n ∈ support F.cones := by
      rw [hs]
      exact hnσ
    obtain ⟨τ', hτ', hnτ'⟩ := Set.mem_iUnion₂.1 hnσ'
    have hne : τ' ≠ ⊥ := by
      rintro rfl
      rw [SetLike.mem_coe, Submodule.mem_bot] at hnτ'
      rw [hnτ', dotProduct_zero] at hn1
      exact zero_ne_one hn1
    have ho := isOrbitCone_orbitPoint (k := k) (⟨τ', hτ'⟩ : F.cones)
    have hη := (isStratumPoint_iff hσ hF hτ m₀ hm₀ hreg ho).2 ⟨hne, rfl⟩
    obtain ⟨T, z, hz⟩ := (isSncPair_comap_toricBoundary hσ hF hτ m₀ hm₀ hreg).exists_isLocalEquations
      (F.orbitPoint k ⟨τ', hτ'⟩)
    have hmem : n ∈ (fun α => ∑ i, α i • toReal (F.rayVector k i.1)) ''
        stratumSimplex ((toricBoundary k σ m₀).comap (F.toricMorphism k σ hF))
          (F.orbitPoint k ⟨τ', hτ'⟩) T := by
      rw [image_stratumSimplex hσ hF hτ m₀ hm₀ hreg hz.1,
        hull_image_rayVector_componentsThrough hσ hF hτ m₀ hm₀ hreg ho]
      exact ⟨hnτ', hnσ, hn1⟩
    obtain ⟨α, hα, rfl⟩ := hmem
    exact ⟨_, hη, T, z, hz, α, hα,
      (isMonomialAt_iff_toricNorm hσ hF hτ m₀ hm₀ hreg hp hη hz hα u).2 hu⟩

end Fan

end Singularity

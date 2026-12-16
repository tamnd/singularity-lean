/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeModel
import Singularity.Frames.BallDenominator
import Singularity.Frames.CubeRegionFrame
import Singularity.Frames.CubeRestrict
import Singularity.Frames.LocalBox
import Singularity.Frames.StableDescent
import Singularity.Control.BoundaryTaylor
import Singularity.Control.GaussCompare
import Singularity.Control.LogBlowupRefinement
import Singularity.Control.StepConstruction

/-!
# The ideal blown up for a cube model

This file is part of item PC.7e of Statement P on issue #1432 (Volume 10, Step 1 of Proposition 14.19). Let `C` be a cube frame of `A` for `S` with cell data `CD`, `J₀` an ideal of `A`, `C₁` a cube frame of `A` for a set `S₁` of new variables, and `q γ : X_{C₁} ⟶ X_C` one map for each cell `γ`. The ideal
`s = J₀ · ∏_{d ∈ Jset} K_d · ∏_γ q_γ^* Ξ₁ · ∏_v ((u_v) + π^(N_v))`
on `C₁` (`CellData.modelIdeal`) is stable when its factors are (`CellData.isStable_modelIdeal`). At every point of a normalized blowup along `s`, each of its factors is principal (`CellData.isPrincipal_modelIdeal_factors`): the inverse image of `s` is principal and nonzero there, and a factor of a nonzero principal ideal of a local domain is principal (`IsNormalizedBlowup.isPrincipal_pullbackIdealAt_of_dvd`).

Example: `A = (𝔸¹_x, (x))`, `S = ∅`, `Ξ₁ = J₀ = (x)`, one cell, `Jset = {0}` with `K_0 = (x)`, `S₁ = {a}` with coordinate `u`, and `q γ` the projection. Then `s = (x)³ ((u) + (x))` on `𝔸²_{x,u}`, its normalized blowup is the blowup of the origin, and at each of its points `(x)`, `(x)` along `q γ` and `(u) + (x)` are principal.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

/-- At a point of a normalized blowup along `K` of an integral scheme, the inverse image of every factor `I` of `K` is principal. -/
theorem IsNormalizedBlowup.isPrincipal_pullbackIdealAt_of_dvd {X Y : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] [IsIntegral Y] {f : Y ⟶ X} {I K : X.IdealSheafData}
    (hf : IsNormalizedBlowup f K) (hIK : I ∣ K) (y : Y) : (pullbackIdealAt f I y).IsPrincipal := by
  obtain ⟨J, rfl⟩ := hIK
  obtain ⟨g, hg⟩ := hf.exists_pullbackIdealAt_eq_span y
  have h0 : pullbackIdealAt f (I * J) y ≠ ⊥ := by
    rw [pullbackIdealAt, Ne, Ideal.map_eq_bot_iff_of_injective
      (stalkMap_injective_of_apply_genericPoint f hf.apply_genericPoint y)]
    exact hf.stalkIdeal_ne_bot y
  rw [pullbackIdealAt_mul] at hg h0
  exact isPrincipal_of_mul_isPrincipal ⟨⟨g, hg⟩⟩ h0

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S S₁ : Finset Patching.Var}
  {C : A.CubeFrame S} {w : A.Link} {Q : Set (Patching.Var → ℝ)} {Ξ : C.frame.X.IdealSheafData}
  (CD : C.CellData w Q Ξ) (J₀ : A.X.IdealSheafData) (C₁ : A.CubeFrame S₁)
  (q : CD.Cell → (C₁.frame.X ⟶ C.frame.X))

/-- The ideal `s = J₀ ∏_{d ∈ Jset} K_d ∏_γ q_γ^* Ξ₁ ∏_v ((u_v) + π^(N_v))` of Step 1 of Proposition 14.19 on the cube frame `C₁`. -/
noncomputable def CellData.modelIdeal : C₁.frame.X.IdealSheafData :=
  J₀.comap C₁.proj * (∏ d ∈ CD.Jset, (CD.piece d).comap C₁.proj) * (∏ γ, CD.Ξ₁.comap (q γ)) *
    C₁.regionIdeal

/-- The ideal `s` is stable when `J₀`, the closure pieces and the ideals `q_γ^* Ξ₁` are. -/
theorem CellData.isStable_modelIdeal (hJ₀ : A.IsStable J₀)
    (hK : ∀ d ∈ CD.Jset, A.IsStable (CD.piece d))
    (hq : ∀ γ, C₁.frame.IsStable (CD.Ξ₁.comap (q γ))) :
    C₁.frame.IsStable (CD.modelIdeal J₀ C₁ q) :=
  (((isStable_comap_proj C₁ hJ₀).mul (IsStable.prod _ fun d hd => isStable_comap_proj C₁ (hK d hd))).mul
    (IsStable.prod _ fun γ _ => hq γ)).mul C₁.isStable_regionIdeal

/-- At every point `y` of a normalized blowup along `s`, the ideals `J₀`, `K_d` for `d ∈ Jset`, `Ξ₁` along each `q γ`, and each coordinate ideal of `C₁` are principal. -/
theorem CellData.isPrincipal_modelIdeal_factors {Y : Scheme.{u}} [IsIntegral Y]
    {f : Y ⟶ C₁.frame.X} (hf : IsNormalizedBlowup f (CD.modelIdeal J₀ C₁ q)) (y : Y) :
    (pullbackIdealAt (f ≫ C₁.proj) J₀ y).IsPrincipal ∧
      (∀ d ∈ CD.Jset, (pullbackIdealAt (f ≫ C₁.proj) (CD.piece d) y).IsPrincipal) ∧
      (∀ γ, (pullbackIdealAt (f ≫ q γ) CD.Ξ₁ y).IsPrincipal) ∧
      ∀ v, (pullbackIdealAt f (C₁.coordIdeal v) y).IsPrincipal := by
  have hc : ∀ {X' : Scheme.{u}} (g : C₁.frame.X ⟶ X') (J : X'.IdealSheafData),
      pullbackIdealAt (f ≫ g) J y = pullbackIdealAt f (J.comap g) y := fun g J =>
    (pullbackIdealAt_comp f g J y).trans (by rw [← stalkIdeal_comap]; rfl)
  refine ⟨?_, fun d hd => ?_, fun γ => ?_, fun v => hf.isPrincipal_pullbackIdealAt_of_dvd
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem C₁.coordIdeal (Finset.mem_univ v)) _) y⟩
  · rw [hc]
    exact hf.isPrincipal_pullbackIdealAt_of_dvd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) y
  · rw [hc]
    exact hf.isPrincipal_pullbackIdealAt_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun d => (CD.piece d).comap C₁.proj) hd) _)
      _) _) y
  · rw [hc]
    exact hf.isPrincipal_pullbackIdealAt_of_dvd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun γ => CD.Ξ₁.comap (q γ)) (Finset.mem_univ γ)) _) _) y

end LinkFrame.CubeFrame

end Singularity

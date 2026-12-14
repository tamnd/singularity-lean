/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeRestrict
import Singularity.Link.Tubes
import Singularity.Scheme.IdealComap

/-!
# Restriction of link points along a map of schemes

For `f : Y ⟶ X` and an ideal sheaf `π` on `X`, a point `w` of the normalized link `L(Y, π 𝒪_Y)` restricts to a point of `L(X, π)`: its restriction `w.comap f` to `X^beth` gives `J` the value of `J 𝒪_Y` at `w`, so `π` gets the value `e⁻¹`. This is the map `L(Y, π 𝒪_Y) → L(X, π)` of Theorem 7.3.5 of Volume 10, and it is continuous.

## Main results

* `Singularity.BethPoint.idealNorm_comap`: `|J|_{w.comap f} = |J 𝒪_Y|_w`.
* `Singularity.BethPoint.LiesOver.eq_comap`: a point of `Y^beth` lies over exactly one point of `X^beth`, its restriction.
* `Singularity.LinkPoint.comap`: the map `L(Y, π 𝒪_Y) → L(X, π)`.
* `Singularity.LinkPoint.continuous_comap`: it is continuous.
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace BethPoint

variable {X Y : Scheme.{u}}

/-- The value of `J` at the restriction of `w` along `f` is the value of `J 𝒪_Y` at `w`. This is
Theorem 7.3.5(2) of Volume 10, for any morphism `f`: `|J|_{p(v)} = |J 𝒪_Y|_v`. -/
theorem idealNorm_comap (f : Y ⟶ X) (w : BethPoint Y) (J : X.IdealSheafData) :
    (w.comap f).idealNorm J = w.idealNorm (J.comap f) := by
  rw [← (liesOver_comap f w).norm_pullbackIdealAt J, ← stalkIdeal_comap]
  rfl

/-- A point of `Y^beth` lies over at most one point of `X^beth`. -/
theorem LiesOver.eq {f : Y ⟶ X} {w' : BethPoint Y} {w₁ w₂ : BethPoint X}
    (h₁ : w'.LiesOver f w₁) (h₂ : w'.LiesOver f w₂) : w₁ = w₂ := by
  obtain ⟨hc₁, hs₁⟩ := h₁
  obtain ⟨hc₂, hs₂⟩ := h₂
  exact ext_of_germ (hc₁.symm.trans hc₂) fun U hU s =>
    (hs₁ U.1 hU s).symm.trans (hs₂ U.1 _ s)

/-- A point of `Y^beth` that lies over `w` restricts to `w`. -/
theorem LiesOver.eq_comap {f : Y ⟶ X} {w' : BethPoint Y} {w : BethPoint X}
    (h : w'.LiesOver f w) : w = w'.comap f :=
  h.eq (liesOver_comap f w')

/-- If `w'` lies over `w`, then the value of `J 𝒪_Y` at `w'` is the value of `J` at `w`. -/
theorem LiesOver.idealNorm_comap {f : Y ⟶ X} {w' : BethPoint Y} {w : BethPoint X}
    (h : w'.LiesOver f w) (J : X.IdealSheafData) : w'.idealNorm (J.comap f) = w.idealNorm J := by
  rw [h.eq_comap, BethPoint.idealNorm_comap]

end BethPoint

namespace LinkPoint

variable {X Y : Scheme.{u}} {π : X.IdealSheafData}

/-- The restriction of a point of the normalized link `L(Y, π 𝒪_Y)` along `f : Y ⟶ X`, a point of
`L(X, π)`. -/
noncomputable def comap (f : Y ⟶ X) (w : LinkPoint Y (π.comap f)) : LinkPoint X π where
  toBethPoint := w.toBethPoint.comap f
  idealNorm_boundary := by rw [BethPoint.idealNorm_comap, w.idealNorm_boundary]

@[simp]
theorem comap_toBethPoint (f : Y ⟶ X) (w : LinkPoint Y (π.comap f)) :
    (comap f w).toBethPoint = w.toBethPoint.comap f :=
  rfl

/-- The value of `J` at the restriction of `w` is the value of `J 𝒪_Y` at `w`. -/
theorem idealNorm_comap (f : Y ⟶ X) (w : LinkPoint Y (π.comap f)) (J : X.IdealSheafData) :
    (comap f w).idealNorm J = w.idealNorm (J.comap f) :=
  BethPoint.idealNorm_comap f w.toBethPoint J

/-- The restriction map `L(Y, π 𝒪_Y) → L(X, π)` is continuous: the value of `J` at the restriction
of `w` is the value of `J 𝒪_Y` at `w`, which is continuous in `w`. -/
theorem continuous_comap (f : Y ⟶ X) : Continuous (comap (π := π) f) := by
  have hind : Topology.IsInducing fun (w : LinkPoint X π) (J : X.IdealSheafData) => w.idealNorm J :=
    ⟨rfl⟩
  refine hind.continuous_iff.mpr (continuous_pi fun J => ?_)
  simp only [Function.comp_apply, idealNorm_comap]
  exact continuous_idealNorm (J.comap f)

/-- A point of `Y^beth` over a point of `L(X, π)` is a point of `L(Y, π 𝒪_Y)`. -/
theorem idealNorm_boundary_of_liesOver {f : Y ⟶ X} {w' : BethPoint Y} {w : LinkPoint X π}
    (h : w'.LiesOver f w.toBethPoint) : w'.idealNorm (π.comap f) = Real.exp (-1) := by
  rw [h.idealNorm_comap, w.idealNorm_boundary]

/-- The points of `L(X, π)` over which some point of `Y^beth` lies are the restrictions of points
of `L(Y, π 𝒪_Y)`. -/
theorem exists_comap_eq_of_liesOver {f : Y ⟶ X} {w' : BethPoint Y} {w : LinkPoint X π}
    (h : w'.LiesOver f w.toBethPoint) :
    ∃ v : LinkPoint Y (π.comap f), v.toBethPoint = w' ∧ comap f v = w := by
  refine ⟨⟨w', idealNorm_boundary_of_liesOver h⟩, rfl, ?_⟩
  obtain ⟨w, hw⟩ := w
  have := h.eq_comap
  dsimp only at this
  subst this
  rfl

end LinkPoint

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeFrameExists
import Singularity.Frames.SelfCube
import Singularity.Frames.WallPoints

/-!
# The Gauss extension of a point of the link to a cube frame

Let `A` be a link frame, `C` a cube frame of `A` for a finite set `S` of variables, `w` a point of the link of `A` and `r : S → ℝ` with `-N_v ≤ r_v < 0`. This file builds a point `γ = γ(w, r)` of the link of `C` that lies over `w` and has `ℓ_v(γ) = r_v` for every `v ∈ S`: the Gauss extension of `w` with the radii `e^(r_v)`. It lies in the cube `L_S`. This is the point used in the proof of P4 for the patching system `G(A)` (Proposition 11.4.1 of Volume 10 of the handbook, Statement P item PC.7): the box of P4 is a set of cube coordinates over a point of the level fibre, and the Gauss extension is a point over `w` at each set of coordinates.

## The proof

One variable at a time. For a list `l` of variables, the point `γ_l` of the link of the cube frame `A_l` of `A` for the variables of `l` is the Gauss point of radius `1` over `w` for the empty list, and for `v :: l` it is the Gauss point of radius `σ_v` over `γ_l` along the map `q : X_{v :: l} ⟶ X_l` (`LinkFrame.CubeFrame.Restricts.gaussLink`). Each step lies over the one before, so `γ_l` lies over `w`. The coordinate `t_v` of the new variable has the norm `σ_v` at the Gauss point, and a coordinate of `l` keeps its norm, since the restriction of `γ_{v :: l}` along `q` is `γ_l`. For a list without repeats, `|t_x|_{γ_l} = σ_x` for each `x` in `l`. For `S`, take the list of `S`, so the set of variables is `S`, and restrict along the map `q_{S S}` to the given cube frame `C`.

## Main definitions

* `LinkFrame.gaussTower`: the point `γ_l` of the link of `A_l` for a list `l` of variables.
* `LinkFrame.CubeFrame.gaussExt`: the Gauss extension `γ(w, r)` of `w` to the link of `C`.

## Main results

* `LinkFrame.restrictLink_gaussTower_cons`: the restriction of `γ_{v :: l}` is `γ_l`.
* `LinkFrame.CubeFrame.gaussExt_liesOver`: `γ(w, r)` lies over `w`.
* `LinkFrame.CubeFrame.logCoord_gaussExt`: `ℓ_v(γ(w, r)) = r_v`.
* `LinkFrame.CubeFrame.gaussExt_mem_cubeLink`: `γ(w, r)` lies in the cube `L_S`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace BethPoint

variable {X Y Z : Scheme.{u}}

/-- Lying over is transitive: if `w''` lies over `w'` along `g` and `w'` lies over `w` along `f`, then `w''` lies over `w` along `g ≫ f`. -/
theorem LiesOver.trans {g : Z ⟶ Y} {f : Y ⟶ X} {w'' : BethPoint Z} {w' : BethPoint Y}
    {w : BethPoint X} (h₁ : w''.LiesOver g w') (h₂ : w'.LiesOver f w) :
    w''.LiesOver (g ≫ f) w := by
  rw [h₂.eq_comap, h₁.eq_comap, ← comap_comp]
  exact liesOver_comap _ _

end BethPoint

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- The variables of `l` are among the variables of `v :: l`. -/
theorem toFinset_subset_cons (v : Patching.Var) (l : List Patching.Var) :
    l.toFinset ⊆ (v :: l).toFinset := fun x hx => by
  rw [List.mem_toFinset] at hx ⊢
  exact List.mem_cons_of_mem v hx

variable (A) in
/-- The point `γ_l` of the link of the cube frame `A_l` for the variables of a list `l`: the Gauss point of radius `1` over `w` for the empty list, and the Gauss point of radius `σ_v` over `γ_l` for `v :: l`. -/
noncomputable def gaussTower (w : A.Link) (σ : Patching.Var → ℝ) (h₀ : ∀ x, 0 ≤ σ x)
    (h₁ : ∀ x, σ x ≤ 1) : (l : List Patching.Var) → (A.cubeFrame l.toFinset).frame.Link
  | [] => (restricts_selfCube (A.cubeFrame ([] : List Patching.Var).toFinset)).gaussLink
      (show A.selfCube.frame.Link from w) zero_le_one le_rfl
  | v :: l => (CubeFrame.restricts_restrictMap (A.cubeFrame (v :: l).toFinset)
      (A.cubeFrame l.toFinset) (toFinset_subset_cons v l)).gaussLink
      (gaussTower w σ h₀ h₁ l) (h₀ v) (h₁ v)

variable (w : A.Link) (σ : Patching.Var → ℝ) (h₀ : ∀ x, 0 ≤ σ x) (h₁ : ∀ x, σ x ≤ 1)

theorem gaussTower_cons (v : Patching.Var) (l : List Patching.Var) :
    A.gaussTower w σ h₀ h₁ (v :: l) = (CubeFrame.restricts_restrictMap
      (A.cubeFrame (v :: l).toFinset) (A.cubeFrame l.toFinset)
      (toFinset_subset_cons v l)).gaussLink (A.gaussTower w σ h₀ h₁ l) (h₀ v) (h₁ v) :=
  rfl

/-- The restriction of `γ_{v :: l}` along `X_{v :: l} ⟶ X_l` is `γ_l`, since the Gauss point over `γ_l` lies over `γ_l`. -/
theorem restrictLink_gaussTower_cons (v : Patching.Var) (l : List Patching.Var) :
    CubeFrame.restrictLink (CubeFrame.restricts_restrictMap (A.cubeFrame (v :: l).toFinset)
      (A.cubeFrame l.toFinset) (toFinset_subset_cons v l)) (A.gaussTower w σ h₀ h₁ (v :: l)) =
      A.gaussTower w σ h₀ h₁ l := by
  have h := ((CubeFrame.restricts_restrictMap (A.cubeFrame (v :: l).toFinset)
    (A.cubeFrame l.toFinset) (toFinset_subset_cons v l)).liesOver_gaussLink
      (A.gaussTower w σ h₀ h₁ l) (h₀ v) (h₁ v)).eq_comap
  rw [gaussTower_cons]
  generalize A.gaussTower w σ h₀ h₁ l = u at h ⊢
  obtain ⟨u₀, hu⟩ := u
  change LinkPoint.mk _ _ = LinkPoint.mk _ _
  congr 1
  exact h.symm

/-- The point `γ_l` lies over `w`. -/
theorem liesOver_gaussTower : ∀ l : List Patching.Var,
    (A.gaussTower w σ h₀ h₁ l).toBethPoint.LiesOver (A.cubeFrame l.toFinset).proj w.toBethPoint
  | [] => (restricts_selfCube (A.cubeFrame ([] : List Patching.Var).toFinset)).liesOver_gaussLink
      (show A.selfCube.frame.Link from w) zero_le_one le_rfl
  | v :: l => by
    have hq := CubeFrame.restricts_restrictMap (A.cubeFrame (v :: l).toFinset)
      (A.cubeFrame l.toFinset) (toFinset_subset_cons v l)
    obtain ⟨-, hp, -⟩ := id hq
    rw [← hp, gaussTower_cons]
    exact (hq.liesOver_gaussLink _ (h₀ v) (h₁ v)).trans (liesOver_gaussTower l)

/-- For a list `l` without repeats, `|t_x|` is `σ_x` at `γ_l` for each variable `x` of `l`. -/
theorem coordNorm_gaussTower : ∀ l : List Patching.Var, l.Nodup →
    ∀ (x : Patching.Var) (hx : x ∈ l.toFinset),
      (A.cubeFrame l.toFinset).coordNorm ⟨x, hx⟩ (A.gaussTower w σ h₀ h₁ l) = σ x
  | [], _, x, hx => absurd hx (by simp)
  | v :: l, hl, x, hx => by
    have hq := CubeFrame.restricts_restrictMap (A.cubeFrame (v :: l).toFinset)
      (A.cubeFrame l.toFinset) (toFinset_subset_cons v l)
    obtain ⟨hvl, hl'⟩ := List.nodup_cons.1 hl
    by_cases hxv : x = v
    · subst hxv
      rw [gaussTower_cons]
      exact hq.coordNorm_gaussLink _ (v := ⟨x, hx⟩) (by simpa using hvl) _ _
    · have hxl : x ∈ l.toFinset := by
        rw [List.mem_toFinset] at hx ⊢
        exact (List.mem_cons.1 hx).resolve_left hxv
      rw [← coordNorm_gaussTower l hl' x hxl, ← restrictLink_gaussTower_cons w σ h₀ h₁ v l,
        CubeFrame.coordNorm_restrictLink hq _ ⟨x, hxl⟩ hx]

end LinkFrame

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- The radius `σ_x = e^(r_x)` for `x ∈ S` and `1` otherwise. -/
noncomputable def gaussRadius (r : S → ℝ) (x : Patching.Var) : ℝ :=
  if hx : x ∈ S then Real.exp (r ⟨x, hx⟩) else 1

theorem gaussRadius_nonneg (r : S → ℝ) (x : Patching.Var) : 0 ≤ gaussRadius r x := by
  unfold gaussRadius
  split_ifs
  exacts [(Real.exp_pos _).le, zero_le_one]

theorem gaussRadius_le_one {r : S → ℝ} (hr : ∀ v, r v ≤ 0) (x : Patching.Var) :
    gaussRadius r x ≤ 1 := by
  unfold gaussRadius
  split_ifs
  exacts [Real.exp_le_one_iff.2 (hr _), le_rfl]

theorem subset_toList_toFinset (S : Finset Patching.Var) : S ⊆ S.toList.toFinset :=
  fun x hx => by rwa [Finset.toList_toFinset]

/-- The Gauss extension `γ(w, r)` of the point `w` of the link of `A` to the link of the cube frame `C` for `S`, with the radii `e^(r_v)`: the point `γ_l` for the list `l` of `S`, restricted along `q_{S S}` to `C`. -/
noncomputable def gaussExt (C : A.CubeFrame S) (w : A.Link) (r : S → ℝ)
    (hr : ∀ v : S, -(v : Patching.Var).bound ≤ r v ∧ r v < 0) : C.frame.Link :=
  restrictLink (restricts_restrictMap (A.cubeFrame S.toList.toFinset) C
    (subset_toList_toFinset S))
    (A.gaussTower w (gaussRadius r) (gaussRadius_nonneg r)
      (gaussRadius_le_one fun v => (hr v).2.le) S.toList)

/-- The Gauss extension `γ(w, r)` lies over `w`. -/
theorem gaussExt_liesOver (C : A.CubeFrame S) (w : A.Link) (r : S → ℝ)
    (hr : ∀ v : S, -(v : Patching.Var).bound ≤ r v ∧ r v < 0) :
    (C.gaussExt w r hr).toBethPoint.LiesOver C.proj w.toBethPoint := by
  obtain ⟨-, hp, -⟩ := restricts_restrictMap (A.cubeFrame S.toList.toFinset) C
    (subset_toList_toFinset S)
  have h := (liesOver_gaussTower (A := A) w (gaussRadius r) (gaussRadius_nonneg r)
    (gaussRadius_le_one fun v => (hr v).2.le) S.toList).eq_comap
  rw [← hp, BethPoint.comap_comp] at h
  rw [h]
  exact BethPoint.liesOver_comap C.proj _

/-- The norm `|t_v|` is `e^(r_v)` at the Gauss extension `γ(w, r)`. -/
theorem coordNorm_gaussExt (C : A.CubeFrame S) (w : A.Link) (r : S → ℝ)
    (hr : ∀ v : S, -(v : Patching.Var).bound ≤ r v ∧ r v < 0) (v : S) :
    C.coordNorm v (C.gaussExt w r hr) = Real.exp (r v) := by
  have hv : (v : Patching.Var) ∈ S.toList.toFinset := subset_toList_toFinset S v.2
  rw [gaussExt, coordNorm_restrictLink _ _ v hv,
    coordNorm_gaussTower _ _ _ _ _ (Finset.nodup_toList S)]
  simp only [gaussRadius, v.2, dite_true]

/-- The cube coordinate `ℓ_v` is `r_v` at the Gauss extension `γ(w, r)`. -/
theorem logCoord_gaussExt (C : A.CubeFrame S) (w : A.Link) (r : S → ℝ)
    (hr : ∀ v : S, -(v : Patching.Var).bound ≤ r v ∧ r v < 0) (v : S) :
    C.logCoord v (C.gaussExt w r hr) = r v := by
  rw [logCoord, coordNorm_gaussExt, Real.log_exp]

/-- The Gauss extension `γ(w, r)` lies in the cube `L_S`, since `r_v ≥ -N_v`. -/
theorem gaussExt_mem_cubeLink (C : A.CubeFrame S) (w : A.Link) (r : S → ℝ)
    (hr : ∀ v : S, -(v : Patching.Var).bound ≤ r v ∧ r v < 0) :
    C.gaussExt w r hr ∈ C.cubeLink := fun v => by
  rw [coordNorm_gaussExt]
  exact Real.exp_le_exp.2 (hr v).1

end LinkFrame.CubeFrame

end Singularity

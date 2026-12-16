/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCells
import Singularity.Frames.CubeFrameExists
import Singularity.Frames.CubeMaps
import Singularity.Frames.CubeRelabel
import Singularity.Frames.DirectionConclusion

/-!
# A copy of the cube variables for each cell

This file is part of item PC.9 of Statement P on issue #1432 (Theorem 7.12 of Volume 10, the cell decomposition, Step 4). Let `CD` be cell data for the cube frame `C` on `S`. Each cell `γ` gets its own copy `t_{(γ, b)}` of the variable `b ∈ S`: the auxiliary variable `aux j e` with `j` the position of `(γ, b)` in `Cell × S` and the bound of `b`. Let `S₁` be the set of all copies and `T_γ` the copies for `γ`. The cube frame on `S₁` restricts to `C`, relabelled along `T_γ ≃ S`, by the map that pulls back `t_b` to `t_{(γ, b)}`. The log radii `ρ₁` are `r_γ(b)` at `t_{(γ, b)}`, and the variables of `S₁` outside `T_γ` are listed as the new variables of the cell `γ`. These are the inputs of `CellData.exists_directionData` other than the charts and the translations.

## Main results

* `LinkFrame.CubeFrame.CellData.exists_cellCopies`: the copies, the log radii, the maps of cube frames and the new variables of each cell.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

open Patching

/-- The exponent `e` of `aux j e`, and `0` for a cube variable. -/
private def varExp : Var → ℕ
  | .cube _ => 0
  | .aux _ e => e

/-- The copy of `b ∈ S` for the index `i`: `aux j e` with `j` the position of `(i, b)` in `ι × S` and `e` such that the bound is the bound of `b`. -/
private noncomputable def cellCopy {ι : Type*} [Fintype ι] (S : Finset Var) (i : ι) (b : S) :
    Var :=
  .aux (Fintype.equivFin (ι × S) (i, b)) (varExp (b : Var))

private theorem cellCopy_bound {ι : Type*} [Fintype ι] (S : Finset Var) (i : ι) (b : S) :
    (cellCopy S i b).bound = (b : Var).bound := by
  rcases b with ⟨_ | ⟨_, _⟩, _⟩ <;> simp [cellCopy, varExp, Var.bound]

private theorem injective_cellCopy {ι : Type*} [Fintype ι] (S : Finset Var) :
    Function.Injective (Function.uncurry (cellCopy (ι := ι) S)) := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  simp only [Function.uncurry_apply_pair, cellCopy, Var.aux.injEq] at h
  exact (Fintype.equivFin _).injective (Fin.ext h.1)

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Var} {C : A.CubeFrame S}
  {w : A.Link} {Q : Set (Var → ℝ)} {Ξ : C.frame.X.IdealSheafData}

/-- **A copy of the cube variables for each cell** (Theorem 7.12 of Volume 10, Step 4). Let `CD` be cell data for `C` on `S`. There are a cube frame `C₁` on a set `S₁`, injective maps `cp_γ : S → S₁` for each cell `γ` with image `T_γ` and inverse `e_γ : T_γ ≃ S` keeping the bounds, and log radii `ρ₁` in the box of `S₁` with `ρ₁(cp_γ b) = r_γ(b)`. For each cell, `q_γ` restricts `C₁` to `C` relabelled by `e_γ`, with map `κ_γ` of function fields extending the maps of stalks, so `κ_γ ∘ ι = ι₁` and `κ_γ(t_b) = t_{cp_γ b}`, and `ν_γ` lists the variables of `S₁` outside `T_γ`. The copies are auxiliary variables indexed by their position in `Cell × S`, and `q_γ` is `restrictMap`. -/
theorem CellData.exists_cellCopies (CD : C.CellData w Q Ξ) :
    ∃ (S₁ : Finset Var) (C₁ : A.CubeFrame S₁) (cp : CD.Cell → S → S₁) (ρ₁ : Var → ℝ)
      (T : CD.Cell → Finset Var) (e : ∀ γ, T γ ≃ S)
      (hb : ∀ γ v, ((e γ v : S) : Var).bound = (v : Var).bound)
      (q : CD.Cell → (C₁.frame.X ⟶ C.frame.X))
      (κ : CD.Cell → (C.frame.X.functionField →+* C₁.frame.X.functionField))
      (s : CD.Cell → ℕ) (ν : ∀ γ, Fin (s γ) → S₁),
      (∀ v ∈ S₁, -v.bound ≤ ρ₁ v ∧ ρ₁ v < 0) ∧
      (∀ γ, C₁.Restricts (C.relabel (e γ) (hb γ)) (q γ)) ∧
      (∀ γ z, (κ γ).comp (algebraMap (C.frame.X.presheaf.stalk (q γ z)) _) =
        (algebraMap (C₁.frame.X.presheaf.stalk z) _).comp ((q γ).stalkMap z).hom) ∧
      (∀ γ, (κ γ).comp C.ι = C₁.ι) ∧ (∀ γ b, κ γ (C.coordFn b) = C₁.coordFn (cp γ b)) ∧
      (∀ γ, Function.Injective (cp γ)) ∧ (∀ γ b, ρ₁ (cp γ b) = CD.r γ b) ∧
      (∀ γ (x : T γ), ρ₁ x = CD.r γ (e γ x)) ∧ (∀ γ, Function.Injective (ν γ)) ∧
      (∀ γ i, (ν γ i : Var) ∉ T γ) ∧ (∀ γ (v : S₁), (v : Var) ∈ T γ ∨ ∃ i, ν γ i = v) ∧
      ∀ γ v, v ∉ Set.range (cp γ) → ∃ i, ν γ i = v := by
  classical
  have hinj := injective_cellCopy (ι := CD.Cell) S
  let S₁ : Finset Var := Finset.univ.map ⟨_, hinj⟩
  have hmem (γ : CD.Cell) (b : S) : cellCopy S γ b ∈ S₁ :=
    Finset.mem_map_of_mem _ (Finset.mem_univ (γ, b))
  let cpe (γ : CD.Cell) : S ↪ Var :=
    ⟨cellCopy S γ, fun b b' h => congrArg Prod.snd (@hinj (γ, b) (γ, b') h)⟩
  let cp (γ : CD.Cell) (b : S) : S₁ := ⟨cellCopy S γ b, hmem γ b⟩
  let ρ₁ := Function.extend (Function.uncurry (cellCopy S)) (fun p : CD.Cell × S => CD.r p.1 p.2) 0
  have hρcp (γ : CD.Cell) (b : S) : ρ₁ (cp γ b) = CD.r γ b :=
    hinj.extend_apply (fun p : CD.Cell × S => CD.r p.1 p.2) 0 (γ, b)
  have hρ₁ : ∀ v ∈ S₁, -v.bound ≤ ρ₁ v ∧ ρ₁ v < 0 := by
    intro v hv
    obtain ⟨⟨γ, b⟩, -, rfl⟩ := Finset.mem_map.1 hv
    have h1 : ρ₁ (cellCopy S γ b) = CD.r γ b := hρcp γ b
    simp only [Function.Embedding.coeFn_mk, Function.uncurry_apply_pair]
    rw [h1, cellCopy_bound]
    exact CD.r_bound γ b b.2
  let T (γ : CD.Cell) : Finset Var := Finset.univ.map (cpe γ)
  let e' (γ : CD.Cell) (b : S) : T γ :=
    ⟨cellCopy S γ b, Finset.mem_map_of_mem _ (Finset.mem_univ b)⟩
  have hbij (γ : CD.Cell) : Function.Bijective (e' γ) :=
    ⟨fun b b' h => (cpe γ).injective (congrArg Subtype.val h), fun x => by
      obtain ⟨b, -, hx⟩ := Finset.mem_map.1 x.2
      exact ⟨b, Subtype.ext hx⟩⟩
  let e (γ : CD.Cell) : T γ ≃ S := (Equiv.ofBijective (e' γ) (hbij γ)).symm
  have he (γ : CD.Cell) (b : S) : e γ (e' γ b) = b :=
    Equiv.ofBijective_symm_apply_apply (e' γ) (hbij γ) b
  have he' (γ : CD.Cell) (x : T γ) : e' γ (e γ x) = x :=
    Equiv.ofBijective_apply_symm_apply (e' γ) (hbij γ) x
  have hb (γ : CD.Cell) (v : T γ) : ((e γ v : S) : Var).bound = (v : Var).bound :=
    (cellCopy_bound S γ (e γ v)).symm.trans (congrArg (fun x : T γ => (x : Var).bound) (he' γ v))
  have hT (γ : CD.Cell) : T γ ⊆ S₁ := fun v hv => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hv
    exact hmem γ b
  have hq (γ : CD.Cell) := restricts_restrictMap (A.cubeFrame S₁) (C.relabel (e γ) (hb γ)) (hT γ)
  choose κ hκ using fun γ => (Exists.choose_spec (hq γ)).2.2
  let F (γ : CD.Cell) : Finset S₁ := Finset.univ.filter fun v : S₁ => (v : Var) ∉ T γ
  have hS' (γ : CD.Cell) (v : S₁) :
      (v : Var) ∈ T γ ∨ ∃ i, ((F γ).equivFin.symm i : S₁) = v := by
    by_cases h : (v : Var) ∈ T γ
    · exact .inl h
    · refine .inr ⟨(F γ).equivFin ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩, ?_⟩
      rw [Equiv.symm_apply_apply]
  refine ⟨S₁, A.cubeFrame S₁, cp, ρ₁, T, e, hb,
    fun γ => restrictMap (A.cubeFrame S₁) (C.relabel (e γ) (hb γ)) (hT γ), κ, fun γ => (F γ).card,
    fun γ i => (F γ).equivFin.symm i, hρ₁, hq, hκ, fun γ => (hq γ).comp_ι (hκ γ),
    fun γ b => ?_, fun γ b b' h => (cpe γ).injective (congrArg Subtype.val h), hρcp,
    fun γ x => (congrArg (fun y : T γ => ρ₁ y) (he' γ x)).symm.trans (hρcp γ (e γ x)),
    fun γ => Subtype.val_injective.comp (F γ).equivFin.symm.injective,
    fun γ i => (Finset.mem_filter.1 ((F γ).equivFin.symm i).2).2, hS',
    fun γ v hv => (hS' γ v).resolve_left fun hv' => hv ?_⟩
  · have h := (hq γ).map_coord (hκ γ) (e' γ b) (hT γ (e' γ b).2)
    rw [relabel_coord, he] at h
    exact h
  · obtain ⟨b, -, hb⟩ := Finset.mem_map.1 hv'
    exact ⟨b, Subtype.ext hb⟩

end LinkFrame.CubeFrame

end Singularity

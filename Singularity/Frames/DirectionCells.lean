/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCells
import Singularity.Frames.CubeGaussDescent
import Singularity.Frames.CubeGaussRestrict
import Singularity.Frames.CubePushTranslation

/-!
# Direction data from cell data

This file is part of item PC.9 of Statement P on issue #1432 (Theorem 7.12 of Volume 10, the cell decomposition, Step 4). Let `CD` be cell data for the cube frame `C` on `S`, and `C₁` a cube frame on `S₁` that restricts along `q_γ` to `C` relabelled by `e_γ : T_γ ≃ S`, for every cell `γ`, with new variables `t_{ν_γ i}`. The point `η₁ = C₁.gaussExtOf w ρ₁` restricts to `ζ_γ = γ(w, r_γ)` when `ρ₁ = r_γ ∘ e_γ` on `T_γ`. Translations `α_{γ,l}` of the cell charts along every coordinate, one of which moves `ζ_γ` at radius `m` for each cell, are pushed to `C₁` and give direction data at `η₁`, with the cells and directions of `CD`.

## Main results

* `LinkFrame.CubeFrame.CellData.exists_directionData`: the direction data, together with the facts that `CellData.exists_isCubeModel` asks of it.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S S₁ : Finset Patching.Var}

/-- A map that moves the restriction of a graded point is moved by every extension: a bound at `η` on the coefficient of the extension would descend to the restriction by `Restricts.normLE_restrictLink`. -/
private theorem movesAt_of_restrictLink {T : Finset Patching.Var} {C' : A.CubeFrame T}
    {C : A.CubeFrame S} {q : C'.frame.X ⟶ C.frame.X} {s : ℕ} {ν : Fin s → T}
    {κ : C.frame.X.functionField →+* C'.frame.X.functionField} (hq : C'.Restricts C q)
    (hκ : ∀ z : C'.frame.X, κ.comp (algebraMap (C.frame.X.presheaf.stalk (q z)) _) =
      (algebraMap (C'.frame.X.presheaf.stalk z) _).comp (q.stalkMap z).hom)
    (hν : Function.Injective ν) (hνS : ∀ i, (ν i : Patching.Var) ∉ S)
    (hS' : ∀ v : T, (v : Patching.Var) ∈ S ∨ ∃ i, ν i = v) {η : C'.frame.Link}
    (hg : C'.IsGaussGraded η) {ζ : C.frame.Link} (hres : restrictLink hq η = ζ)
    {α : C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField}
    {β : C.frame.X.functionField →+* PowerSeries C.frame.X.functionField}
    (hαβ : ∀ g, α (κ g) = PowerSeries.map κ (β g)) {m : ℝ} (h : ζ.toBethPoint.MovesAt β m) :
    η.toBethPoint.MovesAt α m := by
  subst hres
  obtain ⟨f, e, he, hf⟩ := h
  refine ⟨q.stalkMap η.centre f, e, he, fun hle => hf ?_⟩
  have h1 : algebraMap _ C'.frame.X.functionField (q.stalkMap η.centre f) =
      κ (algebraMap _ C.frame.X.functionField f) := (DFunLike.congr_fun (hκ η.centre) f).symm
  rw [h1, hαβ, PowerSeries.coeff_map] at hle
  exact hq.normLE_restrictLink hκ hν hνS hS' hg hle

variable {C : A.CubeFrame S} {w : A.Link} {Q : Set (Patching.Var → ℝ)}
  {Ξ : C.frame.X.IdealSheafData} {C₁ : A.CubeFrame S₁} {ρ₁ : Patching.Var → ℝ}
  {hρ₁ : ∀ v ∈ S₁, -v.bound ≤ ρ₁ v ∧ ρ₁ v < 0}

/-- **Direction data from cell data** (Theorem 7.12 of Volume 10, Step 4). For each cell `γ` of `CD`, let `q_γ` restrict `C₁` to `C` relabelled by `e_γ : T_γ ≃ S`, with map `κ_γ` of function fields and new variables `t_{ν_γ i}`, and `ρ₁ = r_γ ∘ e_γ` on `T_γ`. Let the chart `σ_γ` of `C₁` have the coordinates `κ_γ(ξ_j)` of the cell chart at `eσ_γ j`, with the same flags, and coordinates `t_{ν_γ i}` elsewhere. Let `α_{γ,l}` be the translations of the cell charts, one of which moves `ζ_γ = γ(w, r_γ)` at radius `m` for each `γ`. Then there are direction data at `η₁ = C₁.gaussExtOf w ρ₁` with the cells and directions of `CD`, whose translations extend `κ_γ* α_{γ,l}` and fix the coordinates outside the range of `cp_γ`, with `D` of `CD` and the genuine directions moving `ζ_γ` at radius `m`: the hypotheses on the direction data of `CellData.exists_isCubeModel`. The translations are pushed by `Restricts.exists_pushTranslation`, and the moves are carried from `ζ_γ` to `η₁` by `Restricts.normLE_restrictLink`, since `η₁` restricts to `ζ_γ`. -/
theorem CellData.exists_directionData (CD : C.CellData w Q Ξ)
    (T : CD.Cell → Finset Patching.Var) (e : ∀ γ, T γ ≃ S)
    (hb : ∀ γ v, ((e γ v : S) : Patching.Var).bound = (v : Patching.Var).bound)
    (q : CD.Cell → (C₁.frame.X ⟶ C.frame.X))
    (hq : ∀ γ, C₁.Restricts (C.relabel (e γ) (hb γ)) (q γ))
    (κ : CD.Cell → (C.frame.X.functionField →+* C₁.frame.X.functionField))
    (hκ : ∀ γ z, (κ γ).comp (algebraMap (C.frame.X.presheaf.stalk (q γ z)) _) =
      (algebraMap (C₁.frame.X.presheaf.stalk z) _).comp ((q γ).stalkMap z).hom)
    (s : CD.Cell → ℕ) (ν : ∀ γ, Fin (s γ) → S₁) (hν : ∀ γ, Function.Injective (ν γ))
    (hνS : ∀ γ i, (ν γ i : Patching.Var) ∉ T γ)
    (hS' : ∀ γ (v : S₁), (v : Patching.Var) ∈ T γ ∨ ∃ i, ν γ i = v)
    (hρ : ∀ γ (x : T γ), ρ₁ x = CD.r γ (e γ x))
    (σ : CD.Cell → RingChart C₁.frame.X.functionField)
    (eσ : ∀ γ, Fin (CD.chart γ).d → Fin (σ γ).d)
    (hcoord : ∀ γ j, (σ γ).coord (eσ γ j) = κ γ ((CD.chart γ).coord j))
    (hmono : ∀ γ j, (σ γ).monomial (eσ γ j) = (CD.chart γ).monomial j)
    (hσν : ∀ γ j, j ∉ Set.range (eσ γ) → ∃ i, (σ γ).coord j = C₁.coordFn (ν γ i))
    (hσ_le : ∀ γ, stalkRing (C₁.gaussExtOf w ρ₁ hρ₁).centre ≤ (σ γ).ring)
    (hσ_kept : ∀ γ, C₁.IsKeptChart (σ γ))
    (ϖ : C₁.frame.X.presheaf.stalk (C₁.gaussExtOf w ρ₁ hρ₁).centre)
    (hϖ : (Ideal.span {ϖ}).radical =
      (stalkIdeal C₁.cubeBoundary (C₁.gaussExtOf w ρ₁ hρ₁).centre).radical)
    (sharp : RingChart C₁.frame.X.functionField)
    (hsharp_le : stalkRing (C₁.gaussExtOf w ρ₁ hρ₁).centre ≤ sharp.ring)
    (hsharp_kept : C₁.IsKeptChart sharp)
    (α : ∀ γ, Fin (CD.chart γ).d →
      (C.frame.X.functionField →+* PowerSeries C.frame.X.functionField))
    (hα : ∀ γ l, (CD.chart γ).IsTranslation l (α γ l))
    (hmove : ∀ γ, ∃ l,
      (C.gaussExtOf w (CD.r γ) (CD.r_bound γ)).toBethPoint.MovesAt (α γ l) CD.m)
    (cp : CD.Cell → S → S₁) (hcp : ∀ γ v, v ∉ Set.range (cp γ) → ∃ i, ν γ i = v) :
    ∃ (DD : C₁.DirectionData w ρ₁ hρ₁) (eC : CD.Cell ≃ DD.Cell)
      (eD : ∀ γ, Fin (CD.chart γ).d ≃ DD.Dir (eC γ)),
      (∀ γ l g, DD.α (eC γ) (eD γ l) (κ γ g) = PowerSeries.map (κ γ) (α γ l g)) ∧
      (∀ γ l v, v ∉ Set.range (cp γ) →
        DD.α (eC γ) (eD γ l) (C₁.coordFn v) = PowerSeries.C (C₁.coordFn v)) ∧
      DD.D = CD.D ∧
      ∀ γ l, DD.genuine (eC γ) (eD γ l) → ∃ β, (CD.chart γ).IsTranslation l β ∧
        (C.gaussExtOf w (CD.r γ) (CD.r_bound γ)).toBethPoint.MovesAt β CD.m := by
  have hpush (γ : CD.Cell) (l : Fin (CD.chart γ).d) := (hq γ).exists_pushTranslation (hκ γ)
    (hν γ) (hνS γ) (hS' γ) (α γ l) (hα γ l).constantCoeff_eq
  choose α' h0 hκα hfix using hpush
  have hres (γ) : restrictLink (hq γ) (C₁.gaussExtOf w ρ₁ hρ₁) =
      C.gaussExtOf w (CD.r γ) (CD.r_bound γ) := by
    obtain ⟨hTS, -⟩ := id (hq γ)
    exact ((hq γ).restrictLink_gaussExtOf w hρ₁ (fun v hv => hρ₁ v (hTS hv))
      fun _ _ => rfl).trans (relabel_gaussExtOf (e γ) (hb γ) w _ (CD.r_bound γ) (hρ γ))
  have hT (γ : CD.Cell) (l : Fin (CD.chart γ).d) : (σ γ).IsTranslation (eσ γ l) (α' γ l) :=
    (hα γ l).extend (κ γ) (hcoord γ) (hmono γ) (h0 γ l) (hκα γ l) fun j hj => by
      obtain ⟨i, hi⟩ := hσν γ j hj
      rw [hi, hfix γ l i]
  refine ⟨{
      ϖ := ϖ, radical_ϖ := hϖ, sharp := sharp, sharp_le := hsharp_le,
      sharp_kept := hsharp_kept, Cell := CD.Cell, cell := σ, cell_le := hσ_le,
      cell_kept := hσ_kept, Dir := fun γ => Fin (CD.chart γ).d, coordIdx := eσ, α := α',
      isTranslation := hT,
      genuine := fun γ l => ∃ β, (CD.chart γ).IsTranslation l β ∧
        (C.gaussExtOf w (CD.r γ) (CD.r_bound γ)).toBethPoint.MovesAt β CD.m,
      D := CD.D, one_le_D := CD.one_le_D, m := CD.m, m_pos := CD.m_pos,
      m_mul_lt_one := CD.m_mul_lt_one,
      witness := fun γ => ?_ }, Equiv.refl _, fun γ => Equiv.refl _, hκα, ?_, rfl,
      fun γ l h => h⟩
  · obtain ⟨l, hl⟩ := hmove γ
    exact ⟨l, ⟨α γ l, hα γ l, hl⟩, movesAt_of_restrictLink (hq γ) (hκ γ) (hν γ) (hνS γ)
      (hS' γ) (C₁.isGaussGraded_gaussExt w _ _) (hres γ) (hκα γ l) hl⟩
  · intro γ l v hv
    obtain ⟨i, rfl⟩ := hcp γ v hv
    exact hfix γ l i

end LinkFrame.CubeFrame

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.LogRefinementOn
import Singularity.Frames.DirectionConclusion

/-!
# Cell data of a cube frame

This file is part of item PC.9 of Statement P on issue #1432 (Volume 10, Theorem 7.12 and Proposition 14.19). Let `C` be a cube frame of `A` for a finite set `S` of patching variables, `w` a point of the link of `A`, `Q` a set of log radii and `Ξ` an ideal of `C`. The cell decomposition of Theorem 7.12 is recorded as data, `CubeFrame.CellData C w Q Ξ`:

* a stable ideal `Ξ₁` that is a log refinement of `Ξ` for the boundary of the cube over the region (`CubeFrame.Region`): near the log regular points `z` of a normalized blowup `g` along `Ξ` at which `t_v` divides the extension of `π^(N_v)` for every `v`, the condition of a log refinement holds (`IsLogRefinementOn`). A log refinement of `Ξ` for the boundary `π` gives one (`IsLogRefinement.isLogRefinementOn_region` in `Frames/CubeRegionRefinement.lean`), since in the region `π` and `π ∏ t_v` have the same radical;
* finitely many cells `γ`, each with log radii `r_γ ∈ Q` in the box and a chart `σ_γ`, kept by the chain of `C`, whose ring is the centre of the Gauss point `ζ_γ = γ(w, r_γ)` on the normalized blowup along `Ξ₁`;
* weights `e_{γ,l}` of the non-monomial coordinates, `0` on the monomial ones: the coordinate is `ι(g) ∏_v t_v^(e_{γ,l,v})` for some `g` in the function field of `A`;
* constants `D ≥ 1` and `m > 0` with `m D³ < 1`, and for each cell a coordinate translation that moves `ζ_γ` at radius `m` (Theorem 7.12(ii));
* the cover: every Gauss point with log radii `r' ∈ Q` is centred on the ring of a cell `γ` with `D⁻¹ ≤ exp(Σ_v e_{γ,l,v} (r'_v - r_{γ,v})) ≤ D` for every coordinate `l` (Theorem 7.12(iii));
* the homogeneous components of `Ξ₁`: a nonempty finite set of exponents `d`, ideals `J_d` of `A` and `n` with `Σ_d J_d t^d = Ξ₁ (∏_v t_v)^n`. Each `J_d` is invariant and has support in the boundary, the first two conditions of a stable ideal. The flow bound is not asked for, since it fails in general: on `X = A²` with `π = x`, a translation `y ↦ y + ε` of radius `Λ > e⁻¹` and two variables `u`, `v`, the stable ideal `Ξ₁ = (x³, x² t_u, x² t_v, x t_u², x t_v², x y t_u t_v)` has component `(x², xy)` in degree `(1, 1)`, and no ideal inside it that contains `xy` up to a unit satisfies the flow bound.

A point is centred on a local subring `R` of the function field (`BethPoint.IsCentredOn`) if its absolute value is at most `1` on `R` and smaller than `1` on the maximal ideal of `R`.

## Main definitions

* `Singularity.BethPoint.IsCentredOn`: the point is centred on a local subring of the function field.
* `Singularity.LinkFrame.CubeFrame.Region`: the points of a normalized blowup at which `t_v` divides the extension of `π^(N_v)` for every `v`.
* `Singularity.LinkFrame.CubeFrame.CellData`: the cell decomposition of Theorem 7.12.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace BethPoint

variable {X : Scheme.{u}} [IsIntegral X]

/-- The point `w` is centred on the local subring `R` of `K(X)`: `|q|_w ≤ 1` for `q ∈ R`, and `|q|_w < 1` for `q` in the maximal ideal of `R`. -/
def IsCentredOn (w : BethPoint X) (R : LocalSubring X.functionField) : Prop :=
  (∀ q ∈ R.toSubring, w.NormLE q 1) ∧
    ∀ q (hq : q ∈ R.toSubring), ¬ IsUnit (⟨q, hq⟩ : R.toSubring) → ∃ c < 1, w.NormLE q c

end BethPoint

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- The **region** of the cube frame `C` on `g : Z ⟶ X`: the points `z` of `Z` at which, for every `v ∈ S`, the coordinate `t_v` generates an ideal of the local ring at `z` that contains the extension of `π^(N_v)`. These are the centres of the points of the polyannulus (`pullbackIdealAt_boundary_pow_le_span_coord`). -/
def Region (C : A.CubeFrame S) : ∀ ⦃Z : Scheme.{u}⦄, (Z ⟶ C.frame.X) → Z → Prop :=
  fun _ g z => ∀ v : S, pullbackIdealAt g (C.frame.boundary ^ ⌈(v : Patching.Var).bound⌉₊) z ≤
    Ideal.span {(g.stalkMap z).hom (C.frame.X.presheaf.germ ⊤ (g z) trivial (C.coord v))}

/-- **Cell data** (Theorem 7.12 of Volume 10): the cell decomposition at the point `w` of the link of `A` over the set `Q` of log radii, for the ideal `Ξ` of the cube frame `C`. Here `t_v` is the coordinate `v` in the function field of `C` and `ζ_γ = γ(w, r_γ)` the Gauss point of the cell `γ`. -/
structure CellData (C : A.CubeFrame S) (w : A.Link) (Q : Set (Patching.Var → ℝ))
    (Ξ : C.frame.X.IdealSheafData) where
  /-- The refined ideal `Ξ₁`. -/
  Ξ₁ : C.frame.X.IdealSheafData
  isStable_Ξ₁ : C.frame.IsStable Ξ₁
  isLogRefinement : IsLogRefinementOn C.cubeBoundary Ξ Ξ₁ C.Region
  /-- The cells. -/
  Cell : Type
  [fintypeCell : Fintype Cell]
  /-- The log radii `r_γ` of the cell `γ`. -/
  r : Cell → Patching.Var → ℝ
  r_bound : ∀ γ, ∀ v ∈ S, -v.bound ≤ r γ v ∧ r γ v < 0
  r_mem : ∀ γ, r γ ∈ Q
  /-- The chart `σ_γ` of the cell `γ`. -/
  chart : Cell → RingChart C.frame.X.functionField
  chart_kept : ∀ γ, C.IsKeptChart (chart γ)
  chart_le : ∀ γ, stalkRing (C.gaussExtOf w (r γ) (r_bound γ)).centre ≤ (chart γ).ring
  /-- The ring of `σ_γ` is the local ring at the centre `y` of `ζ_γ` on the normalized blowup along `Ξ₁`. -/
  chart_centre : ∀ γ, ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (f : Y ⟶ C.frame.X)
    (hf : IsNormalizedBlowup f Ξ₁) (y : Y),
    (chart γ).ring = (stalkRing y).map (blowupFieldEquiv isStable_Ξ₁ hf).symm.toRingHom ∧
      (C.gaussExtOf w (r γ) (r_bound γ)).toBethPoint.IsCentredOn (chart γ).ring
  /-- The weights `e_{γ,l}` of the coordinates of `σ_γ`. -/
  weight : ∀ γ, Fin (chart γ).d → S → ℤ
  weight_monomial : ∀ γ l, (chart γ).monomial l → weight γ l = 0
  coord_eq : ∀ γ l, ¬ (chart γ).monomial l → ∃ g, (chart γ).coord l =
    C.ι g * ∏ v, C.coordFn v ^ weight γ l v
  /-- The constant `D` of the cover. -/
  D : ℝ
  one_le_D : 1 ≤ D
  /-- The radius `m` of the witnesses. -/
  m : ℝ
  m_pos : 0 < m
  m_mul_lt_one : m * D ^ 3 < 1
  /-- Theorem 7.12(ii): a coordinate translation of `σ_γ` moves `ζ_γ` at radius `m`. -/
  witness : ∀ γ, ∃ l β, (chart γ).IsTranslation l β ∧
    (C.gaussExtOf w (r γ) (r_bound γ)).toBethPoint.MovesAt β m
  /-- Theorem 7.12(iii): the cells cover `Q`. -/
  cover : ∀ r' ∈ Q, ∀ hr' : (∀ v ∈ S, -v.bound ≤ r' v ∧ r' v < 0), ∃ γ,
    (C.gaussExtOf w r' hr').toBethPoint.IsCentredOn (chart γ).ring ∧ ∀ l,
      D⁻¹ ≤ Real.exp (∑ v, (weight γ l v : ℝ) * (r' v - r γ v)) ∧
        Real.exp (∑ v, (weight γ l v : ℝ) * (r' v - r γ v)) ≤ D
  /-- The exponents `d` of the homogeneous components of `Ξ₁`. -/
  Jset : Finset (S → ℕ)
  Jset_nonempty : Jset.Nonempty
  /-- The component `J_d`, an ideal of `A`. -/
  J : (S → ℕ) → A.X.IdealSheafData
  /-- Each `J_d` is invariant under the torus of `A` and its support lies in the boundary. -/
  isInvariant_J : ∀ d ∈ Jset, A.IsInvariant (J d)
  support_J : ∀ d ∈ Jset, ((J d).support : Set A.X) ⊆ A.boundary.support
  /-- The exponent `n` of the product of the coordinates. -/
  n : ℕ
  /-- `Σ_d J_d t^d = Ξ₁ (∏_v t_v)^n`. -/
  sup_eq : (⨆ d ∈ Jset, (J d).comap C.proj *
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v ^ d v})) =
    Ξ₁ * Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v}) ^ n

attribute [instance] CellData.fintypeCell

end LinkFrame.CubeFrame

end Singularity

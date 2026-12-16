/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrame
import Singularity.Frames.CubeGaussCover

/-!
# Direction data

This file holds the definitions of the first half of step (G0) of item PC.7 of the plan for Statement P (issue #1432): the charts and the direction data at a Gauss point of a cube frame. The direction conclusion, clauses (D1) to (D5), is in `Singularity.Frames.DirectionConclusion`.

## Main definitions

* `Singularity.RingChart K`: a chart of `K` given by a local subring and coordinates `ξ` in it, with flags `ε` that mark the monomial coordinates.
* `Singularity.RingChart.IsTranslation C i β`: `β` is the coordinate translation of `C` along `ξ_i`.
* `Singularity.IsLocalRingOfNormalizedBlowup R0 F j z`: the shape of (D2), `z` is the localization at a prime of the integral closure of `R0[F/j]` in `K`, and `z` dominates `R0`.
* `Singularity.BethPoint.MovesAt w β r`: `β` moves the point `w` at radius `r`.
* `Singularity.LinkFrame.CubeFrame.IsStableCentre C R` and `IsKeptChart C Ch`: `R` is the local ring of a point of a normalized blowup along a stable ideal, and the chart `Ch` is kept by the chain of `C`.
* `Singularity.LinkFrame.CubeFrame.DirectionData C w ρ hρ`: direction data at the Gauss point `η₁ = γ(w, ρ)` of the cube frame `C`.

## The choices

Charts are given by their rings, a local subring of the function field with explicit coordinates, and not by a point. So the data makes sense at a seminorm point `η₁`, where there is no absolute value. The flag `ε_i = true` marks a monomial coordinate, with unit of size `ξ_i`, and `false` a non-monomial one, with unit of size `1`; this is the meaning of `ε` in the law `c_i = [ε_i] X_i` of the coordinate ball (step G10).

The charts `C♯` and `σ_γ` live on normalized blowups of the cube frame along stable ideals, so their rings dominate the local ring `R` of the centre of `η₁`, and `IsStableCentre` records the blowup with the data of `blowupFrameOf`. The rings of `IsStableCentre` are the rings `IsLocalRingOfNormalizedBlowup` at a stalk, for generators of the stable ideal there; this is the lemma of step (G0c).

The word `P` of flows is not part of the data: it is the whole chain of the cube frame, with the torus and the coordinate tori (option O1 of the plan). The clause that these flows keep the chart `C♯` is a theorem of item PC.7e, not a field. In (D3) the torus enters through the generators of the ideal, which are semi-invariant. The coordinates of a kept chart are only asked to be homogeneous for `G_m^S` (7.12(i)), of the form `ι g · ∏_v t_v ^ n_v`, and not semi-invariant for the whole torus: a chart centred off the torus fixed locus of the base has no semi-invariant coordinates in general.

The direction data is indexed by the base point `w` and the log radii `ρ`, with `η₁ = C.gaussExtOf w ρ hρ`, so that a Gauss extension of `η₁` along new variables is again `C'.gaussExtOf w ρ'` with `ρ'` extending `ρ`. The centre at which (D2) to (D5) are asked is the local ring of the cube frame at the centre of that point.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

section Ring

variable {K : Type*} [Field K]

/-- A chart of `K` given by its ring: a local subring with coordinates `ξ` in it, and flags `ε`. `ε i = true` marks a monomial coordinate, with unit of size `ξ_i`, as in the law `c_i = [ε_i] X_i` of the coordinate ball. -/
structure RingChart (K : Type*) [Field K] where
  /-- The ring of the chart. -/
  ring : LocalSubring K
  /-- The number of coordinates. -/
  d : ℕ
  /-- The coordinates `ξ`. -/
  coord : Fin d → K
  /-- The flags `ε`: `true` for a monomial coordinate. -/
  monomial : Fin d → Bool
  coord_mem : ∀ i, coord i ∈ ring.toSubring

namespace RingChart

/-- The unit of size `n_i` of the coordinate `ξ_i`: `ξ_i` if it is monomial, `1` otherwise. -/
def normalizer (C : RingChart K) (i : Fin C.d) : K :=
  if C.monomial i then C.coord i else 1

/-- The monomial `x^a` of the monomial coordinates; the other coordinates are ignored. -/
def mono (C : RingChart K) (a : Fin C.d → ℕ) : K :=
  ∏ i, if C.monomial i then C.coord i ^ a i else 1

/-- `β` is the coordinate translation of `C` along `ξ_i`: constant coefficient the identity, `β(ξ_i) = ξ_i + n_i X`, and `β(ξ_j) = ξ_j` for `j ≠ i`. -/
structure IsTranslation (C : RingChart K) (i : Fin C.d) (β : K →+* PowerSeries K) : Prop where
  constantCoeff_eq : ∀ f, PowerSeries.constantCoeff (β f) = f
  map_self : β (C.coord i) =
    PowerSeries.C (C.coord i) + PowerSeries.C (C.normalizer i) * PowerSeries.X
  map_other : ∀ j, j ≠ i → β (C.coord j) = PowerSeries.C (C.coord j)

end RingChart

/-- The subring `R0[F/j]` of `K`. -/
def blowupChartRing (R0 : Subring K) (F : Finset R0) (j : R0) : Subring K :=
  Subring.closure ((R0 : Set K) ∪ (fun f : R0 => (f : K) / j) '' (F : Set R0))

/-- The integral closure of `R0[F/j]` in `K`, the ring of the chart `j ≠ 0` of the normalized blowup of `R0` along the ideal generated by `F`. -/
noncomputable def normalizedBlowupChartRing (R0 : Subring K) (F : Finset R0) (j : R0) :
    Subring K :=
  (integralClosure (blowupChartRing R0 F j) K).toSubring

/-- The shape of (D2): `z` is a local ring of the normalized blowup of `R0` along the ideal generated by `F`, in the chart of `j ∈ F`. That is, `z` is the localization of the integral closure of `R0[F/j]` at a prime, and `z` dominates `R0`. -/
def IsLocalRingOfNormalizedBlowup (R0 : LocalSubring K) (F : Finset R0.toSubring)
    (j : R0.toSubring) (z : LocalSubring K) : Prop :=
  j ∈ F ∧ (j : K) ≠ 0 ∧ R0 ≤ z ∧
    ∃ (P : Ideal (normalizedBlowupChartRing R0.toSubring F j)) (_ : P.IsPrime),
      z = LocalSubring.ofPrime _ P

end Ring

/-- The image of the local ring at `x` in the function field, as a local subring. -/
noncomputable def stalkRing {X : Scheme.{u}} [IsIntegral X] (x : X) :
    LocalSubring X.functionField :=
  LocalSubring.range (algebraMap (X.presheaf.stalk x) X.functionField)

namespace BethPoint

variable {X : Scheme.{u}} [IsIntegral X]

/-- `β` moves the point `w` at radius `r`: `β` is not norm-nonincreasing at `r` on the local ring at the centre, some `f` there and `e ≥ 1` have `|coeff_e β(f)|_w r^e > |f|_w`. -/
def MovesAt (w : BethPoint X) (β : X.functionField →+* PowerSeries X.functionField) (r : ℝ) :
    Prop :=
  ∃ (f : X.presheaf.stalk w.centre) (e : ℕ), 0 < e ∧
    ¬ w.NormLE (PowerSeries.coeff e (β (algebraMap _ X.functionField f))) (w.seminorm f / r ^ e)

end BethPoint

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- `R` is a stable centre of `C`: the image in `K` of the local ring at a point `y` of a normalized blowup `f : Y ⟶ X` of `C` along a stable ideal, through the isomorphism of function fields. These are the data of `blowupFrameOf`. -/
def IsStableCentre (C : A.CubeFrame S) (R : LocalSubring C.frame.X.functionField) : Prop :=
  ∃ (J : C.frame.X.IdealSheafData) (hJ : C.frame.IsStable J) (Y : Scheme.{u}) (_ : IsIntegral Y)
    (f : Y ⟶ C.frame.X) (hf : IsNormalizedBlowup f J) (y : Y),
    R = (stalkRing y).map (blowupFieldEquiv hJ hf).symm.toRingHom

/-- The chart `Ch` is kept by the chain of `C` (the three facts read by item PC.7e): its ring is a stable centre, every monomial coordinate `x` is nonzero and divides in the ring a power of the image of every element of the boundary ideal `π` at a point whose local ring it dominates, and every coordinate is homogeneous for `G_m^S` (7.12(i)): it is `ι g · ∏_v t_v ^ n_v` with `g` in the function field of the base and `n ∈ ℤ^S`. -/
def IsKeptChart (C : A.CubeFrame S) (Ch : RingChart C.frame.X.functionField) : Prop :=
  C.IsStableCentre Ch.ring ∧
    (∀ i, Ch.monomial i → Ch.coord i ≠ 0 ∧ ∀ x : C.frame.X, stalkRing x ≤ Ch.ring →
      ∀ a ∈ stalkIdeal C.frame.boundary x, ∃ n : ℕ, ∃ h ∈ Ch.ring.toSubring,
        algebraMap _ C.frame.X.functionField a ^ n = h * Ch.coord i) ∧
    ∀ i, ∃ (g : A.X.functionField) (n : S → ℤ), Ch.coord i = C.ι g *
      ∏ v, (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) :
        C.frame.X.functionField) ^ n v

/-- Direction data at the Gauss point `η₁ = γ(w, ρ)` of the cube frame `C`: a boundary section `ϖ` at the centre `R` of `η₁`, the chart `C♯` and the cell charts `σ_γ`, kept by the chain of `C` and with rings that dominate `R`, the coordinate translations `α_{γ,l}` and the genuine ones among them, constants `D ≥ 1` and `m > 0` with `m D³ < 1`, and for each cell a genuine translation that moves `η₁` at radius `m`. -/
structure DirectionData (C : A.CubeFrame S) (w : A.Link) (ρ : Patching.Var → ℝ)
    (hρ : ∀ v ∈ S, -v.bound ≤ ρ v ∧ ρ v < 0) where
  /-- The boundary section `ϖ`. -/
  ϖ : C.frame.X.presheaf.stalk (C.gaussExtOf w ρ hρ).centre
  radical_ϖ : (Ideal.span {ϖ}).radical =
    (stalkIdeal C.cubeBoundary (C.gaussExtOf w ρ hρ).centre).radical
  /-- The chart `C♯`. -/
  sharp : RingChart C.frame.X.functionField
  sharp_le : stalkRing (C.gaussExtOf w ρ hρ).centre ≤ sharp.ring
  sharp_kept : C.IsKeptChart sharp
  /-- The cells. -/
  Cell : Type
  [fintypeCell : Fintype Cell]
  /-- The cell charts `σ_γ`. -/
  cell : Cell → RingChart C.frame.X.functionField
  cell_le : ∀ γ, stalkRing (C.gaussExtOf w ρ hρ).centre ≤ (cell γ).ring
  cell_kept : ∀ γ, C.IsKeptChart (cell γ)
  /-- The directions of a cell. -/
  Dir : Cell → Type
  [fintypeDir : ∀ γ, Fintype (Dir γ)]
  /-- The coordinate of `σ_γ` along which `α_{γ,l}` translates. -/
  coordIdx : ∀ γ, Dir γ → Fin (cell γ).d
  /-- The coordinate translations `α_{γ,l}`. -/
  α : ∀ γ, Dir γ → (C.frame.X.functionField →+* PowerSeries C.frame.X.functionField)
  isTranslation : ∀ γ l, (cell γ).IsTranslation (coordIdx γ l) (α γ l)
  /-- The genuine translations. -/
  genuine : ∀ γ, Dir γ → Prop
  /-- The constant `D`. -/
  D : ℝ
  one_le_D : 1 ≤ D
  /-- The radius `m`. -/
  m : ℝ
  m_pos : 0 < m
  m_mul_lt_one : m * D ^ 3 < 1
  witness : ∀ γ, ∃ l, genuine γ l ∧ (C.gaussExtOf w ρ hρ).toBethPoint.MovesAt (α γ l) m

attribute [instance] DirectionData.fintypeCell DirectionData.fintypeDir

end LinkFrame.CubeFrame

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCells
import Singularity.Frames.CubeCentreContinuity
import Singularity.Frames.CubeClosurePiecesStable
import Singularity.Frames.ClassPartStable
import Singularity.Frames.SelfCube
import Singularity.Frames.StableIntegralClosurePow
import Singularity.Statements.PropertyR

/-!
# Cube models and the cube conclusion

This file is part of item PC.9 of Statement P on issue #1432 (Volume 10, Definitions 14.4 and 14.13). Let `C` be a cube frame of `A` for a finite set `S` of patching variables, `w` a point of the link of `A`, and `CD` cell data of `C` at `w` (`CubeFrame.CellData`).

* The closure pieces `K_d` of `CD`: the coefficient ideals `(\overline{Ξ₁ (∏_v t_v)^n} : t^d) ∩ 𝒪_X` on `A`, one for each exponent `d`. They are stable when `Ξ₁ (∏_v t_v)^n` is stable and `A` has the chain conditions (`CellData.isStable_piece`).
* `CubeFrame.IsCubeModel CD J₀ C' ρ' hρ' I` (Definition 14.13). Here `C'` is a cube frame of `A` for the new variables `S'` only, and `η' = C'.gaussExtOf w ρ'` is the Gauss extension of `w` with log radii `ρ'`. The ideal `I` is a cube model at `η'` when:
  * `I` is stable, and the centre `z` of `η'` on the normalized blowup along `I` is log regular for the boundary `π ∏ u`;
  * `J₀` and every piece `K_d` are principal at `z`;
  * the copies `cp γ` of the variables of `C` have log radii `r_γ`, the directions `ℓ γ` avoid the copies, and a visible witness direction `l₁` satisfies `D c_{ℓ l₁} ≤ 1` and `D² c_{ℓ l₁} ≤ c_{ℓ l'}` for every `l' ∉ F`, where `c = exp ρ'`;
  * the given `k`-linear coordinate translations `α_{γ,l}` have the following property. For every `κ_γ` sending `t_b` to `u_{cp γ b}` and every extension `α_U` of `κ_γ* α_{γ,l}` fixing the other `u`, the rescaled flow `α_U(u_{ℓ γ l} X)` preserves `𝒪_z` and maps the boundary sections of `p = ϖ ∏ u` to unit multiples. It also moves `𝒪_z` visibly when `l ∈ F`;
  * the chain of `C'` preserves `κ_γ(K_C)`.
* `CubeFrame.IsCubeConclusion p C w Q Ξ J` (Definition 14.4, in the shape of `ChartsOverBoxesAtDepth`), with log radii `c_u ∈ (-N_u, 0)` for the auxiliary variables `u ∈ U`. It replaces the radius form `|u|_z = c_u ∈ (e^(-N_u), 1)`. On every cube frame `C'` for `S ∪ U` over `C`, there is a stable `W` that controls the pullback of `J` at every point of the cube link over the level fibre of `w` with `ℓ_U = c` and `ℓ_S ∈ (-1, 0)^S`. When moreover `ℓ_S ∈ Q`, `W` is in the stable chart relation with the pullback of `Ξ`.

## Main definitions

* `Singularity.LinkFrame.CubeFrame.CellData.piece`: the closure piece `K_d`.
* `Singularity.LinkFrame.CubeFrame.IsCubeModel`: Definition 14.13.
* `Singularity.LinkFrame.CubeFrame.IsCubeConclusion`: Definition 14.4.

## Main results

* `Singularity.LinkFrame.CubeFrame.CellData.isStable_piece`: the closure pieces are stable.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}
  {C : A.CubeFrame S} {w : A.Link} {Q : Set (Patching.Var → ℝ)} {Ξ : C.frame.X.IdealSheafData}

/-- The integral closure `\overline{Ξ₁ (∏_v t_v)^n}` of the cell data `CD`. -/
noncomputable def CellData.closure (CD : C.CellData w Q Ξ) : C.frame.X.IdealSheafData :=
  integralClosurePowSheaf
    (CD.Ξ₁ * Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v}) ^ CD.n) 1

/-- The closure piece `K_d = (\overline{Ξ₁ (∏_v t_v)^n} : t^d) ∩ 𝒪_X` of the cell data `CD`, an ideal of `A`. -/
noncomputable def CellData.piece (CD : C.CellData w Q Ξ) (d : S → ℕ) : A.X.IdealSheafData :=
  coeffIdeal C.proj (C.coordMonomial d) CD.closure 1

/-- **The closure pieces are stable** (item PC.9). If `A` has the chain conditions and `Ξ₁ (∏_v t_v)^n` is stable, every piece `K_d` is stable on `A`. The closure is stable (`isStable_integralClosurePowSheaf`) and integrally closed at every point, and `C` restricts to the cube frame of `A` for no variables along its projection (`restricts_selfCube`). -/
theorem CellData.isStable_piece (hA : A.ChainConditions) (CD : C.CellData w Q Ξ)
    (hΞ : C.frame.IsStable
      (CD.Ξ₁ * Scheme.IdealSheafData.ofIdealTop (Ideal.span {∏ v, C.coord v}) ^ CD.n))
    (d : S → ℕ) : A.IsStable (CD.piece d) :=
  (restricts_selfCube C).isStable_coeffIdeal_coordMonomial hA (fun _ hv => by simp at hv)
    (isStable_integralClosurePowSheaf hΞ 1)
    (fun _ _ hf => mem_stalkIdeal_integralClosurePowSheaf_of_isIntegralOverIdeal _ 1 _ hf) 1

/-- **Cube model** (Definition 14.13). The stable ideal `I` of the cube frame `C'` of `A` for the new variables `S'` is a cube model at the Gauss extension `η' = C'.gaussExtOf w ρ'` for the cell data `CD` and the ideal `J₀` of `A`. There are a point `y` of a normalized blowup `f` along `I`, the centre of the lift of `η'`, with ring `𝒪_z` in `K'`, and a boundary section `ϖ` of `A` at the centre of `w`, with `p = ϖ ∏_{v ∈ S'} u_v`, such that:
* `𝒪_z` is log regular for the boundary of `C'`, and `J₀` and every piece `K_d`, `d ∈ CD.Jset`, are principal at `y`;
* the copies `cp γ` are injective with `ρ'(cp γ b) = r_{γ,b}`, the directions `ℓ γ l` avoid the copies, and some `l₁` in the visible set `F` is the direction of a translation that moves `ζ_γ` at radius `m`, with `D c_{ℓ l₁} ≤ 1` and `D² c_{ℓ l₁} ≤ c_{ℓ l'}` for `l' ∉ F`, where `c = exp ρ'`;
* the coordinate translations `α_{γ,l}` of `σ_γ` fix `k`;
* for every `κ_γ : K_C → K'` over `A` with `t_b ↦ u_{cp γ b}`, the chain of `C'` preserves `κ_γ(K_C)`, and for every `α_U` with `α_U ∘ κ_γ = κ_γ α_{γ,l}` fixing `u_v` off the copies, the rescaled flow `β = α_U(u_{ℓ γ l} X)` preserves `𝒪_z` and maps each boundary section `b` of `p` to `b U` with `U ∈ 𝒪_z⟦X⟧` and `U(0) = 1`; if `(γ, l) ∈ F`, `β` moves `𝒪_z` visibly relative to the boundary sections of `p`.

Inhabitant (any field `k`). Let `A` be `(𝔸²_{x,y}, V(x))` with `S = ∅`, `w` the monomial point `|x| = e^(-1)`, `|y| = 0.1`, `Ξ = Ξ₁ = J₀ = (x)`, one cell with the chart `(x, y)` (`x` monomial), `D = 1`, `m = 0.5`. Take `S' = {a}` with `N_a = 3`, `ρ'_a = log 0.1`, `I = (x)(x)(y, u_a)`, `ϖ = x`, `ℓ = a`, `F = {y}`, and `α` the `k`-linear translations `y ↦ y + X` and `x ↦ x + xX`. The centre is `𝒪_z = k[x, u_a, y'']_(x, u_a)` with `y'' = y / u_a`, regular with boundary `x u_a`, and the rescaled flows are `y'' ↦ y'' + X` (visible: the coefficient of `X` is `1`) and `x ↦ x (1 + u_a X)`. -/
def IsCubeModel (CD : C.CellData w Q Ξ) (J₀ : A.X.IdealSheafData) {S' : Finset Patching.Var}
    (C' : A.CubeFrame S') (ρ' : Patching.Var → ℝ) (hρ' : ∀ v ∈ S', -v.bound ≤ ρ' v ∧ ρ' v < 0)
    (I : C'.frame.X.IdealSheafData) : Prop :=
  ∃ (hI : C'.frame.IsStable I) (Y : Scheme.{u}) (_ : IsIntegral Y) (f : Y ⟶ C'.frame.X)
    (hf : IsNormalizedBlowup f I) (y : Y) (ϖ : A.X.presheaf.stalk w.centre)
    (cp : CD.Cell → S → S') (ℓ : ∀ γ, Fin (CD.chart γ).d → S')
    (F : Set (Σ γ, Fin (CD.chart γ).d))
    (α : ∀ γ, Fin (CD.chart γ).d →
      (C.frame.X.functionField →+* PowerSeries C.frame.X.functionField)),
    let Oz := (stalkRing y).map (blowupFieldEquiv hI hf).symm.toRingHom
    let p := C'.ι (algebraMap (A.X.presheaf.stalk w.centre) A.X.functionField ϖ) *
      ∏ v, C'.coordFn v
    (C'.gaussExtOf w ρ' hρ').toBethPoint.IsCentredOn Oz ∧
    (LinkPoint.lift (C'.frame.isModel_of_isStable hI hf) (C'.gaussExtOf w ρ' hρ')).centre = y ∧
    (Ideal.span {ϖ}).radical = (stalkIdeal A.boundary w.centre).radical ∧
    IsLogRegular (Y.presheaf.stalk y) (pullbackIdealAt f C'.cubeBoundary y) ∧
    Submodule.IsPrincipal (pullbackIdealAt (f ≫ C'.proj) J₀ y) ∧
    (∀ d ∈ CD.Jset, Submodule.IsPrincipal (pullbackIdealAt (f ≫ C'.proj) (CD.piece d) y)) ∧
    (∀ γ, Function.Injective (cp γ)) ∧ (∀ γ b, ρ' (cp γ b) = CD.r γ b) ∧
    (∀ γ l, ℓ γ l ∉ Set.range (cp γ)) ∧
    (∀ γ, ∃ l₁, (⟨γ, l₁⟩ : Σ γ, Fin (CD.chart γ).d) ∈ F ∧
      (∃ β, (CD.chart γ).IsTranslation l₁ β ∧
        (C.gaussExtOf w (CD.r γ) (CD.r_bound γ)).toBethPoint.MovesAt β CD.m) ∧
      CD.D * Real.exp (ρ' (ℓ γ l₁)) ≤ 1 ∧
      ∀ l' ∉ F, CD.D ^ 2 * Real.exp (ρ' (ℓ γ l₁)) ≤ Real.exp (ρ' (ℓ l'.1 l'.2))) ∧
    (∀ γ l, (CD.chart γ).IsTranslation l (α γ l)) ∧
    (∀ γ l (a : k), α γ l (toFunctionField C.frame.toBase a) =
      PowerSeries.C (toFunctionField C.frame.toBase a)) ∧
    ∀ γ (κ : C.frame.X.functionField →+* C'.frame.X.functionField),
      κ.comp C.ι = C'.ι → (∀ b, κ (C.coordFn b) = C'.coordFn (cp γ b)) →
      (∀ i g e, PowerSeries.coeff e (C'.frame.flow i (κ g)) ∈ Set.range κ) ∧
      ∀ l (αU : C'.frame.X.functionField →+* PowerSeries C'.frame.X.functionField),
        (∀ g, αU (κ g) = PowerSeries.map κ (α γ l g)) →
        (∀ v, v ∉ Set.range (cp γ) → αU (C'.coordFn v) = PowerSeries.C (C'.coordFn v)) →
        let β := (PowerSeries.rescale (C'.coordFn (ℓ γ l))).comp αU
        PreservesRing β Oz.toSubring ∧
        (∀ b, Hartogs.IsBoundarySection Oz.toSubring p b →
          ∃ U : PowerSeries C'.frame.X.functionField,
            (∀ e, PowerSeries.coeff e U ∈ Oz.toSubring) ∧ PowerSeries.coeff 0 U = 1 ∧
              β b = PowerSeries.C b * U) ∧
        ((⟨γ, l⟩ : Σ γ, Fin (CD.chart γ).d) ∈ F →
          MovesVisiblyIn β Oz.toSubring {b | Hartogs.IsBoundarySection Oz.toSubring p b})

/-- **Cube conclusion** (Definition 14.4). There are a finite set `U` of auxiliary variables disjoint from `S` and log radii `c_u ∈ (-N_u, 0)`, with the following property. For every cube frame `C'` for `S ∪ U` restricting to `C` along `q`, there are a stable ideal `W` of `C'` and the pullbacks `Ξ'` of `Ξ` along `q` and `J'` of `J` along the projection. At every point `z` of the cube link of `C'` over the level fibre of `w`, with `ℓ_u(z) = c_u` for `u ∈ U` and `ℓ_v(z) ∈ (-1, 0)` for `v ∈ S`, `W` controls `J'`. If moreover `ℓ_S(z)` agrees on `S` with a point of `Q`, then `Ξ'` and `W` are in the stable chart relation. This log form replaces the radius form `|u|_z = c_u ∈ (e^(-N_u), 1)`.

Inhabitant. Let `A` be `(𝔸²_{x,y}, V(x))` with the `y`-translation of radius `e^(-1)`, `S = ∅`, `w` the monomial point `|x| = e^(-1)`, `|y| = 0.1`, and `Ξ = J = (x)`. Take `U = {a}` with `N_a = 1`, `c_a = -1/2` and `W = (x)`, which the flow fixes. For every `z` over the level fibre, the centre on `X × 𝔸¹` is the origin, which is log regular for `x u_a`. `J'` is principal there, and the Taylor coefficients of `x g` are bounded by `|x|`, so `W` controls `J'`. -/
def IsCubeConclusion (p : ℕ) (C : A.CubeFrame S) (w : A.Link) (Q : Set (Patching.Var → ℝ))
    (Ξ : C.frame.X.IdealSheafData) (J : A.X.IdealSheafData) : Prop :=
  ∃ (U : Finset Patching.Var) (c : Patching.Var → ℝ), Disjoint S U ∧ (∀ u ∈ U, u.IsAux) ∧
    (∀ u ∈ U, -u.bound < c u ∧ c u < 0) ∧
    ∀ (C' : A.CubeFrame (S ∪ U)) (q : C'.frame.X ⟶ C.frame.X), C'.Restricts C q →
      ∃ Ξ' J' W : C'.frame.X.IdealSheafData, C'.frame.IsStable W ∧
        (∀ z, stalkIdeal Ξ' z = pullbackIdealAt q Ξ z) ∧
        (∀ z, stalkIdeal J' z = pullbackIdealAt C'.proj J z) ∧
        ∀ z ∈ C'.cubeLink, C'.IsOver (A.levelFibre w) z → (∀ u ∈ U, C'.logCoordOf u z = c u) →
          (∀ v ∈ S, C'.logCoordOf v z ∈ Set.Ioo (-1) 0) →
          C'.ControlsAt p W J' z ∧
            ((∃ r ∈ Q, ∀ v ∈ S, C'.logCoordOf v z = r v) → C'.StableChartRel p Ξ' W z)

end LinkFrame.CubeFrame

end Singularity

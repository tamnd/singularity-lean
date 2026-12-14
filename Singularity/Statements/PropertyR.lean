/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Codim
import Singularity.Statements.CubeFrame
import Singularity.Statements.Flow
import Singularity.Statements.LinkInputs

/-!
# Property (R) at a point

This file states property (R) at a valuative point of the link of a frame (Definition 8.4.1), and the three parts of Question 8.4.3, which ask whether Statements M, F and C give clauses (R1), (R2) and (R3). The book treats Question 8.4.3 as open.

## Main definitions

* `LinkFrame.CubeFrame.logCoordOf C v z`: the coordinate `ℓ_v(z)` of a point of the link of a cube frame, and `0` if `v` is not a variable of the frame.
* `LinkFrame.CubeFrame.cubeCoords C i z`: the vector `(ℓ_l(z))_{l < i}` of the first `i` cube coordinates.
* `LinkFrame.CubeFrame.IsOver C s z`: the point `z` of the link of the cube frame lies over a point of the set `s` of the link of `A`.
* `LinkFrame.IsChainExtension A w θ Λ`: the flow `θ` of radius `Λ` can extend the chain of `A` near `w`.
* `LinkFrame.ChartNearFibreAt p A w`: clause (R1) of property (R) at `w`.
* `LinkFrame.ChartsOverBoxesAtDepth p A w i`: clause (R2) of property (R) at `w` for `i` cube variables.
* `LinkFrame.ChartsOverBoxesAt p A w`: clause (R2) of property (R) at `w`.
* `LinkFrame.NewFlowAt p A w`: clause (R3) of property (R) at `w`.
* `LinkFrame.HasPropertyRAt p A w`: the frame `A` has property (R) at `w`.
* `PropertyRAtInDim p n k`: every link frame over `k` of effective dimension at most `n` has property (R) at every valuative point of its link.
* `ChartNearFibreOfLinkInputsOver p n k`, `ChartsOverBoxesOfLinkInputsOver p n k`, `NewFlowOfLinkInputsOver p n k`: parts (a), (b) and (c) of Question 8.4.3 for `k` and `n`.
* `ChartNearFibreOfLinkInputsFFiniteInDim p n`, `ChartsOverBoxesOfLinkInputsFFiniteInDim p n`, `NewFlowOfLinkInputsFFiniteInDim p n`: parts (a), (b) and (c) of Question 8.4.3 for every F-finite field of characteristic `p`.

## The choices

The three clauses are stated as in the book. Control `I ▷_w J` on the link of `A` is `ControlsAt` with the boundary of the frame, and control `I ▷_z J` on a cube frame `A_S` is `LinkFrame.CubeFrame.ControlsAt`, which measures it against the boundary `π_S = π ∏_{v ∈ S} t_v` at the rescaled point `ẑ` (the convention of Section 11.3). The level fibre is `LinkFrame.levelFibre`, and the stable chart relation is `LinkFrame.CubeFrame.StableChartRel` (Definition 11.1.8), stated as a Taylor radius relation: on the link, the radius up to which the Taylor coefficients of `W` on the blowup of `Ξ` stay below `|W|` is an `N`-th root of a ratio of two monomials of a chart on the blowup of `W`.

Clause (R2) speaks of the cube frames `A_{[i]}` and `A_{[i] ∪ U}`. A cube frame is data that is unique up to isomorphism (see `Singularity.Statements.CubeFrame`). The clause takes any cube frame `C` for `[i]` and the stable ideal `Ξ` on it, and asks for a cube frame `C'` for `[i] ∪ U` with a map `q` to `C` that commutes with the projections and the coordinates. The restriction `Ξ|` of `Ξ` is the pullback of `Ξ` along `q`, and the ideal `J` of `A` is read on `C` and on `C'` as its pullbacks `J₀` and `J'` along the projections. All three are stated on stalks. A point of the link of `C` lies over `Fib(w)` if it lies over a point of `Fib(w)` for the projection.

The hypothesis of (R2) asks that each point of `L_{[i]}` over `Fib(w)` with `(ℓ_l(z))_{l < i} ∈ Q` has a neighbourhood in the link of `C` that lies in `L_{[i]}` and on which `Ξ` controls `J₀`. As in the book, the interior is taken in the link of `C`. It does not ask only that these points lie in the interior of the good locus of `Ξ`. With that weaker hypothesis (R2) fails for the trivial frame of `(𝔸², V(x))` with `J = (x, y)` and `Ξ = 𝒪`.

Clause (R3) asks for an approximate additive flow `θ` at a valuation `v` equivalent to `w`. The book asks that `θ` is compatible with `π` and normalized by the flows of the chain. The sources do not define normalization, and `LinkFrame` does not state it either, so it is left out. Compatibility with `π` and with the torus is `IsChainExtension`: `θ` maps `K_ℓ` into `K_{ℓ + m χ}` in degree `m` for a character `χ`, and `|θ_m(g)|_w Λ^m ≤ |π|_w` for the germs `g` of `π` at the centre of `w`. It is stated at `w` only, because `θ` is given at a valuation and not on `X`. The book asks that the orbit field of the centre of `w` for the longer chain has larger transcendence degree; Definition 11.1.10 makes this number precise as the orbit rank `ω_c`, so the orbit rank at the centre of `w` for the chain followed by `θ` must be larger than for the chain. The characteristic of `K` is `p` because `K` contains `k`, so `IsApproximateAdditiveFlow` is stated under the hypothesis `ExpChar K p`.

Question 8.4.3 assumes Statements M, F and C for transcendence degree at most `n` over `k`, and asks one part for each clause: part (a) for (R1), part (b) for (R2) and part (c) for (R3). A positive answer to the question is a positive answer to all three parts. Each part is stated for one field `k`, with `LinkInputsOver p k n`, the three statements over `k`, as in the book. The forms over F-finite fields ask the part for each F-finite field of characteristic `p`.
-/

open AlgebraicGeometry CategoryTheory NNReal PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

namespace CubeFrame

variable {A : LinkFrame.{u} k} {S : Finset Patching.Var}

open Classical in
/-- The coordinate `ℓ_v(z) = log |t_v|_z` of a point of the link of a cube frame, and `0` if `v` is not a variable of the frame. -/
noncomputable def logCoordOf (C : A.CubeFrame S) (v : Patching.Var) (z : C.frame.Link) : ℝ :=
  if h : v ∈ S then C.logCoord ⟨v, h⟩ z else 0

/-- The first `i` cube coordinates `(ℓ_l(z))_{l < i}` of a point of the link of a cube frame. -/
noncomputable def cubeCoords (C : A.CubeFrame S) (i : ℕ) (z : C.frame.Link) : Fin i → ℝ :=
  fun l => C.logCoordOf (Patching.Var.cube l) z

/-- The point `z` of the link of the cube frame `C` lies over a point of the set `s` of the link of `A`, for the projection. -/
def IsOver (C : A.CubeFrame S) (s : Set A.Link) (z : C.frame.Link) : Prop :=
  ∃ w ∈ s, z.LiesOver C.proj w.toBethPoint

end CubeFrame

variable (A : LinkFrame.{u} k)

/-- The flow `θ : K → K⟦T⟧` of radius `Λ` can extend the chain of `A` near the point `w`: `θ` is equivariant for the torus up to a character `χ`, mapping `K_ℓ` into `K_{ℓ + m χ}` in degree `m`, and it is compatible with the boundary at `w`: `|θ_m(g)|_w Λ^m ≤ |π|_w` for every germ `g` of `π` at the centre of `w` and every `m ≥ 1`. -/
def IsChainExtension (w : A.Link) (θ : A.X.functionField →+* PowerSeries A.X.functionField)
    (Λ : ℝ≥0) : Prop :=
  (∃ χ : Fin A.rank → ℤ, ∀ ℓ g (m : ℕ), g ∈ A.weight ℓ →
    coeff m (θ g) ∈ A.weight (ℓ + (m : ℤ) • χ)) ∧
  ∀ g ∈ stalkIdeal A.boundary w.centre, ∀ m : ℕ, 0 < m →
    w.NormLE (coeff m (θ (algebraMap _ _ g))) (w.idealNorm A.boundary / (Λ : ℝ) ^ m)

/-- Clause (R1) of property (R) at the point `w` (Definition 8.4.1): a chart near the level fibre. For every stable ideal `J` there are a stable ideal `I` and an open set `N ⊇ Fib(w)` such that `I ▷_{w'} J` for every `w' ∈ N`. -/
def ChartNearFibreAt (p : ℕ) (w : A.Link) : Prop :=
  ∀ J : A.X.IdealSheafData, A.IsStable J →
    ∃ I : A.X.IdealSheafData, A.IsStable I ∧ ∃ N : Set A.Link, IsOpen N ∧ A.levelFibre w ⊆ N ∧
      ∀ w' ∈ N, ControlsAt p A.boundary I J w'.toBethPoint

/-- Clause (R2) of property (R) at the point `w` (Definition 8.4.1) for `i` cube variables. Let `Q ⊆ (-1, 0)^i` be compact and nonempty, `B` a box, `C` a cube frame for `[i]`, `Ξ` a stable ideal of `C` and `J` a stable ideal of `A`, read on `C` as its pullback `J₀` along the projection. Assume that every point `z ∈ L_{[i]}` over `Fib(w)` with `(ℓ_l(z))_{l < i} ∈ Q` lies in the interior, taken in the link of `C`, of the set of points of `L_{[i]}` at which `Ξ` controls `J₀`. Then there are a finite set `U` of auxiliary variables, values `c_u ∈ (-N_u, 0)`, a cube frame `C'` for `[i] ∪ U` over `C`, and a stable ideal `W` of `C'`, such that every point `z ∈ L_{[i] ∪ U}` over `Fib(w)` with `ℓ_U(z) = c` and `(ℓ_l(z))_{l < i} ∈ B` has `W ▷_z J`, and `ρ(Ξ|, W; z)` if moreover `(ℓ_l(z))_{l < i} ∈ Q`. Control on the cube frames is `LinkFrame.CubeFrame.ControlsAt`: the boundary is `π ∏ t_v` and the point is rescaled. -/
def ChartsOverBoxesAtDepth (p : ℕ) (w : A.Link) (i : ℕ) : Prop :=
  ∀ (Q : Set (Fin i → ℝ)) (B : Patching.Box)
    (C : A.CubeFrame (Patching.cubeVars i)) (Ξ : C.frame.X.IdealSheafData)
    (J : A.X.IdealSheafData) (J₀ : C.frame.X.IdealSheafData),
    IsCompact Q → Q.Nonempty → (∀ r ∈ Q, ∀ l, -1 < r l ∧ r l < 0) → C.frame.IsStable Ξ →
    A.IsStable J → (∀ z, stalkIdeal J₀ z = pullbackIdealAt C.proj J z) →
    (∀ z ∈ C.cubeLink, C.IsOver (A.levelFibre w) z → C.cubeCoords i z ∈ Q →
      z ∈ interior {z' | z' ∈ C.cubeLink ∧ C.ControlsAt p Ξ J₀ z'}) →
    ∃ (U : Finset Patching.Var) (c : Patching.Var → ℝ)
      (C' : A.CubeFrame (Patching.cubeVars i ∪ U)) (q : C'.frame.X ⟶ C.frame.X),
      (∀ u ∈ U, u.IsAux) ∧ (∀ u ∈ U, -u.bound < c u ∧ c u < 0) ∧ C'.Restricts C q ∧
      ∃ Ξ' J' W : C'.frame.X.IdealSheafData, C'.frame.IsStable W ∧
        (∀ z, stalkIdeal Ξ' z = pullbackIdealAt q Ξ z) ∧
        (∀ z, stalkIdeal J' z = pullbackIdealAt C'.proj J z) ∧
        ∀ z ∈ C'.cubeLink, C'.IsOver (A.levelFibre w) z → (∀ u ∈ U, C'.logCoordOf u z = c u) →
          (∀ l < i, C'.logCoordOf (Patching.Var.cube l) z ∈ Set.Icc (B.lo l) (B.hi l)) →
          C'.ControlsAt p W J' z ∧ (C'.cubeCoords i z ∈ Q → C'.StableChartRel p Ξ' W z)

/-- Clause (R2) of property (R) at the point `w` (Definition 8.4.1): charts over boxes on cube frames, for every number `i` of cube variables (`ChartsOverBoxesAtDepth`). -/
def ChartsOverBoxesAt (p : ℕ) (w : A.Link) : Prop :=
  ∀ i, A.ChartsOverBoxesAtDepth p w i

/-- Clause (R3) of property (R) at the point `w` (Definition 8.4.1): a new flow. If the codimension at `w` is positive, there is an approximate additive flow `θ` at a valuation equivalent to `w` that can extend the chain, and that raises the orbit rank at the centre of `w`. -/
def NewFlowAt (p : ℕ) (w : A.Link) : Prop :=
  0 < A.codim w.centre →
    ∃ (v : Valuation A.X.functionField ℝ≥0)
      (θ : A.X.functionField →+* PowerSeries A.X.functionField) (Λ : ℝ≥0),
      w.IsEquivalentValuation v ∧ (∃ _ : ExpChar A.X.functionField p,
        IsApproximateAdditiveFlow p v θ Λ) ∧ A.IsChainExtension w θ Λ ∧
      A.orbitRank A.flow w.centre < A.orbitRank (Fin.snoc (α := fun _ => _) A.flow θ) w.centre

/-- The frame `A` has property (R) at the point `w` of its link (Definition 8.4.1). The book asks it at valuative points.

* (R1) A chart near the level fibre: `ChartNearFibreAt`.
* (R2) Charts over boxes on cube frames: `ChartsOverBoxesAt`.
* (R3) A new flow when the codimension is positive: `NewFlowAt`. -/
structure HasPropertyRAt (p : ℕ) (w : A.Link) : Prop where
  chartNearFibre : A.ChartNearFibreAt p w
  chartsOverBoxes : A.ChartsOverBoxesAt p w
  newFlow : A.NewFlowAt p w

end LinkFrame

/-- Every link frame over `k` of effective dimension at most `n` has property (R) at every valuative point of its link. This is the hypothesis of Theorems 8.5.1 and 11.2.4. -/
def PropertyRAtInDim (p n : ℕ) (k : Type u) [Field k] : Prop :=
  ∀ A : LinkFrame.{u} k, A.n ≤ n → ∀ w : A.Link, w.IsValuative → A.HasPropertyRAt p w

/-- Part (a) of Question 8.4.3 for `k` and `n`, open in the book. If Statements `M_n(k)`, `F_n(k)` and `C_n(k)` hold, then every link frame over `k` of effective dimension at most `n` satisfies clause (R1) at every valuative point of its link. -/
def ChartNearFibreOfLinkInputsOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Prop :=
  LinkInputsOver p k n →
    ∀ A : LinkFrame.{u} k, A.n ≤ n → ∀ w : A.Link, w.IsValuative → A.ChartNearFibreAt p w

/-- Part (b) of Question 8.4.3 for `k` and `n`, open in the book. If Statements `M_n(k)`, `F_n(k)` and `C_n(k)` hold, then every link frame over `k` of effective dimension at most `n` satisfies clause (R2) at every valuative point of its link. -/
def ChartsOverBoxesOfLinkInputsOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Prop :=
  LinkInputsOver p k n →
    ∀ A : LinkFrame.{u} k, A.n ≤ n → ∀ w : A.Link, w.IsValuative → A.ChartsOverBoxesAt p w

/-- Part (c) of Question 8.4.3 for `k` and `n`, open in the book. If Statements `M_n(k)`, `F_n(k)` and `C_n(k)` hold, then every link frame over `k` of effective dimension at most `n` satisfies clause (R3) at every valuative point of its link. -/
def NewFlowOfLinkInputsOver (p n : ℕ) [Fact p.Prime] (k : Type u) [Field k] : Prop :=
  LinkInputsOver p k n →
    ∀ A : LinkFrame.{u} k, A.n ≤ n → ∀ w : A.Link, w.IsValuative → A.NewFlowAt p w

/-- Part (a) of Question 8.4.3 over F-finite fields: part (a) for every F-finite field `k` of characteristic `p` and `n`. -/
def ChartNearFibreOfLinkInputsFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → ChartNearFibreOfLinkInputsOver p n k

/-- Part (b) of Question 8.4.3 over F-finite fields: part (b) for every F-finite field `k` of characteristic `p` and `n`. -/
def ChartsOverBoxesOfLinkInputsFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → ChartsOverBoxesOfLinkInputsOver p n k

/-- Part (c) of Question 8.4.3 over F-finite fields: part (c) for every F-finite field `k` of characteristic `p` and `n`. -/
def NewFlowOfLinkInputsFFiniteInDim (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p → NewFlowOfLinkInputsOver p n k

end Singularity

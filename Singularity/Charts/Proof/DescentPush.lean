/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ConfigurationLater
import Singularity.Charts.Proof.PushGaussLater

/-!
# The push read by the descent chart

The descent chart of a push (step S11 of the corank step) reads a view `P` of a push over a
tower record `R` through more conditions than `Charts.Descent.PushView.IsPush`, and it reads
later Gauss variables `b` over the push together with a chart `R₁` of their image.

* `Charts.Descent.PushView.IsPushPt`: a push point on the product chart of `C₂`, stated for any
  view. `Charts.Configuration.hasPushPoint_iff` says that the push point of a configuration is
  this one.
* `Charts.Descent.PushView.IsDescentPush`: the conditions of `IsPush`, a centred push point that
  also carries the backward families, the backward letter flow on `C₁`, `gΘ` fixing `(a, c)`, a
  torus flow along `u`, `Q(K)(u)` full with `(a, c)` Gauss of radius `1` over it, and `Θi`
  inverse to `Θ`.
* `Charts.Configuration.PushData.IsPush.isDescentPush`: a push of a configuration is a descent
  push once the centred push point, the backward letter flow, the torus flow and the inverse
  action are given.
* `Charts.Descent.LaterGauss`, `Charts.Descent.LaterGauss.IsLater`: later Gauss variables `b` of
  radii `rb`, the extension `Qb` of `Q` to `K(u)(b)` and a monomial chart `R₁` of its image.
* `Charts.Descent.LaterGauss.IsOver`, `Charts.Descent.LaterGauss.HasBallLifting`: a point of
  `R₁` over a point of `C₁`, and the lifting of close points into a unit ball.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by
Bhargav Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

namespace Descent

open Tower Letter

variable {p : ℕ} {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
  {a : Fin N → HahnSeries ℝ κ} {n : ℕ}
  {FF : Fin n → Bridge.IsometricFamily K a} {nA : ℕ} {ℓA : Fin nA → HenselianPointAction K 1}
  {R : TowerData p K a FF ℓA}

namespace PushView

variable (P : PushView R)

/-- `Q₂` is a push point of `P` on `C₂`: it is `QK` on the ring of `C₂`, fixes `a`, and the
forward family `g₁ t ∘ QK` on the ring of `C₁` is `Q₂` (extended to `H(C₂, a)`) after `FF t`. -/
def IsPushPt (Q₂ : ChartPt R.C₂ a) : Prop :=
  (∀ f : chartSub K R.C₂, Q₂ (chartPtIncl K R.C₂ a f) = P.QK (f : K)) ∧
    (∀ j (x : (productChart R.C₂ a).ring), (x : Ω) = a j → Q₂ x = a j) ∧
    ∀ t (f : chartSub K R.C₁) (f' : chartHenselSubring R.C₂ a),
      (f' : Ω) = (FF t).flow true ((f : K) : Ω) → P.g₁ t (P.QK (f : K)) = extendToHensel Q₂ f'

/-- The parameter `s' / u` of the push. -/
def pushParam : Fin R.e → Ω := fun i => P.s' i / P.u

/-- **The push conditions the descent chart reads.** Those of `IsPush`, plus: a centred push
point whose backward families also factor through it; the backward letter flow on `C₁` is the
lift `T₂ false`; `gΘ` fixes `(a, c)`; a torus flow along `u`; `Q(K)(u)` is full with
`(a, c)` Gauss of radius `1` over it; and the action `Θi` of the tower inverts `Θ`. -/
structure IsDescentPush : Prop extends P.IsPush where
  pushPt : ∃ Q₂ : ChartPt R.C₂ a, IsCentredPt (ptTuple R.mono.2.1.toIsRegularLocalChart a) Q₂ ∧
    P.IsPushPt Q₂ ∧ ∀ t (f : chartSub K R.C₁) (f' : chartHenselSubring R.C₂ a),
      (f' : Ω) = (FF t).flow false ((f : K) : Ω) →
        (P.g₁ t).symm (P.QK (f : K)) = extendToHensel Q₂ f'
  gΘ_symm : ∀ f : chartSub K R.C₁, P.gΘ.symm (P.QK (f : K)) =
    R.T₂ false (extendPt (restrictPt P.QK R.C₂)
      fun i => restrictPt P.QK R.C₂ R.ν₂ * (P.c i / P.u)) f
  gΘ_fix : ∀ i, P.gΘ (Fin.append a P.c i) = Fin.append a P.c i
  torus : ∃ g : Ω ≃+* Ω, IsIsometric g ∧ (∀ f ∈ P.field, g f = f) ∧
    (∀ i, g (Fin.append a P.c i) = Fin.append a P.c i) ∧
    ∃ l, g P.u = P.u * (1 + Fin.append a P.c l)
  full : IsFull (adjoinTuple P.field ![P.u])
  gauss₁ : IsGaussTuple (adjoinTuple P.field ![P.u]) (Fin.append a P.c) fun _ => 1
  inv : IsInverseAction R.Θ R.Θi

end PushView

/-- The push point of a configuration is the push point of its view. -/
theorem _root_.Singularity.Charts.Configuration.hasPushPoint_iff {X : Configuration k κ}
    {FF : Fin X.q → Bridge.IsometricFamily X.field X.a}
    {ℓA : Fin nA → HenselianPointAction X.field 1} {R : TowerData p X.field X.a FF ℓA}
    (V : PushView R) :
    X.HasPushPoint V ↔ ∃ Q₂, V.IsPushPt Q₂ := Iff.rfl

/-- A push of a configuration is a descent push, given a centred push point that also carries
the backward families, the backward letter flow on `C₁`, a torus flow along `u` and the
inverse action of the tower. -/
theorem _root_.Singularity.Charts.Configuration.PushData.IsPush.isDescentPush
    {X : Configuration k κ} {P : X.PushData} {G : (Ω ≃+* Ω) → Prop} (h : P.IsPush G)
    (ha : IsGaussTuple X.field X.a fun _ => 1)
    (hpt : ∃ Q₂, IsCentredPt (ptTuple P.R.mono.2.1.toIsRegularLocalChart X.a) Q₂ ∧
      P.V.IsPushPt Q₂ ∧ ∀ t (f : chartSub X.field P.R.C₁) (f' : chartHenselSubring P.R.C₂ X.a),
        (f' : Ω) = (P.FF t).flow false ((f : X.field) : Ω) →
          (P.V.g₁ t).symm (P.V.QK (f : X.field)) = extendToHensel Q₂ f')
    (hΘ : ∀ f : chartSub X.field P.R.C₁, P.V.gΘ.symm (P.V.QK (f : X.field)) =
      P.R.T₂ false (extendPt (restrictPt P.V.QK P.R.C₂)
        fun i => restrictPt P.V.QK P.R.C₂ P.R.ν₂ * (P.V.c i / P.V.u)) f)
    (hτ : ∃ g : Ω ≃+* Ω, IsIsometric g ∧ (∀ f ∈ P.V.field, g f = f) ∧
      (∀ i, g (Fin.append X.a P.V.c i) = Fin.append X.a P.V.c i) ∧
      ∃ l, g P.V.u = P.V.u * (1 + Fin.append X.a P.V.c l))
    (hinv : IsInverseAction P.R.Θ P.R.Θi) :
    P.V.IsDescentPush where
  toIsPush := h.view
  pushPt := hpt
  gΘ_symm := hΘ
  gΘ_fix := h.gΘ_fix
  torus := hτ
  full := P.laterField_eq h.view.isPushCoreView ▸ h.full
  gauss₁ := h.view.isPushCoreView.isGaussTuple_later_adjoin ha
  inv := hinv

/-- Later Gauss variables over a push: `b` of radii `rb`, the extension `Qb` of `Q` to
`K(u)(b)`, a model `A₁` of `C₁` and a chart `R₁` of the image of `Qb`. -/
structure LaterGauss (P : PushView R) where
  /-- The number of later Gauss variables. -/
  m : ℕ
  /-- The later Gauss variables. -/
  b : Fin m → Ω
  /-- Their radii. -/
  rb : Fin m → ℝ≥0
  /-- The extension of `Q` to `K(u)(b)`. -/
  Qb : adjoinTuple K (Fin.cons (α := fun _ => Ω) P.u b) →ₐ[k] Ω
  /-- An affine model of `K` with local ring the ring of `C₁`. -/
  A₁ : Subalgebra k Ω
  /-- The later chart. -/
  R₁ : Chart k κ

namespace LaterGauss

variable {P : PushView R} (G : LaterGauss P)

/-- The tuple `(u, b)`. -/
def ub : Fin (G.m + 1) → Ω := Fin.cons (α := fun _ => Ω) P.u G.b

/-- The conditions on later Gauss variables: `b` is Gauss over `K(a)(u, s', c) ⊔ Q(K(u))`, `Qb`
extends `Q` and fixes `b`, and `R₁` is a monomial chart of `Qb(K(u, b))` with monomial
denominators over the image of `A₁[u, b]`, in which `u`, `b` are monomials and which lies above
`C₃`. -/
structure IsLater : Prop where
  rb_mem : ∀ i, 0 < G.rb i ∧ G.rb i < 1
  gauss : IsGaussTuple (adjoinTuple (adjoinTuple K a) P.tuple ⊔ P.Q.fieldRange) G.b G.rb
  Qb_Q : ∀ (f : adjoinTuple K ![P.u]) (g : adjoinTuple K G.ub), (f : Ω) = g → G.Qb g = P.Q f
  Qb_b : ∀ i (g : adjoinTuple K G.ub), (g : Ω) = G.b i → G.Qb g = G.b i
  A₁_model : IsAffineModelIn K G.A₁ ∧ R.C₁.ring = localRing G.A₁
  chart : IsMonomialChart G.Qb.fieldRange G.R₁
  den : HasMonomialDenominators G.R₁
    (G.Qb '' {g | (g : Ω) ∈ G.A₁ ⊔ Algebra.adjoin k (Set.range G.ub)})
  mono : ∀ i, IsMonomial G.R₁ (G.ub i)
  above : ∀ g : adjoinTuple K G.ub, (g : Ω) ∈ R.C₃.ring →
    G.Qb g ∈ G.R₁.ring ∧ (absVal (g : Ω) < 1 → G.Qb g / ∏ i, G.R₁.z i ∈ G.R₁.ring) ∧
      (IsMonomial R.C₃ g → IsMonomial G.R₁ (G.Qb g))
  nu : ∀ g : adjoinTuple K G.ub, (g : Ω) = ((R.ν₃ : K) : Ω) / P.u →
    G.Qb g / ∏ i, G.R₁.z i ∈ G.R₁.ring

/-- `π` is a point of the product chart of `R₁` over the point `Q₀` of that of `C₁`. -/
def IsOver (π : ChartPt G.R₁ a) (Q₀ : ChartPt R.C₁ a) : Prop :=
  (∀ (g : adjoinTuple K G.ub) (f₀ : (productChart R.C₁ a).ring)
      (f₁ : (productChart G.R₁ a).ring), (g : Ω) ∈ R.C₁.ring → (g : Ω) = f₀ →
        (f₁ : Ω) = G.Qb g → Q₀ f₀ = π f₁) ∧
    ∀ i (f₀ : (productChart R.C₁ a).ring) (f₁ : (productChart G.R₁ a).ring),
      (f₀ : Ω) = a i → (f₁ : Ω) = a i → Q₀ f₀ = π f₁

/-- Ball lifting: a centred point `π` of the product chart of `R₁` over `Q₀` lifts, for every `Q₁`
close to `Q₀`, to a point `π'` over `Q₁` in the unit ball of `π` that keeps `u` and `b`. In the
unit ball `π'` moves every element by less than `1`, and each coordinate `z i` of `R₁` by less
than the value of `π` at it. -/
def HasBallLifting (hG : G.IsLater) : Prop :=
  ∀ (π : ChartPt G.R₁ a) (Q₀ Q₁ : ChartPt R.C₁ a),
    IsCentredPt (ptTuple hG.chart.toIsRegularLocalChart a) π → G.IsOver π Q₀ → R.Close Q₀ Q₁ →
      ∃ π' : ChartPt G.R₁ a, (∀ f, absVal (π' f - π f) < 1) ∧
        (∀ i (f : (productChart G.R₁ a).ring), (f : Ω) = G.R₁.z i →
          absVal (π' f - π f) < absVal (π f)) ∧ G.IsOver π' Q₁ ∧
        ∀ f : (productChart G.R₁ a).ring, (f : Ω) ∈ Set.range G.ub → π' f = π f

end LaterGauss

end Descent

end

end Singularity.Charts

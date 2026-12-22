/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.DescentPush
import Singularity.Charts.Proof.BallPoint

/-!
# The descent chart

Step S11 of the corank step builds, from later Gauss variables `(u, b)` over a push, a chart of
`K(u, b)` whose unit ball points match those of the later chart `R₁`. This file states what is
built and the objects the construction reads.

* `Charts.Descent.LaterGauss.DPt`: a descent point, a point of the product chart of `C₁` with
  values for `(u, b)`, and `Charts.Descent.LaterGauss.SameBall`, the unit balls of `R₁` on them.
* `Charts.Descent.LaterGauss.disc`, `Charts.Descent.LaterGauss.thetaDisc`: the disc of a point at
  a parameter, the backward letter move of the unit ball of its forward move.
* `Charts.Descent.LaterGauss.IsBallEq`: the disc of the identity at `s' / u` is cut out by the
  ball points of the Henselization of a chart.
* `Charts.Descent.LaterGauss.IsBallDynamics`, `Charts.Descent.LaterGauss.ThetaDiscFacts`: the
  unit ball dynamics of the descent points and the disc facts they give.
* `Charts.Descent.IsDescentChart`: the descent chart.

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

/-! ### Descent points and the ball equality -/

namespace LaterGauss

variable {P : PushView R} (G : LaterGauss P) (hG : G.IsLater)

/-- A descent point: a point of the product chart of `C₁` with values for `(u, b)`. -/
abbrev DPt := ChartPt R.C₁ a × (Fin (G.m + 1) → Ω)

/-- The identity descent point: the inclusion, with `(u, b)` itself. -/
def idPt : G.DPt := ((productChart R.C₁ a).ring.val, G.ub)

/-- The point `π` of the product chart of `R₁` lies over the descent point `D`. -/
def LiesOver (π : ChartPt G.R₁ a) (D : G.DPt) : Prop :=
  G.IsOver π D.1 ∧ ∀ i (f : (productChart G.R₁ a).ring), (f : Ω) = G.ub i → π f = D.2 i

/-- `π'` is in the unit ball of `π` for the coordinates of `R₁`. -/
def IsNear (π π' : ChartPt G.R₁ a) : Prop :=
  (∀ f, absVal (π' f - π f) < 1) ∧
    ∀ i (f : (productChart G.R₁ a).ring), (f : Ω) = G.R₁.z i → absVal (π' f - π f) < absVal (π f)

/-- Two descent points are in the same unit ball: equal, or under a centred point of `R₁` and
a point near it. -/
def SameBall (D D' : G.DPt) : Prop :=
  D = D' ∨ ∃ π π' : ChartPt G.R₁ a, IsCentredPt (ptTuple hG.chart.toIsRegularLocalChart a) π ∧
    G.LiesOver π D ∧ G.LiesOver π' D' ∧ G.IsNear π π'

/-- The letter move of a descent point, in the direction `b` at the parameter `s`. -/
def move (b : Bool) (s : Fin R.e → Ω) (D : G.DPt) : G.DPt := (R.mΘ b s D.1, D.2)

/-- The disc of `D₀` at `s`: the backward move of the unit ball of the forward move of `D₀`. -/
def disc (D₀ : G.DPt) (s : Fin R.e → Ω) : Set G.DPt :=
  G.move false s '' {D | G.SameBall hG (G.move true s D₀) D}

/-- The disc of the identity at parameter `s`. -/
def thetaDisc (s : Fin R.e → Ω) : Set G.DPt := G.disc hG G.idPt s

/-! ### The ball dynamics of descent points and the disc facts -/

/-- Level `l`: the point of `C₁` is in `Lev l` and `(u, b)` keep their norms. -/
def InLev (l : ℕ) : Set G.DPt := {D | D.1 ∈ R.Lev l ∧ ∀ i, absVal (D.2 i) = absVal (G.ub i)}

/-- A parameter within the letter radius. -/
def IsSmall (_G : LaterGauss P) (s : Fin R.e → Ω) : Prop := ∀ i, absVal (s i) ≤ R.ρ

/-- A shift below `1 / r`. -/
def IsTiny (_G : LaterGauss P) (s : Fin R.e → Ω) : Prop := ∀ i, absVal (s i) * P.r < 1

/-- Close points of `C₁` with the same `(u, b)` values. -/
def Near (D D' : G.DPt) : Prop := R.Close D.1 D'.1 ∧ D.2 = D'.2

/-- `D` is the identity point moved by an isometric automorphism fixing `a`. -/
def IsConjId (D : G.DPt) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, IsIsometric j.toRingEquiv ∧ (∀ i, j (a i) = a i) ∧
    (∀ f : (productChart R.C₁ a).ring, D.1 f = j f) ∧ ∀ i, D.2 i = j (G.ub i)

/-- `D` lies under the inclusion of `R₁` moved by an isometric automorphism fixing `a`. -/
def IsConjLater (D : G.DPt) : Prop :=
  ∃ j : Ω ≃ₐ[k] Ω, IsIsometric j.toRingEquiv ∧ (∀ i, j (a i) = a i) ∧
    G.LiesOver ((j : Ω →ₐ[k] Ω).comp (productChart G.R₁ a).ring.val) D

/-- `s` is a generic parameter at `D`: `u` keeps its norm, `s u` is integral, and no
polynomial in `s u` over the values of `D` is smaller than any of its coefficients. -/
def IsGenericParam (D : G.DPt) (s : Fin R.e → Ω) : Prop :=
  absVal (D.2 0) = absVal P.u ∧ (∀ i, absVal (s i * D.2 0) ≤ 1) ∧
    ∀ (q : MvPolynomial (Fin R.e) (MvPolynomial (Fin (G.m + 1)) (productChart R.C₁ a).ring)) d,
      absVal (MvPolynomial.eval₂Hom (D.1 : (productChart R.C₁ a).ring →+* Ω) D.2 (q.coeff d)) ≤
        absVal (MvPolynomial.eval₂ (MvPolynomial.eval₂Hom (D.1 : _ →+* Ω) D.2)
          (fun i => s i * D.2 0) q)

/-- **Ball dynamics.** The unit ball dynamics of the descent points. -/
structure IsBallDynamics : Prop where
  conjId_lev : ∀ D, G.IsConjId D → D ∈ G.InLev 6
  gen_small : ∀ D s, G.IsGenericParam D s → G.IsSmall s
  gen_tiny : ∀ D s s', G.IsGenericParam D s → G.IsTiny (s - s') → G.IsGenericParam D s'
  gen_later : ∀ D s, G.IsConjId D → G.IsGenericParam D s → G.IsConjLater (G.move true s D)
  gen_later' : ∀ D s, G.IsConjLater D → G.IsGenericParam D s → G.IsConjLater (G.move true s D)
  gen_third : ∀ D s s', G.IsConjId D → G.IsGenericParam D s → G.IsGenericParam D s' →
    ∃ t, G.IsGenericParam D t ∧ G.IsGenericParam (G.move true s D) (t - s) ∧
      G.IsGenericParam (G.move true s' D) (t - s') ∧ G.IsGenericParam (G.move true t D) (s - t)
  ball_equiv : Equivalence (G.SameBall hG)
  ball_lev : ∀ D D', G.IsConjLater D → G.SameBall hG D D' → D' ∈ G.InLev 6
  ball_near : ∀ D D' D'', G.IsConjLater D → G.SameBall hG D D' → G.Near D' D'' →
    G.SameBall hG D D''
  shift_into : ∀ D s s' D', G.IsConjLater D → G.IsGenericParam D s → G.IsTiny (s - s') →
    G.SameBall hG D D' → G.SameBall hG (G.move true s D) (G.move true s' D')
  shift_onto : ∀ D s s' D'', G.IsConjLater D → G.IsGenericParam D s → G.IsTiny (s - s') →
    G.SameBall hG (G.move true s D) D'' → ∃ D', G.SameBall hG D D' ∧ G.move true s' D' = D''

/-- **Disc facts.** The disc facts, and `s' / u` generic at the identity. -/
structure ThetaDiscFacts : Prop where
  indep : ∀ D s s', G.IsConjId D → G.IsGenericParam D s → G.IsGenericParam D s' →
    G.disc hG D s = G.disc hG D s'
  into : ∀ D s s' D', G.IsConjId D → G.IsGenericParam D s → G.IsTiny (s - s') →
    D' ∈ G.disc hG D s → G.SameBall hG (G.move true s D) (G.move true s' D')
  onto : ∀ D s s' D', G.IsConjId D → G.IsGenericParam D s → G.IsTiny (s - s') →
    D' ∈ G.InLev 4 → G.SameBall hG (G.move true s D) (G.move true s' D') → D' ∈ G.disc hG D s
  lev : ∀ D s D', G.IsConjId D → G.IsGenericParam D s → D' ∈ G.disc hG D s → D' ∈ G.InLev 5
  gen_id : G.IsGenericParam G.idPt P.pushParam

/-- **Ball equality at `C`.** The disc at `s' / u` is exactly the set of descent points cut
out by the ball points of `H(C)`: agreeing on the values in the ring of `C₁`, moving `a` by
less than `1`, and giving `(u, b)` their values. The agreement is read on values in `C₁`
only, so it does not grow with `H(C)` under a refinement of `C`. -/
def IsBallEq (C : Chart k κ) : Prop :=
  ∀ D : G.DPt, D ∈ G.thetaDisc hG P.pushParam ↔
    ∃ π : hensClosure C.ring.toSubring →+* Ω, IsBallPoint k (hensClosure C.ring.toSubring) C.z 0 π ∧
      (∀ (f : (productChart R.C₁ a).ring) (z : hensClosure C.ring.toSubring),
        (f : Ω) ∈ R.C₁.ring → (f : Ω) = z → D.1 f = π z) ∧
      (∀ i (f : (productChart R.C₁ a).ring), (f : Ω) = a i → absVal (D.1 f - a i) < 1) ∧
      ∀ i (z : hensClosure C.ring.toSubring), (z : Ω) = G.ub i → D.2 i = π z

end LaterGauss

/-- A torus move over `L₀` along the tuple `T`: `g` is isometric, fixes `a` and `L₀`, and moves
each `T i` either not at all or to `T i (1 + a l)`. -/
def IsTorusMove (L₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (a : Fin N → Ω)
    (g : Ω ≃+* Ω) : Prop :=
  IsIsometric g ∧ (∀ i, g (a i) = a i) ∧ (∀ f ∈ L₀, g f = f) ∧
    ∀ i, g (T i) = T i ∨ ∃ l, g (T i) = T i * (1 + a l)

variable (R) in
/-- `π'` is the move of `π` by the extra letter `l` at the parameter `c`: it agrees with `π`
on `Z`, and on the ring of `C₁`, read through `ι`, it is the lift `TA l` at `νA c` over every
point of `C₂` that `π` induces through `ι`. -/
def IsLetterMove (l : Fin nA) (c : Ω) (ι : K → Ω) (Z : Set Ω) {S : Subring Ω}
    (π π' : S →+* Ω) : Prop :=
  (∀ f : S, (f : Ω) ∈ Z → π' f = π f) ∧
    ∀ π₂ : chartSub K R.C₂ →+* Ω, (∀ (g : chartSub K R.C₂) (f : S), (f : Ω) = ι g → π₂ g = π f) →
      ∀ (g : chartSub K R.C₁) (f : S), (f : Ω) = ι g →
        π' f = R.TA l (extendPt π₂ fun _ => π₂ R.νA * c) g

/-- A unit ball point of the chart `C`: a ball point of its ring with bound `0`. -/
abbrev IsUnitPt (C : Chart k κ) (π : C.ring.toSubring →+* Ω) : Prop :=
  IsBallPoint k C.ring.toSubring C.z 0 π

/-- The pushed families are stable at `R₁` and fix the later variables `(u, b)`. -/
abbrev HasStableFamilies {P : PushView R} (G : LaterGauss P) : Prop :=
  ∀ t, ∃ g : Ω ≃+* Ω, IsIsometric g ∧ FixesGround k g ∧
    (∀ f ∈ adjoinTuple P.field (Fin.append a P.c), g f = P.g₁ t f) ∧
    (∀ i, g (G.ub i) = G.ub i) ∧ IsStableAt G.R₁ (Fin.append a P.c) g

/-- The pushed letter flow is stable at `R₁`. -/
abbrev HasStableTheta {P : PushView R} (G : LaterGauss P) : Prop :=
  ∃ g : Ω ≃+* Ω, IsIsometric g ∧ FixesGround k g ∧
    (∀ f ∈ adjoinTuple P.field (Fin.append a P.c), g f = P.gΘ f) ∧
    (∀ i, g (G.b i) = G.b i) ∧ IsStableAt G.R₁ (Fin.append a P.c) g

/-- Stability at the chart `C` under every isometry that acts on `K(a)` as a family and fixes
`(u, b)`, and under every torus move over `K` along `(u, b)`. -/
abbrev StableAt {P : PushView R} (G : LaterGauss P) (C : Chart k κ) : Prop :=
  (∀ t (g : Ω ≃+* Ω), IsIsometric g → FixesGround k g →
    (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → (∀ i, g (G.ub i) = G.ub i) →
      IsStableAt C a g) ∧
  ∀ g, IsTorusMove K G.ub a g → IsStableAt C a g

variable (R) in
/-- **The descent chart.** `C` is a monomial chart of `K(u, b)` with monomial denominators
over `A₂[u, b]`, in which the coordinates of `C₂` are monomials and `u`, `b` and `Ψ` are
adapted; it is stable under every isometry that acts on `K(a)` as a family and fixes `u` and
`b`, and under every torus move over `K` along `(u, b)`; and each unit ball point of `C` has a
unit ball point of `R₁` that agrees on `(u, b)` and has the same letter moves. -/
structure IsDescentChart {P : PushView R} (G : LaterGauss P) (A₂ : Subalgebra k Ω)
    (Ψ : Finset Ω) (C : Chart k κ) : Prop where
  chart : IsMonomialChart (adjoinTuple K G.ub) C
  den : HasMonomialDenominators C (A₂ ⊔ Algebra.adjoin k (Set.range G.ub) : Subalgebra k Ω)
  mono₂ : ∀ i, IsMonomial C (R.C₂.z i)
  adapted_ub : ∀ i, IsAdapted C (G.ub i)
  adapted_Ψ : ∀ ψ ∈ Ψ, IsAdapted C ψ
  stable_family : ∀ t (g : Ω ≃+* Ω), IsIsometric g → FixesGround k g →
    (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) → (∀ i, g (G.ub i) = G.ub i) → IsStableAt C a g
  stable_torus : ∀ g, IsTorusMove K G.ub a g → IsStableAt C a g
  ball : ∀ π, IsUnitPt C π → ∃ π₁, IsUnitPt G.R₁ π₁ ∧
    (∀ (f : C.ring.toSubring) (f₁ : G.R₁.ring.toSubring), (f : Ω) ∈ Set.range G.ub →
      (f : Ω) = f₁ → π₁ f₁ = π f) ∧
    ∀ l c, absVal c ≤ R.ρA →
      ((∃ π', IsUnitPt C π' ∧ IsLetterMove R l c (fun f => (f : Ω)) (Set.range G.ub) π π') ↔
        ∃ π₁', IsUnitPt G.R₁ π₁' ∧
          IsLetterMove R l c (fun f => P.QK f) (Set.range G.ub) π₁ π₁')

/-- The stability clauses of a descent chart. -/
theorem IsDescentChart.stableAt {P : PushView R} {G : LaterGauss P} {A₂ : Subalgebra k Ω}
    {Ψ : Finset Ω} {C : Chart k κ} (h : IsDescentChart R G A₂ Ψ C) : StableAt G C :=
  ⟨h.stable_family, h.stable_torus⟩

end Descent

end

end Singularity.Charts

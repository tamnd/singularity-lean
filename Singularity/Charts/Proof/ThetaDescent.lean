/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaPush

/-!
# The descent of route Θ

This file states Θ5 of route Θ for Statement C♭ with no translations (item Θ0-ii of Statement C, part d): a flat solution of the later datum `X′` of a push descends to a flat solution of the datum (L5). The descent chart is a monomial chart of `X(v)` for a new tuple `v`, in which the flows of `X` and the torus flows of `v` are stable, and whose ball points correspond to tower points over the ball points of the later chart.

## Main definitions

* `Charts.ThetaPush.BallCorrespondence`: every ball point of a chart ring of the datum is near a tower point over a later ball point.
* `Charts.ThetaPush.newTuple`: the new tuple `(u, S′.u)` of the descended solution.
* `Charts.IsDescentChart`: a descent chart for a push and a solution of the later datum.
* `Charts.DescentStep`: Θ5, as a statement.

## The choices

The ball correspondence is relative and uniform in the point, at the tower constant `ϑ'`. It is stated with a ring hom `Q̃` from the chart ring of the descent to the chart ring of the tower, and a map `lift` from later points to points of `H(C', a)`. The descent chart asks only that some `Q̃` and `lift` exist.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- The ball correspondence of a push. Every ball point `π` of `H(C₀, a)` is near a tower point over a later ball point: there are a ball point `π₁` of `H(C′, a′)` fixing `a′` and `|s| ≤ ρ` with `|π f - eval (lift π₁) s (Q̃ f)| ≤ ϑ' |f|` for every `f`. -/
def ThetaPush.BallCorrespondence {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
    {Θ : (D.field →+* Ω) → (Fin e → Ω) → (D.field →+* Ω)} {T : ChartTowerθ D.field D.a ϑ Θ}
    (P : ThetaPush D T) (C₀ : Chart k κ)
    (Q̃ : chartHenselSubring C₀ D.a →+* chartHenselSubring T.H.C D.a)
    (lift : (chartHenselSubring T.H.C' P.later.a →+* Ω) → (chartHenselSubring T.H.C' D.a →+* Ω)) :
    Prop :=
  ∀ π : chartHenselSubring C₀ D.a →+* Ω, IsBallPoint k (chartHenselSubring C₀ D.a) C₀.z 0 π →
    ∃ (π₁ : chartHenselSubring T.H.C' P.later.a →+* Ω) (s : Fin e → Ω),
      IsBallPoint k (chartHenselSubring T.H.C' P.later.a) T.H.C'.z 0 π₁ ∧
      (∀ i (h : P.later.a i ∈ chartHenselSubring T.H.C' P.later.a), π₁ ⟨P.later.a i, h⟩ = P.later.a i) ∧
      (∀ i, absVal (s i) ≤ T.ρ) ∧
      ∀ f : chartHenselSubring C₀ D.a,
        absVal (π f - T.eval (lift π₁) s (Q̃ f)) ≤ T.ϑ' * absVal (f : Ω)

/-- The new tuple of the descended solution: `v = (u, S′.u)`. -/
def ThetaPush.newTuple {D : Datum k κ} {e : ℕ} {ϑ : ℝ≥0}
    {Θ : (D.field →+* Ω) → (Fin e → Ω) → (D.field →+* Ω)} {T : ChartTowerθ D.field D.a ϑ Θ}
    (P : ThetaPush D T) (S' : P.later.Solution) : Fin (1 + S'.d) → Ω :=
  Fin.append ![P.u] S'.u

/-- A descent chart of `X` for the push `P` and the solution `S′` of `X′`: a monomial chart of `X(v)` with monomial denominators over `A[v]`, in which `Ψ` and `v` are adapted, every isometric extension of a flow of `X` fixing `a` and `v` is stable, every isometric torus flow of `v` over `X` fixing `a` is stable, and the ball correspondence holds. -/
structure IsDescentChart (X : Datum k κ) {e : ℕ} {ϑ : ℝ≥0}
    {Θ : (X.field →+* Ω) → (Fin e → Ω) → (X.field →+* Ω)} {T : ChartTowerθ X.field X.a ϑ Θ}
    (P : ThetaPush X T) (S' : P.later.Solution) {d : ℕ} (v : Fin d → Ω)
    (C : Chart k κ) : Prop where
  chart : IsMonomialChart (adjoinTuple X.field v) C
  denominators : HasMonomialDenominators C (Algebra.adjoin k ((X.A : Set Ω) ∪ Set.range v))
  adapted_Ψ : ∀ ψ ∈ X.Ψ, IsAdapted C ψ
  adapted_v : ∀ j, IsAdapted C (v j)
  flow_stable : ∀ t (h : Ω ≃+* Ω), IsIsometric h → (∀ f ∈ X.field, h f = X.g t f) →
    (∀ i, h (X.a i) = X.a i) → (∀ j, h (v j) = v j) → IsStableAt C X.a h
  torus_stable : ∀ j (h : Ω ≃+* Ω), IsIsometric h → (∀ i, h (X.a i) = X.a i) →
    IsTorusFlow X.field v j X.a h → IsStableAt C X.a h
  /-- The ball correspondence, for some `Q̃` and `lift`. -/
  ball : ∃ (Q̃ : chartHenselSubring C X.a →+* chartHenselSubring T.H.C X.a)
    (lift : (chartHenselSubring T.H.C' P.later.a →+* Ω) → (chartHenselSubring T.H.C' X.a →+* Ω)),
    P.BallCorrespondence C Q̃ lift

variable (k) in
/-- **Θ5.** A flat solution of the later datum descends to a flat solution of the datum. The hypothesis `hG` says that the flows of `G` are isometric. -/
def DescentStep (n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
    (∀ g, G κ g → IsIsometric g) →
      ∀ (X : Datum k κ), X.IsFlatDatum (G κ) n → X.m = 0 →
        ∀ (e : ℕ) (ϑ : ℝ≥0) (Θ : (X.field →+* HahnSeries ℝ κ) → (Fin e → HahnSeries ℝ κ) →
            (X.field →+* HahnSeries ℝ κ)) (T : ChartTowerθ X.field X.a ϑ Θ) (P : ThetaPush X T),
          P.IsThetaPush (G κ) n → ∀ S' : P.later.Solution, S'.IsFlatSolution (G κ) →
            ∃ S : X.Solution, S.IsFlatSolution (G κ)

end Singularity.Charts

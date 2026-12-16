/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaExpansion
import Singularity.Charts.Tower.TowerData
import Singularity.Charts.Tower.InclusionEval

/-!
# The normal action and the chart tower from one tower record

This file states Θ2 and Θ3 of route Θ together, for Statement C♭ with no translations. Start data give a tower record over the field of the start datum. Its pushed action, extended to all ring homs, is a normal action. A chart tower for that action agrees exactly with the lifts of the action in the record, at the first and at the second level.

## Main definitions

* `Bridge.TowerAt p L a w letters`: a tower record over `L` and `a` whose action fixes `w` and whose families have the automorphisms `letters`.
* `Bridge.ringHomAction`: a point action extended to all ring homs of `L`.
* `Bridge.toThetaAction`, `Bridge.toThetaInverse`: the action and the inverse of a tower record on ring homs.
* `Bridge.NormalTowerStep`: Θ2 and Θ3 from one tower record built from the start data.

## The choices

* The action on ring homs is the point action on `k`-linear isometric embeddings with a parameter in the closed unit polydisc, and the ring hom itself elsewhere. The test is kept by every isometric automorphism of `Ω` that fixes `k`.
* The inverse is the inverse action of the record, not the action at `-s`, so that it matches the exact inverse clause of the record on levels.
* `NormalTowerStep` supersedes `NormalActionStep` and `ChartTowerStep`, which stay as deprecated statements.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

namespace Bridge

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A tower record over `L` and `a`, with its isometric families `FF` and its extra letters `ℓA` as fields, such that the action has at least one parameter, the action and its inverse fix `w` at every point over `k` and every parameter of the closed unit polydisc, and the automorphisms of the families are exactly `letters`. -/
structure TowerAt (p : ℕ) (L : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) (w : L) (letters : Set (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) where
  /-- The number of families. -/
  n : ℕ
  /-- The isometric families. -/
  FF : Fin n → IsometricFamily L a
  /-- The number of extra letters. -/
  nA : ℕ
  /-- The extra one-parameter letters. -/
  ℓA : Fin nA → Letter.HenselianPointAction L 1
  /-- The tower record. -/
  X : Tower.TowerData p L a FF ℓA
  e_pos : 1 ≤ X.e
  /-- The action and its inverse fix `w`. -/
  fixes_w : ∀ (P : L →ₐ[k] HahnSeries ℝ κ) (s : Fin X.e → HahnSeries ℝ κ), Letter.IsPt P →
    (∀ i, absVal (s i) ≤ 1) → X.Θ.act P s w = P w ∧ X.Θi.act P s w = P w
  /-- The automorphisms of the families are the letters. -/
  letters_eq : Set.range (fun t => (FF t).g) = letters

/-- A point action extended to all ring homs of `L`: on a `k`-linear isometric embedding `P` and a parameter in the closed unit polydisc it is `ℓ.act`, and elsewhere it returns `P`. -/
def ringHomAction {L : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}
    (ℓ : Letter.HenselianPointAction L e) (P : L →+* HahnSeries ℝ κ) (s : Fin e → HahnSeries ℝ κ) :
    L →+* HahnSeries ℝ κ := by
  classical
  exact if h : (∀ c : k, P (algebraMap k L c) = algebraMap k (HahnSeries ℝ κ) c) ∧
      IsIsometricEmbedding P ∧ ∀ i, absVal (s i) ≤ 1 then
    ((ℓ.act { toRingHom := P, commutes' := h.1 } s : L →ₐ[k] HahnSeries ℝ κ) :
      L →+* HahnSeries ℝ κ)
  else P

/-- The action of the tower record `X` on the ring homs of `L`. -/
def toThetaAction {p : ℕ} {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {w : L} {letters : Set (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)}
    (X : TowerAt p L a w letters) :
    (L →+* HahnSeries ℝ κ) → (Fin X.X.e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ) :=
  ringHomAction X.X.Θ

/-- The inverse action of the tower record `X` on the ring homs of `L`. -/
def toThetaInverse {p : ℕ} {L : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}
    {a : Fin N → HahnSeries ℝ κ} {w : L} {letters : Set (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)}
    (X : TowerAt p L a w letters) :
    (L →+* HahnSeries ℝ κ) → (Fin X.X.e → HahnSeries ℝ κ) → (L →+* HahnSeries ℝ κ) :=
  ringHomAction X.X.Θi

-- The tower record is chosen from the start data: its finite sets S₁ and S₂, its degree bound
-- Dn, its radius ρ₀ and its closeness constant θ₀ never depend on the chart tower or the push.
variable (k) in
/-- **Θ2 and Θ3 from one tower record.** Start data give pushed-action data `PA` over the flows of the start datum, read as isometric families with a group law, and a tower record `XA` with the same action. The action of `XA` on ring homs is a normal action, and some chart tower `T` for it has `T.ρ * r(F) < 1`, a power series and a Laurent expansion, the bottom chart of `XA` and a radius at most that of `XA`. On the whole radius, `T` over the inclusion agrees exactly with the lift `T₂` of the action, and an evaluation `E₂` of `H(C₂, a)` agrees exactly with the lift `T₃`. The tower record is built from the start data alone: its finite sets, degree bound, radius and closeness constant are chosen from the start data, never from the chart tower or the push. -/
def NormalTowerStep (p n : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (G : ∀ (κ : Type u) [Field κ] [Algebra k κ], (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) :
    Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
    (∀ g, G κ g → IsIsometric g) →
      ∀ (D : Datum k κ) (hN : 0 < D.N) (u : Fin 3 → HahnSeries ℝ κ) (q₁ : ℕ)
        (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (C : Chart k κ) (F : FormalFlow D.field)
        (φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) (κ₀ : IntermediateField k κ),
        IsStartData (G κ) n D hN u g₁ C F φ κ₀ →
        ∃ (FF : Fin (D.withStart u g₁).q → IsometricFamily (D.withStart u g₁).field D.a)
          (PA : Tower.PushAxioms p (D.withStart u g₁).field D.a FF)
          (XA : TowerAt p (D.withStart u g₁).field D.a (ofAmbient _ (u 1 / u 2)) (Set.range g₁)),
          (∀ t f, (FF t).flow true f = (D.withStart u g₁).g t f) ∧ (∀ t, (FF t).IsGroupLaw) ∧
          (XA.X.e = PA.e ∧ HEq XA.X.Θ PA.Θ ∧ HEq XA.X.Θi PA.Θi) ∧
          ∃ (Dg : ℕ) (ϑ : ℝ≥0),
            (XA.X.e : Cardinal) ≤ Algebra.trdeg k (D.withStart u g₁).field ∧
            IsNormalActionθ p (D.withStart u g₁).field D.a XA.X.e Dg ϑ (toThetaAction XA)
              (toThetaInverse XA) (ofAmbient _ (u 1 / u 2)) (Set.range g₁) ∧
            ∃ T : ChartTowerθ (D.withStart u g₁).field D.a ϑ (toThetaAction XA),
              T.ρ * F.radius < 1 ∧ T.HasExpansion ∧ T.HasLaurentExpansion ∧
              T.H.C = XA.X.C₁ ∧ T.ρ ≤ XA.X.ρ ∧
              (∀ s : Fin XA.X.e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ T.ρ) →
                ∀ (f : Tower.chartSub (D.withStart u g₁).field XA.X.C₁)
                  (hf : ((f : (D.withStart u g₁).field) : HahnSeries ℝ κ) ∈
                    chartHenselSubring T.H.C D.a),
                  T.eval (chartHenselSubring T.H.C' D.a).subtype s ⟨_, hf⟩ =
                    XA.X.T₂ true (Tower.extendPt
                      (Tower.restrictPt (D.withStart u g₁).field.val XA.X.C₂)
                      fun i => ((XA.X.ν₂ : (D.withStart u g₁).field) : HahnSeries ℝ κ) * s i) f) ∧
              ∃ E₂ : Tower.InclusionEval (D.withStart u g₁).field XA.X.C₂ D.a XA.X.e T.ρ,
                ∀ s : Fin XA.X.e → HahnSeries ℝ κ, (∀ i, absVal (s i) ≤ T.ρ) →
                  ∀ (f : Tower.chartSub (D.withStart u g₁).field XA.X.C₂)
                    (hf : ((f : (D.withStart u g₁).field) : HahnSeries ℝ κ) ∈
                      chartHenselSubring XA.X.C₂ D.a),
                    E₂.eval s ⟨_, hf⟩ =
                      XA.X.T₃ true (Tower.extendPt
                        (Tower.restrictPt (D.withStart u g₁).field.val XA.X.C₃)
                        fun i => ((XA.X.ν₃ : (D.withStart u g₁).field) : HahnSeries ℝ κ) * s i) f

end

end Bridge

end Singularity.Charts

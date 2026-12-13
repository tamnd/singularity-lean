/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaExpansion

/-!
# The normal action and its chart tower, in one step

`NormalActionStep` (Θ2) gives a normal action and `ChartTowerStep` (Θ3) asks for a chart tower for every normal action. The construction of the tower comes with its own action, so the two steps are fused here around one action `Θ`: start data give a normal action and a chart tower of that action whose radius keeps the start flow inside its disc of convergence, with an expansion over the inclusion. As in `NormalActionStep`, the start tie lives at the level of the start letter and is not stated here.

## Main definitions

* `Charts.NormalTowerStep`: Θ2 and Θ3 for one action, as a statement.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k]

variable (k) in
/-- **Θ2 and Θ3 for one action.** Start data give a normal action `Θ` on the points of `L = D₁.field`, with the flows of `D₁` as letters and the semi-invariant `u₁ / u₂`. A chart tower of `Θ`, on `a` followed by finitely many further elements `α`, has radius `ρ` with `ρ r(F) < 1` and an expansion over the inclusion. The hypothesis `hG` says that the flows of `G` are isometric. -/
def NormalTowerStep (p n : ℕ) (G : ∀ (κ : Type u) [Field κ] [Algebra k κ],
    (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop) : Prop :=
  ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
    Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
    (∀ g, G κ g → IsIsometric g) →
      ∀ (D : Datum k κ) (hN : 0 < D.N) (u : Fin 3 → HahnSeries ℝ κ) (q₁ : ℕ)
        (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (C : Chart k κ) (F : FormalFlow D.field)
        (φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)) (κ₀ : IntermediateField k κ),
        IsStartData (G κ) n D hN u g₁ C F φ κ₀ →
        ∃ (e Dg : ℕ) (ϑ : ℝ≥0) (Θ Θi : ((D.withStart u g₁).field →+* HahnSeries ℝ κ) →
            (Fin e → HahnSeries ℝ κ) → ((D.withStart u g₁).field →+* HahnSeries ℝ κ)),
          1 ≤ e ∧ (e : Cardinal) ≤ Algebra.trdeg k (D.withStart u g₁).field ∧
          IsNormalActionθ p (D.withStart u g₁).field D.a e Dg ϑ Θ Θi
            (ofAmbient _ (u 1 / u 2)) (Set.range g₁) ∧
          ∃ (M : ℕ) (α : Fin M → HahnSeries ℝ κ)
            (T : ChartTowerθ (D.withStart u g₁).field (Fin.append D.a α) ϑ Θ),
            T.ρ * F.radius < 1 ∧ T.HasExpansion

end Singularity.Charts

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaStart
import Singularity.Charts.Proof.SeparationBlock
import Singularity.Charts.CorankZero
import Singularity.Charts.Rescaled
import Singularity.Charts.Ascent

/-!
# The corank of the start datum

This file proves that the start datum `D₁ = D.withStart u g₁` of route Θ has the same corank as `D`. The start data record only `corank D₁ ≤ corank D` (`IsStartData.corank_le`). Equality holds because the new variables `u` are a Gauss tuple with positive radii `r(F)`, `c`, `c` over `K(a)`, hence over `K`, and adjoining a finite Gauss tuple with positive radii to a finitely generated subfield keeps the corank (`Charts.corank_adjoinTuple`, Lemma 20.2.9(a)). So positive corank at `D` gives positive corank at `D₁`.

## Main results

* `Charts.Datum.withStart_field`: the field of the start datum is `K(u)`.
* `Charts.IsStartData.corank_eq`: `corank D₁ = corank D`.
* `Charts.IsStartData.corank_pos`: positive corank passes from `D` to `D₁`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The field of the start datum `D₁ = D.withStart u g₁` is `K(u)`, for `K = K₀(T)` the field of `D`. -/
theorem Datum.withStart_field (D : Datum k κ) (u : Fin 3 → HahnSeries ℝ κ)
    {q₁ : ℕ} (g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) :
    (D.withStart u g₁).field = adjoinTuple D.field u :=
  (adjoinTuple_adjoinTuple_append D.K₀ D.T u).symm

variable {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} {n : ℕ} {D : Datum k κ} {hN : 0 < D.N}
  {u : Fin 3 → HahnSeries ℝ κ} {q₁ : ℕ} {g₁ : Fin q₁ → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}
  {C : Chart k κ} {F : FormalFlow D.field}
  {φ : HahnSeries ℝ κ → (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ)} {κ₀ : IntermediateField k κ}

/-- **The corank of the start datum.** For start data of a datum `D`, the start datum `D₁` has the same corank as `D`. The new variables `u` are Gauss over `K(a)` with the positive radii `r(F)`, `c`, `c`, so they are Gauss over `K` with the same radii. `K` is finitely generated over `k`, so Lemma 20.2.9(a) (`Charts.corank_adjoinTuple`) gives `corank K(u) = corank K`. -/
theorem IsStartData.corank_eq (h : IsStartData G n D hN u g₁ C F φ κ₀) :
    Monomialization.corank (D.withStart u g₁).field = Monomialization.corank D.field := by
  obtain ⟨c, hc0, -, -, hG⟩ := h.gauss
  have hfg : D.field.FG := fg_adjoinTuple h.datum.fg D.T
  have hG' : IsGaussTuple D.field u ![F.radius, c, c] := hG.mono (le_adjoinTuple _ _)
  have hpos : ∀ i, 0 < (![F.radius, c, c] : Fin 3 → ℝ≥0) i := by
    intro i
    fin_cases i
    · exact h.radius_pos
    · exact hc0
    · exact hc0
  rw [Datum.withStart_field]
  exact corank_adjoinTuple hfg hG' hpos

/-- Positive corank passes from a datum `D` to its start datum `D₁`, by `IsStartData.corank_eq`. -/
theorem IsStartData.corank_pos (h : IsStartData G n D hN u g₁ C F φ κ₀)
    (hD : 0 < Monomialization.corank D.field) :
    0 < Monomialization.corank (D.withStart u g₁).field :=
  h.corank_eq ▸ hD

end Singularity.Charts

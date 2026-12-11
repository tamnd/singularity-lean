/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Charts.Proof.Configuration

/-!
# Local monomialization of the field of a datum

Hypothesis (H1) of Statement C (Volume 10, Definition 21.1.2) gives local monomialization at all embeddings only for the field `K₀`. This file shows that the field `K = K₀(T)` of a datum, or of a configuration, has local monomialization as well, when the allowed automorphisms are isometric (item SC-lmK of the plan of #1435).

**The proof.** By (H4), for each `i` some flow `g_t` is a generic flow over `(K, a)` and a torus flow for `T_i` over `K₀`. Since `a` is a Gauss tuple of radius `1` over `K` by (H3), Lemma 20.2.9(c) (`Charts.isGaussTuple_of_isGenericFlow`) makes `T` a Gauss tuple over `K₀` with radii `|T_i|`. Each `T_i` is non-zero, because `T` is algebraically independent over `K₀` by (H2), so the radii are positive. Local monomialization at all embeddings gives local monomialization of `K₀` at the identity embedding, and Theorem 20.4.1 (`Charts.hasLM_gaussExtension`) carries it to the Gauss extension `K₀(T) = K`.

## Main results

* `Charts.HasLMAtAllEmbeddings.hasLM`: local monomialization at all embeddings implies local monomialization.
* `Charts.Datum.IsDatum.hasLM_field`: the field of a datum has local monomialization.
* `Charts.Configuration.IsConfiguration.hasLM_field`: the field of a configuration has local monomialization.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Local monomialization at all embeddings implies local monomialization: take the identity embedding `L → Ω`, whose image is `L`. -/
theorem HasLMAtAllEmbeddings.hasLM {L : IntermediateField k (HahnSeries ℝ κ)}
    (h : HasLMAtAllEmbeddings L) : HasLM L := by
  simpa using h L.val

/-- The field `K = K₀(T)` of a datum of Statement C has local monomialization, when the allowed automorphisms are isometric. The torus flows of (H4) make `T` a Gauss tuple over `K₀` with the positive radii `|T_i|`, and local monomialization ascends from `K₀` along Gauss extensions. -/
theorem Datum.IsDatum.hasLM_field {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop}
    (hG : ∀ g, G g → IsIsometric g) {n : ℕ} {D : Datum k κ} (hD : D.IsDatum G n) :
    HasLM D.field := by
  have hTG : IsGaussTuple D.K₀ D.T fun i => absVal (D.T i) :=
    isGaussTuple_of_isGenericFlow hG hD.gauss fun i =>
      (hD.torus i).elim fun t h => ⟨D.g t, hD.flow t, h⟩
  have hc : ∀ i, 0 < absVal (D.T i) := fun i => by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact hD.algebraicIndependent.ne_zero i
  exact hasLM_gaussExtension hD.lm.hasLM hD.fg hTG hc

/-- The field `K = K₀(T)` of a configuration has local monomialization, when the allowed automorphisms are isometric. The proof is that of `Charts.Datum.IsDatum.hasLM_field`. -/
theorem Configuration.IsConfiguration.hasLM_field
    {G : (HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) → Prop} (hG : ∀ g, G g → IsIsometric g) {n : ℕ}
    {X : Configuration k κ} (hX : X.IsConfiguration G n) : HasLM X.field := by
  have hTG : IsGaussTuple X.K₀ X.T fun i => absVal (X.T i) :=
    isGaussTuple_of_isGenericFlow hG hX.gauss fun i =>
      (hX.torus i).elim fun t h => ⟨X.g t, hX.flow t, h⟩
  have hc : ∀ i, 0 < absVal (X.T i) := fun i => by
    rw [pos_iff_ne_zero, Ne, Valuation.zero_iff]
    exact hX.algebraicIndependent.ne_zero i
  exact hasLM_gaussExtension hX.lm.hasLM hX.fg hTG hc

end Singularity.Charts

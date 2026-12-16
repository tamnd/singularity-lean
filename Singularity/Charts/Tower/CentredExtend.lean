/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Tower.Point

/-!
# Extension of centred points to the Hensel ring

A centred point of the product chart of a regular local chart `C` and a Gauss tuple `a` of radius `1` with `|a| ≤ 1` extends uniquely to a local contraction of `H(C, a)`.

## Main results

* `Tower.IsCentredPt.existsUnique_extend_chartHensel`: the unique extension of a centred point to a local contraction of `H(C, a)`.

## The proof

The ring of the product chart is the base ring `D`, which lies in the closed unit ball. So the first two centred clauses make the point a local contraction of `D`. The ring `D` is local and integrally closed, and a local contraction of `D` extends to a local contraction of `Hens(D)` (`Charts.exists_specialize_hensClosure`), which contains `H(C, a)`. Two local contractions of `H(C, a)` that agree on `D` are equal (`Charts.ringHom_ext_hensClosure`).

The centred point need not be near the inclusion, so the ball point extension does not apply. For instance the point that fixes the model of `C` and sends a coordinate `a i` to `a i + 1` is centred, but moves `a i` by `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Charts.Tower

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Centred points extend to `H(C, a)`.** Let `C` be a regular local chart of `L` and `a` a Gauss tuple of radius `1` over `L` with `|a| ≤ 1`. Every point `π` of the product chart of `C` and `a` that is centred for some tuple `x` extends uniquely to a local contraction of `H(C, a)` that agrees with `π` on the ring of the product chart. -/
theorem IsCentredPt.existsUnique_extend_chartHensel {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} (hC : IsRegularLocalChart L C) {N : ℕ} {a : Fin N → HahnSeries ℝ κ}
    (ha : IsGaussTuple L a fun _ => 1) (ha1 : ∀ i, absVal (a i) ≤ 1) {ι : Type*}
    {x : ι → (Monomialization.productChart C a).ring} {π : ChartPt C a} (hπ : IsCentredPt x π) :
    ∃! π' : chartHenselSubring C a →+* HahnSeries ℝ κ, IsLocalContraction π' ∧
      ∀ f, π' (inclHens C a f) = π f := by
  have hD := hC.chartBaseRing_le_integer ha1
  have := hC.isIntegrallyClosed_chartBaseRing ha ha1
  have hloc : ∀ y ∈ (chartBaseRing C a).toSubring, absVal y = 1 →
      y⁻¹ ∈ (chartBaseRing C a).toSubring := fun y hy h1 =>
    Monomialization.inv_mem_localRing hy h1
  let π₀ : (chartBaseRing C a).toSubring →+* HahnSeries ℝ κ := π.toRingHom
  have hπ₀ : IsLocalContraction π₀ := ⟨fun f => hπ.1 f (hD f.2), fun f hf => hπ.2.1 f hf⟩
  obtain ⟨σ, hσ, hσD⟩ := exists_specialize_hensClosure hD hloc hπ₀
  have hle := chartHenselSubring_le_hensClosure (C := C) (a := a)
  have hσ' : IsLocalContraction (σ.comp (Subring.inclusion hle)) := by
    refine ⟨fun y => ?_, fun y hy => ?_⟩
    · rw [RingHom.comp_apply]
      exact hσ.1 _
    · rw [RingHom.comp_apply]
      refine hσ.2 _ ?_
      rw [Subring.coe_inclusion]
      exact hy
  have hag : ∀ f (hf : f ∈ chartBaseRing C a),
      σ.comp (Subring.inclusion hle) ⟨f, chartBaseRing_le_chartHenselSubring hf⟩ = π ⟨f, hf⟩ :=
    fun f hf => hσD ⟨f, hf⟩
  refine ⟨_, ⟨hσ', fun f => hag f f.2⟩, fun π₁ ⟨h₁, e₁⟩ =>
    ringHom_ext_hensClosure h₁ hσ' fun y hy => ?_⟩
  have hyD : y ∈ chartBaseRing C a := (Subring.closure_le (t := (chartBaseRing C a).toSubring)).2
    ring_union_range_subset_chartBaseRing hy
  exact (e₁ ⟨y, hyD⟩).trans (hag y hyD).symm

end Singularity.Charts.Tower

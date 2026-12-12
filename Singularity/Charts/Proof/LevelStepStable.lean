/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelStep

/-!
# Stability of a level step

Item LC2a of the proof of Statement C. An isometric automorphism `g` stable at a monomial chart `C` stays stable at the chart of Lemma V for core exchange data, as long as it moves `u` by a factor in `H(C, a)`; `u` need not be fixed. A level step has the ring and the monomial coordinates of that chart, so the same holds there with `u = y_{j₀}`.

## Main results

* `Charts.isStableAt_of_ring_eq`: stability depends only on the ring and the set of monomial coordinates.
* `Charts.map_div_mem_of_sub_div_mem` and `Charts.map_zMonomial_div_mem`: two sources of quotients `g(y) / y` in `H(C, a)`.
* `Charts.IsExchangeCore.isStableAt_of_map_div_mem`: stability of the chart of Lemma V when `g(u) / u ∈ H(C, a)`.
* `Charts.IsLevelStepData.isStableAt`: stability of a level step when `g(y_{j₀}) / y_{j₀} ∈ H(C, a)`.
-/

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {n : ℕ} {a : Fin n → HahnSeries ℝ κ} {g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ}

/-- Stability depends only on the ring and the set of monomial coordinates: `H(C, a)` depends only on the ring. -/
theorem isStableAt_of_ring_eq {C C' : Chart k κ} (hR : C'.ring = C.ring)
    (hz : Set.range C'.z = Set.range C.z) (hst : IsStableAt C a g) : IsStableAt C' a g := by
  have hH : chartHensel C' a = chartHensel C a := by
    unfold chartHensel
    rw [hR]
  refine ⟨by rw [hH]; exact hst.1, fun i => ?_⟩
  obtain ⟨j, hj⟩ : C'.z i ∈ Set.range C.z := by
    rw [← hz]
    exact Set.mem_range_self i
  rw [hH, ← hj]
  exact hst.2 j

/-- The displacement form gives the ratio form: `g(y) / y = 1 + (g(y) - y) / y`. -/
theorem map_div_mem_of_sub_div_mem {C : Chart k κ} {y : HahnSeries ℝ κ} (hy : y ≠ 0)
    (hD : (g y - y) / y ∈ chartHensel C a) : g y / y ∈ chartHensel C a := by
  rw [show g y / y = (g y - y) / y + 1 by rw [sub_div, div_self hy, sub_add_cancel]]
  exact (hensClosure _).add_mem hD (hensClosure _).one_mem

/-- A map stable at a monomial chart `C` moves Laurent monomials in `z` by factors in `H(C, a)`. -/
theorem map_zMonomial_div_mem {L : IntermediateField k (HahnSeries ℝ κ)} {C : Chart k κ}
    (hC : IsMonomialChart L C) (hg : IsIsometric g) (hst : IsStableAt C a g) (ν : Fin C.r → ℤ) :
    g (zMonomial C ν) / zMonomial C ν ∈ chartHensel C a :=
  map_div_mem_of_prod_zpow (isHenselClosed_hensClosure _) hg hC.z_ne_zero hst.2 ν

variable {C : Chart k κ} {u : HahnSeries ℝ κ} {N : ℕ} {ν : Fin C.r → ℤ}
  {h : Polynomial (HahnSeries ℝ κ)} {ζ : Fin C.r → HahnSeries ℝ κ} {w' : Fin C.s → HahnSeries ℝ κ}
  {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **Stability of the chart of Lemma V when `u` moves.** If `g` is stable at `C` and `g(u) / u ∈ H(C, a)`, then `g` is stable at `C♭`. For `g⁻¹`, `g⁻¹(u) / u = g⁻¹(g(u) / u)⁻¹` lies in `H(C, a)`, since `H(C, a)` is Hensel closed and `|g⁻¹(g(u) / u)| = 1`; then `IsExchangeCore.image_chartHensel_subset` applies to `g` and `g⁻¹`. -/
theorem IsExchangeCore.isStableAt_of_map_div_mem (hC : IsMonomialChart L C)
    (hX : IsExchangeCore C u N ν h ζ w') (hg : IsIsometric g) (hst : IsStableAt C a g)
    (hu : g u / u ∈ chartHensel C a) : IsStableAt (exchangeChart C u N ν h ζ w') a g := by
  have hsub : chartHensel C a ⊆ chartHensel (exchangeChart C u N ν h ζ w') a :=
    hensClosure_mono (Subring.closure_mono (Set.union_subset_union_left _
      (ring_le_exchangeChart (C := C) (u := u) (N := N) (ν := ν) (h := h) (ζ := ζ) (w' := w'))))
  have hmem : ∀ g' : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ, IsStableAt C a g' →
      ∀ f ∈ (C.ring : Set (HahnSeries ℝ κ)) ∪ Set.range a,
        g' f ∈ chartHensel (exchangeChart C u N ν h ζ w') a := fun g' hg' f hf => by
    refine hsub ?_
    rw [← hg'.1]
    exact Set.mem_image_of_mem _ (le_hensClosure _ (Subring.subset_closure hf))
  have hs := hst.symm hg
  have hu' : g.symm u / u ∈ chartHensel C a := by
    have h1 : g.symm (g u / u) ∈ chartHensel C a := by
      rw [← hs.1]
      exact Set.mem_image_of_mem _ hu
    have habs : absVal (g.symm (g u / u)) = 1 := by
      rw [hg.symm, absVal_map_div_self hg hX.u_ne_zero]
    have := (isHenselClosed_hensClosure _).1 _ h1 habs
    rwa [map_div₀, RingEquiv.symm_apply_apply, inv_div] at this
  obtain ⟨h1, h2⟩ := hX.image_chartHensel_subset hC hg (fun x hx => hmem g hst x (Or.inl hx))
    (fun i => hsub (hst.2 i)) (hsub hu) (fun i => hmem g hst _ (Or.inr ⟨i, rfl⟩))
  obtain ⟨h1', -⟩ := hX.image_chartHensel_subset hC hg.symm
    (fun x hx => hmem _ hs x (Or.inl hx)) (fun i => hsub (hs.2 i)) (hsub hu')
    (fun i => hmem _ hs _ (Or.inr ⟨i, rfl⟩))
  exact ⟨subset_antisymm h1 fun x hx => ⟨g.symm x, h1' ⟨x, hx, rfl⟩, g.apply_symm_apply x⟩, h2⟩

variable {j₀ : Fin C.c}

/-- **Stability of a level step.** If `g` is stable at `C` and moves the level coordinate by a factor in `H(C, a)`, then `g` is stable at the level step, which has the ring and the monomial coordinates of the chart of Lemma V for `u = y_{j₀}`. -/
theorem IsLevelStepData.isStableAt (hC : IsMonomialChart L C)
    (hX : IsLevelStepData C j₀ N ν h ζ w') (hg : IsIsometric g) (hst : IsStableAt C a g)
    (hu : g (C.y j₀) / C.y j₀ ∈ chartHensel C a) :
    IsStableAt (levelChartStep C j₀ N ν h ζ w') a g :=
  isStableAt_of_ring_eq ring_levelChartStep (by rw [exchangeChart_eq_refine]; rfl)
    (hX.toIsExchangeCore.isStableAt_of_map_div_mem hC hg hst hu)

end Singularity.Charts

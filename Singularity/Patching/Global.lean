/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Four
import Singularity.Patching.Glue

/-!
# Global models

This file proves Proposition 10.4.5 of Volume 10 of the handbook: P1, P7 on `L_∅`, P8 and `Hyp(0, k)` imply `Glob(k)`. Near each level fibre P8 gives a model, and a bump cuts out a neighbourhood of the fibre where it sees `λ`. Finitely many bumps cover `K`, and the local models are joined one at a time by `Hyp(0, k)` and Lemma 10.3.5(a), after P7 has made them see the bump.

## Main results

* `PatchingSystem.GlobalHypotheses`: the hypotheses used here, P1, P7 on `L_∅` with no family, and P8, with `PatchingSystem.Hypotheses.globalHypotheses`.
* `PatchingSystem.hypersurfaceJoin_zero`: `Hyp(0, k)` in the form used here, on `L_∅` with no box.
* `PatchingSystem.exists_principal`: P7 with no family, on `L_∅`.
* `PatchingSystem.exists_bump_lt`: a bump with a negative bound on the fibre.
* `PatchingSystem.exists_model_of_hypersurfaceJoin`: the first part of `Glob(k)`.
* `PatchingSystem.globalModels_of_hypersurfaceJoin`: Proposition 10.4.5.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {D : ℕ}

open PLFun

variable (G) in
/-- The hypotheses of Proposition 10.4.5: P1, P7 on `L_∅ = L_{[0]}` with no family besides `K₀`, and P8. -/
structure GlobalHypotheses : Prop where
  /-- P1. -/
  gluing : G.GluingProperty
  /-- P7 on `L_∅` with `n = 0`. -/
  principalization : ∀ (K₀ : Set (G.L ∅)) (ψ : G.PLFun ∅) (f : G.L ∅ → ℝ) (s₀ : G.M ∅),
    f ∈ G.Φ ∅ → G.IsSaturated K₀ → K₀ ⊆ interior (G.VisPL s₀ ψ) →
    ∃ t₀ : G.M ∅, K₀ ⊆ interior (G.Vis t₀ f) ∩ interior (G.Vis t₀ (G.logFn s₀)) ∧
      K₀ ∩ interior (G.Vis s₀ f) ⊆ interior (G.Vis s₀ (G.logFn t₀))
  /-- P8. -/
  chartsNearFibres : ∀ (w : G.L ∅) (f : G.L ∅ → ℝ), f ∈ G.Φ ∅ →
    ∃ s : G.M ∅, G.levelFibre w ⊆ interior (G.Vis s f)

/-- P1 to P8 contain the hypotheses of Proposition 10.4.5. -/
theorem Hypotheses.globalHypotheses (hG : G.Hypotheses D) : G.GlobalHypotheses where
  gluing := hG.gluingProperty
  principalization := by
    intro K₀ ψ f s₀ hf hK₀ h
    obtain ⟨t₀, -, h0, -⟩ := hG.familyPrincipalization 0 0 K₀ Fin.elim0 ψ (-1) 0 f s₀ Fin.elim0
      (by norm_num) hf hK₀ (fun l => l.elim0) h (fun l => l.elim0) (fun l => l.elim0)
    exact ⟨t₀, h0⟩
  chartsNearFibres := hG.chartsNearFibres

/-- `Hyp(0, k)` on `L_∅`. For `i = 0` the box sets are the sets themselves and the boundary condition is empty. Only the first two conclusions are kept. -/
theorem hypersurfaceJoin_zero {k : ℕ} (hJ : G.HypersurfaceJoin 0 k) {K : Set (G.L ∅)}
    (hK : G.IsSaturated K) (hKk : G.HasIndepLevels K k) (ψ : G.PLFun ∅) {x y : ℝ} (hxy : x < y)
    {lam : G.L ∅ → ℝ} (hlam : lam ∈ G.Φ ∅) {s t : G.M ∅}
    (hs : K ∩ {z | ψ.eval z ≤ y} ⊆ interior (G.Vis s (G.weight lam ψ)))
    (ht : K ∩ {z | x ≤ ψ.eval z} ⊆ interior (G.Vis t (G.weight lam ψ))) :
    ∃ x' : ℝ, x < x' ∧ x' < y ∧ ∃ r : G.M ∅,
      K ∩ {z | x ≤ ψ.eval z} ⊆ interior (G.Vis r (G.weight lam ψ)) ∧
      K ∩ {z | x ≤ ψ.eval z ∧ ψ.eval z ≤ x'} ⊆ interior (G.Mt r s) := by
  have hw : (fun z : G.L (cubeVars 0) => G.weight lam ψ (G.base z)) = G.weight lam ψ :=
    funext fun z => by rw [base_zero]
  obtain ⟨x', y', r, hxx', hx'y', hy'y, hr1, hr2, -, -⟩ :=
    hJ K hK hKk Box.std ψ x y hxy lam hlam s t
      (by rw [boxSet_zero, hw]; exact hs) (by rw [boxSet_zero, hw]; exact ht)
      (by rw [boxBoundary_zero]; exact empty_subset _)
  rw [boxSet_zero, hw] at hr1
  rw [boxSet_zero] at hr2
  exact ⟨x', hxx', hx'y'.trans hy'y, r, hr1, hr2⟩

/-- P7 with no family, on `L_∅`: a model valid on a neighbourhood of a saturated set `K₀` gives a model that sees a given log function there. -/
theorem exists_principal (hG : G.GlobalHypotheses) {K₀ : Set (G.L ∅)} (hK₀ : G.IsSaturated K₀)
    {s₀ : G.M ∅} (hs₀ : K₀ ⊆ interior (G.Val s₀)) {f : G.L ∅ → ℝ} (hf : f ∈ G.Φ ∅) :
    ∃ t : G.M ∅, K₀ ⊆ interior (G.Vis t f) := by
  have h0 : K₀ ⊆ interior (G.VisPL s₀ (const 0)) :=
    hs₀.trans ((isUnivSeen_const 0).interior_val_subset s₀)
  obtain ⟨t₀, h1, -⟩ := hG.principalization K₀ (const 0) f s₀ hf hK₀ h0
  exact ⟨t₀, fun z hz => (h1 hz).1⟩

/-- A bump at `w` (Lemma 10.3.1(e)) with a negative bound `c` on the fibre. -/
theorem exists_bump_lt {S : Finset Var} (w : G.L S) {N : Set (G.L S)} (hN : IsOpen N)
    (hwN : G.levelFibre w ⊆ N) :
    ∃ (β : G.PLFun S) (c : ℝ), c < 0 ∧ (∀ z ∈ G.levelFibre w, β.eval z < c) ∧
      {z | β.eval z ≤ 0} ⊆ N := by
  obtain ⟨β, hβ, hβN⟩ := exists_bump w hN hwN
  obtain ⟨z₀, hz₀, hmax⟩ := (isClosed_levelFibre w).isCompact.exists_isMaxOn
    ⟨w, mem_levelFibre_self w⟩ β.continuous_eval.continuousOn
  have hneg := hβ z₀ hz₀
  refine ⟨β, β.eval z₀ / 2, by linarith, fun z hz => ?_, hβN⟩
  have : β.eval z ≤ β.eval z₀ := hmax hz
  linarith

/-- The intersection of a saturated set with a finite union of sublevel sets of PL functions is saturated. -/
theorem IsSaturated.inter_exists_le {S : Finset Var} {ι : Type*} {K : Set (G.L S)}
    (hK : G.IsSaturated K) (F : Finset ι) (β : ι → G.PLFun S) (c : ι → ℝ) :
    G.IsSaturated (K ∩ {z | ∃ u ∈ F, (β u).eval z ≤ c u}) := by
  have e : {z | ∃ u ∈ F, (β u).eval z ≤ c u} = ⋃ u ∈ F, {z | (β u).eval z ≤ c u} := by
    ext z
    simp
  refine hK.inter ?_ ?_
  · rw [e]
    exact isClosed_biUnion_finset fun u _ => isClosed_le (β u).continuous_eval continuous_const
  · rintro z ⟨u, hu, hle⟩ z' h
    exact ⟨u, hu, by rw [(β u).eval_eq_of_mem_levelFibre h]; exact hle⟩

/-- The first part of Proposition 10.4.5: P1, P7 on `L_∅`, P8 and `Hyp(0, k)` give a model that sees `λ` on `K`. -/
theorem exists_model_of_hypersurfaceJoin (hG : G.GlobalHypotheses) {k : ℕ}
    (hJ : G.HypersurfaceJoin 0 k) {K : Set (G.L ∅)} (hK : G.IsSaturated K)
    (hKk : G.HasIndepLevels K k) {lam : G.L ∅ → ℝ} (hlam : lam ∈ G.Φ ∅) :
    ∃ s : G.M ∅, K ⊆ interior (G.Vis s lam) := by
  classical
  choose sv hsv using fun v : G.L ∅ => hG.chartsNearFibres v lam hlam
  choose β c hc hβc hβN using fun v : G.L ∅ => exists_bump_lt v isOpen_interior (hsv v)
  -- joining the local models one bump at a time
  have key : ∀ F : Finset (G.L ∅), ∃ s : G.M ∅,
      K ∩ {z | ∃ u ∈ F, (β u).eval z ≤ c u} ⊆ interior (G.Vis s lam) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      obtain ⟨s⟩ := G.nonempty ∅
      refine ⟨s, fun z hz => ?_⟩
      obtain ⟨u, hu, -⟩ := hz.2
      exact absurd hu (Finset.notMem_empty u)
    | insert v F _ ih =>
      obtain ⟨sF, hsF⟩ := ih
      set K' := K ∩ {z | ∃ u ∈ insert v F, (β u).eval z ≤ c u} with hK'
      have hK'sat : G.IsSaturated K' := hK.inter_exists_le _ β c
      have hK'k : G.HasIndepLevels K' k := hKk.mono inter_subset_left
      set ψ := β v with hψ
      set x := 2 * c v / 3 with hx
      set y := c v / 3 with hy
      have hcv := hc v
      have hxy : x < y := by rw [hx, hy]; linarith
      have hy0 : y < 0 := by rw [hy]; linarith
      have hcx : c v < x := by rw [hx]; linarith
      -- the new local model sees `λ'` where `ψ ≤ y`
      have h1 : K' ∩ {z | ψ.eval z ≤ y} ⊆ interior (G.Val (sv v)) := fun z hz =>
        interior_vis_subset_val (sv v) hlam (hβN v (show ψ.eval z ≤ 0 by
          linarith [show ψ.eval z ≤ y from hz.2]))
      obtain ⟨t₀, ht₀⟩ := exists_principal hG (hK'sat.inter_le ψ y) h1 (weight_mem hlam ψ)
      -- the old model sees `λ'` where `ψ ≥ x`
      have hsub : K' ∩ {z | x ≤ ψ.eval z} ⊆ K ∩ {z | ∃ u ∈ F, (β u).eval z ≤ c u} := by
        rintro z ⟨⟨hzK, u, hu, hle⟩, hzx⟩
        refine ⟨hzK, u, ?_, hle⟩
        rcases Finset.mem_insert.mp hu with h | hu
        · rw [h, ← hψ] at hle
          have : x ≤ ψ.eval z := hzx
          exfalso
          linarith
        · exact hu
      have h2 : K' ∩ {z | x ≤ ψ.eval z} ⊆ interior (G.Val sF) := fun z hz =>
        interior_vis_subset_val sF hlam (hsF (hsub hz))
      obtain ⟨t₁, ht₁⟩ := exists_principal hG (hK'sat.inter_ge ψ x) h2 (weight_mem hlam ψ)
      -- join across `ψ` and glue
      obtain ⟨x', hxx', hx'y, r, hr1, hr2⟩ :=
        hypersurfaceJoin_zero hJ hK'sat hK'k ψ hxy hlam ht₀ ht₁
      have hw : ∀ (s : G.M ∅) (z : G.L ∅), z ∈ interior (G.Vis s (G.weight lam ψ)) →
          z ∈ interior (G.Vis s lam) ∧ z ∈ interior (G.VisPL s ψ) := fun s z hz => by
        rwa [interior_vis_weight s hlam] at hz
      obtain ⟨r', hr's, hr'r⟩ := glue_interior_of hG.gluing (K := K') ψ hxx' (s := t₀) (t := r)
        (fun z hz => (hw t₀ z (ht₀ ⟨hz.1, le_trans hz.2 hx'y.le⟩)).2)
        (fun z hz => (hw r z (hr1 hz)).2)
        (fun z hz => mem_interior_mt_symm (hr2 hz))
      refine ⟨r', fun z hzK' => ?_⟩
      by_cases hzψ : ψ.eval z ≤ x'
      · exact mem_interior_vis_of_mt hlam (hr's ⟨hzK', hzψ⟩)
          (hw t₀ z (ht₀ ⟨hzK', le_trans hzψ hx'y.le⟩)).1
      · have hxz : x ≤ ψ.eval z := by linarith [not_le.mp hzψ]
        exact mem_interior_vis_of_mt hlam (hr'r ⟨hzK', hxz⟩) (hw r z (hr1 ⟨hzK', hxz⟩)).1
  -- finitely many bumps cover `K`
  obtain ⟨F, hF⟩ := hK.1.elim_finite_subcover (fun v => {z | (β v).eval z < c v})
    (fun v => isOpen_lt (β v).continuous_eval continuous_const)
    (fun z _ => mem_iUnion.mpr ⟨z, hβc z z (mem_levelFibre_self z)⟩)
  obtain ⟨s, hs⟩ := key F
  refine ⟨s, fun z hz => hs ⟨hz, ?_⟩⟩
  obtain ⟨u, hu, hlt⟩ := mem_iUnion₂.mp (hF hz)
  exact ⟨u, hu, le_of_lt hlt⟩

/-- Proposition 10.4.5 (global models). P1, P7 on `L_∅`, P8 and `Hyp(0, k)` imply `Glob(k)`. -/
theorem globalModels_of_hypersurfaceJoin (hG : G.GlobalHypotheses) {k : ℕ}
    (hJ : G.HypersurfaceJoin 0 k) : G.GlobalModels k := by
  intro K hK hKk lam hlam
  refine ⟨exists_model_of_hypersurfaceJoin hG hJ hK hKk hlam, fun ψ a' a s₀ ha h₀ => ?_⟩
  -- a model that sees `λ'` on `K ∩ {ψ ≥ a'}`
  have hK₃ : G.IsSaturated (K ∩ {z | a' ≤ ψ.eval z}) := hK.inter_ge ψ a'
  obtain ⟨t', ht'⟩ := exists_model_of_hypersurfaceJoin hG hJ hK₃ (hKk.mono inter_subset_left) hlam
  obtain ⟨t, ht⟩ := exists_principal hG hK₃ (ht'.trans (interior_vis_subset_val t' hlam))
    (weight_mem hlam ψ)
  have hs₀ : K ∩ {z | ψ.eval z ≤ a} ⊆ interior (G.Vis s₀ (G.weight lam ψ)) := by
    rw [interior_vis_weight s₀ hlam]
    exact h₀
  obtain ⟨x', hax', hx'a, r, hr1, hr2⟩ := hypersurfaceJoin_zero hJ hK hKk ψ ha hlam hs₀ ht
  have hw : ∀ (s : G.M ∅) (z : G.L ∅), z ∈ interior (G.Vis s (G.weight lam ψ)) →
      z ∈ interior (G.Vis s lam) ∧ z ∈ interior (G.VisPL s ψ) := fun s z hz => by
    rwa [interior_vis_weight s hlam] at hz
  obtain ⟨r', hr's, hr'r⟩ := glue_interior_of hG.gluing (K := K) ψ hax' (s := s₀) (t := r)
    (fun z hz => (h₀ ⟨hz.1, le_trans hz.2 hx'a.le⟩).2)
    (fun z hz => (hw r z (hr1 hz)).2)
    (fun z hz => mem_interior_mt_symm (hr2 hz))
  refine ⟨r', fun z hz => ?_, fun z hz => hr's ⟨hz.1, le_trans hz.2 hax'.le⟩⟩
  by_cases hzψ : ψ.eval z ≤ x'
  · exact mem_interior_vis_of_mt hlam (hr's ⟨hz, hzψ⟩) (h₀ ⟨hz, le_trans hzψ hx'a.le⟩).1
  · have hxz : a' ≤ ψ.eval z := by linarith [not_le.mp hzψ]
    exact mem_interior_vis_of_mt hlam (hr'r ⟨hz, hxz⟩) (hw r z (hr1 ⟨hz, hxz⟩)).1

end PatchingSystem

end Patching

end Singularity

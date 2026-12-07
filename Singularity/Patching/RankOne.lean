/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Global
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The case of rank one

This file proves Proposition 10.2.4 of Volume 10 of the handbook, the case `D = 1`: the abstract patching theorem holds for a patching system that satisfies P1, P3 with `D = 1`, P7 on `L_∅` with no family, and P8.

Under P3 with `D = 1` every PL function takes rational values on `L_∅` (Step 1 of the book). So an irrational level of a PL function is empty, and over a compact set a whole band around it is empty. Two models that see a PL function below and above such a band glue across it by Lemma 10.3.5(a) with nothing to match (Step 2). This is `Hyp(0, k)` of Definition 10.4.1, and Steps 3 to 6 of the book are the proof of Proposition 10.4.5, which gives `Glob(k)`.

## Main results

* `PatchingSystem.RankOneHypotheses`: P1, P3 with `D = 1`, P7 on `L_∅` with no family, and P8.
* `PatchingSystem.RankOneHypotheses.exists_eval_eq_rat`: Step 1, PL functions take rational values.
* `PatchingSystem.RankOneHypotheses.exists_join`: Step 2, joining across an empty level.
* `PatchingSystem.RankOneHypotheses.hypersurfaceJoin`: `Hyp(0, k)` for every `k`.
* `Patching.rankOne_patching`: Proposition 10.2.4, the conclusion of Theorem 10.2.1.
* `Patching.exists_visible_univ_of_rankOne`: the absolute form.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {D : ℕ}

open PLFun

variable (G) in
/-- The hypotheses of Proposition 10.2.4: P1, P7 on `L_∅` with no family, P8, and P3 with `D = 1`. -/
structure RankOneHypotheses : Prop extends G.GlobalHypotheses where
  /-- P3 with `D = 1`. -/
  rationalRank : ∀ (w : G.L ∅) (n : ℕ) (ψ : Fin n → G.PLFun ∅),
    LinearIndependent ℚ (fun j => (ψ j).eval w) → n ≤ 1

/-- P1 to P8 with `D ≤ 1` contain the hypotheses of Proposition 10.2.4. -/
theorem Hypotheses.rankOneHypotheses (hG : G.Hypotheses D) (hD : D ≤ 1) :
    G.RankOneHypotheses where
  toGlobalHypotheses := hG.globalHypotheses
  rationalRank := by
    intro w n ψ hψ
    exact (hG.rationalRank w n ψ hψ).trans hD

namespace RankOneHypotheses

variable (hR : G.RankOneHypotheses)
include hR

/-- Step 1 of Proposition 10.2.4: every PL function on `L_∅` takes rational values. -/
theorem exists_eval_eq_rat (ψ : G.PLFun ∅) (w : G.L ∅) : ∃ q : ℚ, ψ.eval w = q := by
  by_contra h
  rw [not_exists] at h
  have e : (fun j : Fin 2 => ((![const 1, ψ] : Fin 2 → G.PLFun ∅) j).eval w) =
      ![(1 : ℝ), ψ.eval w] := by
    funext j
    fin_cases j <;> simp
  have hli : LinearIndependent ℚ
      (fun j : Fin 2 => ((![const 1, ψ] : Fin 2 → G.PLFun ∅) j).eval w) := by
    rw [e, LinearIndependent.pair_iff]
    intro a b hab
    rw [Rat.smul_def, Rat.smul_def] at hab
    by_cases hb : b = 0
    · subst hb
      refine ⟨?_, rfl⟩
      exact_mod_cast (show (a : ℝ) = 0 by simpa using hab)
    · exfalso
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      have h1 : ψ.eval w = -(a : ℝ) / b := by
        rw [eq_div_iff hb']
        linarith
      exact h (-a / b) (by rw [h1]; push_cast; ring)
  have := hR.rationalRank w 2 _ hli
  omega

/-- An irrational level of a PL function on `L_∅` is empty. -/
theorem eval_ne_of_irrational (ψ : G.PLFun ∅) {c : ℝ} (hc : Irrational c) (w : G.L ∅) :
    ψ.eval w ≠ c := by
  obtain ⟨q, hq⟩ := hR.exists_eval_eq_rat ψ w
  rw [hq]
  exact fun h => hc.ne_rat q h.symm

/-- Step 2 of Proposition 10.2.4, joining across an empty level. Let `K ⊆ L_∅` be compact, `x < y`, and let `s` see `ψ` near `K ∩ {ψ ≤ y}` and `t` see `ψ` near `K ∩ {ψ ≥ x}`. Then there are `x < b < c < y` and a model `r` that matches `s` near `K ∩ {ψ ≤ c}` and `t` near `K ∩ {ψ ≥ b}`. -/
theorem exists_join {K : Set (G.L ∅)} (hK : IsCompact K) (ψ : G.PLFun ∅) {x y : ℝ} (hxy : x < y)
    {s t : G.M ∅} (hs : K ∩ {z | ψ.eval z ≤ y} ⊆ interior (G.VisPL s ψ))
    (ht : K ∩ {z | x ≤ ψ.eval z} ⊆ interior (G.VisPL t ψ)) :
    ∃ b c : ℝ, x < b ∧ b < c ∧ c < y ∧ ∃ r : G.M ∅,
      K ∩ {z | ψ.eval z ≤ c} ⊆ interior (G.Mt r s) ∧
      K ∩ {z | b ≤ ψ.eval z} ⊆ interior (G.Mt r t) := by
  obtain ⟨c₀, hirr, hxc, hcy⟩ := exists_irrational_btwn hxy
  -- a band around the irrational level `c₀` misses `K`
  obtain ⟨d, hd, hdK⟩ := exists_pos_sublevel_subset (A := K) (N := ∅)
    (f := fun z => |ψ.eval z - c₀|) hK isOpen_empty
    (ψ.continuous_eval.sub continuous_const).abs.continuousOn (fun z hz => by
      have h0 : |ψ.eval z - c₀| ≤ 0 := hz.2
      have h1 : ψ.eval z = c₀ := by
        have := abs_nonpos_iff.mp h0
        linarith
      exact (hR.eval_ne_of_irrational ψ hirr z h1).elim)
  set e := min d (min (c₀ - x) (y - c₀)) / 2 with he
  have hm1 : min d (min (c₀ - x) (y - c₀)) ≤ d := min_le_left _ _
  have hm2 : min d (min (c₀ - x) (y - c₀)) ≤ c₀ - x :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : min d (min (c₀ - x) (y - c₀)) ≤ y - c₀ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hm0 : 0 < min d (min (c₀ - x) (y - c₀)) :=
    lt_min hd (lt_min (by linarith) (by linarith))
  have he0 : 0 < e := by rw [he]; linarith
  have hxb : x < c₀ - e := by rw [he]; linarith
  have hcy' : c₀ + e < y := by rw [he]; linarith
  have hband : ∀ z ∈ K, c₀ - e ≤ ψ.eval z → ψ.eval z ≤ c₀ + e → False := by
    intro z hz h1 h2
    have hed : e ≤ d := by rw [he]; linarith
    have : |ψ.eval z - c₀| ≤ d := by
      rw [abs_le]
      constructor <;> linarith
    exact hdK ⟨hz, this⟩
  obtain ⟨r, hr1, hr2⟩ := glue_interior_of hR.gluing (K := K) ψ
    (show c₀ - e < c₀ + e by linarith) (s := s) (t := t)
    (fun z hz => hs ⟨hz.1, show ψ.eval z ≤ y by linarith [show ψ.eval z ≤ c₀ + e from hz.2]⟩)
    (fun z hz => ht ⟨hz.1, show x ≤ ψ.eval z by linarith [show c₀ - e ≤ ψ.eval z from hz.2]⟩)
    (fun z hz => (hband z hz.1 hz.2.1 hz.2.2).elim)
  exact ⟨c₀ - e, c₀ + e, hxb, by linarith, hcy', r, hr1, hr2⟩

/-- `Hyp(0, k)` holds for every `k` under the hypotheses of Proposition 10.2.4. -/
theorem hypersurfaceJoin (k : ℕ) : G.HypersurfaceJoin 0 k := by
  intro K hK _ B ψ x y hxy lam hlam s t hs ht _
  have hw : (fun z : G.L (cubeVars 0) => G.weight lam ψ (G.base z)) = G.weight lam ψ :=
    funext fun z => by rw [base_zero]
  rw [boxSet_zero, hw] at hs ht
  have hvis : ∀ (s : G.M ∅) (z : G.L ∅), z ∈ interior (G.Vis s (G.weight lam ψ)) →
      z ∈ interior (G.VisPL s ψ) := fun s z hz => by
    rw [interior_vis_weight s hlam] at hz
    exact hz.2
  obtain ⟨b, c, hxb, hbc, hcy, r, hr1, hr2⟩ := hR.exists_join hK.isCompact ψ hxy (s := s) (t := t)
    (fun z hz => hvis s z (hs hz)) (fun z hz => hvis t z (ht hz))
  refine ⟨b, c, r, hxb, hbc, hcy, ?_, ?_, ?_, ?_⟩
  · rw [boxSet_zero, hw]
    intro z hz
    by_cases h : ψ.eval z ≤ c
    · exact mem_interior_vis_of_mt (weight_mem hlam ψ) (hr1 ⟨hz.1, h⟩)
        (hs ⟨hz.1, show ψ.eval z ≤ y by linarith⟩)
    · exact mem_interior_vis_of_mt (weight_mem hlam ψ)
        (hr2 ⟨hz.1, show b ≤ ψ.eval z by linarith [not_le.mp h]⟩) (ht hz)
  · rw [boxSet_zero]
    exact fun z hz => hr1 ⟨hz.1, show ψ.eval z ≤ c by linarith [hz.2.2]⟩
  · rw [boxSet_zero]
    exact fun z hz => hr2 ⟨hz.1, show b ≤ ψ.eval z by linarith [show c ≤ ψ.eval z from hz.2]⟩
  · rw [boxBoundary_zero]
    exact empty_subset _

/-- `Glob(k)` holds for every `k` under the hypotheses of Proposition 10.2.4. -/
theorem globalModels (k : ℕ) : G.GlobalModels k :=
  globalModels_of_hypersurfaceJoin hR.toGlobalHypotheses (hR.hypersurfaceJoin k)

end RankOneHypotheses

end PatchingSystem

open PatchingSystem

/-- Proposition 10.2.4, the case `D = 1`. Let `G` satisfy P1, P3 with `D = 1`, P7 on `L_∅` with no family, and P8. Then the conclusion of Theorem 10.2.1 holds: for log functions `λ, α, β` on `L_∅`, `x' < x` and a model `s₀` that sees `λ`, `α` and `β` on a neighbourhood of each point of `{α - β ≤ x}`, some model `s` sees `λ` at every point and matches `s₀` on a neighbourhood of each point of `{α - β ≤ x'}`. -/
theorem rankOne_patching {G : PatchingSystem.{u, v}} (hR : G.RankOneHypotheses)
    {lam α β : G.L ∅ → ℝ} (hlam : lam ∈ G.Φ ∅) (hα : α ∈ G.Φ ∅) (hβ : β ∈ G.Φ ∅)
    {x' x : ℝ} (hx : x' < x) (s₀ : G.M ∅)
    (hs₀ : {z | α z - β z ≤ x} ⊆ interior (G.Vis s₀ lam) ∩ interior (G.Vis s₀ α) ∩
      interior (G.Vis s₀ β)) :
    ∃ s : G.M ∅, G.Vis s lam = univ ∧ {z | α z - β z ≤ x'} ⊆ interior (G.Mt s s₀) := by
  let ψ : G.PLFun ∅ := ⟨α, β, hα, hβ⟩
  obtain ⟨-, hrel⟩ := hR.globalModels 0 univ isSaturated_univ (hasIndepLevels_zero univ) lam hlam
  obtain ⟨s, hs, hss₀⟩ := hrel ψ x' x s₀ hx (fun z hz => by
    have h := hs₀ (show α z - β z ≤ x from hz.2)
    refine ⟨h.1.1, ?_⟩
    rw [interior_visPL]
    exact ⟨h.1.2, h.2⟩)
  exact ⟨s, eq_univ_of_univ_subset (hs.trans interior_subset),
    fun z hz => hss₀ ⟨mem_univ z, hz⟩⟩

/-- The absolute form of Proposition 10.2.4: under its hypotheses, for every log function `λ` on `L_∅` some model sees `λ` at every point. -/
theorem exists_visible_univ_of_rankOne {G : PatchingSystem.{u, v}} (hR : G.RankOneHypotheses)
    {lam : G.L ∅ → ℝ} (hlam : lam ∈ G.Φ ∅) : ∃ s : G.M ∅, G.Vis s lam = univ := by
  obtain ⟨s, hs, -⟩ := rankOne_patching hR hlam (G.zero_mem ∅) (G.zero_mem ∅)
    (show (-2 : ℝ) < -1 by norm_num) (G.nonempty ∅).some
    (fun z hz => by
      have h : (0 : ℝ) - 0 ≤ -1 := hz
      norm_num at h)
  exact ⟨s, hs⟩

end Patching

end Singularity

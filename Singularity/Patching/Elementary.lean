/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Saturated
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Rat.Cast.Order

/-!
# The elementary facts

This file proves Lemma 10.3.1 of Volume 10 of the handbook.

## Main results

* `Patching.exists_pos_sublevel_subset`: (a), a compactness statement: if `A ∩ {f ≤ 0} ⊆ N` with `A` compact and `N` open, then `A ∩ {f ≤ d} ⊆ N` for some `d > 0`.
* `PatchingSystem.eq_empty_of_indepLevels_ge`: (b), under P3 a set with `k ≥ D` independent levels is empty.
* `PatchingSystem.exists_level_indep`: (c), a generic level of a PL function adds an independent level.
* `PatchingSystem.exists_indep_values`: (d), a point of a set with `k` independent levels has `k + 1` log functions with independent values.
* `PatchingSystem.exists_bump`: (e), bumps near a level fibre.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

/-- Lemma 10.3.1(a). Let `A` be compact, `N` open and `f` continuous on `A` with `A ∩ {f ≤ 0} ⊆ N`. Then `A ∩ {f ≤ d} ⊆ N` for some `d > 0`. -/
theorem exists_pos_sublevel_subset {X : Type*} [TopologicalSpace X] {A N : Set X} {f : X → ℝ}
    (hA : IsCompact A) (hN : IsOpen N) (hf : ContinuousOn f A) (h : A ∩ {z | f z ≤ 0} ⊆ N) :
    ∃ d > 0, A ∩ {z | f z ≤ d} ⊆ N := by
  rcases (A \ N).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun z hz => ?_⟩
    by_contra hzN
    have : z ∈ A \ N := ⟨hz.1, hzN⟩
    rw [he] at this
    exact this
  · obtain ⟨z₀, hz₀, hmin⟩ := (hA.diff hN).exists_isMinOn hne (hf.mono sdiff_subset)
    have hpos : 0 < f z₀ := by
      by_contra hle
      exact hz₀.2 (h ⟨hz₀.1, not_lt.mp hle⟩)
    refine ⟨f z₀ / 2, half_pos hpos, fun z hz => ?_⟩
    by_contra hzN
    have h1 : f z₀ ≤ f z := hmin ⟨hz.1, hzN⟩
    have h2 : f z ≤ f z₀ / 2 := hz.2
    linarith

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {S : Finset Var}

open PLFun

/-- Lemma 10.3.1(b). If P3 holds with the bound `D`, every set with `k ≥ D` independent levels is empty. -/
theorem eq_empty_of_indepLevels_ge {D : ℕ} (hG : G.Hypotheses D) {K : Set (G.L ∅)} {k : ℕ}
    (hK : G.HasIndepLevels K k) (hk : D ≤ k) : K = ∅ := by
  obtain ⟨φ, c, hφ, hc⟩ := hK
  by_contra hne
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr hne
  have e : (fun j => (Fin.cons (const 1) φ : Fin (k + 1) → G.PLFun ∅) j |>.eval z) =
      (Fin.cons (1 : ℝ) c : Fin (k + 1) → ℝ) := by
    funext j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · simp [hφ l z hz]
  have := hG.rationalRank z (k + 1) _ (by rw [e]; exact hc)
  omega

/-- Lemma 10.3.1(c). If `K` has `k` independent levels, `ψ` is a PL function and `x < y`, then some level `c ∈ (x, y)` of `ψ` cuts out a subset of `K` with `k + 1` independent levels. -/
theorem exists_level_indep {K : Set (G.L ∅)} {k : ℕ} (hK : G.HasIndepLevels K k)
    (ψ : G.PLFun ∅) {x y : ℝ} (hxy : x < y) :
    ∃ c ∈ Ioo x y, G.HasIndepLevels (K ∩ {z | ψ.eval z = c}) (k + 1) := by
  obtain ⟨φ, c, hφ, hc⟩ := hK
  have hcount : (range fun q : Fin (k + 1) → ℚ =>
      ∑ i, q i • (Fin.cons (1 : ℝ) c : Fin (k + 1) → ℝ) i).Countable := countable_range _
  obtain ⟨c₀, hc₀, hc₀'⟩ := (hcount.dense_compl ℝ).exists_between hxy
  refine ⟨c₀, hc₀', Fin.snoc φ ψ, Fin.snoc c c₀, ?_, ?_⟩
  · intro l z hz
    refine Fin.lastCases ?_ (fun j => ?_) l
    · simp only [Fin.snoc_last]
      exact hz.2
    · simp only [Fin.snoc_castSucc]
      exact hφ j z hz.1
  · rw [Fin.cons_snoc_eq_snoc_cons, linearIndependent_finSnoc]
    refine ⟨hc, fun hmem => hc₀ ?_⟩
    obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
    exact ⟨q, hq⟩

/-- Lemma 10.3.1(d). If `K` has `k` independent levels and `w ∈ K`, there are `k + 1` log functions whose values at `w` are linearly independent over `ℚ`. -/
theorem exists_indep_values {K : Set (G.L ∅)} {k : ℕ} (hK : G.HasIndepLevels K k) {w : G.L ∅}
    (hw : w ∈ K) : ∃ lam : Fin (k + 1) → (G.L ∅ → ℝ), (∀ j, lam j ∈ G.Φ ∅) ∧
      LinearIndependent ℚ (fun j => lam j w) := by
  obtain ⟨φ, c, hφ, hc⟩ := hK
  set Y0 : Set ℝ := insert (-1) (range (fun l => (φ l).pos w) ∪ range (fun l => (φ l).neg w))
    with hY0def
  have hY0fin : Y0.Finite := ((finite_range _).union (finite_range _)).insert _
  have hY0 : ∀ y ∈ Y0, ∃ f ∈ G.Φ ∅, f w = y := by
    intro y hy
    rcases hy with rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨_, G.neg_one_mem ∅, rfl⟩
    · exact ⟨_, (φ l).pos_mem, rfl⟩
    · exact ⟨_, (φ l).neg_mem, rfl⟩
  have hspan : range (Fin.cons (1 : ℝ) c : Fin (k + 1) → ℝ) ⊆ Submodule.span ℚ Y0 := by
    rintro _ ⟨j, rfl⟩
    refine Fin.cases ?_ (fun l => ?_) j
    · have h1 : (-1 : ℝ) ∈ Submodule.span ℚ Y0 := Submodule.subset_span (mem_insert _ _)
      have h2 := Submodule.neg_mem _ h1
      simpa using h2
    · have hp : (φ l).pos w ∈ Submodule.span ℚ Y0 :=
        Submodule.subset_span (mem_insert_of_mem _ (Or.inl ⟨l, rfl⟩))
      have hn : (φ l).neg w ∈ Submodule.span ℚ Y0 :=
        Submodule.subset_span (mem_insert_of_mem _ (Or.inr ⟨l, rfl⟩))
      have := Submodule.sub_mem _ hp hn
      simp only [Fin.cons_succ]
      rw [← hφ l w hw]
      exact this
  obtain ⟨b, hbY, hbspan, hbli⟩ := exists_linearIndependent ℚ Y0
  have hbfin : b.Finite := hY0fin.subset hbY
  let _ : Fintype b := hbfin.fintype
  have hcard := linearIndependent_le_span' _ hc b (by rw [hbspan]; exact hspan)
  have hle : k + 1 ≤ Fintype.card b := by
    simpa using hcard
  let e : Fin (k + 1) → b := fun j => (Fintype.equivFin b).symm (Fin.castLE hle j)
  have he : Function.Injective e := by
    intro j j' h
    exact Fin.castLE_injective hle ((Fintype.equivFin b).symm.injective h)
  choose f hf hfw using fun j => hY0 (e j) (hbY (e j).2)
  refine ⟨f, hf, ?_⟩
  have : (fun j => f j w) = (fun y : b => (y : ℝ)) ∘ e := by
    funext j
    exact hfw j
  rw [this]
  exact hbli.comp e he

/-- Lemma 10.3.1(e), bumps. For `w ∈ L_S` and an open `N ⊇ Fib(w)` there is a PL function `β` with `β < 0` on `Fib(w)` and `{β ≤ 0} ⊆ N`. -/
theorem exists_bump (w : G.L S) {N : Set (G.L S)} (hN : IsOpen N) (hwN : G.levelFibre w ⊆ N) :
    ∃ β : G.PLFun S, (∀ z ∈ G.levelFibre w, β.eval z < 0) ∧ {z | β.eval z ≤ 0} ⊆ N := by
  have hsep : ∀ z : ↥Nᶜ, ∃ φ : G.PLFun S, 0 < φ.eval w ∧ φ.eval z < 0 := by
    rintro ⟨z, hz⟩
    have hz' : z ∉ G.levelFibre w := fun h => hz (hwN h)
    simp only [levelFibre, mem_ofPred_eq, not_forall] at hz'
    obtain ⟨f, hf, hne⟩ := hz'
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      refine ⟨sub (ofLog f hf) (const r), ?_, ?_⟩ <;> simp <;> linarith
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
      refine ⟨sub (const r) (ofLog f hf), ?_, ?_⟩ <;> simp <;> linarith
  choose φ hφw hφz using hsep
  let U : ↥Nᶜ → Set (G.L S) := fun i => {u | (φ i).eval u < 0}
  have hU : ∀ i, IsOpen (U i) := fun i => isOpen_lt (φ i).continuous_eval continuous_const
  have hcover : Nᶜ ⊆ ⋃ i, U i := fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, hφz ⟨z, hz⟩⟩
  obtain ⟨t, ht⟩ := hN.isClosed_compl.isCompact.elim_finite_subcover U hU hcover
  classical
  have key : ∀ t : Finset ↥Nᶜ, ∃ β : G.PLFun S, (∀ z ∈ G.levelFibre w, β.eval z < 0) ∧
      ∀ u, β.eval u ≤ 0 → ∀ i ∈ t, u ∉ U i := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨const (-1), fun z _ => ?_, fun u _ i hi => absurd hi (Finset.notMem_empty i)⟩
      simp
    | insert i t _ ih =>
      obtain ⟨β, hβ, hβU⟩ := ih
      refine ⟨PLFun.sup β (PLFun.negate (φ i)), fun z hz => ?_, fun u hu j hj => ?_⟩
      · simp only [eval_sup, eval_negate, max_lt_iff]
        refine ⟨hβ z hz, ?_⟩
        rw [(φ i).eval_eq_of_mem_levelFibre hz]
        linarith [hφw i]
      · simp only [eval_sup, eval_negate, max_le_iff] at hu
        rcases Finset.mem_insert.mp hj with rfl | hj
        · show ¬ (φ j).eval u < 0
          linarith
        · exact hβU u hu.1 j hj
  obtain ⟨β, hβ, hβU⟩ := key t
  refine ⟨β, hβ, fun u hu => ?_⟩
  by_contra huN
  obtain ⟨i, hi, hui⟩ := mem_iUnion₂.mp (ht huN)
  exact hβU u hu i hi hui

end PatchingSystem

end Patching

end Singularity

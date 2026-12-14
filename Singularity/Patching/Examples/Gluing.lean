/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Examples.NonCompact

/-!
# P1 is needed

This file formalizes Example 10.5.3 of Volume 10 of the handbook. The base `L_∅` is the discrete space `{0, 1}`, here `Bool` with `false` for `0`, and `L_S = {0, 1} × ∏_{v ∈ S} [-N_v, 0]`. The log functions are the nonpositive continuous functions whose values at `z` lie in the `ℚ`-span of `1` and the coordinates of `z`; they include the function `λ` with `λ(z) = -1` if `z_0 = 0` and `λ(z) = -2` if `z_0 = 1`. There are two models, `a = false` and `b = true`. The model `a` sees every function on `{z_0 = 0}`, the model `b` on `{z_0 = 1}`, and `ρ(t, W; z)` holds when `t = W` and `z` lies in the valid locus of `t`.

These data form a patching system that satisfies P2 to P8, with `D = 1` in P3. P1 fails, and no model sees `λ` at both points of `L_∅`. So P1 cannot be dropped from the abstract patching theorem.

## Main definitions

* `Examples.Gluing`: the statement of P1 for a patching system.
* `Examples.gluingSystem`: the patching system of Example 10.5.3.

## Main results

* `Examples.gluingSystem_hypotheses`: P1 is the only hypothesis that can fail.
* `Examples.not_gluing`: P1 fails.
* `Examples.gluing_needed`: Example 10.5.3.
-/

open Set Submodule

namespace Singularity

namespace Patching

namespace Examples

/-- P1 (gluing) for a patching system. -/
def Gluing (G : PatchingSystem.{0, 0}) : Prop :=
  ∀ {S : Finset Var} (C : Set (G.L S)) (ψ : G.PLFun S) (x y : ℝ) (s t : G.M S), x < y →
    C ∩ {z | ψ.eval z ≤ y} ⊆ G.VisPL s ψ → C ∩ {z | x ≤ ψ.eval z} ⊆ G.VisPL t ψ →
    C ∩ {z | x ≤ ψ.eval z ∧ ψ.eval z ≤ y} ⊆ G.Mt s t →
    ∃ r : G.M S, C ∩ {z | ψ.eval z ≤ y} ⊆ G.Mt r s ∧ C ∩ {z | x ≤ ψ.eval z} ⊆ G.Mt r t

/-- The data of Example 10.5.3: the model `s` sees every function on `{z_0 = s}`. -/
abbrev gluingData : PatchingData.{0, 0} :=
  simpleData Bool (fun _ => 1) Bool (fun s => {s}) (fun t W x => t = W ∧ x = t)

instance compactSpace_gluingData (S : Finset Var) : CompactSpace (gluingData.L S) :=
  inferInstanceAs (CompactSpace (ExL Bool S))

/-- The patching system of Example 10.5.3. -/
abbrev gluingSystem : PatchingSystem.{0, 0} :=
  gluingData.toSystem

/-- The log function `λ`: `-1` on `{z_0 = 0}` and `-2` on `{z_0 = 1}`. -/
def gluingLam {S : Finset Var} (z : ExL Bool S) : ℝ :=
  cond z.1 (-2) (-1)

theorem isExLog_gluingLam {S : Finset Var} : IsExLog (fun _ : Bool => (1 : ℝ)) (gluingLam (S := S)) where
  continuous := (continuous_of_discreteTopology (f := fun b : Bool => cond b (-2 : ℝ) (-1))).comp
    continuous_fst
  nonpos z := by
    obtain ⟨b, _⟩ := z
    cases b <;> norm_num [gluingLam]
  mem_span z := by
    obtain ⟨b, c⟩ := z
    have h1 : (-1 : ℝ) ∈ span ℚ (exValues (fun _ : Bool => (1 : ℝ)) (b, c)) :=
      neg_mem (subset_span (one_mem_exValues _))
    cases b
    · exact h1
    · show (-2 : ℝ) ∈ _
      rw [show (-2 : ℝ) = -1 + -1 by norm_num]
      exact add_mem h1 h1

/-- Points in one level fibre have the same first coordinate, because `λ` separates the two values. -/
theorem gluing_fst_eq {S : Finset Var} {z w : ExL Bool S} (h : z ∈ gluingData.levelFibre w) :
    z.1 = w.1 := by
  have h' := h _ isExLog_gluingLam
  obtain ⟨a, _⟩ := z
  obtain ⟨b, _⟩ := w
  cases a <;> cases b <;> first | rfl | norm_num [gluingLam] at h'

theorem gluing_vis_subset_interior {S : Finset Var} (s : Bool) :
    {z : ExL Bool S | z.1 ∈ ({s} : Set Bool)} ⊆ interior {z : ExL Bool S | z.1 ∈ ({s} : Set Bool)} :=
  interior_maximal subset_rfl ((isOpen_discrete _).preimage continuous_fst)

/-- The system of Example 10.5.3 satisfies P2 to P8, with `D = 1` in P3: with P1 it would satisfy all the hypotheses. -/
theorem gluingSystem_hypotheses (h1 : Gluing gluingSystem) : gluingSystem.Hypotheses 1 where
  gluing := h1
  sliceGluing := by
    intro S v hv α β f _ _ _ Ξ s₁ s₂
    refine ⟨Ξ, fun w h₁ h₂ hfib => ?_⟩
    obtain ⟨u, hu, hcu⟩ := exists_lift (Finset.subset_insert v S) w (fun _ => α w - β w) (by
      intro x hx hxS
      obtain rfl : x = v := by simpa [hxS] using hx
      exact ⟨h₁.le, h₂.le⟩)
    have hΞ : u ∈ {z : ExL Bool _ | z.1 ∈ ({Ξ} : Set Bool)} := (hfib ⟨hu, by
      show exCoord _ v u = _
      rw [exCoord_of_mem (Finset.mem_insert_self v S)]
      exact hcu v _ hv⟩).1.1
    subst hu
    exact ⟨hΞ, fun s _ hsα _ _ => ⟨hΞ, hsα⟩⟩
  rationalRank w n ψ hψ :=
    (simpleData_rationalRank w
      (fun j => (⟨(ψ j).pos, (ψ j).neg, (ψ j).pos_mem, (ψ j).neg_mem⟩ : gluingData.PLFun ∅))
      hψ).trans (by simp)
  localBox := by
    intro i w Ξ f _ Q B _ hQne hQ1 hN
    obtain ⟨q, hq⟩ := hQne
    obtain ⟨u, hu, hcu⟩ := exists_lift_cube w q (hQ1 q hq)
    have hcube : gluingSystem.cubeCoords i u = q := funext hcu
    have hbase : gluingSystem.base u ∈ gluingSystem.levelFibre w := by
      rw [← hu]
      exact fun _ _ => rfl
    have hΞ : w.1 = Ξ := by
      have h := interior_subset (hN u hbase (hcube ▸ hq))
      rw [← hu]
      exact h
    refine ⟨∅, fun _ => 0, Ξ, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (Finset.notMem_empty _ h).elim, fun z hz _ _ => ?_⟩
    have hzΞ : z.1 = Ξ := (gluing_fst_eq hz).trans hΞ
    exact ⟨hzΞ, fun _ => ⟨rfl, hzΞ⟩⟩
  extension := by
    intro S t W K₀ hK₀ hρ
    obtain ⟨j, hjS⟩ := exists_aux_notMem S
    refine ⟨Var.aux j 1, hjS, -7 / 4, -5 / 4, t, by norm_num [Var.bound], by norm_num,
      by norm_num, fun u => ⟨fun hu _ => hK₀ hu, fun hu _ => ⟨hu, hu⟩, fun hu _ _ => ?_⟩⟩
    obtain ⟨rfl, h⟩ := hρ _ hu
    exact ⟨h, h⟩
  thickening := by
    intro S Z ψ _ C hC _
    exact ⟨Z, fun z hz => gluing_vis_subset_interior Z (hC hz), fun z hz => ⟨hz, hz⟩⟩
  familyPrincipalization := by
    intro i n K₀ K ψ a' a f s₀ s ha _ _ _ hK₀ hK h₃
    have h0 : ∀ z ∈ K₀, z ∈ {z : ExL Bool (cubeVars i) | z.1 ∈ ({s₀} : Set Bool)} :=
      fun z hz => (interior_subset (hK₀ hz)).1
    have hl : ∀ l, ∀ z ∈ K l, z ∈ {z : ExL Bool (cubeVars i) | z.1 ∈ ({s l} : Set Bool)} :=
      fun l z hz => (interior_subset (hK l hz)).1
    refine ⟨s₀, s, ⟨fun z hz => ⟨gluing_vis_subset_interior s₀ (h0 z hz),
        gluing_vis_subset_interior s₀ (h0 z hz)⟩, inter_subset_right⟩,
      fun l => ⟨fun z hz => ⟨gluing_vis_subset_interior (s l) (hl l z hz),
        gluing_vis_subset_interior (s l) (hl l z hz)⟩, inter_subset_right,
        fun z hz => (h₃ l ⟨hz.1, le_trans hz.2 ha.le⟩).2⟩⟩
  chartsNearFibres w f _ := ⟨w.1, fun z hz => gluing_vis_subset_interior w.1 (gluing_fst_eq hz)⟩

/-- The PL function `λ - 0`. -/
def gluingPL : gluingSystem.PLFun ∅ :=
  ⟨gluingLam, fun _ => 0, isExLog_gluingLam, isExLog_zero⟩

theorem gluingPL_eval_false (c) : gluingPL.eval ((false, c) : ExL Bool ∅) = -1 := by
  simp [gluingPL, PatchingSystem.PLFun.eval, gluingLam]

theorem gluingPL_eval_true (c) : gluingPL.eval ((true, c) : ExL Bool ∅) = -2 := by
  simp [gluingPL, PatchingSystem.PLFun.eval, gluingLam]

/-- The point of `L_∅` with first coordinate `b`. -/
def gluingPt (b : Bool) : ExL Bool ∅ :=
  (b, fun v => (Finset.notMem_empty _ v.2).elim)

/-- P1 fails for the system of Example 10.5.3: the models `b` and `a` see `λ` on `{λ ≤ -5/4}` and on `{λ ≥ -7/4}`, the band between is empty, and no model matches both. -/
theorem not_gluing : ¬ Gluing gluingSystem := by
  intro h
  have hA : univ ∩ {z | gluingPL.eval z ≤ -5 / 4} ⊆ gluingSystem.VisPL true gluingPL := by
    rintro ⟨b, c⟩ ⟨-, hz⟩
    cases b
    · have hz' : gluingPL.eval ((false, c) : ExL Bool ∅) ≤ -5 / 4 := hz
      rw [gluingPL_eval_false] at hz'
      norm_num at hz'
    · exact ⟨rfl, rfl⟩
  have hB : univ ∩ {z | -7 / 4 ≤ gluingPL.eval z} ⊆ gluingSystem.VisPL false gluingPL := by
    rintro ⟨b, c⟩ ⟨-, hz⟩
    cases b
    · exact ⟨rfl, rfl⟩
    · have hz' : -7 / 4 ≤ gluingPL.eval ((true, c) : ExL Bool ∅) := hz
      rw [gluingPL_eval_true] at hz'
      norm_num at hz'
  have hC : univ ∩ {z | -7 / 4 ≤ gluingPL.eval z ∧ gluingPL.eval z ≤ -5 / 4} ⊆
      gluingSystem.Mt true false := by
    rintro ⟨b, c⟩ ⟨-, hz⟩
    have hz' : -7 / 4 ≤ gluingPL.eval ((b, c) : ExL Bool ∅) ∧
        gluingPL.eval ((b, c) : ExL Bool ∅) ≤ -5 / 4 := hz
    cases b
    · rw [gluingPL_eval_false] at hz'
      norm_num at hz'
    · rw [gluingPL_eval_true] at hz'
      norm_num at hz'
  obtain ⟨r, h₁, h₂⟩ := h univ gluingPL (-7 / 4) (-5 / 4) true false (by norm_num) hA hB hC
  have ht : true = r := (h₁ ⟨mem_univ (gluingPt true),
    show gluingPL.eval (gluingPt true) ≤ -5 / 4 by
      rw [gluingPt, gluingPL_eval_true]
      norm_num⟩).1
  have hf : false = r := (h₂ ⟨mem_univ (gluingPt false),
    show -7 / 4 ≤ gluingPL.eval (gluingPt false) by
      rw [gluingPt, gluingPL_eval_false]
      norm_num⟩).1
  exact absurd (ht.trans hf.symm) (by decide)

/-- Example 10.5.3: P1 is needed. The system satisfies P2 to P8, with `D = 1` in P3, P1 fails, and no model sees `λ` at both points of `L_∅`. -/
theorem gluing_needed : ∃ G : PatchingSystem.{0, 0},
    (Gluing G → G.Hypotheses 1) ∧ ¬ Gluing G ∧ ∃ lam ∈ G.Φ ∅, ∀ s : G.M ∅, G.Vis s lam ≠ univ := by
  refine ⟨gluingSystem, gluingSystem_hypotheses, not_gluing, gluingLam, isExLog_gluingLam,
    fun s h => ?_⟩
  have hmem : gluingPt (!s) ∈ gluingSystem.Vis s gluingLam := h ▸ mem_univ _
  exact absurd (show (!s) = s from hmem) (by cases s <;> decide)

end Examples

end Patching

end Singularity

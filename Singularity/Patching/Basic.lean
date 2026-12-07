/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Patching
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Separation.Hausdorff

/-!
# The matching calculus of a patching system

This file proves Lemma 10.1.3 of Volume 10 of the handbook, the matching calculus, and the first facts on log functions and valid loci.

## Main results

* `PatchingSystem.mt_self`: `Mt(s, s) = Val(s)`.
* `PatchingSystem.mt_subset_val_left`, `PatchingSystem.mt_subset_val_right`: `Mt(s, t) ⊆ Val(s) ∩ Val(t)`.
* `PatchingSystem.mt_trans`: `Mt(r, s) ∩ Mt(s, t) ⊆ Mt(r, t)`.
* `PatchingSystem.vis_of_mt`: `Mt(s, t) ∩ Vis_t(λ) ⊆ Vis_s(λ)`.
* `PatchingSystem.interior_mt_trans`, `PatchingSystem.interior_vis_of_mt`: the same for interiors.
* `PatchingSystem.preimage_mt_subset`: `p_{ST}⁻¹ Mt(s, t) ⊆ Mt(s|_T, t|_T)`.
* `PatchingSystem.const_mem`: a nonpositive rational constant is a log function, and `PatchingSystem.val_subset_const` says that it is seen on the valid locus.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

theorem _root_.Singularity.Patching.cubeVars_zero : cubeVars 0 = ∅ := rfl

variable {G : PatchingSystem.{u, v}} {S T : Finset Var}

example (s : G.M ∅) : G.M (cubeVars 0) := s

example (K : Set (G.L ∅)) : Set (G.L (cubeVars 0)) := K

theorem vis_subset_val' (s : G.M S) {f : G.L S → ℝ} (hf : f ∈ G.Φ S) : G.Vis s f ⊆ G.Val s :=
  G.vis_subset_val s hf

theorem val_subset_logFn' (s : G.M S) : G.Val s ⊆ G.Vis s (G.logFn s) :=
  G.val_subset_logFn s

theorem val_subset_neg_one' (s : G.M S) : G.Val s ⊆ G.Vis s (fun _ => -1) :=
  G.val_subset_neg_one s

theorem val_subset_coord' (s : G.M S) {v : Var} (hv : v ∈ S) : G.Val s ⊆ G.Vis s (G.coord S v) :=
  G.val_subset_coord s hv

theorem zero_mem' : (fun _ => (0 : ℝ)) ∈ G.Φ S := G.zero_mem S

theorem comp_mem' (h : S ⊆ T) {f : G.L S → ℝ} (hf : f ∈ G.Φ S) :
    (fun z => f (G.proj h z)) ∈ G.Φ T :=
  G.comp_mem h hf

/-- `Mt(s, s) = Val(s)`. -/
theorem mt_self (s : G.M S) : G.Mt s s = G.Val s := by
  unfold Mt
  rw [inter_self]
  exact Subset.antisymm (G.vis_subset_val s (G.logFn_mem s)) (G.val_subset_logFn s)

theorem mt_comm (s t : G.M S) : G.Mt s t = G.Mt t s := by
  unfold Mt
  rw [inter_comm]

theorem mt_subset_val_left (s t : G.M S) : G.Mt s t ⊆ G.Val s :=
  fun _ hz => G.vis_subset_val s (G.logFn_mem t) hz.1

theorem mt_subset_val_right (s t : G.M S) : G.Mt s t ⊆ G.Val t :=
  fun _ hz => G.vis_subset_val t (G.logFn_mem s) hz.2

/-- Transitivity of matching, the first inclusion of (10.1). -/
theorem mt_trans (r s t : G.M S) : G.Mt r s ∩ G.Mt s t ⊆ G.Mt r t := by
  rintro z ⟨⟨h1, h2⟩, h3, h4⟩
  exact ⟨G.vis_trans s r (G.logFn_mem t) ⟨h1, h3⟩, G.vis_trans s t (G.logFn_mem r) ⟨h4, h2⟩⟩

/-- Transfer of visibility along matching, the second inclusion of (10.1). -/
theorem vis_of_mt (s t : G.M S) {f : G.L S → ℝ} (hf : f ∈ G.Φ S) :
    G.Mt s t ∩ G.Vis t f ⊆ G.Vis s f :=
  fun _ hz => G.vis_trans t s hf ⟨hz.1.1, hz.2⟩

theorem mem_mt_trans {r s t : G.M S} {z : G.L S} (h₁ : z ∈ G.Mt r s) (h₂ : z ∈ G.Mt s t) :
    z ∈ G.Mt r t :=
  G.mt_trans r s t ⟨h₁, h₂⟩

theorem mem_mt_symm {s t : G.M S} {z : G.L S} (h : z ∈ G.Mt s t) : z ∈ G.Mt t s := by
  rwa [mt_comm]

theorem interior_mt_trans (r s t : G.M S) :
    interior (G.Mt r s) ∩ interior (G.Mt s t) ⊆ interior (G.Mt r t) := by
  rw [← interior_inter]
  exact interior_mono (G.mt_trans r s t)

theorem interior_vis_of_mt (s t : G.M S) {f : G.L S → ℝ} (hf : f ∈ G.Φ S) :
    interior (G.Mt s t) ∩ interior (G.Vis t f) ⊆ interior (G.Vis s f) := by
  rw [← interior_inter]
  exact interior_mono (G.vis_of_mt s t hf)

theorem mem_interior_mt_trans {r s t : G.M S} {z : G.L S} (h₁ : z ∈ interior (G.Mt r s))
    (h₂ : z ∈ interior (G.Mt s t)) : z ∈ interior (G.Mt r t) :=
  G.interior_mt_trans r s t ⟨h₁, h₂⟩

theorem mem_interior_mt_symm {s t : G.M S} {z : G.L S} (h : z ∈ interior (G.Mt s t)) :
    z ∈ interior (G.Mt t s) := by
  rwa [mt_comm]

theorem mem_interior_vis_of_mt {s t : G.M S} {f : G.L S → ℝ} (hf : f ∈ G.Φ S) {z : G.L S}
    (h₁ : z ∈ interior (G.Mt s t)) (h₂ : z ∈ interior (G.Vis t f)) :
    z ∈ interior (G.Vis s f) :=
  G.interior_vis_of_mt s t hf ⟨h₁, h₂⟩

theorem interior_mt_self (s : G.M S) : interior (G.Mt s s) = interior (G.Val s) := by
  rw [mt_self]

theorem interior_vis_subset_val (s : G.M S) {f : G.L S → ℝ} (hf : f ∈ G.Φ S) :
    interior (G.Vis s f) ⊆ interior (G.Val s) :=
  interior_mono (G.vis_subset_val s hf)

theorem interior_mt_subset_val_left (s t : G.M S) :
    interior (G.Mt s t) ⊆ interior (G.Val s) :=
  interior_mono (G.mt_subset_val_left s t)

theorem interior_mt_subset_val_right (s t : G.M S) :
    interior (G.Mt s t) ⊆ interior (G.Val t) :=
  interior_mono (G.mt_subset_val_right s t)

/-- Restriction preserves visibility of pulled back log functions, (V5) in the form used below. -/
theorem vis_res' (h : S ⊆ T) (s : G.M S) {f : G.L S → ℝ} (hf : f ∈ G.Φ S) {z : G.L T}
    (hz : G.proj h z ∈ G.Vis s f) : z ∈ G.Vis (G.res h s) (fun z => f (G.proj h z)) :=
  G.vis_res h s hf hz

theorem logFn_res' (h : S ⊆ T) (s : G.M S) :
    G.logFn (G.res h s) = fun z => G.logFn s (G.proj h z) :=
  funext (G.logFn_res h s)

/-- Restriction preserves validity. -/
theorem val_res {h : S ⊆ T} {s : G.M S} {z : G.L T} (hz : G.proj h z ∈ G.Val s) :
    z ∈ G.Val (G.res h s) :=
  G.vis_res h s (G.zero_mem S) hz

/-- Restriction preserves matching: `p_{ST}⁻¹ Mt(s, t) ⊆ Mt(s|_T, t|_T)`. -/
theorem preimage_mt_subset (h : S ⊆ T) (s t : G.M S) :
    G.proj h ⁻¹' G.Mt s t ⊆ G.Mt (G.res h s) (G.res h t) := by
  rintro z ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · rw [logFn_res']
    exact G.vis_res h s (G.logFn_mem t) h1
  · rw [logFn_res']
    exact G.vis_res h t (G.logFn_mem s) h2

theorem preimage_interior_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : Continuous p) (A : Set Y) : p ⁻¹' interior A ⊆ interior (p ⁻¹' A) :=
  preimage_interior_subset_interior_preimage hp

/-- A nonpositive rational constant is a log function. -/
theorem const_mem (c : ℚ) (hc : c ≤ 0) : (fun _ => (c : ℝ)) ∈ G.Φ S := by
  rcases hc.lt_or_eq with hc | hc
  · have h := G.smul_mem (-c) (neg_pos.mpr hc) (G.neg_one_mem S)
    convert h using 2
    push_cast
    ring
  · subst hc
    simpa using G.zero_mem S

/-- A model sees each nonpositive rational constant on its valid locus. -/
theorem val_subset_const (s : G.M S) (c : ℚ) (hc : c ≤ 0) :
    G.Val s ⊆ G.Vis s (fun _ => (c : ℝ)) := by
  rcases hc.lt_or_eq with hc | hc
  · have h := G.vis_smul s (-c) (neg_pos.mpr hc) (G.neg_one_mem S)
    have e : (fun _ : G.L S => (c : ℝ)) = fun z => ((-c : ℚ) : ℝ) * (fun _ => (-1 : ℝ)) z := by
      funext z
      push_cast
      ring
    rw [e, h]
    exact G.val_subset_neg_one s
  · subst hc
    intro z hz
    simpa [Val] using hz

theorem val_eq_vis_zero (s : G.M S) : G.Val s = G.Vis s (fun _ => 0) := rfl

theorem continuous_logFn (s : G.M S) : Continuous (G.logFn s) :=
  G.continuous_of_mem (G.logFn_mem s)

theorem continuous_coord {v : Var} (hv : v ∈ S) : Continuous (G.coord S v) :=
  G.continuous_of_mem (G.coord_mem hv)

theorem continuous_base : Continuous (G.base : G.L S → G.L ∅) :=
  G.continuous_proj _

theorem base_proj (h : S ⊆ T) (z : G.L T) : G.base (G.proj h z) = G.base z := by
  unfold base
  rw [G.proj_proj]

theorem proj_proj' {R : Finset Var} (h₁ : R ⊆ S) (h₂ : S ⊆ T) (h₃ : R ⊆ T) (z : G.L T) :
    G.proj h₁ (G.proj h₂ z) = G.proj h₃ z :=
  G.proj_proj h₁ h₂ z

/-- The sum of two log functions is a log function, in the form with an explicit sum. -/
theorem add_mem' {f g : G.L S → ℝ} (hf : f ∈ G.Φ S) (hg : g ∈ G.Φ S) :
    (fun z => f z + g z) ∈ G.Φ S := G.add_mem hf hg

theorem vis_add_iff (s : G.M S) {f g : G.L S → ℝ} (hf : f ∈ G.Φ S) (hg : g ∈ G.Φ S)
    {z : G.L S} : z ∈ G.Vis s (fun z => f z + g z) ↔ z ∈ G.Vis s f ∧ z ∈ G.Vis s g := by
  rw [G.vis_add s hf hg]
  rfl

theorem interior_vis_add (s : G.M S) {f g : G.L S → ℝ} (hf : f ∈ G.Φ S) (hg : g ∈ G.Φ S) :
    interior (G.Vis s (fun z => f z + g z)) = interior (G.Vis s f) ∩ interior (G.Vis s g) := by
  rw [G.vis_add s hf hg, interior_inter]

end PatchingSystem

end Patching

end Singularity

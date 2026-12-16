/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Elementary

/-!
# The cutoff

This file proves Lemma 10.3.2 of Volume 10 of the handbook. A cutoff of a log function `λ` along a universally seen PL function `θ` is a log function `λ_c` that every model sees where it is valid and `θ` is small, and whose visibility implies visibility of `λ` where `θ` is large. It replaces a partition of unity.

## Main results

* `PatchingSystem.exists_cutoff`: Lemma 10.3.2.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {S : Finset Var}

open PLFun

/-- Lemma 10.3.2, the cutoff. Let `θ` be a universally seen PL function, `λ` a log function and `f₁ < f₂`. There is a log function `λ_c` such that for every model `s` and point `z`: if `z ∈ Val°(s)` and `θ(z) < f₁`, then `z ∈ Vis°_s(λ_c)`; if `z ∈ Vis°_s(λ_c)` and `θ(z) > f₂`, then `z ∈ Vis°_s(λ)`. -/
theorem exists_cutoff {θ : G.PLFun S} (hθ : θ.IsUnivSeen) {lam : G.L S → ℝ} (hlam : lam ∈ G.Φ S)
    {f₁ f₂ : ℝ} (hf : f₁ < f₂) :
    ∃ lamc ∈ G.Φ S, ∀ (s : G.M S) (z : G.L S),
      (z ∈ interior (G.Val s) → θ.eval z < f₁ → z ∈ interior (G.Vis s lamc)) ∧
      (z ∈ interior (G.Vis s lamc) → f₂ < θ.eval z → z ∈ interior (G.Vis s lam)) := by
  rcases isEmpty_or_nonempty (G.L S) with hE | hE
  · exact ⟨lam, hlam, fun _ z => isEmptyElim z⟩
  obtain ⟨z₀, -, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (G.continuous_of_mem hlam).continuousOn
  set M : ℝ := -lam z₀ + 1 with hM
  have hMpos : 0 < M := by
    have := G.nonpos_of_mem hlam z₀
    rw [hM]
    linarith
  have hMbound : ∀ z, -lam z < M := by
    intro z
    have : lam z₀ ≤ lam z := hz₀ (mem_univ z)
    rw [hM]
    linarith
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hf
  obtain ⟨q, hq⟩ := exists_rat_gt (M / (f₂ - r))
  have hfr : 0 < f₂ - r := by linarith
  have hqpos : 0 < q := by
    have : 0 < M / (f₂ - r) := div_pos hMpos hfr
    exact_mod_cast this.trans hq
  have hqM : M < q * (f₂ - r) := by
    rw [div_lt_iff₀ hfr] at hq
    linarith
  set φ : G.PLFun S := smul q hqpos (sub θ (const r)) with hφ
  have hφeval : ∀ z, φ.pos z - φ.neg z = q * (θ.eval z - r) := by
    intro z
    have := eval_smul q hqpos (sub θ (const r)) z
    simp only [eval_sub, eval_const] at this
    exact this
  have hφseen : φ.IsUnivSeen := (hθ.sub (isUnivSeen_const r)).smul q hqpos
  set lamc : G.L S → ℝ := fun z => max (lam z + φ.pos z) (φ.neg z) with hlamc
  have hlamc_mem : lamc ∈ G.Φ S := G.max_mem (G.add_mem hlam φ.pos_mem) φ.neg_mem
  have hlevel : ∀ z z', φ.pos z' - φ.neg z' = φ.pos z - φ.neg z → θ.eval z' = θ.eval z := by
    intro z z' h
    rw [hφeval, hφeval] at h
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
    have := mul_left_cancel₀ hq' h
    linarith
  refine ⟨lamc, hlamc_mem, fun s z => ⟨fun hz hθz => ?_, fun hz hθz => ?_⟩⟩
  · have hO : IsOpen (interior (G.Val s) ∩ {z | θ.eval z < f₁}) :=
      isOpen_interior.inter (isOpen_lt θ.continuous_eval continuous_const)
    refine interior_maximal (fun z' hz' => ?_) hO ⟨hz, hθz⟩
    have hval : z' ∈ G.Val s := interior_subset hz'.1
    have hseen := hφseen.val_subset s hval
    refine G.vis_local s φ.pos_mem φ.neg_mem φ.neg_mem hlamc_mem z' hseen.1 hseen.2 hseen.2
      (fun z'' h => ?_)
    have h1 : θ.eval z'' < f₁ := by rw [hlevel z' z'' h]; exact hz'.2
    have h2 : φ.pos z'' - φ.neg z'' < 0 := by
      rw [hφeval]
      have : θ.eval z'' - r < 0 := by linarith
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hqpos) this
    have h3 := G.nonpos_of_mem hlam z''
    show φ.neg z'' = max (lam z'' + φ.pos z'') (φ.neg z'')
    rw [max_eq_right (by linarith)]
  · have hO : IsOpen (interior (G.Vis s lamc) ∩ {z | f₂ < θ.eval z}) :=
      isOpen_interior.inter (isOpen_lt continuous_const θ.continuous_eval)
    refine interior_maximal (fun z' hz' => ?_) hO ⟨hz, hθz⟩
    have hvis : z' ∈ G.Vis s lamc := interior_subset hz'.1
    have hval : z' ∈ G.Val s := G.vis_subset_val s hlamc_mem hvis
    have hseen := hφseen.val_subset s hval
    have hsum : z' ∈ G.Vis s (fun z => lam z + φ.pos z) := by
      refine G.vis_local s φ.pos_mem φ.neg_mem hlamc_mem (G.add_mem hlam φ.pos_mem) z' hseen.1
        hseen.2 hvis (fun z'' h => ?_)
      have h1 : f₂ < θ.eval z'' := by rw [hlevel z' z'' h]; exact hz'.2
      have h2 : M < φ.pos z'' - φ.neg z'' := by
        rw [hφeval]
        have : q * (f₂ - r) < q * (θ.eval z'' - r) :=
          mul_lt_mul_of_pos_left (by linarith) (by exact_mod_cast hqpos)
        linarith
      have h3 := hMbound z''
      show max (lam z'' + φ.pos z'') (φ.neg z'') = lam z'' + φ.pos z''
      rw [max_eq_left (by linarith)]
    rw [G.vis_add s hlam φ.pos_mem] at hsum
    exact hsum.1

end PatchingSystem

end Patching

end Singularity

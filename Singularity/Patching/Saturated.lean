/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.PL
import Mathlib.Topology.Order.OrderClosed
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Level fibres, saturated sets and independent levels

This file collects the facts on level fibres, saturated sets and sets with independent levels (Definitions 10.1.7 and 10.1.8 of Volume 10 of the handbook) that the proof uses without comment.

## Main results

* `PatchingSystem.isClosed_levelFibre`, `PatchingSystem.mem_levelFibre_self`: level fibres are closed and contain their point.
* `PatchingSystem.IsSaturated.inter`: the intersection of a saturated set with a closed union of level fibres is saturated; the sublevel sets and level sets of PL functions are such sets (`PatchingSystem.isSaturated_inter_le` and its variants).
* `PatchingSystem.isSaturated_univ`, `PatchingSystem.isSaturated_levelFibre`, `PatchingSystem.IsSaturated.union`.
* `PatchingSystem.HasIndepLevels.mono`: a subset of a set with `k` independent levels has `k` independent levels.
* `PatchingSystem.hasIndepLevels_zero`: every set has `0` independent levels.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {S : Finset Var}

theorem mem_levelFibre_self (z : G.L S) : z ∈ G.levelFibre z := fun _ _ => rfl

theorem mem_levelFibre_symm {z z' : G.L S} (h : z' ∈ G.levelFibre z) : z ∈ G.levelFibre z' :=
  fun f hf => (h f hf).symm

theorem mem_levelFibre_trans {z z' z'' : G.L S} (h₁ : z' ∈ G.levelFibre z)
    (h₂ : z'' ∈ G.levelFibre z') : z'' ∈ G.levelFibre z :=
  fun f hf => (h₂ f hf).trans (h₁ f hf)

theorem isClosed_levelFibre (z : G.L S) : IsClosed (G.levelFibre z) := by
  have e : G.levelFibre z = ⋂ f ∈ G.Φ S, {z' | f z' = f z} := by
    ext z'
    simp [levelFibre]
  rw [e]
  exact isClosed_biInter fun f hf => isClosed_eq (G.continuous_of_mem hf) continuous_const

/-- A set is a union of level fibres. -/
def IsFibreUnion (A : Set (G.L S)) : Prop :=
  ∀ z ∈ A, G.levelFibre z ⊆ A

theorem IsSaturated.isCompact {K : Set (G.L S)} (hK : G.IsSaturated K) : IsCompact K := hK.1

theorem IsSaturated.isClosed {K : Set (G.L S)} (hK : G.IsSaturated K) : IsClosed K :=
  hK.1.isClosed

theorem IsSaturated.mem {K : Set (G.L S)} (hK : G.IsSaturated K) {z z' : G.L S} (hz : z ∈ K)
    (h : z' ∈ G.levelFibre z) : z' ∈ K :=
  hK.2 z hz h

/-- The intersection of a saturated set with a closed union of level fibres is saturated. -/
theorem IsSaturated.inter {K A : Set (G.L S)} (hK : G.IsSaturated K) (hA : IsClosed A)
    (hA' : G.IsFibreUnion A) : G.IsSaturated (K ∩ A) :=
  ⟨hK.1.inter_right hA, fun z hz _ h => ⟨hK.2 z hz.1 h, hA' z hz.2 h⟩⟩

theorem IsSaturated.union {K K' : Set (G.L S)} (hK : G.IsSaturated K) (hK' : G.IsSaturated K') :
    G.IsSaturated (K ∪ K') :=
  ⟨hK.1.union hK'.1, fun z hz => hz.elim (fun h => (hK.2 z h).trans subset_union_left)
    (fun h => (hK'.2 z h).trans subset_union_right)⟩

theorem isSaturated_empty : G.IsSaturated (∅ : Set (G.L S)) :=
  ⟨isCompact_empty, fun _ h => h.elim⟩

theorem isSaturated_univ : G.IsSaturated (univ : Set (G.L S)) :=
  ⟨isCompact_univ, fun _ _ => subset_univ _⟩

theorem isSaturated_levelFibre (w : G.L S) : G.IsSaturated (G.levelFibre w) :=
  ⟨(isClosed_levelFibre w).isCompact, fun _ hz _ h => mem_levelFibre_trans hz h⟩

theorem isFibreUnion_preimage (ψ : G.PLFun S) (A : Set ℝ) : G.IsFibreUnion (ψ.eval ⁻¹' A) :=
  fun z hz z' h => by
    show ψ.eval z' ∈ A
    rw [ψ.eval_eq_of_mem_levelFibre h]
    exact hz

theorem IsSaturated.inter_preimage {K : Set (G.L S)} (hK : G.IsSaturated K) (ψ : G.PLFun S)
    {A : Set ℝ} (hA : IsClosed A) : G.IsSaturated (K ∩ ψ.eval ⁻¹' A) :=
  hK.inter (hA.preimage ψ.continuous_eval) (isFibreUnion_preimage ψ A)

theorem IsSaturated.inter_le {K : Set (G.L S)} (hK : G.IsSaturated K) (ψ : G.PLFun S) (a : ℝ) :
    G.IsSaturated (K ∩ {z | ψ.eval z ≤ a}) :=
  hK.inter_preimage ψ isClosed_Iic

theorem IsSaturated.inter_ge {K : Set (G.L S)} (hK : G.IsSaturated K) (ψ : G.PLFun S) (a : ℝ) :
    G.IsSaturated (K ∩ {z | a ≤ ψ.eval z}) :=
  hK.inter_preimage ψ isClosed_Ici

theorem IsSaturated.inter_eq {K : Set (G.L S)} (hK : G.IsSaturated K) (ψ : G.PLFun S) (a : ℝ) :
    G.IsSaturated (K ∩ {z | ψ.eval z = a}) :=
  hK.inter_preimage ψ (isClosed_singleton (x := a))

theorem IsSaturated.inter_Icc {K : Set (G.L S)} (hK : G.IsSaturated K) (ψ : G.PLFun S)
    (a b : ℝ) : G.IsSaturated (K ∩ {z | a ≤ ψ.eval z ∧ ψ.eval z ≤ b}) :=
  hK.inter_preimage ψ (isClosed_Icc (a := a) (b := b))

theorem HasIndepLevels.mono {K K' : Set (G.L ∅)} {k : ℕ} (hK : G.HasIndepLevels K k)
    (h : K' ⊆ K) : G.HasIndepLevels K' k := by
  obtain ⟨φ, c, hφ, hc⟩ := hK
  exact ⟨φ, c, fun l z hz => hφ l z (h hz), hc⟩

/-- Every set has `0` independent levels. -/
theorem hasIndepLevels_zero (K : Set (G.L ∅)) : G.HasIndepLevels K 0 := by
  refine ⟨Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_succ] at hg
  simp at hg
  rcases i with ⟨_ | n, hn⟩
  · exact hg
  · omega

end PatchingSystem

end Patching

end Singularity

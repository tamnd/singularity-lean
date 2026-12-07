/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Patching.Global

/-!
# The proof of the abstract patching theorem

This file assembles the proof of Theorem 10.2.1 of Volume 10 of the handbook from the four statements of Definition 10.4.1. The descending induction on the number of independent levels gives `Sph(i, k)` for all `i + 1 ≤ k`, from Propositions 10.4.2, 10.4.3 and 10.4.4 and the vacuous case `k ≥ D`. Then `Sph(0, 1)` gives `Hyp(0, 0)`, Proposition 10.4.5 gives `Glob(0)`, and `Glob(0)` for `K = L_∅` and `ψ = α - β` is the theorem.

Propositions 10.4.3 and 10.4.4 are not yet formalized. They enter as the hypotheses `SphereFillingOfPointFilling` and `PointFillingHolds`, together with `HypersurfaceJoinOfSphereFilling` for Proposition 10.4.2, which is proved as `Patching.hypersurfaceJoinOfSphereFilling` in `Singularity.Patching.HypersurfaceJoin`. Everything else in the proof, including Proposition 10.4.5, is proved.

## Main results

* `PatchingSystem.sphereFilling_of_steps`: the descending induction.
* `PatchingSystem.globalModels_zero_of_steps`: `Glob(0)`.
* `Patching.abstractPatchingTheorem_of_steps`: Theorem 10.2.1, from Propositions 10.4.2, 10.4.3 and 10.4.4.
-/

universe u v

open Set

namespace Singularity

namespace Patching

namespace PatchingSystem

variable {G : PatchingSystem.{u, v}} {D : ℕ}

/-- The descending induction of the proof of Theorem 10.2.1: if `Sph(i, k + 1)` gives `Hyp(i, k)`, `Pt(i, k)` and `Hyp(i + 1, k)` give `Sph(i, k)`, and `Pt(i, k)` holds for `i + 1 ≤ k`, then `Sph(i, k)` holds for `i + 1 ≤ k`. The induction runs on `n` with `D ≤ k + n`. -/
theorem sphereFilling_of_steps (hG : G.Hypotheses D)
    (h₂ : ∀ i k : ℕ, G.SphereFilling i (k + 1) → G.HypersurfaceJoin i k)
    (h₃ : ∀ i k : ℕ, G.PointFilling i k → G.HypersurfaceJoin (i + 1) k → G.SphereFilling i k)
    (h₄ : ∀ i k : ℕ, i + 1 ≤ k → G.PointFilling i k) :
    ∀ n k i : ℕ, D ≤ k + n → i + 1 ≤ k → G.SphereFilling i k := by
  intro n
  induction n with
  | zero => exact fun k i hk _ => sphereFilling_of_le hG (by omega)
  | succ n ih =>
    intro k i hk hik
    rcases le_or_gt D k with hDk | hDk
    · exact sphereFilling_of_le hG hDk
    · exact h₃ i k (h₄ i k hik) (h₂ (i + 1) k (ih (k + 1) (i + 1) (by omega) (by omega)))

/-- `Glob(0)`, from Propositions 10.4.2, 10.4.3 and 10.4.4. -/
theorem globalModels_zero_of_steps (hG : G.Hypotheses D)
    (h₂ : ∀ i k : ℕ, G.SphereFilling i (k + 1) → G.HypersurfaceJoin i k)
    (h₃ : ∀ i k : ℕ, G.PointFilling i k → G.HypersurfaceJoin (i + 1) k → G.SphereFilling i k)
    (h₄ : ∀ i k : ℕ, i + 1 ≤ k → G.PointFilling i k) :
    G.GlobalModels 0 :=
  globalModels_of_hypersurfaceJoin hG
    (h₂ 0 0 (sphereFilling_of_steps hG h₂ h₃ h₄ D 1 0 (by omega) le_rfl))

end PatchingSystem

open PatchingSystem

/-- Theorem 10.2.1, the abstract patching theorem, from the statements of Propositions 10.4.2, 10.4.3 and 10.4.4. -/
theorem abstractPatchingTheorem_of_steps (h₂ : HypersurfaceJoinOfSphereFilling.{u, v})
    (h₃ : SphereFillingOfPointFilling.{u, v}) (h₄ : PointFillingHolds.{u, v}) :
    AbstractPatchingTheorem.{u, v} := by
  intro G D hG lam α β hlam hα hβ x' x hx s₀ hs₀
  have hGl : G.GlobalModels 0 :=
    globalModels_zero_of_steps hG (h₂ G D hG) (h₃ G D hG) (h₄ G D hG)
  let ψ : G.PLFun ∅ := ⟨α, β, hα, hβ⟩
  obtain ⟨-, hrel⟩ := hGl univ isSaturated_univ (hasIndepLevels_zero univ) lam hlam
  obtain ⟨s, hs, hss₀⟩ := hrel ψ x' x s₀ hx (fun z hz => by
    have h := hs₀ (show α z - β z ≤ x from hz.2)
    refine ⟨h.1.1, ?_⟩
    rw [interior_visPL]
    exact ⟨h.1.2, h.2⟩)
  exact ⟨s, eq_univ_of_univ_subset (hs.trans interior_subset),
    fun z hz => hss₀ ⟨mem_univ z, hz⟩⟩

end Patching

end Singularity

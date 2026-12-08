/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.PBasis.Differentials
import Singularity.Monomialization.PBasis.MacLane

/-!
# Differentials of a separable extension

This file proves Theorem 3.3.4(c) of Volume 10 of the handbook for fields with finite `p`-bases. Let `K / k` be a separable extension of fields of characteristic `p` (Definition 3.2.2), where `k` has a finite `p`-basis and `K` is F-finite. Then the natural map `K ⊗_k Ω_k → Ω_K` of absolute differentials is injective.

## Main results

* `Singularity.injective_mapBaseChange_of_isTranscendentalSeparable`: Theorem 3.3.4(c), the map `K ⊗_k Ω_k → Ω_K` is injective.

## The proof

Let `B` be a finite `p`-basis of `k`. By part (a) the `db`, `b ∈ B`, are a basis of `Ω_k`, so the `1 ⊗ db` are a basis of `K ⊗_k Ω_k`. By Mac Lane's criterion (Theorem 3.2.7) the image of `B` in `K` is `p`-independent and extends to a `p`-basis `B'` of `K` (`Singularity.exists_isPBasis_superset_image`), and by part (a) for `K` the `db`, `b ∈ B'`, are a basis of `Ω_K`. The map sends `1 ⊗ db` to `db`, so it sends a basis to a linearly independent family and is injective.

## What is not here

Infinite `p`-bases.
-/

open Module Singularity.Algebra
open scoped TensorProduct

namespace Singularity

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
  [CharP K p] [DecidableEq k] [DecidableEq K]

/-- **The differentials of a separable extension** (Theorem 3.3.4(c) of Volume 10 of the handbook). Let `K / k` be a separable extension of fields of characteristic `p` (Definition 3.2.2), where `k` has a finite `p`-basis `B` and `K` is F-finite. Then the natural map `K ⊗_k Ω_k → Ω_K` of absolute differentials is injective. -/
theorem injective_mapBaseChange_of_isTranscendentalSeparable
    [Algebra.IsTranscendentalSeparable k K] (hK : IsFFiniteField K p) {B : Finset k}
    (hB : IsPBasis (⊥ : Subfield k) p B) :
    Function.Injective (KaehlerDifferential.mapBaseChange ℤ k K) := by
  obtain ⟨B', hBB', hB'⟩ := exists_isPBasis_superset_image hK hB
  set f := KaehlerDifferential.mapBaseChange ℤ k K
  set b := (IsPBasis.kaehlerBasis hB).baseChange K
  have hfb : f ∘ b = fun s : B => IsPBasis.kaehlerBasis hB'
      ⟨algebraMap k K s, hBB' (Finset.mem_image_of_mem _ s.2)⟩ := by
    funext s
    simp only [Function.comp_apply, b, Basis.baseChange_apply, f,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, IsPBasis.kaehlerBasis_apply,
      KaehlerDifferential.map_D]
  have hli : LinearIndependent K (f ∘ b) := by
    rw [hfb]
    exact (IsPBasis.kaehlerBasis hB').linearIndependent.comp _ fun s t hst =>
      Subtype.ext ((algebraMap k K).injective (congrArg Subtype.val hst))
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have h0 : Finsupp.linearCombination K (f ∘ b) (b.repr x) = 0 := by
    rw [← Finsupp.apply_linearCombination, b.linearCombination_repr]
    exact LinearMap.mem_ker.mp hx
  exact b.repr.map_eq_zero_iff.mp (linearIndependent_iff.mp hli _ h0)

end Singularity

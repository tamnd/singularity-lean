/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Unramified.Field
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

/-!
# Coordinates whose differentials span give a separable extension

This file proves the separability input of step (G19e) of item PC.7f of the plan for Statement P (issue #1432). Let `k ⊆ K` be fields with `K` essentially of finite type over `k`, and let `t_i ∈ K` be elements whose differentials `d t_i` span `Ω_{K/k}` over `K`, as frame coordinates do. Then `K` is separable algebraic over `k(t)` (`Singularity.Hartogs.isSeparable_adjoin_of_span_D`). This is the hypothesis of `Singularity.Hartogs.doubleExpand_eq_subst_commuteSubst`.

Proof: put `F = k(t)`. The map `Ω_{K/k} → Ω_{K/F}` is onto and kills every `d t_i`, since `t_i ∈ F`. So `Ω_{K/F} = 0`, that is, `K` is formally unramified over `F`. As `K` is essentially of finite type over `F`, it is separable algebraic over `F`. No perfectness of `k` is needed.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open KaehlerDifferential

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- If the differentials of `t_i` span `Ω_{K/k}` and `K` is essentially of finite type over `k`, then `K` is separable algebraic over `k(t)`. -/
theorem isSeparable_adjoin_of_span_D [Algebra.EssFiniteType k K] {ι : Type*} (t : ι → K)
    (ht : Submodule.span K (Set.range fun i => D k K (t i)) = ⊤) :
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K := by
  set F := IntermediateField.adjoin k (Set.range t)
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k F K
  have hle : Submodule.span K (Set.range fun i => D k K (t i)) ≤ LinearMap.ker (map k F K K) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hti : t i = algebraMap F K ⟨t i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ := rfl
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_D, Algebra.algebraMap_self, RingHom.id_apply, hti,
      Derivation.map_algebraMap]
  rw [ht] at hle
  have : Algebra.FormallyUnramified F K := by
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨a, rfl⟩ := map_surjective k F K a
    obtain ⟨b, rfl⟩ := map_surjective k F K b
    rw [LinearMap.mem_ker.mp (hle Submodule.mem_top), LinearMap.mem_ker.mp (hle Submodule.mem_top)]
  exact Algebra.FormallyUnramified.isSeparable F K

/-- If the differentials of `t_i` form a basis of `Ω_{K/k}` and `K` is essentially of finite type over `k`, then `K` is separable algebraic over `k(t)`. -/
theorem isSeparable_adjoin_of_basis [Algebra.EssFiniteType k K] {ι : Type*} (t : ι → K)
    (b : Module.Basis ι K Ω[K⁄k]) (hb : ∀ i, b i = D k K (t i)) :
    Algebra.IsSeparable (IntermediateField.adjoin k (Set.range t)) K :=
  isSeparable_adjoin_of_span_D t (by rw [← b.span_eq]; congr 1; ext; simp [hb])

end Singularity.Hartogs

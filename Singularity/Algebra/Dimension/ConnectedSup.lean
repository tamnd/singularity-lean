/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.Connected

/-!
# Joins of connected subgroups

This file continues `Dimension/Connected.lean` (issue #1435, part of item Θ2e). The join of two
connected subgroups is connected, so the join of finitely many is connected. Since the dimension
of a connected subgroup is at most `n`, the join of any family of connected subgroups is already
the join of a finite subfamily, and it is connected.

The join `H ⊔ K` is the orbit subgroup of `x y` over a common flat `B`, where `x` is generic in
`H` over `B` and `y` is generic in `K` over `B` with least support independent of that of `x`.
Over the closure of `B` and the least support of `y`, the elements fixing it move `x y` as they
move `x`, which puts `H` in the orbit subgroup of `x y`; `K` is the same up to conjugation by `x`.

Test case: for `H = ⊥` the join is `K`, which is connected.

* `Singularity.Dimension.IsConnectedSubgroup.sup`: the join of two connected subgroups.
* `isConnectedSubgroup_sSup_of_finite`: the join of a finite family.
* `isConnectedSubgroup_sSup`: the join of any family is connected, and equals the join of a finite
  subfamily.

All three use both `hG` (the action is homogeneous) and `hF` (least supports of rank at most `n`).
The finite subfamily comes from a maximal join of a finite subfamily, which exists because the
dimension is bounded by `n`, so it needs `hF` as well.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Dimension

open Set Pointwise Matroid

variable {κ : Type*} {Γ : Type*} [Group Γ] [MulAction Γ κ] {M : Matroid κ} {n : ℕ}
  {G : Type*} [Group G] [MulDistribMulAction Γ G] {H K : Subgroup G}

variable (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M G n)
include hG hF

/-- The join of two connected subgroups is connected. -/
theorem IsConnectedSubgroup.sup (hH : IsConnectedSubgroup Γ M H)
    (hK : IsConnectedSubgroup Γ M K) : IsConnectedSubgroup Γ M (H ⊔ K) := by
  obtain ⟨A, g, hA, rfl⟩ := hH
  obtain ⟨A', g', hA', rfl⟩ := hK
  have fs := fun w : G => (isFinFlat_leastSupport hG hF w).2
  have cl : ∀ {X Y : Set κ}, X ⊆ Y → X ⊆ M.closure Y := fun h =>
    M.subset_closure_of_subset' h (hG.subset_ground _)
  set B := M.closure (A ∪ A')
  have hB : IsFinFlat M B := isFinFlat_closure (hA.2.union hA'.2)
  have hAB : A ⊆ B := cl subset_union_left
  have hA'B : A' ⊆ B := cl subset_union_right
  obtain ⟨x, hx⟩ := exists_isGenericOver_orbitSubgroup hG hF hA hB hAB g
  obtain ⟨y₀, hy₀⟩ := exists_isGenericOver_orbitSubgroup hG hF hA' hB hA'B g'
  obtain ⟨y, hy, i⟩ := exists_mem_typeOrbit_indepOver hG hF hB.2 (fs x) y₀
  have hxH : x ∈ orbitSubgroup Γ A g := hx.1
  have hyK : y ∈ orbitSubgroup Γ A' g' := typeOrbit_subset_orbitSubgroup hA'B hy₀.1 hy
  set C := M.closure (B ∪ leastSupport Γ M y)
  set D := M.closure (B ∪ leastSupport Γ M x)
  have eH : orbitSubgroup Γ C x = orbitSubgroup Γ A g := by
    rw [orbitSubgroup_eq_of_indepOver hG hF hB (isFinFlat_closure (hB.2.union (fs y)))
      (cl subset_union_left) (mem_typeOrbit_self B x)
      (i.symm.mono_right_of_subset_closure subset_rfl (((fs x).union hB.2).union (fs y))),
      hx.orbitSubgroup_eq hG hF hA hB hAB]
  have eK : orbitSubgroup Γ D y = orbitSubgroup Γ A' g' := by
    rw [orbitSubgroup_eq_of_indepOver hG hF hB (isFinFlat_closure (hB.2.union (fs x)))
      (cl subset_union_left) hy
      (i.mono_right_of_subset_closure subset_rfl (((fs y).union hB.2).union (fs x))),
      hy₀.orbitSubgroup_eq hG hF hA' hB hA'B]
  have hxy : ∀ σ ∈ fixingSubgroup Γ B, σ • (x * y) ∈ typeOrbit Γ B (x * y) := fun σ hσ =>
    mem_typeOrbit_iff.2 ⟨σ, hσ, rfl⟩
  have h1 : orbitSubgroup Γ A g ≤ orbitSubgroup Γ B (x * y) := by
    rw [← eH]
    refine orbitSubgroup_le fun a ha b hb => ?_
    obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 ha
    obtain ⟨τ, hτ, rfl⟩ := mem_typeOrbit_iff.1 hb
    have e : ∀ ρ ∈ fixingSubgroup Γ C, ρ • (x * y) = ρ • x * y := fun ρ hρ => by
      rw [smul_mul', smul_eq_of_leastSupport_subset hG hF hρ (cl subset_union_right)]
    have := mul_inv_mem_orbitSubgroup
      (hxy σ (mem_fixingSubgroup_of_subset hσ (cl subset_union_left)))
      (hxy τ (mem_fixingSubgroup_of_subset hτ (cl subset_union_left)))
    rw [e σ hσ, e τ hτ] at this
    simpa [mul_assoc] using this
  have h2 : orbitSubgroup Γ A' g' ≤ orbitSubgroup Γ B (x * y) := by
    rw [← eK]
    refine orbitSubgroup_le fun a ha b hb => ?_
    obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 ha
    obtain ⟨τ, hτ, rfl⟩ := mem_typeOrbit_iff.1 hb
    have e : ∀ ρ ∈ fixingSubgroup Γ D, ρ • (x * y) = x * ρ • y := fun ρ hρ => by
      rw [smul_mul', smul_eq_of_leastSupport_subset hG hF hρ (cl subset_union_right)]
    have := mul_inv_mem_orbitSubgroup
      (hxy σ (mem_fixingSubgroup_of_subset hσ (cl subset_union_left)))
      (hxy τ (mem_fixingSubgroup_of_subset hτ (cl subset_union_left)))
    rw [e σ hσ, e τ hτ] at this
    have hx' := h1 hxH
    have := mul_mem (mul_mem (inv_mem hx') this) hx'
    simpa [mul_assoc] using this
  refine ⟨B, x * y, hB, le_antisymm (sup_le h1 h2) (orbitSubgroup_le fun a ha b hb => ?_)⟩
  have key : ∀ z ∈ typeOrbit Γ B (x * y), z ∈ orbitSubgroup Γ A g ⊔ orbitSubgroup Γ A' g' := by
    intro z hz
    obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 hz
    rw [smul_mul']
    exact Subgroup.mul_mem_sup (smul_mem_orbitSubgroup (mem_fixingSubgroup_of_subset hσ hAB) hxH)
      (smul_mem_orbitSubgroup (mem_fixingSubgroup_of_subset hσ hA'B) hyK)
  exact mul_mem (key a ha) (inv_mem (key b hb))

/-- The join of a finite family of connected subgroups is connected. -/
theorem isConnectedSubgroup_sSup_of_finite {T : Set (Subgroup G)} (hT : T.Finite)
    (h : ∀ H ∈ T, IsConnectedSubgroup Γ M H) : IsConnectedSubgroup Γ M (sSup T) := by
  induction T, hT using Set.Finite.induction_on with
  | empty => rw [sSup_empty]; exact isConnectedSubgroup_bot hG hF
  | insert _ _ ih =>
    rw [sSup_insert]
    exact (h _ (mem_insert _ _)).sup hG hF (ih fun H hH => h H (mem_insert_of_mem _ hH))

/-- The join of a family of connected subgroups is connected, and it is the join of a finite
subfamily. -/
theorem isConnectedSubgroup_sSup {S : Set (Subgroup G)}
    (h : ∀ H ∈ S, IsConnectedSubgroup Γ M H) :
    IsConnectedSubgroup Γ M (sSup S) ∧ ∃ T ⊆ S, T.Finite ∧ sSup T = sSup S := by
  obtain ⟨_, ⟨T, hT, fT, rfl⟩, hm⟩ := exists_maximal_isConnectedSubgroup hG hF
    (S := {K | ∃ T ⊆ S, T.Finite ∧ sSup T = K})
    (by
      rintro _ ⟨T, hT, fT, rfl⟩
      exact isConnectedSubgroup_sSup_of_finite hG hF fT fun H hH => h H (hT hH))
    ⟨_, ∅, empty_subset _, finite_empty, rfl⟩
  have e : sSup T = sSup S := by
    refine le_antisymm (sSup_le_sSup hT) (sSup_le fun H hH => ?_)
    rw [hm _ ⟨insert H T, insert_subset hH hT, fT.insert H, rfl⟩
      (sSup_le_sSup (subset_insert _ _))]
    exact le_sSup (mem_insert _ _)
  exact ⟨e ▸ isConnectedSubgroup_sSup_of_finite hG hF fT fun H hH => h H (hT hH), T, hT, fT, e⟩

end Singularity.Dimension

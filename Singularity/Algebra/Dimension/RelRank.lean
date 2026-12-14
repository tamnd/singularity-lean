/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.LeastSupport

/-!
# Relative rank and type orbits

This file continues the dimension theory of the folder (issue #1435, item Θ2c) after `Dimension/LeastSupport.lean`. For a homogeneous action of `Γ` on `κ` with a matroid `M` and an action on `Y` with supports of bounded rank, it defines the rank of the least support of `y` over a set `A` and the type orbit of `y` over `A`, the orbit under the elements that fix `A`.

* `Singularity.Dimension.relRank`: the relative rank, with `relRank_le`, `relRank_anti`, `relRank_eq_zero_iff`, `relRank_smul_of_mem` and `relRank_eq_of_mem_typeOrbit`.
* `Singularity.Dimension.typeOrbit`: the type orbit, with `mem_typeOrbit_iff`, `exists_mem_typeOrbit_indepOver` (the orbit has an element whose least support is independent of `B` over `A`) and `mem_typeOrbit_of_indepOver` (two such elements lie in one orbit over `A ∪ B`).
* For a group `G` with a distributive action: `leastSupport_mul_subset`, `leastSupport_inv`, `relRank_inv`, `relRank_mul_left` and `relRank_mul_right` (a factor whose least support lies in the closure of `B` does not change the relative rank over `B`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Dimension

open Set Pointwise Matroid

variable {κ : Type*} (Γ : Type*) [Group Γ] [MulAction Γ κ] (M : Matroid κ)
  {Y : Type*} [MulAction Γ Y]

/-- The rank of the least support of `y` over `A`. -/
noncomputable def relRank (A : Set κ) (y : Y) : ℕ∞ :=
  M.eRk (leastSupport Γ M y ∪ A) - M.eRk A

/-- The type orbit of `y` over `A`: its orbit under the elements of `Γ` that fix `A`. -/
abbrev typeOrbit (A : Set κ) (y : Y) : Set Y := MulAction.orbit (fixingSubgroup Γ A) y

variable {Γ M} {A B : Set κ} {n : ℕ} {x y z : Y}

theorem mem_typeOrbit_iff : z ∈ typeOrbit Γ A y ↔ ∃ σ ∈ fixingSubgroup Γ A, σ • y = z :=
  ⟨fun ⟨g, hg⟩ => ⟨g, g.2, hg⟩, fun ⟨σ, hσ, h⟩ => ⟨⟨σ, hσ⟩, h⟩⟩

theorem mem_typeOrbit_self (A : Set κ) (y : Y) : y ∈ typeOrbit Γ A y :=
  MulAction.mem_orbit_self y

/-! ### Relative rank -/

theorem relRank_le (hF : HasBoundedSupport Γ M Y n) (A : Set κ) (y : Y) :
    relRank Γ M A y ≤ n :=
  (eRk_union_tsub_le (leastSupport Γ M y) A).trans (eRk_leastSupport_le hF y)

theorem relRank_anti (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M Y n)
    (hB : M.IsRkFinite B) (hAB : A ⊆ B) (y : Y) : relRank Γ M B y ≤ relRank Γ M A y :=
  eRk_union_tsub_anti ((isFinFlat_leastSupport hG hF y).2.union hB) hAB

theorem relRank_eq_zero_iff (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M Y n)
    (hA : IsFinFlat M A) (y : Y) : relRank Γ M A y = 0 ↔ leastSupport Γ M y ⊆ A := by
  rw [relRank,
    eRk_union_tsub_eq_zero_iff hG.ground_eq ((isFinFlat_leastSupport hG hF y).2.union hA.2),
    hA.1.closure]

theorem relRank_smul_of_mem (hG : IsHomogeneousAction Γ M) {σ : Γ}
    (hσ : σ ∈ fixingSubgroup Γ A) (y : Y) : relRank Γ M A (σ • y) = relRank Γ M A y := by
  rw [relRank, relRank, leastSupport_smul hG, eRk_smul_union_tsub_of_mem hG hσ]

theorem relRank_eq_of_mem_typeOrbit (hG : IsHomogeneousAction Γ M) (h : x ∈ typeOrbit Γ A y) :
    relRank Γ M A x = relRank Γ M A y := by
  obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 h
  exact relRank_smul_of_mem hG hσ y

/-- The type orbit of `y` over `A` has an element whose least support is independent of `B`. -/
theorem exists_mem_typeOrbit_indepOver (hG : IsHomogeneousAction Γ M)
    (hF : HasBoundedSupport Γ M Y n) (hA : M.IsRkFinite A) (hB : M.IsRkFinite B) (y : Y) :
    ∃ x ∈ typeOrbit Γ A y, IndepOver M (leastSupport Γ M x) A B := by
  obtain ⟨σ, hσ, hi⟩ := hG.exists_indepOver A B _ hA hB (isFinFlat_leastSupport hG hF y).2
  exact ⟨σ • y, mem_typeOrbit_iff.2 ⟨σ, hσ, rfl⟩, by rwa [leastSupport_smul hG]⟩

/-- Two elements of one type orbit over a flat `A` whose least supports are independent of `B` lie in one type orbit over `A ∪ B`. -/
theorem mem_typeOrbit_of_indepOver (hG : IsHomogeneousAction Γ M)
    (hF : HasBoundedSupport Γ M Y n) (hA : IsFinFlat M A) (hB : M.IsRkFinite B)
    (hx : x ∈ typeOrbit Γ A y) (hix : IndepOver M (leastSupport Γ M x) A B)
    (hiy : IndepOver M (leastSupport Γ M y) A B) : x ∈ typeOrbit Γ (A ∪ B) y := by
  obtain ⟨σ, hσ, rfl⟩ := mem_typeOrbit_iff.1 hx
  rw [leastSupport_smul hG] at hix
  obtain ⟨τ, hτ, e⟩ := hG.stationary A B _ σ hA hB (isFinFlat_leastSupport hG hF y).2 hσ hiy hix
  refine mem_typeOrbit_iff.2 ⟨τ, hτ, ?_⟩
  have h := supports_iff_fixingSubgroup.1 (supports_leastSupport hG hF y) (σ⁻¹ * τ)
    ((mem_fixingSubgroup_iff Γ).2 fun a ha => by rw [mul_smul, e a ha, inv_smul_smul])
  rwa [mul_smul, inv_smul_eq_iff] at h

/-! ### Groups with a distributive action -/

section Group

variable {G : Type*} [Group G] [MulDistribMulAction Γ G]

/-- The least support of a product lies in the closure of the least supports of the factors. -/
theorem leastSupport_mul_subset (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M G n)
    (x y : G) :
    leastSupport Γ M (x * y) ⊆ M.closure (leastSupport Γ M x ∪ leastSupport Γ M y) :=
  leastSupport_subset_closure hG hF
    ((isFinFlat_leastSupport hG hF x).2.union (isFinFlat_leastSupport hG hF y).2)
    (supports_iff_fixingSubgroup.2 fun σ hσ => by
      rw [smul_mul', smul_eq_of_leastSupport_subset hG hF hσ subset_union_left,
        smul_eq_of_leastSupport_subset hG hF hσ subset_union_right])

theorem leastSupport_inv (x : G) : leastSupport Γ M x⁻¹ = leastSupport Γ M x := by
  simp only [leastSupport, MulAction.Supports, smul_inv', inv_inj]

theorem relRank_inv (A : Set κ) (x : G) : relRank Γ M A x⁻¹ = relRank Γ M A x := by
  rw [relRank, relRank, leastSupport_inv]

private lemma relRank_mul_le (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M G n)
    {y : G} (hy : leastSupport Γ M y ⊆ M.closure B) (x : G) :
    relRank Γ M B (x * y) ≤ relRank Γ M B x := by
  rw [relRank, relRank]
  refine tsub_le_tsub_right ?_ _
  have hB : B ⊆ M.closure (leastSupport Γ M x ∪ B) :=
    M.subset_closure_of_subset' subset_union_right (hG.subset_ground B)
  have hxy : leastSupport Γ M (x * y) ⊆ M.closure (leastSupport Γ M x ∪ B) :=
    (leastSupport_mul_subset hG hF x y).trans (M.closure_subset_closure_of_subset_closure
      (union_subset (M.subset_closure_of_subset' subset_union_left (hG.subset_ground _))
        (hy.trans (M.closure_subset_closure_of_subset_closure hB))))
  calc M.eRk (leastSupport Γ M (x * y) ∪ B)
      ≤ M.eRk (M.closure (leastSupport Γ M x ∪ B)) := M.eRk_mono (union_subset hxy hB)
    _ = M.eRk (leastSupport Γ M x ∪ B) := M.eRk_closure_eq _

/-- A right factor whose least support lies in the closure of `B` does not change the relative rank over `B`. -/
theorem relRank_mul_left (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M G n)
    {y : G} (hy : leastSupport Γ M y ⊆ M.closure B) (x : G) :
    relRank Γ M B (x * y) = relRank Γ M B x := by
  refine le_antisymm (relRank_mul_le hG hF hy x) ?_
  have h := relRank_mul_le hG hF (y := y⁻¹) (B := B) (by rwa [leastSupport_inv]) (x * y)
  rwa [mul_inv_cancel_right] at h

/-- A left factor whose least support lies in the closure of `B` does not change the relative rank over `B`. -/
theorem relRank_mul_right (hG : IsHomogeneousAction Γ M) (hF : HasBoundedSupport Γ M G n)
    {x : G} (hx : leastSupport Γ M x ⊆ M.closure B) (y : G) :
    relRank Γ M B (x * y) = relRank Γ M B y := by
  rw [← relRank_inv B (x * y), mul_inv_rev,
    relRank_mul_left hG hF (y := x⁻¹) (B := B) (by rwa [leastSupport_inv]), relRank_inv]

end Group

end Singularity.Dimension
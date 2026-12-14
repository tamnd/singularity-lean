/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Combinatorics.Matroid.Rank.Finite
import Mathlib.GroupTheory.GroupAction.FixingSubgroup

/-!
# Independence over a base in a matroid

This file starts the dimension theory of connected subgroups that the proof of Statement C uses (issue #1435). The theory is abstract: a group `Γ` acts on a set `κ` that carries a matroid `M`, and in the application `κ` is an algebraically closed field, `M` is its algebraic matroid over a subfield and `Γ` is a group of field automorphisms. This file holds the matroid calculus that the later files of the folder use, and the axioms on the action.

Mathlib has the rank `M.eRk` with values in `ℕ∞`, closures and flats, but no relative rank and no independence over a base. We use rank additivity. For sets `C`, `A` and `B`, submodularity of the rank gives `r(C ∪ A ∪ B) + r(A) ≤ r(C ∪ A) + r(A ∪ B)` (`eRk_union_add_eRk_le`), and `C` is independent of `B` over `A` when this is an equality (`IndepOver`). In the algebraic matroid this is algebraic independence of `C` and `B` over `A`.

* `Singularity.Dimension.IndepOver`: independence over a base, with `IndepOver.symm`, `indepOver_iff_le`, `indepOver_of_subset_closure`, the monotonicity `IndepOver.mono_right`, `IndepOver.mono_left` and `IndepOver.mono_base`, the transitivity `IndepOver.trans`, `IndepOver.union_closure_right` and `IndepOver.mono_right_of_subset_closure`, `indepOver_closure_base`, `indepOver_union_base`, and `IndepOver.subset_closure_of_self` (a set independent of itself over `A` lies in the closure of `A`).
* `Singularity.Dimension.IsFinFlat`: a flat of finite rank, with `IsFinFlat.inter` and `isFinFlat_closure`.
* `Singularity.Dimension.IsHomogeneousAction`: the axioms on the action of `Γ`. The action keeps the rank and commutes with the closure; a set of finite rank can be moved over `A` to be independent of `B` (free); two copies of `C` that are both independent of `B` over a finite-rank flat `A` are moved into each other by an element that fixes `A ∪ B` (stationary); and independence over two finite-rank flats gives independence over their intersection (canonical). The file proves `IsHomogeneousAction.isRkFinite_smul`, `IsHomogeneousAction.isFlat_smul`, `IsHomogeneousAction.isFinFlat_smul` and `IsHomogeneousAction.indepOver_smul`.
* `Singularity.Dimension.smul_eq_of_mem_fixingSubgroup`: an element of the fixing subgroup of `A` maps `A` to itself.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Dimension

open Set Pointwise Matroid

/-- Proves an inclusion between unions and intersections of sets by propositional logic. -/
local macro "set_sub" : tactic =>
  `(tactic| (intro x hx; simp only [Set.mem_union, Set.mem_inter_iff] at hx ⊢; tauto))

/-- Proves an equality between unions and intersections of sets by propositional logic. -/
local macro "set_eq" : tactic =>
  `(tactic| (ext x; simp only [Set.mem_union, Set.mem_inter_iff]; tauto))

variable {κ : Type*} (M : Matroid κ)

/-- `C` is independent of `B` over `A`: the rank is additive over `A`, that is `r(C ∪ A ∪ B) + r(A) = r(C ∪ A) + r(A ∪ B)`. Submodularity always gives `≤` (`eRk_union_add_eRk_le`). When `A` has infinite rank both sides are infinite, so the lemmas below assume finite rank where they need it. -/
def IndepOver (C A B : Set κ) : Prop :=
  M.eRk (C ∪ A ∪ B) + M.eRk A = M.eRk (C ∪ A) + M.eRk (A ∪ B)

/-- A flat of finite rank. -/
def IsFinFlat (A : Set κ) : Prop := M.IsFlat A ∧ M.IsRkFinite A

variable {M} {A B B' C C' D X Y : Set κ}

private lemma exists_eRk_eq (h : M.IsRkFinite X) (hY : Y ⊆ X) : ∃ n : ℕ, M.eRk Y = n := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (h.subset hY).eRk_lt_top.ne
  exact ⟨n, hn.symm⟩

/-- Adding a set inside the closure of `X` does not change the rank of `X`. -/
theorem eRk_union_eq_of_subset_closure (h : Y ⊆ M.closure X) : M.eRk (X ∪ Y) = M.eRk X := by
  refine le_antisymm ?_ (M.eRk_mono subset_union_left)
  calc M.eRk (X ∪ Y) ≤ M.eRk (X ∪ M.closure X) := M.eRk_mono (union_subset_union subset_rfl h)
    _ = M.eRk X := by rw [eRk_union_closure_right_eq, union_self]

/-- Adding a set inside the closure of a set of finite rank keeps the rank finite. -/
theorem isRkFinite_union_of_subset_closure (hX : M.IsRkFinite X) (h : Y ⊆ M.closure X) :
    M.IsRkFinite (X ∪ Y) :=
  hX.union (hX.closure.subset h)

/-- Submodularity of the rank, in the form that `IndepOver` is the equality case of. -/
theorem eRk_union_add_eRk_le (C A B : Set κ) :
    M.eRk (C ∪ A ∪ B) + M.eRk A ≤ M.eRk (C ∪ A) + M.eRk (A ∪ B) := by
  have h := M.eRk_inter_add_eRk_union_le (C ∪ A) (A ∪ B)
  rw [show C ∪ A ∪ (A ∪ B) = C ∪ A ∪ B by set_eq] at h
  rw [add_comm]
  exact (add_le_add (M.eRk_mono (subset_inter subset_union_right subset_union_left)) le_rfl).trans h

/-- Independence over `A` is the inequality opposite to submodularity. -/
theorem indepOver_iff_le :
    IndepOver M C A B ↔ M.eRk (C ∪ A) + M.eRk (A ∪ B) ≤ M.eRk (C ∪ A ∪ B) + M.eRk A :=
  ⟨fun h => Eq.ge h, fun h => (eRk_union_add_eRk_le C A B).antisymm h⟩

/-- Independence over a base is symmetric. -/
theorem IndepOver.symm (h : IndepOver M C A B) : IndepOver M B A C := by
  unfold IndepOver at h ⊢
  rw [show B ∪ A ∪ C = C ∪ A ∪ B by set_eq, union_comm B A, union_comm A C, h, add_comm]

theorem indepOver_comm : IndepOver M C A B ↔ IndepOver M B A C :=
  ⟨IndepOver.symm, IndepOver.symm⟩

/-- Every set is independent over `A` of a set inside the closure of `A`. -/
theorem indepOver_of_subset_closure (hB : B ⊆ M.closure A) : IndepOver M C A B := by
  unfold IndepOver
  rw [eRk_union_eq_of_subset_closure (hB.trans (M.closure_subset_closure subset_union_right)),
    eRk_union_eq_of_subset_closure hB]

/-- Independence over a base passes to subsets on the right. -/
theorem IndepOver.mono_right (h : IndepOver M C A B) (hB : B' ⊆ B)
    (hfin : M.IsRkFinite (C ∪ A ∪ B)) : IndepOver M C A B' := by
  rw [indepOver_iff_le]
  unfold IndepOver at h
  have hs := M.eRk_inter_add_eRk_union_le (C ∪ A ∪ B') (A ∪ B)
  have hi : M.eRk (A ∪ B') ≤ M.eRk ((C ∪ A ∪ B') ∩ (A ∪ B)) := by
    exact M.eRk_mono (subset_inter (by set_sub) (union_subset_union subset_rfl hB))
  rw [show C ∪ A ∪ B' ∪ (A ∪ B) = C ∪ A ∪ B by
    ext x; have := @hB x; simp only [mem_union] at this ⊢; tauto] at hs
  have hB₁ : C ∪ A ∪ B' ⊆ C ∪ A ∪ B := union_subset_union subset_rfl hB
  obtain ⟨a, ha⟩ := exists_eRk_eq hfin (show A ⊆ C ∪ A ∪ B by set_sub)
  obtain ⟨ca, hca⟩ := exists_eRk_eq hfin (show C ∪ A ⊆ C ∪ A ∪ B by set_sub)
  obtain ⟨ab, hab⟩ := exists_eRk_eq hfin (show A ∪ B ⊆ C ∪ A ∪ B by set_sub)
  obtain ⟨cab, hcab⟩ := exists_eRk_eq hfin subset_rfl
  obtain ⟨y, hy⟩ := exists_eRk_eq hfin hB₁
  obtain ⟨x, hx⟩ := exists_eRk_eq hfin (show A ∪ B' ⊆ C ∪ A ∪ B from
    (union_subset_union subset_rfl hB).trans (by set_sub))
  obtain ⟨i, hi'⟩ := exists_eRk_eq hfin (show (C ∪ A ∪ B') ∩ (A ∪ B) ⊆ C ∪ A ∪ B from
    inter_subset_left.trans hB₁)
  rw [ha, hca, hab, hcab] at h
  rw [hi', hcab, hy, hab] at hs
  rw [hx, hi'] at hi
  rw [hca, hx, hy, ha]
  norm_cast at h hs hi ⊢
  omega

/-- Independence over a base passes to subsets on the left. -/
theorem IndepOver.mono_left (h : IndepOver M C A B) (hC : C' ⊆ C)
    (hfin : M.IsRkFinite (C ∪ A ∪ B)) : IndepOver M C' A B :=
  (h.symm.mono_right hC (hfin.subset (by set_sub))).symm

/-- If `C` is independent of `B` over `A`, it stays independent of `B` over `A ∪ D` for `D ⊆ B`. -/
theorem IndepOver.mono_base (h : IndepOver M C A B) (hD : D ⊆ B)
    (hfin : M.IsRkFinite (C ∪ A ∪ B)) : IndepOver M C (A ∪ D) B := by
  rw [indepOver_iff_le]
  unfold IndepOver at h
  have hs := M.eRk_inter_add_eRk_union_le (C ∪ A) (A ∪ D)
  have hi : M.eRk A ≤ M.eRk ((C ∪ A) ∩ (A ∪ D)) := M.eRk_mono (by set_sub)
  rw [show C ∪ A ∪ (A ∪ D) = C ∪ (A ∪ D) by set_eq] at hs
  rw [show C ∪ (A ∪ D) ∪ B = C ∪ A ∪ B by
      ext x; have := @hD x; simp only [mem_union] at this ⊢; tauto,
    show A ∪ D ∪ B = A ∪ B by ext x; have := @hD x; simp only [mem_union] at this ⊢; tauto]
  have hAD : A ∪ D ⊆ C ∪ A ∪ B := union_subset (by set_sub) (hD.trans (by set_sub))
  obtain ⟨a, ha⟩ := exists_eRk_eq hfin (show A ⊆ C ∪ A ∪ B by set_sub)
  obtain ⟨ca, hca⟩ := exists_eRk_eq hfin (show C ∪ A ⊆ C ∪ A ∪ B by set_sub)
  obtain ⟨ab, hab⟩ := exists_eRk_eq hfin (show A ∪ B ⊆ C ∪ A ∪ B by set_sub)
  obtain ⟨cab, hcab⟩ := exists_eRk_eq hfin subset_rfl
  obtain ⟨ad, had⟩ := exists_eRk_eq hfin hAD
  obtain ⟨cad, hcad⟩ := exists_eRk_eq hfin (show C ∪ (A ∪ D) ⊆ C ∪ A ∪ B from
    union_subset (by set_sub) hAD)
  obtain ⟨i, hi'⟩ := exists_eRk_eq hfin (show (C ∪ A) ∩ (A ∪ D) ⊆ C ∪ A ∪ B by set_sub)
  rw [ha, hca, hab, hcab] at h
  rw [hi', hcad, hca, had] at hs
  rw [ha, hi'] at hi
  rw [hcad, hab, hcab, had]
  norm_cast at h hs hi ⊢
  omega

/-- Transitivity: independence of `C` from `B` over `A` and from `D` over `A ∪ B` give independence of `C` from `B ∪ D` over `A`. -/
theorem IndepOver.trans (h₁ : IndepOver M C A B) (h₂ : IndepOver M C (A ∪ B) D)
    (hfin : M.IsRkFinite (C ∪ A ∪ B ∪ D)) : IndepOver M C A (B ∪ D) := by
  unfold IndepOver at h₁ h₂ ⊢
  rw [show C ∪ (A ∪ B) ∪ D = C ∪ A ∪ (B ∪ D) by set_eq,
    show C ∪ (A ∪ B) = C ∪ A ∪ B by set_eq, show A ∪ B ∪ D = A ∪ (B ∪ D) by set_eq] at h₂
  obtain ⟨a, ha⟩ := exists_eRk_eq hfin (show A ⊆ C ∪ A ∪ B ∪ D by set_sub)
  obtain ⟨ca, hca⟩ := exists_eRk_eq hfin (show C ∪ A ⊆ C ∪ A ∪ B ∪ D by set_sub)
  obtain ⟨ab, hab⟩ := exists_eRk_eq hfin (show A ∪ B ⊆ C ∪ A ∪ B ∪ D by set_sub)
  obtain ⟨cab, hcab⟩ := exists_eRk_eq hfin (show C ∪ A ∪ B ⊆ C ∪ A ∪ B ∪ D by set_sub)
  obtain ⟨abd, habd⟩ := exists_eRk_eq hfin (show A ∪ (B ∪ D) ⊆ C ∪ A ∪ B ∪ D by set_sub)
  obtain ⟨u, hu⟩ := exists_eRk_eq hfin (show C ∪ A ∪ (B ∪ D) ⊆ C ∪ A ∪ B ∪ D by set_sub)
  rw [ha, hca, hab, hcab] at h₁
  rw [hu, hab, hcab, habd] at h₂
  rw [hu, ha, hca, habd]
  norm_cast at h₁ h₂ ⊢
  omega

/-- Adding to `B` a set inside the closure of `A ∪ B` keeps independence over `A`. -/
theorem IndepOver.union_closure_right (h : IndepOver M C A B) (hB : B' ⊆ M.closure (A ∪ B)) :
    IndepOver M C A (B ∪ B') := by
  unfold IndepOver at h ⊢
  rw [show C ∪ A ∪ (B ∪ B') = C ∪ A ∪ B ∪ B' by set_eq,
    eRk_union_eq_of_subset_closure
      (hB.trans (M.closure_subset_closure (show A ∪ B ⊆ C ∪ A ∪ B by set_sub))),
    ← union_assoc, eRk_union_eq_of_subset_closure hB, h]

/-- Independence over a base passes to sets inside the closure of the base and the right side. -/
theorem IndepOver.mono_right_of_subset_closure (h : IndepOver M C A B)
    (hB : B' ⊆ M.closure (A ∪ B)) (hfin : M.IsRkFinite (C ∪ A ∪ B)) : IndepOver M C A B' := by
  refine (h.union_closure_right hB).mono_right subset_union_right ?_
  rw [← union_assoc]
  exact isRkFinite_union_of_subset_closure hfin
    (hB.trans (M.closure_subset_closure (show A ∪ B ⊆ C ∪ A ∪ B by set_sub)))

/-- Independence over `A` only depends on the closure of `A`. -/
theorem indepOver_closure_base : IndepOver M C (M.closure A) B ↔ IndepOver M C A B := by
  unfold IndepOver
  rw [show C ∪ M.closure A ∪ B = C ∪ B ∪ M.closure A by set_eq, eRk_union_closure_right_eq,
    eRk_union_closure_right_eq, eRk_union_closure_left_eq, eRk_closure_eq,
    show C ∪ B ∪ A = C ∪ A ∪ B by set_eq]

theorem indepOver_union_base : IndepOver M C A (A ∪ B) ↔ IndepOver M C A B := by
  unfold IndepOver
  rw [show C ∪ A ∪ (A ∪ B) = C ∪ A ∪ B by set_eq, ← union_assoc, union_self]

/-- A set of finite rank that is independent of itself over `A` lies in the closure of `A`. -/
theorem IndepOver.subset_closure_of_self (h : IndepOver M C A C) (hfin : M.IsRkFinite (C ∪ A))
    (hC : C ⊆ M.E) : C ⊆ M.closure A := by
  unfold IndepOver at h
  rw [show C ∪ A ∪ C = C ∪ A by set_eq, union_comm A C] at h
  have hr : M.eRk (C ∪ A) ≤ M.eRk A := by
    obtain ⟨n, hn⟩ := exists_eRk_eq hfin subset_rfl
    obtain ⟨a, ha⟩ := exists_eRk_eq hfin (show A ⊆ C ∪ A by set_sub)
    rw [hn, ha] at h ⊢
    norm_cast at h ⊢
    omega
  rw [(hfin.subset subset_union_right).closure_eq_closure_of_subset_of_eRk_ge_eRk
    subset_union_right hr]
  exact M.subset_closure_of_subset' subset_union_left hC

/-- The intersection of two flats of finite rank is a flat of finite rank. -/
theorem IsFinFlat.inter (hA : IsFinFlat M A) (hB : IsFinFlat M B) : IsFinFlat M (A ∩ B) := by
  refine ⟨isFlat_iff_closure_eq.2 (subset_antisymm ?_ ?_), hA.2.inter_right⟩
  · exact subset_inter ((M.closure_subset_closure inter_subset_left).trans hA.1.closure.subset)
      ((M.closure_subset_closure inter_subset_right).trans hB.1.closure.subset)
  · exact M.subset_closure _ (inter_subset_left.trans hA.1.subset_ground)

/-- The closure of a set of finite rank is a flat of finite rank. -/
theorem isFinFlat_closure (h : M.IsRkFinite X) : IsFinFlat M (M.closure X) :=
  ⟨by simp, h.closure⟩

variable (Γ : Type*) [Group Γ] [MulAction Γ κ]

/-- The axioms that the dimension theory needs from the action of `Γ` on `κ` and the matroid `M`. In the application `κ` is an algebraically closed field of infinite transcendence degree over a subfield `κ₀`, `M` is the algebraic matroid of `κ` over `κ₀`, and `Γ` is the group of automorphisms of `κ` over `κ₀`. -/
structure IsHomogeneousAction (M : Matroid κ) : Prop where
  ground_eq : M.E = univ
  eRk_smul : ∀ (σ : Γ) (S : Set κ), M.eRk (σ • S) = M.eRk S
  closure_smul : ∀ (σ : Γ) (S : Set κ), M.closure (σ • S) = σ • M.closure S
  /-- Free: a set of finite rank can be moved, over `A`, to be independent of `B`. -/
  exists_indepOver : ∀ A B C : Set κ, M.IsRkFinite A → M.IsRkFinite B → M.IsRkFinite C →
    ∃ σ ∈ fixingSubgroup Γ A, IndepOver M (σ • C) A B
  /-- Stationary: over a flat of finite rank, two copies of `C` that are both independent of `B` are moved into each other by an element fixing `A ∪ B`. -/
  stationary : ∀ (A B C : Set κ) (σ : Γ), IsFinFlat M A → M.IsRkFinite B → M.IsRkFinite C →
    σ ∈ fixingSubgroup Γ A → IndepOver M C A B → IndepOver M (σ • C) A B →
    ∃ τ ∈ fixingSubgroup Γ (A ∪ B), ∀ x ∈ C, τ • x = σ • x
  /-- Canonical: independence over two flats of finite rank gives independence over their intersection. -/
  indepOver_inter : ∀ A B D C : Set κ, IsFinFlat M A → IsFinFlat M B → A ⊆ D → B ⊆ D →
    M.IsRkFinite D → M.IsRkFinite C → IndepOver M C A D → IndepOver M C B D →
    IndepOver M C (A ∩ B) D

variable {Γ}

/-- An element of the fixing subgroup of `A` maps `A` to itself. -/
theorem smul_eq_of_mem_fixingSubgroup {σ : Γ} (hσ : σ ∈ fixingSubgroup Γ A) : σ • A = A := by
  ext y
  rw [mem_smul_set]
  refine ⟨?_, fun hy => ⟨y, hy, (mem_fixingSubgroup_iff Γ).1 hσ y hy⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [(mem_fixingSubgroup_iff Γ).1 hσ x hx]

namespace IsHomogeneousAction

theorem isRkFinite_smul (hM : IsHomogeneousAction Γ M) (σ : Γ) (X : Set κ) :
    M.IsRkFinite (σ • X) ↔ M.IsRkFinite X := by
  rw [← eRk_lt_top_iff, ← eRk_lt_top_iff, hM.eRk_smul]

theorem isFlat_smul (hM : IsHomogeneousAction Γ M) (σ : Γ) (F : Set κ) :
    M.IsFlat (σ • F) ↔ M.IsFlat F := by
  rw [isFlat_iff_closure_eq, isFlat_iff_closure_eq, hM.closure_smul]
  exact ⟨fun h => by simpa using congrArg (σ⁻¹ • ·) h, fun h => by rw [h]⟩

theorem isFinFlat_smul (hM : IsHomogeneousAction Γ M) (σ : Γ) (F : Set κ) :
    IsFinFlat M (σ • F) ↔ IsFinFlat M F := by
  unfold IsFinFlat
  rw [hM.isFlat_smul, hM.isRkFinite_smul]

/-- The action keeps independence over a base. -/
theorem indepOver_smul (hM : IsHomogeneousAction Γ M) (σ : Γ) (C A B : Set κ) :
    IndepOver M (σ • C) (σ • A) (σ • B) ↔ IndepOver M C A B := by
  simp only [IndepOver, ← smul_set_union, hM.eRk_smul]

end IsHomogeneousAction

end Singularity.Dimension

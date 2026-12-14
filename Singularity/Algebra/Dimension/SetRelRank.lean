/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.Dimension.AlgebraicMatroid

/-!
# The rank of a set over another set

For a matroid `M` and sets `T` and `B`, `relRkNat M T B` is the rank of `T` over `B`, the number
`r(T ∪ B) - r(B)`. It is a natural number, and it is `0` when `T ∪ B` has infinite rank. The
dimension theory of `Dimension/RelRank.lean` measures group elements; this file measures sets, as
the absorbing word of the proof of Statement C (issue #1435, item Θ2e) needs.

* `Singularity.Dimension.relRkNat`, with `cast_relRkNat` and `eRk_union_eq_relRkNat_add` in finite
  rank, and `relRkNat_closure_right`: the base may be replaced by its closure.
* `Singularity.Dimension.indepOver_iff_relRkNat_le` and `indepOver_iff_relRkNat_union_eq`: in
  finite rank, `C` is independent of `B` over `A` exactly when adding `B` to the base does not lower
  the rank of `C`; it never raises it (`relRkNat_union_le`).
* `Singularity.Dimension.IsHomogeneousAction.relRkNat_smul` and
  `Singularity.Dimension.relRkNat_image_algEquiv`: the rank over a set is invariant under a
  homogeneous action and under automorphisms of a field in its algebraic matroid
  (`eRk_image_algEquiv`, `isRkFinite_image_algEquiv`).
* `Singularity.Dimension.eRk_union_eq_add_intermediateField`,
  `Singularity.Dimension.isRkFinite_intermediateField_iff` and
  `Singularity.Dimension.eRk_intermediateField_eq_relRkNat`: for an intermediate field `K` of
  finite rank over `F`, the rank of `s` in the algebraic matroid over `K` is the rank of `s` over
  `K` in the algebraic matroid over `F`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Dimension

open Set Pointwise Matroid

variable {α : Type*} (M : Matroid α)

/-- The rank of `T` over `B` in `M`, as a natural number: `r(T ∪ B) - r(B)`, truncated to `0` when
`T ∪ B` has infinite rank. -/
noncomputable def relRkNat (T B : Set α) : ℕ := (M.eRk (T ∪ B) - M.eRk B).toNat

variable {M} {A B C T : Set α}

/-- The empty set has rank `0` over every set. -/
@[simp]
theorem relRkNat_empty_left (B : Set α) : relRkNat M ∅ B = 0 := by
  simp [relRkNat]

/-- In finite rank, `relRkNat` is the difference of the ranks. -/
theorem cast_relRkNat (h : M.IsRkFinite (T ∪ B)) :
    (relRkNat M T B : ℕ∞) = M.eRk (T ∪ B) - M.eRk B :=
  ENat.natCast_toNat (ne_top_of_le_ne_top h.eRk_lt_top.ne tsub_le_self)

/-- In finite rank, the rank of `T ∪ B` is the rank of `T` over `B` plus the rank of `B`. -/
theorem eRk_union_eq_relRkNat_add (h : M.IsRkFinite (T ∪ B)) :
    M.eRk (T ∪ B) = relRkNat M T B + M.eRk B := by
  rw [cast_relRkNat h, tsub_add_cancel_of_le (M.eRk_mono subset_union_right)]

/-- The rank over a set is the rank over its closure. -/
@[simp]
theorem relRkNat_closure_right : relRkNat M T (M.closure B) = relRkNat M T B := by
  rw [relRkNat, relRkNat, eRk_union_closure_right_eq, eRk_closure_eq]

/-- In finite rank, `C` is independent of `B` over `A` exactly when the rank of `C` over `A ∪ B`
is at least its rank over `A` (it is always at most, by submodularity). -/
theorem indepOver_iff_relRkNat_le (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) : IndepOver M C A B ↔ relRkNat M C A ≤ relRkNat M C (A ∪ B) := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hA.eRk_lt_top.ne
  obtain ⟨ca, hca⟩ := ENat.ne_top_iff_exists.1 (hC.union hA).eRk_lt_top.ne
  obtain ⟨ab, hab⟩ := ENat.ne_top_iff_exists.1 (hA.union hB).eRk_lt_top.ne
  obtain ⟨cab, hcab⟩ := ENat.ne_top_iff_exists.1 ((hC.union hA).union hB).eRk_lt_top.ne
  have h1 : (a : ℕ∞) ≤ ca := by rw [ha, hca]; exact M.eRk_mono subset_union_right
  have h2 : (ab : ℕ∞) ≤ cab := by
    rw [hab, hcab]
    exact M.eRk_mono (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
  have h3 : (cab : ℕ∞) + a ≤ ca + ab := by
    rw [ha, hca, hab, hcab]; exact eRk_union_add_eRk_le C A B
  have r1 : relRkNat M C A = ca - a := by
    rw [relRkNat, ← hca, ← ha, ← ENat.natCast_sub, ENat.toNat_natCast]
  have r2 : relRkNat M C (A ∪ B) = cab - ab := by
    rw [relRkNat, ← union_assoc, ← hcab, ← hab, ← ENat.natCast_sub, ENat.toNat_natCast]
  rw [IndepOver, ← hcab, ← ha, ← hca, ← hab, r1, r2]
  norm_cast at h1 h2 h3 ⊢
  constructor <;> intro h <;> omega

/-- Submodularity: in finite rank, enlarging the base does not raise the rank of `C`. -/
theorem relRkNat_union_le (hC : M.IsRkFinite C) (hA : M.IsRkFinite A) (hB : M.IsRkFinite B) :
    relRkNat M C (A ∪ B) ≤ relRkNat M C A := by
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hA.eRk_lt_top.ne
  obtain ⟨ca, hca⟩ := ENat.ne_top_iff_exists.1 (hC.union hA).eRk_lt_top.ne
  obtain ⟨ab, hab⟩ := ENat.ne_top_iff_exists.1 (hA.union hB).eRk_lt_top.ne
  obtain ⟨cab, hcab⟩ := ENat.ne_top_iff_exists.1 ((hC.union hA).union hB).eRk_lt_top.ne
  have h2 : (ab : ℕ∞) ≤ cab := by
    rw [hab, hcab]
    exact M.eRk_mono (union_subset (subset_union_right.trans subset_union_left) subset_union_right)
  have h3 : (cab : ℕ∞) + a ≤ ca + ab := by
    rw [ha, hca, hab, hcab]; exact eRk_union_add_eRk_le C A B
  rw [relRkNat, relRkNat, ← union_assoc, ← hcab, ← hab, ← hca, ← ha, ← ENat.natCast_sub,
    ← ENat.natCast_sub, ENat.toNat_natCast, ENat.toNat_natCast]
  norm_cast at h2 h3
  omega

/-- In finite rank, `C` is independent of `B` over `A` exactly when adding `B` to the base keeps
the rank of `C`. -/
theorem indepOver_iff_relRkNat_union_eq (hC : M.IsRkFinite C) (hA : M.IsRkFinite A)
    (hB : M.IsRkFinite B) : IndepOver M C A B ↔ relRkNat M C (A ∪ B) = relRkNat M C A := by
  rw [indepOver_iff_relRkNat_le hC hA hB]
  exact ⟨fun h => (relRkNat_union_le hC hA hB).antisymm h, fun h => h.ge⟩

/-- A homogeneous action keeps the rank of a set over another set. -/
theorem IsHomogeneousAction.relRkNat_smul {κ Γ : Type*} [Group Γ] [MulAction Γ κ]
    {M : Matroid κ} (hM : IsHomogeneousAction Γ M) (σ : Γ) (T B : Set κ) :
    relRkNat M (σ • T) (σ • B) = relRkNat M T B := by
  rw [relRkNat, relRkNat, ← smul_set_union, hM.eRk_smul, hM.eRk_smul]

section Field

variable {F κ : Type*} [Field F] [Field κ] [Algebra F κ]

/-- An automorphism of `κ` over `F` keeps the rank in the algebraic matroid. -/
theorem eRk_image_algEquiv (σ : κ ≃ₐ[F] κ) (s : Set κ) :
    (AlgebraicIndependent.matroid F κ).eRk (σ '' s) = (AlgebraicIndependent.matroid F κ).eRk s := by
  have := eRk_image_of_injective (σ : κ →ₐ[F] κ) σ.injective s
  rwa [AlgEquiv.coe_toAlgHom] at this

/-- An automorphism of `κ` over `F` keeps finite rank in the algebraic matroid. -/
theorem isRkFinite_image_algEquiv (σ : κ ≃ₐ[F] κ) {s : Set κ}
    (hs : (AlgebraicIndependent.matroid F κ).IsRkFinite s) :
    (AlgebraicIndependent.matroid F κ).IsRkFinite (σ '' s) := by
  rw [← eRk_ne_top_iff] at hs ⊢
  rwa [eRk_image_algEquiv]

/-- An automorphism of `κ` over `F` keeps the rank of a set over another set in the algebraic
matroid. -/
theorem relRkNat_image_algEquiv (σ : κ ≃ₐ[F] κ) (T B : Set κ) :
    relRkNat (AlgebraicIndependent.matroid F κ) (σ '' T) (σ '' B) =
      relRkNat (AlgebraicIndependent.matroid F κ) T B := by
  rw [relRkNat, relRkNat, ← image_union, eRk_image_algEquiv, eRk_image_algEquiv]

/-- For an intermediate field `K` of `κ / F`, the rank over `F` of `K ∪ s` is the rank of `K`
plus the rank of `s` over `K`. -/
theorem eRk_union_eq_add_intermediateField (K : IntermediateField F κ) (s : Set κ) :
    (AlgebraicIndependent.matroid F κ).eRk ((K : Set κ) ∪ s) =
      (AlgebraicIndependent.matroid F κ).eRk (K : Set κ) +
        (AlgebraicIndependent.matroid K κ).eRk s :=
  eRk_union_eq_add_of_closure_eq rfl rfl (fun t => by
    rw [closure_algebraicMatroid_tower (K := F), show range (algebraMap K κ) = (K : Set κ) from
      Subtype.range_coe]) s

/-- Over an intermediate field of finite rank, finite rank over `K` is finite rank over `F`. -/
theorem isRkFinite_intermediateField_iff {K : IntermediateField F κ}
    (hK : (AlgebraicIndependent.matroid F κ).IsRkFinite (K : Set κ)) {s : Set κ} :
    (AlgebraicIndependent.matroid K κ).IsRkFinite s ↔
      (AlgebraicIndependent.matroid F κ).IsRkFinite s := by
  have h : (AlgebraicIndependent.matroid F κ).IsRkFinite s ↔
      (AlgebraicIndependent.matroid F κ).IsRkFinite ((K : Set κ) ∪ s) :=
    ⟨hK.union, fun h => h.subset subset_union_right⟩
  rw [h, ← eRk_ne_top_iff, ← eRk_ne_top_iff, eRk_union_eq_add_intermediateField]
  rw [← eRk_ne_top_iff] at hK
  simp [hK]

/-- Over an intermediate field `K` of finite rank, the rank of a set `s` of finite rank in the
algebraic matroid over `K` is the rank of `s` over `K` in the algebraic matroid over `F`. -/
theorem eRk_intermediateField_eq_relRkNat {K : IntermediateField F κ}
    (hK : (AlgebraicIndependent.matroid F κ).IsRkFinite (K : Set κ)) {s : Set κ}
    (hs : (AlgebraicIndependent.matroid F κ).IsRkFinite s) :
    (AlgebraicIndependent.matroid K κ).eRk s =
      relRkNat (AlgebraicIndependent.matroid F κ) s (K : Set κ) := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hK.eRk_lt_top.ne
  obtain ⟨m, hm⟩ :=
    ENat.ne_top_iff_exists.1 ((isRkFinite_intermediateField_iff hK).2 hs).eRk_lt_top.ne
  rw [relRkNat, union_comm, eRk_union_eq_add_intermediateField, ← hk, ← hm, ← Nat.cast_add,
    ← ENat.natCast_sub, Nat.add_sub_cancel_left, ENat.toNat_natCast]

end Field

end Singularity.Dimension

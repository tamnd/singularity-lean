/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Singularity.Algebra.Dimension.AlgebraicMatroid

/-!
# Generic tuples over a set

Item Θ2e-1 of issue #1435. A tuple `a` of elements of `κ` is generic over a set `B` when it is algebraically independent over the field `F(B)`. We characterize this by the algebraic matroid of `κ` over `F`: `a` is injective and no `a i` lies in the closure of `B` together with the other entries (`isGenericTupleOver_iff`). So genericity passes to every set inside the closure of `B` and to images under automorphisms, with no condition of finite rank.

## Main results

* `Words.IsGenericTupleOver`, `Words.IsGenericFamilyOver`: generic tuples, and generic families of tuples `α : J → Fin N → κ`.
* `Words.IsGenericTupleOver.of_subset_closure`, `Words.IsGenericTupleOver.image`, `Words.IsGenericTupleOver.map_of_fixes`: genericity passes to subsets of the closure and along automorphisms.
* `Words.isGenericTupleOver_sumElim_iff`, `Words.IsGenericTupleOver.exchange`: a joined tuple is generic when its first part is generic and its second part is generic over the first.
* `Words.IsGenericTupleOver.union_of_indepOver`: a generic tuple over `A` that is independent of `B` over `A` is generic over `A ∪ B`.
* `Words.exists_isGenericTupleOver_of_not_isRkFinite`: generic tuples exist over a set of finite rank when `κ` has infinite rank.
* `Words.IsGenericTupleOver.exists_algEquiv_map_eq`: two generic tuples over a set in an algebraically closed field differ by an automorphism fixing the closure of the set.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set Matroid

namespace Singularity.Words

open Dimension

variable {F κ : Type*} [Field F] [Field κ] [Algebra F κ]

local notation "𝔸" => AlgebraicIndependent.matroid F κ

variable (F) in
/-- The tuple `a` is generic over `B`: algebraically independent over the field `F(B)`. -/
def IsGenericTupleOver {ι : Type*} (B : Set κ) (a : ι → κ) : Prop :=
  AlgebraicIndependent (IntermediateField.adjoin F B) a

variable (F) in
/-- The family of tuples `α` is generic over `B`: all its entries together form a generic tuple. -/
def IsGenericFamilyOver {J : Type*} {N : ℕ} (B : Set κ) (α : J → Fin N → κ) : Prop :=
  IsGenericTupleOver F B fun x : J × Fin N => α x.1 x.2

variable {ι ι' J : Type*} {N : ℕ} {A B : Set κ} {a : ι → κ} {b : ι' → κ}

/-- Algebraic independence over a field `K` between `F` and `κ`, in terms of the closure of the algebraic matroid over `F`. -/
theorem algebraicIndependent_iff_forall_notMem_closure {K : Type*} [Field K] [Algebra F K]
    [Algebra K κ] [IsScalarTower F K κ] :
    AlgebraicIndependent K a ↔
      Function.Injective a ∧ ∀ i, a i ∉ (𝔸).closure (range (algebraMap K κ) ∪ (range a \ {a i})) := by
  constructor
  · intro h
    refine ⟨h.injective, fun i => ?_⟩
    have hI : (AlgebraicIndependent.matroid K κ).Indep (range a) :=
      AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range
    have := hI.notMem_closure_sdiff_of_mem (mem_range_self i)
    rwa [closure_algebraicMatroid_tower (K := F)] at this
  · rintro ⟨hinj, h⟩
    rw [← algebraicIndependent_subtype_range hinj]
    refine AlgebraicIndependent.matroid_indep_iff.1
      ((indep_iff_forall_notMem_closure_sdiff (subset_univ _)).2 ?_)
    rintro _ ⟨i, rfl⟩
    rw [closure_algebraicMatroid_tower (K := F)]
    exact h i

theorem range_algebraMap_intermediateField (L : IntermediateField F κ) :
    range (algebraMap L κ) = L :=
  Subtype.range_coe

theorem coe_adjoin_subset_closure (B : Set κ) : (IntermediateField.adjoin F B : Set κ) ⊆ (𝔸).closure B := by
  rw [← coe_closureField]
  exact IntermediateField.adjoin_le_iff.2 (by rw [coe_closureField]; exact (𝔸).subset_closure B (subset_univ _))

/-- If `A` lies in the closure of `B`, then `A ∪ t` lies in the closure of `B ∪ t`. -/
theorem union_subset_closure_union (hA : A ⊆ (𝔸).closure B) (t : Set κ) :
    A ∪ t ⊆ (𝔸).closure (B ∪ t) :=
  union_subset (hA.trans ((𝔸).closure_subset_closure subset_union_left))
    (subset_union_right.trans ((𝔸).subset_closure _ (subset_univ _)))

theorem closure_adjoin_union (B s : Set κ) :
    (𝔸).closure ((IntermediateField.adjoin F B : Set κ) ∪ s) = (𝔸).closure (B ∪ s) :=
  subset_antisymm ((𝔸).closure_subset_closure_of_subset_closure
      (union_subset_closure_union (coe_adjoin_subset_closure B) s))
    ((𝔸).closure_subset_closure (union_subset_union_left _ (IntermediateField.subset_adjoin F B)))

/-- **Genericity by the closure.** A tuple is generic over `B` exactly when it is injective and no entry lies in the closure of `B` together with the other entries. -/
theorem isGenericTupleOver_iff :
    IsGenericTupleOver F B a ↔ Function.Injective a ∧ ∀ i, a i ∉ (𝔸).closure (B ∪ (range a \ {a i})) := by
  rw [IsGenericTupleOver, algebraicIndependent_iff_forall_notMem_closure (F := F),
    range_algebraMap_intermediateField]
  simp only [closure_adjoin_union]

theorem isGenericTupleOver_intermediateField_iff (L : IntermediateField F κ) :
    IsGenericTupleOver F (L : Set κ) a ↔ AlgebraicIndependent L a := by
  rw [isGenericTupleOver_iff, algebraicIndependent_iff_forall_notMem_closure (F := F),
    range_algebraMap_intermediateField]

theorem IsGenericTupleOver.injective (h : IsGenericTupleOver F B a) : Function.Injective a :=
  (isGenericTupleOver_iff.1 h).1

theorem IsGenericTupleOver.of_subset_closure (h : IsGenericTupleOver F B a) (hA : A ⊆ (𝔸).closure B) :
    IsGenericTupleOver F A a := by
  rw [isGenericTupleOver_iff] at h ⊢
  exact ⟨h.1, fun i hi => h.2 i ((𝔸).closure_subset_closure_of_subset_closure
    (union_subset_closure_union hA _) hi)⟩

theorem IsGenericTupleOver.mono (h : IsGenericTupleOver F B a) (hA : A ⊆ B) : IsGenericTupleOver F A a :=
  h.of_subset_closure (hA.trans ((𝔸).subset_closure B (subset_univ _)))

theorem isGenericTupleOver_closure_iff :
    IsGenericTupleOver F ((𝔸).closure B) a ↔ IsGenericTupleOver F B a :=
  ⟨fun h => h.mono ((𝔸).subset_closure B (subset_univ _)), fun h => h.of_subset_closure subset_rfl⟩

theorem IsGenericTupleOver.comp (h : IsGenericTupleOver F B a) (f : ι' → ι) (hf : Function.Injective f) :
    IsGenericTupleOver F B (a ∘ f) :=
  AlgebraicIndependent.comp h f hf

theorem IsGenericTupleOver.image (h : IsGenericTupleOver F B a) (σ : κ ≃ₐ[F] κ) :
    IsGenericTupleOver F (σ '' B) fun i => σ (a i) := by
  rw [isGenericTupleOver_iff] at h ⊢
  refine ⟨σ.injective.comp h.1, fun i => ?_⟩
  have e : σ '' B ∪ (range (fun i => σ (a i)) \ {σ (a i)}) = σ '' (B ∪ (range a \ {a i})) := by
    rw [image_union, image_sdiff σ.injective, image_singleton, ← range_comp]
    try rfl
  rw [e, closure_image_algEquiv, σ.injective.mem_set_image]
  exact h.2 i

theorem IsGenericTupleOver.map_of_fixes (h : IsGenericTupleOver F B a) (σ : κ ≃ₐ[F] κ)
    (hσ : ∀ c ∈ B, σ c = c) : IsGenericTupleOver F B fun i => σ (a i) := by
  have := h.image σ
  rwa [image_congr hσ, image_id'] at this

/-- A joined tuple is generic over `B` exactly when its first part is generic over `B` and its second part is generic over `B` and the first part. -/
theorem isGenericTupleOver_sumElim_iff :
    IsGenericTupleOver F B (Sum.elim a b) ↔
      IsGenericTupleOver F B a ∧ IsGenericTupleOver F (B ∪ range a) b := by
  have e : Sum.elim b a ∘ Equiv.sumComm ι ι' = Sum.elim a b := by
    ext (x | x) <;> rfl
  rw [IsGenericTupleOver, ← e, algebraicIndependent_equiv, AlgebraicIndependent.sumElim_iff,
    ← IntermediateField.algebraicIndependent_adjoin_iff]
  refine and_congr Iff.rfl ?_
  have hs : ((IntermediateField.adjoin (IntermediateField.adjoin F B) (range a) : Set κ)) =
      IntermediateField.adjoin F (B ∪ range a) := by
    rw [← IntermediateField.adjoin_adjoin_left]
    rfl
  have hsub : (IntermediateField.adjoin F B : Set κ) ⊆ IntermediateField.adjoin F (B ∪ range a) :=
    IntermediateField.adjoin.mono F _ _ subset_union_left
  rw [algebraicIndependent_iff_forall_notMem_closure (F := IntermediateField.adjoin F B),
    isGenericTupleOver_iff, range_algebraMap_intermediateField, hs]
  simp only [closure_algebraicMatroid_tower (K := F) (L := IntermediateField.adjoin F B),
    range_algebraMap_intermediateField, ← union_assoc, union_eq_right.2 hsub, closure_adjoin_union]

theorem IsGenericTupleOver.sumElim_swap (h : IsGenericTupleOver F B (Sum.elim a b)) :
    IsGenericTupleOver F B (Sum.elim b a) := by
  have := h.comp Sum.swap (Function.LeftInverse.injective Sum.swap_swap)
  convert this using 1
  ext (x | x) <;> rfl

theorem IsGenericTupleOver.exchange (ha : IsGenericTupleOver F B a)
    (hb : IsGenericTupleOver F (B ∪ range a) b) : IsGenericTupleOver F (B ∪ range b) a :=
  (isGenericTupleOver_sumElim_iff.1 (isGenericTupleOver_sumElim_iff.2 ⟨ha, hb⟩).sumElim_swap).2

/-- A generic tuple over `B` is an independent family of the matroid over the closure field of `B`. -/
theorem isGenericTupleOver_iff_indep :
    IsGenericTupleOver F B a ↔
      Function.Injective a ∧ (AlgebraicIndependent.matroid (closureField F B) κ).Indep (range a) := by
  rw [← isGenericTupleOver_closure_iff, ← coe_closureField (κ₀ := F),
    isGenericTupleOver_intermediateField_iff]
  refine ⟨fun h => ⟨h.injective, AlgebraicIndependent.matroid_indep_iff.2 h.to_subtype_range⟩,
    fun h => ?_⟩
  rw [← algebraicIndependent_subtype_range h.1]
  exact AlgebraicIndependent.matroid_indep_iff.1 h.2

/-- A generic tuple over `A` that is independent of `B` over `A` is generic over `A ∪ B`. -/
theorem IsGenericTupleOver.union_of_indepOver [Finite ι] (h : IsGenericTupleOver F A a)
    (hA : (𝔸).IsRkFinite A) (hB : (𝔸).IsRkFinite B) (hi : IndepOver 𝔸 (range a) A B) :
    IsGenericTupleOver F (A ∪ B) a := by
  rw [isGenericTupleOver_iff_indep] at h ⊢
  refine ⟨h.1, ?_⟩
  have hfin : (range a).Finite := finite_range a
  rw [indep_iff_eRk_eq_encard_of_finite hfin] at h ⊢
  rw [indepOver_iff_eRk_union_eq_add hA] at hi
  have e1 := eRk_union_eq_add_closureField (κ₀ := F) (A ∪ B) (range a)
  have e2 := eRk_union_eq_add_closureField (κ₀ := F) A (range a ∪ B)
  have e3 := eRk_union_eq_add_closureField (κ₀ := F) A B
  have e4 : A ∪ B ∪ range a = A ∪ (range a ∪ B) := by
    rw [union_assoc, union_comm B]
  rw [e4, e2, hi, h.2, e3] at e1
  have hne : (𝔸).eRk (A ∪ B) ≠ ⊤ := (hA.union hB).eRk_lt_top.ne
  rw [e3] at hne
  refine add_right_injective_of_ne_top _ hne ?_
  dsimp only
  rw [← e1]
  ring

/-- Over a set of finite rank of a field of infinite rank, there are generic tuples of every finite length. -/
theorem exists_isGenericTupleOver_of_not_isRkFinite (hinf : ¬ (𝔸).IsRkFinite univ)
    (hB : (𝔸).IsRkFinite B) (ι : Type*) [Finite ι] : ∃ a : ι → κ, IsGenericTupleOver F B a := by
  set M := AlgebraicIndependent.matroid (closureField F B) κ
  obtain ⟨s, hs⟩ := M.exists_isBase
  have hi : s.Infinite := fun hf => hinf (by
    have h1 := (M.isRkFinite_of_finite hf).closure
    rw [hs.closure_eq] at h1
    exact ((isRkFinite_closureField_iff hB).1 h1).subset fun x _ => Or.inr trivial)
  have := hi.to_subtype
  obtain ⟨f⟩ : Nonempty (ι ↪ s) := by
    obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    exact ⟨(e.toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding s)⟩
  have h1 : AlgebraicIndependent (closureField F B) ((↑) : s → κ) :=
    AlgebraicIndependent.matroid_indep_iff.1 hs.indep
  refine ⟨fun i => (f i : κ), ?_⟩
  rw [← isGenericTupleOver_closure_iff, ← coe_closureField (κ₀ := F),
    isGenericTupleOver_intermediateField_iff]
  exact h1.comp f f.injective

/-- Two generic tuples over a set in an algebraically closed field differ by an automorphism over `F` that fixes the closure of the set. -/
theorem IsGenericTupleOver.exists_algEquiv_map_eq [IsAlgClosed κ] [Finite ι] {a b : ι → κ}
    (ha : IsGenericTupleOver F B a) (hb : IsGenericTupleOver F B b) :
    ∃ τ : κ ≃ₐ[F] κ, (∀ c ∈ (𝔸).closure B, τ c = c) ∧ ∀ i, τ (a i) = b i := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have key : ∀ {a : ι → κ}, IsGenericTupleOver F B a →
      AlgebraicIndependent (closureField F B) (a ∘ e.symm) := fun {a} h => by
    rw [← isGenericTupleOver_intermediateField_iff, coe_closureField, isGenericTupleOver_closure_iff]
    exact h.comp e.symm e.symm.injective
  have hR : Algebra.trdeg (closureField F B) (MvPolynomial (Fin m) (closureField F B)) < Cardinal.aleph0 := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  obtain ⟨τ, hτ⟩ := exists_algEquiv_comp_eq_of_injective hR (MvPolynomial.aeval (a ∘ e.symm))
    (MvPolynomial.aeval (b ∘ e.symm)) (key ha) (key hb)
  refine ⟨τ.restrictScalars F, fun c hc => ?_, fun i => ?_⟩
  · rw [← coe_closureField (κ₀ := F)] at hc
    exact τ.commutes ⟨c, hc⟩
  · simpa using hτ (MvPolynomial.X (e i))

/-! ### Families of tuples -/

/-- The set of all entries of a family of tuples. -/
def blockCoordinateRange (α : J → Fin N → κ) : Set κ :=
  range fun x : J × Fin N => α x.1 x.2

omit [Field κ] in
theorem range_subset_blockCoordinateRange (α : J → Fin N → κ) (j : J) :
    range (α j) ⊆ blockCoordinateRange α := by
  rintro _ ⟨k, rfl⟩
  exact ⟨(j, k), rfl⟩

omit [Field κ] in
theorem isRkFinite_blockCoordinateRange [Finite J] (M : Matroid κ) (α : J → Fin N → κ) :
    M.IsRkFinite (blockCoordinateRange α) :=
  M.isRkFinite_of_finite (finite_range _)

variable {α β : J → Fin N → κ}

theorem IsGenericFamilyOver.apply (h : IsGenericFamilyOver F B α) (j : J) :
    IsGenericTupleOver F B (α j) :=
  IsGenericTupleOver.comp h (fun k => (j, k)) fun _ _ e => (Prod.ext_iff.1 e).2

theorem IsGenericFamilyOver.of_subset_closure (h : IsGenericFamilyOver F B α) (hA : A ⊆ (𝔸).closure B) :
    IsGenericFamilyOver F A α :=
  IsGenericTupleOver.of_subset_closure h hA

theorem IsGenericFamilyOver.mono (h : IsGenericFamilyOver F B α) (hA : A ⊆ B) :
    IsGenericFamilyOver F A α :=
  IsGenericTupleOver.mono h hA

theorem IsGenericFamilyOver.image (h : IsGenericFamilyOver F B α) (σ : κ ≃ₐ[F] κ) :
    IsGenericFamilyOver F (σ '' B) fun j k => σ (α j k) :=
  IsGenericTupleOver.image h σ

theorem IsGenericFamilyOver.map_of_fixes (h : IsGenericFamilyOver F B α) (σ : κ ≃ₐ[F] κ)
    (hσ : ∀ c ∈ B, σ c = c) : IsGenericFamilyOver F B fun j k => σ (α j k) :=
  IsGenericTupleOver.map_of_fixes h σ hσ

theorem IsGenericFamilyOver.exchange (ha : IsGenericFamilyOver F B α)
    (hb : IsGenericFamilyOver F (B ∪ blockCoordinateRange α) β) :
    IsGenericFamilyOver F (B ∪ blockCoordinateRange β) α :=
  IsGenericTupleOver.exchange ha hb

theorem IsGenericFamilyOver.exists_algEquiv_map_eq [IsAlgClosed κ] [Finite J]
    (ha : IsGenericFamilyOver F B α) (hb : IsGenericFamilyOver F B β) :
    ∃ τ : κ ≃ₐ[F] κ, (∀ c ∈ (𝔸).closure B, τ c = c) ∧ ∀ j k, τ (α j k) = β j k :=
  let ⟨τ, h1, h2⟩ := IsGenericTupleOver.exists_algEquiv_map_eq ha hb
  ⟨τ, h1, fun j k => h2 (j, k)⟩

theorem exists_isGenericFamilyOver_of_not_isRkFinite (hinf : ¬ (𝔸).IsRkFinite univ)
    (hB : (𝔸).IsRkFinite B) (J : Type*) [Finite J] (N : ℕ) :
    ∃ α : J → Fin N → κ, IsGenericFamilyOver F B α :=
  let ⟨a, h⟩ := exists_isGenericTupleOver_of_not_isRkFinite hinf hB (J × Fin N)
  ⟨fun j k => a (j, k), h⟩

/-- A family of `m + 1` tuples is generic over `B` exactly when its first tuple is generic over `B` and the others are generic over `B` and the first tuple. -/
theorem isGenericFamilyOver_succ_iff {m : ℕ} {α : Fin (m + 1) → Fin N → κ} :
    IsGenericFamilyOver F B α ↔ IsGenericTupleOver F B (α 0) ∧
      IsGenericFamilyOver F (B ∪ range (α 0)) fun j : Fin m => α j.succ := by
  rw [IsGenericFamilyOver, IsGenericFamilyOver, ← isGenericTupleOver_sumElim_iff]
  constructor
  · intro h
    have := h.comp (Sum.elim (fun k => (0, k)) fun x : Fin m × Fin N => (x.1.succ, x.2)) (by
      rintro (x | x) (y | y) e
      · simpa using e
      · simp [(Fin.succ_ne_zero _).symm] at e
      · simp [Fin.succ_ne_zero] at e
      · simpa [Prod.ext_iff] using e)
    convert this using 1
    ext (x | x) <;> rfl
  · intro h
    have := h.comp (fun x : Fin (m + 1) × Fin N =>
      Fin.cases (motive := fun _ => Fin N ⊕ Fin m × Fin N) (.inl x.2) (fun i => .inr (i, x.2)) x.1)
      (by
        rintro ⟨i, x⟩ ⟨j, y⟩ e
        cases i using Fin.cases <;> cases j using Fin.cases <;> simp_all)
    convert this using 1
    ext ⟨i, x⟩
    cases i using Fin.cases <;> simp

end Singularity.Words

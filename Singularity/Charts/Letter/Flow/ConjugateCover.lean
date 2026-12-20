/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Additive.Character

/-!
# Conjugating an additive cover

Part of block B3.4a of round R1 of Statement C (issue #1435). A legal move carries the word family
at a moved class to the word family at the class itself. Conjugation by the move bijection is a
group isomorphism `φ : G' ≃* G` between the two finite rank support groups. Values of the family
`h'` at the moved class match values of `h` at the class, but at a partner tuple: the value of `h'`
at `α` is sent by `φ` to the value of `h` at some `α'`. This file proves, with no reference to
move systems, that `φ ∘ Θ` is an additive cover of `h` when `Θ` is an additive cover of `h'`
(`IsAdditiveCover.map_mulEquiv_of_partner`).

Additivity and the kernel move through `φ` directly, and the range moves because partners exist in
both directions. The degree condition is the only real step, because partner tuples do not span
the same closure. Let the data be given at `α'`, generic over a flat `B`, and take the partner `α`
over `B`. Enlarge `B` by a basis of `α'` over the closure of `B` and `α`
(`exists_isFinFlat_generic_closure_eq`). Then `α` stays generic over the larger flat, and its
closure with `α` is the closure of `B`, `α` and `α'`. Move the point `s` by an automorphism that
fixes the closure of `B` and `α'` until it leaves that larger closure
(`exists_algEquiv_fixing_notMem`). The relation and the cover equation move along that
automorphism, and the degree condition of `Θ` over the larger flat applies.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set Polynomial Matroid Dimension

variable {κ : Type*} [Field κ] (p : ℕ) {L : Type*} [Field L] [Algebra L κ] {N e : ℕ}

local notation "𝕄" => AlgebraicIndependent.matroid L κ

/-- Enlarge a set `B` of finite rank by a basis of `α'` over the closure of `B` and `α`. The tuple
`α` stays generic over the resulting flat, and the closure of the flat and `α` is the closure of
`B`, `α` and `α'`. -/
theorem exists_isFinFlat_generic_closure_eq {B : Set κ} (hB : (𝕄).IsRkFinite B)
    {α α' : Fin N → κ} (hα : Words.IsGenericTupleOver L B α) :
    ∃ B₂, IsFinFlat 𝕄 B₂ ∧ B ⊆ B₂ ∧ Words.IsGenericTupleOver L B₂ α ∧
      (𝕄).closure (B₂ ∪ range α) = (𝕄).closure (B ∪ range α ∪ range α') := by
  obtain ⟨I, hI⟩ := (𝕄).exists_isBasis (B ∪ range α) (subset_univ _)
  obtain ⟨J, hJ, hIJ⟩ := hI.indep.subset_isBasis_of_subset
    (hI.subset.trans (subset_union_left (t := range α'))) (subset_univ _)
  have hfin : (𝕄).IsRkFinite (B ∪ range α ∪ range α') :=
    (hB.union ((𝕄).isRkFinite_of_finite (finite_range α))).union
      ((𝕄).isRkFinite_of_finite (finite_range α'))
  have hT : (𝕄).IsRkFinite (B ∪ (J \ I)) :=
    hfin.subset (union_subset (subset_union_left.trans subset_union_left)
      (sdiff_subset.trans hJ.subset))
  -- The new basis elements form a generic tuple over `B` and `α`.
  have hgT : Words.IsGenericTupleOver L (B ∪ range α) ((↑) : ↥(J \ I) → κ) := by
    refine Words.isGenericTupleOver_iff.2 ⟨Subtype.val_injective, fun x => ?_⟩
    rw [Subtype.range_coe, closure_union_congr_left hI.closure_eq_closure.symm]
    have hJx : I ∪ ((J \ I) \ {(x : κ)}) = J \ {(x : κ)} := by
      ext y
      simp only [mem_union, mem_sdiff, mem_singleton_iff]
      constructor
      · rintro (hy | ⟨⟨hyJ, _⟩, hyx⟩)
        · exact ⟨hIJ hy, fun h => x.2.2 (h ▸ hy)⟩
        · exact ⟨hyJ, hyx⟩
      · rintro ⟨hyJ, hyx⟩
        by_cases hy : y ∈ I
        · exact Or.inl hy
        · exact Or.inr ⟨⟨hyJ, hy⟩, hyx⟩
    rw [hJx]
    exact hJ.indep.notMem_closure_sdiff_of_mem x.2.1
  refine ⟨(𝕄).closure (B ∪ (J \ I)), isFinFlat_closure hT,
    subset_union_left.trans ((𝕄).subset_closure _ (subset_univ _)), ?_, ?_⟩
  · have h := hα.exchange hgT
    rw [Subtype.range_coe] at h
    exact Words.isGenericTupleOver_closure_iff.2 h
  · rw [closure_union_closure_left_eq]
    refine subset_antisymm ((𝕄).closure_subset_closure (union_subset ?_ ?_)) ?_
    · exact union_subset (subset_union_left.trans subset_union_left)
        (sdiff_subset.trans hJ.subset)
    · exact subset_union_right.trans subset_union_left
    · rw [← hJ.closure_eq_closure]
      refine (𝕄).closure_subset_closure fun y hy => ?_
      by_cases hyI : y ∈ I
      · rcases hI.subset hyI with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      · exact Or.inl (Or.inr ⟨hy, hyI⟩)

variable [IsAlgClosed κ]

/-- Homogeneity of the algebraic matroid: a point outside a flat `B'` is moved, by an automorphism
fixing `B'`, out of any set `C ⊇ B'` of finite rank, as long as `κ` has infinite rank over `L`. -/
theorem exists_algEquiv_fixing_notMem (hinf : ¬ (𝕄).IsRkFinite univ) {B' C : Set κ}
    (hC : (𝕄).IsRkFinite C) (hB'C : B' ⊆ C) (hB' : (𝕄).closure B' = B') {s : κ} (hs : s ∉ B') :
    ∃ τ : κ ≃ₐ[L] κ, (∀ c ∈ B', τ c = c) ∧ τ s ∉ C := by
  obtain ⟨t, ht⟩ := Words.exists_isGenericTupleOver_of_not_isRkFinite hinf hC (Fin 1)
  have hs1 : Words.IsGenericTupleOver L B' fun _ : Fin 1 => s := by
    refine Words.isGenericTupleOver_iff.2 ⟨Function.injective_of_subsingleton _, fun _ => ?_⟩
    simpa [range_const, hB'] using hs
  obtain ⟨τ, hτ, hτs⟩ := hs1.exists_algEquiv_map_eq (ht.mono hB'C)
  refine ⟨τ, fun c hc => hτ c (by rwa [hB']), ?_⟩
  have h0 : τ s = t 0 := hτs 0
  rw [h0]
  exact fun h => (Words.isGenericTupleOver_iff.1 ht).2 0
    ((𝕄).subset_closure _ (subset_univ _) (Or.inl h))

variable {G G' : Type*} [Group G] [Group G'] [MulDistribMulAction (κ ≃ₐ[L] κ) G]

/-- A cover conjugated by a group isomorphism that matches values at partner tuples is a cover.
Let `φ : G' ≃* G` send each value of `h'` at a generic `α` to the value of `h` at a partner `α'`.
Partners exist from `α` to `α'` over `∅`, and from `α'` to `α` over every set of finite rank.
If `h` is equivariant at generic tuples, `φ ∘ Θ` is equivariant and `Θ` is an additive cover of
`h'`, then `φ ∘ Θ` is an additive cover of `h`. -/
theorem IsAdditiveCover.map_mulEquiv_of_partner (hinf : ¬ (𝕄).IsRkFinite univ)
    {h : (Fin N → κ) → κ → G} {h' : (Fin N → κ) → κ → G'} (φ : G' ≃* G) {Θ : (Fin e → κ) → G'}
    (hh : ∀ (σ : κ ≃ₐ[L] κ) α s, Words.IsGenericTupleOver L ∅ α →
      σ • h α s = h (fun i => σ (α i)) (σ s))
    (hΘ : ∀ (σ : κ ≃ₐ[L] κ) z, σ • φ (Θ z) = φ (Θ fun l => σ (z l)))
    (hpart : ∀ B : Set κ, (𝕄).IsRkFinite B → ∀ α', Words.IsGenericTupleOver L B α' →
      ∃ α, Words.IsGenericTupleOver L B α ∧ ∀ s, φ (h' α s) = h α' s)
    (hpart' : ∀ α, Words.IsGenericTupleOver L ∅ α →
      ∃ α', Words.IsGenericTupleOver L ∅ α' ∧ ∀ s, φ (h' α s) = h α' s)
    (hc : IsAdditiveCover p L h' Θ) : IsAdditiveCover p L h fun z => φ (Θ z) where
  map_add s t := by rw [hc.map_add, map_mul]
  range_eq := by
    have hr : range (fun z => φ (Θ z)) =
        ((genericValuesSubgroup L h').map (φ : G' →* G) : Set G) := by
      rw [Subgroup.coe_map, ← hc.range_eq, ← range_comp]
      rfl
    rw [hr]
    unfold genericValuesSubgroup
    rw [MonoidHom.map_closure]
    congr 2
    ext g
    constructor
    · rintro ⟨_, ⟨α, s, hα, rfl⟩, rfl⟩
      obtain ⟨α', hα', he⟩ := hpart' α hα
      exact ⟨α', s, hα', (he s).symm⟩
    · rintro ⟨α', s, hα', rfl⟩
      obtain ⟨α, hα, he⟩ := hpart ∅ ((𝕄).isRkFinite_of_finite finite_empty) α' hα'
      exact ⟨_, ⟨α, s, hα, rfl⟩, he s⟩
  isAlgebraic_of_eq_one s hs := hc.isAlgebraic_of_eq_one s (by simpa using hs)
  degree := by
    intro B hB χ hχ hχB α' hα' B' hB' s z hz hs a b ha hb hb0 hrel
    obtain ⟨α, hα, hαα'⟩ := hpart B hB.2 α' hα'
    obtain ⟨B₂, hB₂, hBB₂, hαB₂, hcl⟩ := exists_isFinFlat_generic_closure_eq (α' := α') hB.2 hα
    -- The closure of `B`, `α` and `α'`: the flat in which the moved relation lives.
    have hB'C : B' ⊆ (𝕄).closure (B ∪ range α ∪ range α') := by
      rw [← hB']
      exact (𝕄).closure_subset_closure (union_subset_union_left _ subset_union_left)
    have hC : (𝕄).IsRkFinite ((𝕄).closure (B ∪ range α ∪ range α')) :=
      ((hB.2.union ((𝕄).isRkFinite_of_finite (finite_range α))).union
        ((𝕄).isRkFinite_of_finite (finite_range α'))).closure
    obtain ⟨τ, hτ, hτs⟩ :=
      exists_algEquiv_fixing_notMem hinf hC hB'C (by rw [← hB', closure_closure]) hs
    have hτfix : τ ∈ fixingSubgroup (κ ≃ₐ[L] κ) B' := (mem_fixingSubgroup_iff _).2 hτ
    have hsub : B ∪ range α' ⊆ B' := by
      rw [← hB']
      exact (𝕄).subset_closure _ (subset_univ _)
    have hα'τ : (fun i => τ (α' i)) = α' := funext fun i => hτ _ (hsub (Or.inr ⟨i, rfl⟩))
    -- The cover equation at the moved point, read at the partner `α`.
    have hz0 : φ (Θ z) = h α' s := hz
    have hz' : Θ (fun l => τ (z l)) = h' α (τ s) := by
      apply φ.injective
      rw [← hΘ τ z, hz0, hh τ α' s (hα'.mono (empty_subset _)), hα'τ, hαα']
    have hχB' : ∀ l, CoeffsMem B' (χ l) := fun l n => hsub (Or.inl (hχB l n))
    have hrel' : additivePolyEval p a (τ s) +
        additivePolyEval p b (characterEval p χ fun l => τ (z l)) ∈ B' := by
      rw [← map_characterEval_of_coeffsMem p hχB' hτfix, ← ha.apply_additivePolyEval p hτfix,
        ← hb.apply_additivePolyEval p hτfix, ← _root_.map_add τ, hτ _ hrel]
      exact hrel
    exact hc.degree B₂ hB₂ χ hχ (fun l n => hBB₂ (hχB l n)) α hαB₂ _ hcl (τ s) _ hz' hτs a b
      (fun n => hB'C (ha n)) (fun n => hB'C (hb n)) hb0 (hB'C hrel')

end Singularity.Charts.Letter

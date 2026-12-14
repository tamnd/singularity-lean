/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.Conjugate

/-!
# Products of generic conjugate loops

Item Θ2e-2 of issue #1435. When the moves `(i, true)` compose as a group law, every generic
conjugate loop over a set `B` of finite rank is a quotient `γ₁ * γ₂⁻¹` of two generic conjugate
loops over `B` with the same conjugating word. The proof needs an exchange property of generic
tuples: a generic tuple over `B` in the closure of `B` and a tuple with no more entries makes that
tuple generic over `B`, with the same closure.

The file also extends a permutation of the fibre through `y₀` to a permutation of the classes, by
the identity off the fibre. The extension is an injective homomorphism on the finite-rank-support
group, and it turns the action of the stabilizer of `y₀` into conjugation.

## Main results

* `Words.IsGenericTupleOver.of_range_subset_closure`: the exchange property of generic tuples.
* `Words.MoveSystem.exists_eq_mul_inv_of_mem_genericConjugateLoops`: a generic conjugate loop is a
  quotient of two generic conjugate loops.
* `Words.MoveSystem.permExtendHom`, `Words.MoveSystem.permExtendHom_injective`,
  `Words.MoveSystem.permExtendHom_smul`: the extension by the identity off the fibre.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words

variable {F κ : Type*} [Field F] [Field κ] [Algebra F κ]

local notation "𝔸" => AlgebraicIndependent.matroid F κ

variable {ι ι' : Type*} {B : Set κ} {a : ι → κ} {b : ι' → κ}

/-- **Exchange of generic tuples.** A generic tuple over `B` that lies in the closure of `B` and a
tuple with no more entries makes that tuple generic over `B`, and the two tuples have the same
closure over `B`. -/
theorem IsGenericTupleOver.of_range_subset_closure [Finite ι] [Finite ι']
    (ha : IsGenericTupleOver F B a) (h : range a ⊆ (𝔸).closure (B ∪ range b))
    (hc : Nat.card ι' ≤ Nat.card ι) :
    IsGenericTupleOver F B b ∧ range b ⊆ (𝔸).closure (B ∪ range a) := by
  set M := AlgebraicIndependent.matroid (Dimension.closureField F B) κ
  have hM : ∀ s, M.closure s = (𝔸).closure (B ∪ s) := fun s => by
    rw [Dimension.closure_algebraicMatroid_tower (K := F), range_algebraMap_intermediateField,
      Dimension.coe_closureField, Matroid.closure_union_closure_left_eq]
  rw [isGenericTupleOver_iff_indep] at ha ⊢
  rw [← hM] at h ⊢
  have hJ : (range b).encard ≤ Nat.card ι' := by
    rw [← (finite_range b).cast_ncard_eq, ← Nat.card_coe_set_eq]
    exact_mod_cast Finite.card_range_le b
  have e1 : M.eRk (range a) = Nat.card ι := by
    rw [ha.2.eRk_eq_encard, ha.1.encard_range, ENat.card_eq_coe_natCard]
  have e2 : M.eRk (range a) ≤ M.eRk (range b) :=
    (M.eRk_mono h).trans (M.eRk_closure_eq _).le
  have e3 : (Nat.card ι' : ℕ∞) ≤ M.eRk (range b) :=
    (Nat.cast_le.2 hc).trans (e1.symm.le.trans e2)
  have hb : M.eRk (range b) = (range b).encard :=
    le_antisymm (M.eRk_le_encard _) (hJ.trans e3)
  have hinj : Function.Injective b := by
    have h1 : ((range b).ncard : ℕ∞) = Nat.card ι' := by
      rw [(finite_range b).cast_ncard_eq]
      exact le_antisymm hJ (e3.trans hb.le)
    have h2 : Nat.card (range b) = Nat.card ι' := by
      rw [Nat.card_coe_set_eq]
      exact_mod_cast h1
    obtain ⟨e⟩ := Finite.card_eq.1 h2.symm
    have := (Finite.injective_iff_surjective_of_equiv e).2 rangeFactorization_surjective
    exact fun x y hxy => this (Subtype.ext hxy)
  refine ⟨⟨hinj, (Matroid.indep_iff_eRk_eq_encard_of_finite (finite_range b)).2 hb⟩, ?_⟩
  have hB := ha.2.isBasis_of_eRk_ge (finite_range a) h (by
    rw [M.eRk_closure_eq, hb, e1]
    exact hJ.trans (Nat.cast_le.2 hc))
  rw [hB.closure_eq_closure, M.closure_closure]
  exact M.subset_closure _ (subset_univ _)

namespace MoveSystem

variable {𝒜 Y Ξ I : Type*} [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] {N n r : ℕ}
  {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {y y₀ : Y} {γ : Equiv.Perm Y} {ℓ : Fin r → I × Bool} {i : I}

/-- When the moves `(i, true)` compose as a group law, a generic conjugate loop over a set of
finite rank is a quotient `γ₁ * γ₂⁻¹` of two generic conjugate loops over it. -/
theorem exists_eq_mul_inv_of_mem_genericConjugateLoops (hinf : ¬ (𝔸).IsRkFinite univ)
    (hi : S.MovePreservesIndex i) (hG : S.MovesCompose i) (hB : (𝔸).IsRkFinite B)
    (hL : (S.defField (S.grade y₀) : Set κ) ⊆ (𝔸).closure B)
    (h : γ ∈ genericConjugateLoops R (S.grade y₀) B ℓ i) :
    ∃ γ₁ ∈ genericConjugateLoops R (S.grade y₀) B ℓ i,
      ∃ γ₂ ∈ genericConjugateLoops R (S.grade y₀) B ℓ i, γ = γ₁ * γ₂⁻¹ := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  have f1 : (𝔸).IsRkFinite (B ∪ blockCoordinateRange a) :=
    hB.union (isRkFinite_blockCoordinateRange _ a)
  obtain ⟨c, hc⟩ := exists_isGenericTupleOver_of_not_isRkFinite hinf
    (f1.union ((𝔸).isRkFinite_of_finite (finite_range b))) (Fin N)
  have hc1 := hc.mono subset_union_left
  have hcb := isGenericTupleOver_sumElim_iff.2 ⟨hc1, h2.exchange hc⟩
  set y₁ := runWord R (conjugatingWord ℓ a) y₀
  obtain ⟨m, m1, m2, m3⟩ :=
    hG y₁ c b (algebraicIndependent_defField_runWord_conjugatingWord hL h1 hcb)
  have hL' : (S.defField (S.grade y₁) : Set κ) ⊆ (𝔸).closure (B ∪ blockCoordinateRange a) :=
    (isLegalWord_conjugatingWord (R := R) (ℓ := ℓ) (h1.of_subset_closure hL)).2.trans
      ((𝔸).closure_subset_closure_of_subset_closure (union_subset_closure_union hL _))
  have ex := (((isGenericTupleOver_intermediateField_iff _).2 m2).of_range_subset_closure
    (b := Sum.elim c b) (by
      rw [Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (subset_union_right.trans
        ((𝔸).subset_closure _ (subset_univ _)))) ?_
      rintro _ ⟨j, rfl⟩
      exact coe_sup_adjoin_subset_closure _ _ (m1 j)) le_rfl).2
  have hm := ((hcb.of_range_subset_closure (b := Sum.elim c m) (ex.trans
    ((𝔸).closure_subset_closure_of_subset_closure (union_subset_closure_union hL' _))))
    le_rfl).1
  have hm' := (isGenericTupleOver_sumElim_iff.1 hm).2.mono subset_union_left
  obtain ⟨γ₁, g1⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hL h1 hm'
  obtain ⟨γ₂, g2⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hL h1 hc1
  refine ⟨γ₁, ⟨a, m, h1, hm', g1⟩, γ₂, ⟨a, c, h1, hc1, g2⟩, ?_⟩
  rw [← mul_eq_of_isLegalLoop_conjugateWord h3 g2 g1
    (hi _ _ (algebraicIndependent_defField_runWord_conjugatingWord hL h1 hc1)) m3,
    mul_inv_cancel_right]

/-! ### The extension of a permutation of the fibre -/

theorem Stab.smul_grade (σ : S.Stab y₀) : σ.val • S.grade y₀ = S.grade y₀ := by
  rw [← S.grade_smul, σ.val_smul_eq]

open Classical in
variable (S) in
/-- A permutation of the fibre through `y₀`, extended by the identity off the fibre. -/
noncomputable def permExtendHom (y₀ : Y) : S.finiteRankSupportSubgroup y₀ →* Equiv.Perm Y :=
  (Equiv.Perm.ofSubtype (p := fun y => S.grade y = S.grade y₀)).comp
    (S.finiteRankSupportSubgroup y₀).subtype

theorem permExtendHom_apply_of_grade_eq (g : S.finiteRankSupportSubgroup y₀)
    (h : S.grade y = S.grade y₀) : permExtendHom S y₀ g y = (g.1 ⟨y, h⟩).1 := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_mem (p := fun y => S.grade y = S.grade y₀) g.1 h

theorem permExtendHom_apply_of_grade_ne (g : S.finiteRankSupportSubgroup y₀)
    (h : S.grade y ≠ S.grade y₀) : permExtendHom S y₀ g y = y := by
  classical
  exact Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun y => S.grade y = S.grade y₀) g.1 h

theorem permExtendHom_injective (y₀ : Y) : Function.Injective (permExtendHom S y₀) :=
  fun g g' h => finiteRankSupportSubgroup.ext_of_apply_fiberBasePoint_eq S (Subtype.ext (by
    have := congrArg (· y₀) h
    simp only [permExtendHom_apply_of_grade_eq (y := y₀) _ rfl] at this
    exact this))

/-- The extension turns the action of the stabilizer of `y₀` into conjugation. -/
theorem permExtendHom_smul (σ : S.Stab y₀) (g : S.finiteRankSupportSubgroup y₀) :
    permExtendHom S y₀ (σ • g) = permConj σ.val (permExtendHom S y₀ g) := by
  ext y
  rw [permConj_apply]
  by_cases h : S.grade y = S.grade y₀
  · have h' : S.grade (σ.val⁻¹ • y) = S.grade y₀ := by
      rw [S.grade_smul, h, inv_smul_eq_iff, σ.smul_grade]
    rw [permExtendHom_apply_of_grade_eq _ h, permExtendHom_apply_of_grade_eq _ h']
    rfl
  · have h' : S.grade (σ.val⁻¹ • y) ≠ S.grade y₀ := by
      rwa [S.grade_smul, Ne, inv_smul_eq_iff, σ.smul_grade]
    rw [permExtendHom_apply_of_grade_ne _ h, permExtendHom_apply_of_grade_ne _ h', smul_inv_smul]

end MoveSystem

end Singularity.Words

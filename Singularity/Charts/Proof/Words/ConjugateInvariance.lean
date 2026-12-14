/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CentralCommutator
import Singularity.Charts.Proof.Words.ConjugateNilpotent

/-!
# Invariance of the generic conjugate subgroup

Item Θ2e-2 of issue #1435.

The group moves generic conjugate subgroups, and conjugating by the run of a legal word of moves
keeps them. So the generic conjugate subgroup of the moves in `T'` normalizes the one of the moves
in `T`, when the moves in `T` keep the graded data.

## Main definitions

* `Words.AllMoves`: a word with only move letters.

## Main results

* `Words.MoveSystem.permConj_mem_genericConjugateSubgroup_smul`
* `Words.MoveSystem.inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord`
* `Words.MoveSystem.mul_mul_inv_mem_genericConjugateSubgroup`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set Matroid

namespace Singularity.Words

section AllMoves

variable {I κ : Type*} {N r : ℕ}

/-- A word with only move letters, no additive letter. -/
def AllMoves (w : List (Letter I κ N)) : Prop :=
  ∀ t ∈ w, t.isLeft

theorem allMoves_conjugatingWord (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) :
    AllMoves (conjugatingWord ℓ a) := by
  intro t ht
  rcases List.mem_ofFn.1 ht with ⟨k, rfl⟩
  rfl

theorem AllMoves.wordInv [Neg κ] {w : List (Letter I κ N)} (h : AllMoves w) :
    AllMoves (Words.wordInv w) := by
  intro t ht
  rw [Words.wordInv, List.mem_reverse, List.mem_map] at ht
  rcases ht with ⟨t', ht', rfl⟩
  rcases t' with ⟨⟨_, _⟩, _⟩ | v
  · rfl
  · exact absurd (h _ ht') (by simp)

theorem allMoves_conjugateWord_inl [Neg κ] (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ)
    (p : (I × Bool) × (Fin N → κ)) : AllMoves (conjugateWord ℓ a (.inl p)) := by
  have hC := allMoves_conjugatingWord ℓ a
  intro t ht
  rw [conjugateWord, List.mem_append, List.mem_append, List.mem_singleton] at ht
  obtain hw | rfl | hw := ht
  · exact hC t hw
  · rfl
  · exact hC.wordInv t hw

end AllMoves

namespace MoveSystem

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n r : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {T T' : Set I}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {u : List (Letter I κ N)}

local notation "𝔸" => AlgebraicIndependent.matroid F κ

theorem genericConjugateSubgroup_mono (h : T ⊆ T') :
    genericConjugateSubgroup R T x ≤ genericConjugateSubgroup R T' x :=
  Subgroup.closure_mono fun _ ⟨r, ℓ, i, hi, h'⟩ => ⟨r, ℓ, i, h hi, h'⟩

/-- The group moves generic conjugate subgroups. -/
theorem permConj_mem_genericConjugateSubgroup_smul (g : 𝒜)
    (h : γ ∈ genericConjugateSubgroup R T x) :
    permConj g γ ∈ genericConjugateSubgroup R T (g • x) := by
  suffices hs : genericConjugateGenerators R T x (S.defField x) ⊆
      (genericConjugateSubgroup R T (g • x)).comap (permConj g).toMonoidHom from
    (Subgroup.closure_le _).2 hs h
  rintro δ ⟨m, ℓ', k, hk, hδ⟩
  show permConj g δ ∈ genericConjugateSubgroup R T (g • x)
  apply Subgroup.subset_closure
  refine ⟨m, ℓ', k, hk, ?_⟩
  rw [S.coe_defField_smul]
  exact permConj_mem_genericConjugateLoops_smul g hδ

theorem mem_genericConjugateSubgroup_iff_permConj_mem_smul (g : 𝒜) :
    γ ∈ genericConjugateSubgroup R T x ↔ permConj g γ ∈ genericConjugateSubgroup R T (g • x) := by
  constructor
  · exact permConj_mem_genericConjugateSubgroup_smul g
  · intro hg
    have back := permConj_mem_genericConjugateSubgroup_smul g⁻¹ hg
    have e : permConj g⁻¹ (permConj g γ) = γ := by simpa using permConj_permConj_inv g⁻¹ γ
    rwa [inv_smul_smul, e] at back

theorem inv_mul_mul_mem_genericConjugateSubgroup_nil (hP : AgreesOnFiber R [] y₀ P)
    (h : γ ∈ genericConjugateSubgroup R T (S.grade y₀)) :
    P⁻¹ * γ * P ∈ genericConjugateSubgroup R T (S.grade y₀) := by
  refine Charts.inv_mul_mul_mem_of_mem_closure (fun δ hδ => ?_) h
  obtain ⟨m, ℓ', k, hk, a', b', g1, g2, g3⟩ := hδ
  apply Subgroup.subset_closure
  refine ⟨m, ℓ', k, hk, a', b', g1, g2, ?_⟩
  simpa [wordInv_nil] using IsLegalLoop.conj (u := []) trivial hP g3

variable [IsAlgClosed κ]

theorem inv_mul_mul_mem_genericConjugateSubgroup_move (hinf : ¬ (𝔸).IsRkFinite univ)
    (hG : ∀ i, S.MovesCompose i) (hT : ∀ i ∈ T, S.MovePreservesIndex i) {l : I × Bool}
    {c : Fin N → κ} (hc : S.IsLegal y₀ c) (hP : AgreesOnFiber R [.inl (l, c)] y₀ P)
    (h : γ ∈ genericConjugateSubgroup R T (S.grade (S.mv l c y₀))) :
    P⁻¹ * γ * P ∈ genericConjugateSubgroup R T (S.grade y₀) := by
  have fL := S.defField_fin (S.grade y₀)
  have f1 := fL.union ((𝔸).isRkFinite_of_finite (finite_range c))
  have fB := (S.defField_fin (S.grade (S.mv l c y₀))).union f1
  rw [genericConjugateSubgroup_eq_closure hinf hT hG fB
    (subset_union_left.trans ((𝔸).subset_closure _ (subset_univ _)))] at h
  refine Charts.inv_mul_mul_mem_of_mem_closure (fun δ hδ => ?_) h
  obtain ⟨m, ℓ', k, hk, a', b', g1, g2, g3⟩ := hδ
  have hB : ∀ {A}, A ⊆ (S.defField (S.grade (S.mv l c y₀)) : Set κ) ∪
      ((S.defField (S.grade y₀) : Set κ) ∪ range c) → A ⊆ (𝔸).closure
        ((S.defField (S.grade (S.mv l c y₀)) : Set κ) ∪
          ((S.defField (S.grade y₀) : Set κ) ∪ range c)) :=
    fun hA => hA.trans ((𝔸).subset_closure _ (subset_univ _))
  apply Subgroup.subset_closure
  refine ⟨m + 1, Fin.cons l ℓ', k, hk, Fin.cons c a', b', ?_, ?_, ?_⟩
  · rw [isGenericFamilyOver_succ_iff, Fin.cons_zero]
    simp only [Fin.cons_succ]
    exact ⟨(isGenericTupleOver_intermediateField_iff _).2 hc,
      g1.of_subset_closure (hB subset_union_right)⟩
  · refine g2.of_subset_closure ((union_subset (fun z hz => .inl (.inr (.inl hz))) ?_).trans
      ((𝔸).subset_closure _ (subset_univ _)))
    rintro _ ⟨⟨q, n⟩, rfl⟩
    cases q using Fin.cases with
    | zero => exact Or.inl (Or.inr (Or.inr ⟨n, rfl⟩))
    | succ q => exact Or.inr ⟨(q, n), rfl⟩
  · have hconj := IsLegalLoop.conj (u := [.inl (l, c)])
      (show IsLegalWord R [.inl (l, c)] y₀ from ⟨hc, trivial⟩) hP g3
    convert hconj using 2
    simp [conjugateWord, conjugatingWord_succ, wordInv_cons, wordInv_nil]

/-- Conjugating by the run of a legal word of moves keeps the generic conjugate subgroup. -/
theorem inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord
    (hinf : ¬ (𝔸).IsRkFinite univ) (hG : ∀ i, S.MovesCompose i)
    (hT : ∀ i ∈ T, S.MovePreservesIndex i) (hl : AllMoves u) (hu : IsLegalWord R u y₀)
    (hP : AgreesOnFiber R u y₀ P)
    (h : γ ∈ genericConjugateSubgroup R T (S.grade (runWord R u y₀))) :
    P⁻¹ * γ * P ∈ genericConjugateSubgroup R T (S.grade y₀) := by
  induction u generalizing P y₀ with
  | nil =>
    apply inv_mul_mul_mem_genericConjugateSubgroup_nil hP
    exact h
  | cons t v ih =>
    rcases Sum.isLeft_iff.1 (hl t (List.mem_cons.2 (.inl rfl))) with ⟨⟨l, c⟩, rfl⟩
    have hw1 : IsLegalWord R [.inl (l, c)] y₀ := ⟨hu.1, trivial⟩
    rcases exists_agreesOnFiber hw1 with ⟨Q, hQ, -⟩
    have hPQ : AgreesOnFiber R v (S.mv l c y₀) (P * Q⁻¹) := fun y hy => by
      obtain ⟨-, g1, g2⟩ := hw1.wordInv_of_grade_eq (y' := y) hy
      rw [Equiv.Perm.mul_apply, hQ.wordInv hw1 y hy, hP _ g1]
      exact congrArg (runWord R v) g2
    have hv := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)) hu.2 hPQ h
    simpa [mul_assoc] using
      inv_mul_mul_mem_genericConjugateSubgroup_move hinf hG hT hu.1 hQ hv

/-- The generic conjugate subgroup of the moves in `T'` normalizes the one of the moves in `T`. -/
theorem mul_mul_inv_mem_genericConjugateSubgroup (hinf : ¬ (𝔸).IsRkFinite univ)
    (hG : ∀ i, S.MovesCompose i) (hT : ∀ i ∈ T, S.MovePreservesIndex i)
    (h' : γ' ∈ genericConjugateSubgroup R T' (S.grade y₀))
    (h : γ ∈ genericConjugateSubgroup R T (S.grade y₀)) :
    γ' * γ * γ'⁻¹ ∈ genericConjugateSubgroup R T (S.grade y₀) := by
  have key : ∀ {w P}, AllMoves w → IsLegalLoop R (S.grade y₀) w P →
      ∀ γ ∈ genericConjugateSubgroup R T (S.grade y₀),
        P⁻¹ * γ * P ∈ genericConjugateSubgroup R T (S.grade y₀) := fun {w P} hw hP γ h =>
    inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord hinf hG hT hw (hP.1 _ rfl).1
      (fun y hy => (hP.1 y hy).2) (by rwa [← (hP.1 _ rfl).2, hP.grade_apply rfl])
  have hN : genericConjugateSubgroup R T' (S.grade y₀) ≤
      Subgroup.normalizer (genericConjugateSubgroup R T (S.grade y₀) : Set (Equiv.Perm Y)) := by
    refine (Subgroup.closure_le _).2 fun Q hQ => ?_
    obtain ⟨m, ℓ', k, hk, a', b', -, -, g3⟩ := hQ
    rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
    intro z
    constructor
    · intro hz
      simpa using key ((allMoves_conjugateWord_inl ℓ' a' _).wordInv) g3.inv z hz
    · intro hz
      simpa [mul_assoc] using key (allMoves_conjugateWord_inl ℓ' a' _) g3 _ hz
  exact ((Subgroup.mem_normalizer_iff.1 (hN h')) γ).1 h
end MoveSystem

end Singularity.Words

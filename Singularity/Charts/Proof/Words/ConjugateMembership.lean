/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.ConjugateInvariance

/-!
# Membership in the generic conjugate subgroup

Item Θ2e-2 of issue #1435.

A conjugate word of `ρ s` with generic conjugating parameters gives a loop in the generic
conjugate subgroup of the additive move. That subgroup is not trivial, and it is normalized by the
generic conjugate subgroup of all the moves that keep the graded data. So it has central iterated
commutators of some length `m` that are additive in the first slot, with the subgroup not inside
the `m`-th term of the upper central series.

## Main results

* `Words.MoveSystem.mem_genericConjugateSubgroup_of_isLegalLoop_conjugateWord`
* `Words.MoveSystem.exists_hasCentralIteratedCommutators_genericConjugateSubgroup`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set Matroid

namespace Singularity.Words

open Dimension

section Translate

variable {F κ ι : Type*} [Field F] [Field κ] [Algebra F κ]

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- Translating a generic tuple by an element of the base keeps it generic. -/
theorem IsGenericTupleOver.const_add {B : Set κ} {b : ι → κ} {s : κ} (hs : s ∈ B)
    (h : IsGenericTupleOver F B b) : IsGenericTupleOver F B fun j => s + b j := by
  rw [isGenericTupleOver_iff] at h ⊢
  refine ⟨fun j k e => h.1 (add_left_cancel e), fun i hi => h.2 i ?_⟩
  set K := closureField F (B ∪ (range b \ {b i}))
  have hK : (K : Set κ) = (𝔸).closure (B ∪ (range b \ {b i})) := coe_closureField _
  have hsK : s ∈ K := by
    rw [← SetLike.mem_coe, hK]
    exact (𝔸).subset_closure _ (subset_univ _) (.inl hs)
  have hsub : B ∪ (range (fun j => s + b j) \ {s + b i}) ⊆ (K : Set κ) := by
    rintro c (hc | ⟨⟨j, rfl⟩, hj⟩)
    · rw [hK]
      exact (𝔸).subset_closure _ (subset_univ _) (.inl hc)
    · have hj' : b j ∈ (K : Set κ) := by
        rw [hK]
        refine (𝔸).subset_closure _ (subset_univ _) (.inr ⟨⟨j, rfl⟩, fun e => hj ?_⟩)
        rw [mem_singleton_iff] at e ⊢
        show s + b j = s + b i
        rw [e]
      exact K.add_mem hsK hj'
  rw [hK] at hsub
  have h2 : s + b i ∈ K := by
    rw [← SetLike.mem_coe, hK]
    exact (𝔸).closure_subset_closure_of_subset_closure hsub hi
  have h3 : b i ∈ K := by simpa using K.sub_mem h2 hsK
  rwa [← SetLike.mem_coe, hK] at h3

end Translate

namespace MoveSystem

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n r : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y₀ : Y} {x : Ξ} {γ γ' P : Equiv.Perm Y} {T T' : Set I}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {u : List (Letter I κ N)}

local notation "𝔸" => AlgebraicIndependent.matroid F κ

variable [IsAlgClosed κ]

omit [IsAlgClosed κ] in
/-- A conjugate word of `ρ s` with conjugating parameters generic over the defining field gives a
loop in the generic conjugate subgroup of the additive move. -/
theorem mem_genericConjugateSubgroup_of_isLegalLoop_conjugateWord
    (hinf : ¬ (𝔸).IsRkFinite univ) {s : κ}
    (h1 : IsGenericFamilyOver F (S.defField (S.grade y₀) : Set κ) a)
    (h : IsLegalLoop R (S.grade y₀) (conjugateWord ℓ a (.inr s)) γ) :
    γ ∈ genericConjugateSubgroup R {i₀} (S.grade y₀) := by
  have hi := movePreservesIndex_of_additiveFamily R
  have f2 := ((S.defField_fin (S.grade y₀)).union (isRkFinite_blockCoordinateRange 𝔸 a)).union
    ((𝔸).isRkFinite_of_finite (finite_singleton s))
  obtain ⟨b, hb⟩ := exists_isGenericTupleOver_of_not_isRkFinite hinf f2 (Fin N)
  have hb' := (hb.const_add (subset_union_right (mem_singleton s))).mono subset_union_left
  replace hb := hb.mono subset_union_left
  have hL : (S.defField (S.grade y₀) : Set κ) ⊆ (𝔸).closure (S.defField (S.grade y₀)) :=
    (𝔸).subset_closure _ (subset_univ _)
  obtain ⟨γ₁, g1⟩ :=
    exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hL h1 hb'
  obtain ⟨γ₂, g2⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hL h1 hb
  have c1 := algebraicIndependent_defField_runWord_conjugatingWord (R := R) (ℓ := ℓ) hL h1 hb
  have c2 := algebraicIndependent_defField_runWord_conjugatingWord (R := R) (ℓ := ℓ) hL h1 hb'
  have hmul : γ * γ₂ = γ₁ := mul_eq_of_isLegalLoop_conjugateWord h g2 g1 (hi _ _ c1) (by
    simp only [applyLetter]
    rw [R.rho_mv _ _ c1, R.rho_mv _ _ c2, R.rho_add])
  have m1 : γ₁ ∈ genericConjugateSubgroup R {i₀} (S.grade y₀) :=
    Subgroup.subset_closure ⟨r, ℓ, i₀, rfl, a, _, h1, hb', g1⟩
  have m2 : γ₂ ∈ genericConjugateSubgroup R {i₀} (S.grade y₀) :=
    Subgroup.subset_closure ⟨r, ℓ, i₀, rfl, a, _, h1, hb, g2⟩
  simpa [← hmul] using mul_mem m1 (inv_mem m2)

omit [IsAlgClosed κ] in
/-- The generic conjugate subgroup of the additive move is not trivial: the conjugate word of a
value of `ρ` that moves a point gives a loop in it that is not the identity. -/
theorem genericConjugateSubgroup_singleton_ne_bot (hinf : ¬ (𝔸).IsRkFinite univ) (y₀ : Y) :
    genericConjugateSubgroup R {i₀} (S.grade y₀) ≠ ⊥ := by
  rcases R.rho_ne with ⟨t, y₁, ht⟩
  rcases S.trans y₁ y₀ with ⟨g, rfl⟩
  have h1 : IsGenericFamilyOver F (S.defField (S.grade (g • y₁)) : Set κ)
      (Fin.elim0 : Fin 0 → Fin N → κ) :=
    algebraicIndependent_empty_type
  obtain ⟨γ, hγ⟩ := exists_isLegalLoop_conjugateWord (R := R) (ℓ := Fin.elim0)
    (t := .inr (S.res g t)) h1 trivial (R.rho_grade _ _)
  intro hbot
  have hone : γ = 1 := by
    simpa [hbot] using mem_genericConjugateSubgroup_of_isLegalLoop_conjugateWord hinf h1 hγ
  have e := (hγ.1 (g • y₁) rfl).2
  rw [hone] at e
  simp only [conjugateWord, conjugatingWord_zero, wordInv_nil, List.nil_append,
    List.singleton_append, runWord_cons, runWord_nil, applyLetter, Equiv.Perm.one_apply] at e
  exact ht ((MulAction.injective g) (by rwa [← R.rho_smul] at e)).symm

/-- **The central iterated commutators.** For some `m`, at every class, the iterated commutators
`⁅⁅x, y₁⁆, …, yₘ⁆` with `x` in the generic conjugate subgroup `N` of the additive move and `yⱼ` in
the generic conjugate subgroup `W` of all the moves that keep the graded data are central in `W`
and additive in `x`; and `N` is not inside the `m`-th term of the upper central series of `W`. -/
theorem exists_hasCentralIteratedCommutators_genericConjugateSubgroup
    (hinf : ¬ (𝔸).IsRkFinite univ) (hG : ∀ i, S.MovesCompose i) (hN : S.ConnectedNilpotent)
    (y₀ : Y) :
    ∃ m, (∀ y, Charts.HasCentralIteratedCommutators (genericConjugateSubgroup R {i₀} (S.grade y))
        (genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y)) m) ∧
      ¬ genericConjugateSubgroup R {i₀} (S.grade y₀) ≤ Charts.upperCentralSeriesMap
        (genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y₀)) m := by
  have h0 : ∀ i ∈ ({i₀} : Set I), S.MovePreservesIndex i := by
    rintro _ rfl
    exact movePreservesIndex_of_additiveFamily R
  obtain ⟨m, h1, h2⟩ := Charts.exists_hasCentralIteratedCommutators_not_le
    (N := genericConjugateSubgroup R {i₀} (S.grade y₀))
    (W := genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y₀)) rfl rfl
    (genericConjugateSubgroup_mono h0)
    (fun w hw => Subgroup.mem_normalizer_iff.2 fun z => ⟨fun hz =>
      mul_mul_inv_mem_genericConjugateSubgroup hinf hG h0 hw hz, fun hz => by
        simpa [mul_assoc] using mul_mul_inv_mem_genericConjugateSubgroup hinf hG h0
          (inv_mem hw) hz⟩)
    (isNilpotent_genericConjugateSubgroup hinf (fun _ h => h) hG hN y₀)
    (genericConjugateSubgroup_singleton_ne_bot hinf y₀)
  refine ⟨m, ?_, h2⟩
  intro y
  rcases S.trans y y₀ with ⟨g, rfl⟩
  rw [S.grade_smul] at h1
  exact h1.of_mulEquiv (permConj g) (fun _ h => permConj_mem_genericConjugateSubgroup_smul g h)
    fun _ => mem_genericConjugateSubgroup_iff_permConj_mem_smul g

end MoveSystem

end Singularity.Words

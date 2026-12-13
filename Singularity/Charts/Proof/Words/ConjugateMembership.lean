/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.CentralCommutator
import Singularity.Charts.Proof.Words.ConjugateNilpotent

/-!
# Membership in the generic conjugate subgroup

Item Θ2e-2 of issue #1435. DRAFT: the statements are final, several proofs are still `sorry`.

The group moves generic conjugate subgroups, and conjugating by the run of a legal word of moves
keeps them. A conjugate word of `ρ s` with generic conjugating parameters gives a loop in the
generic conjugate subgroup of the additive move. The generic conjugate subgroup of the additive
move is normalized by the generic conjugate subgroup of all the moves that keep the graded data,
is not trivial, and so has central iterated commutators of some length `m` that are additive in
the first slot, with the subgroup not inside the `m`-th term of the upper central series.

## Main definitions

* `Words.AllMoves`: a word with only move letters.

## Main results

* `Words.MoveSystem.mem_genericConjugateSubgroup_of_isLegalLoop_conjugateWord`
* `Words.MoveSystem.inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord`
* `Words.MoveSystem.exists_hasCentralIteratedCommutators_genericConjugateSubgroup`
-/

open Set Matroid

namespace Singularity.Words

/-- A word with only move letters, no additive letter. -/
def AllMoves {I κ : Type*} {N : ℕ} (w : List (Letter I κ N)) : Prop :=
  ∀ t ∈ w, t.isLeft

theorem allMoves_conjugatingWord {I κ : Type*} {N r : ℕ} (ℓ : Fin r → I × Bool)
    (a : Fin r → Fin N → κ) : AllMoves (conjugatingWord ℓ a) := by
  intro t ht
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ht
  rfl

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
  sorry

theorem mem_genericConjugateSubgroup_iff_permConj_mem_smul (g : 𝒜) :
    γ ∈ genericConjugateSubgroup R T x ↔ permConj g γ ∈ genericConjugateSubgroup R T (g • x) := by
  sorry

variable [IsAlgClosed κ]

/-- A conjugate word of `ρ s` with conjugating parameters generic over the defining field gives a
loop in the generic conjugate subgroup of the additive move. -/
theorem mem_genericConjugateSubgroup_of_isLegalLoop_conjugateWord
    (hinf : ¬ (𝔸).IsRkFinite univ) {s : κ}
    (h1 : IsGenericFamilyOver F (S.defField (S.grade y₀) : Set κ) a)
    (h : IsLegalLoop R (S.grade y₀) (conjugateWord ℓ a (.inr s)) γ) :
    γ ∈ genericConjugateSubgroup R {i₀} (S.grade y₀) := by
  sorry

/-- Conjugating by the run of a legal word of moves keeps the generic conjugate subgroup. -/
theorem inv_mul_mul_mem_genericConjugateSubgroup_of_isLegalWord
    (hinf : ¬ (𝔸).IsRkFinite univ) (hG : ∀ i, S.MovesCompose i)
    (hT : ∀ i ∈ T, S.MovePreservesIndex i) (hl : AllMoves u) (hu : IsLegalWord R u y₀)
    (hP : AgreesOnFiber R u y₀ P)
    (h : γ ∈ genericConjugateSubgroup R T (S.grade (runWord R u y₀))) :
    P⁻¹ * γ * P ∈ genericConjugateSubgroup R T (S.grade y₀) := by
  sorry

/-- The generic conjugate subgroup of the moves in `T'` normalizes the one of the moves in `T`. -/
theorem mul_mul_inv_mem_genericConjugateSubgroup (hinf : ¬ (𝔸).IsRkFinite univ)
    (hG : ∀ i, S.MovesCompose i) (hT : ∀ i ∈ T, S.MovePreservesIndex i)
    (h' : γ' ∈ genericConjugateSubgroup R T' (S.grade y₀))
    (h : γ ∈ genericConjugateSubgroup R T (S.grade y₀)) :
    γ' * γ * γ'⁻¹ ∈ genericConjugateSubgroup R T (S.grade y₀) := by
  sorry

theorem genericConjugateSubgroup_singleton_ne_bot (hinf : ¬ (𝔸).IsRkFinite univ) (y₀ : Y) :
    genericConjugateSubgroup R {i₀} (S.grade y₀) ≠ ⊥ := by
  sorry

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
  sorry

end MoveSystem

end Singularity.Words

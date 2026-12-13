/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.ConjugateMembership

/-!
# Commutator shapes

Item Θ2e-2 of issue #1435. DRAFT: the definitions and statements are final, several proofs are
still `sorry`.

A commutator shape of depth `j` is a shape `sh` such that, at every class `y` and for block
constants `α` generic over the defining field of `y`, there are a family `ν s` in the generic
conjugate subgroup `N` of the additive move, additive in `s`, and `j` elements `z₁, …, zⱼ` of the
generic conjugate subgroup `W` of all the moves that keep the graded data, such that the legal
loop of `sh(α, s)` is the iterated commutator `⁅⁅ν s, z₁⁆, …, zⱼ⁆` for every `s`.

The slot form. Words run from left to right, and the loop of `w ++ w'` is `γ' * γ`. With `γ` the
loop of `sh` and `γ'` the generic conjugate loop `C ⬝ (i, true) ⬝ C⁻¹` of a move `i` that keeps
the graded data, the commutator shape `shapeInv c ++ shapeInv sh ++ c ++ sh` has the loop
`γ * γ' * γ⁻¹ * γ'⁻¹ = ⁅γ, γ'⁆`. So one step adds one slot on the right:
`⁅⁅ν s, z₁⁆, …, zⱼ⁆ ↦ ⁅⁅⁅ν s, z₁⁆, …, zⱼ⁆, γ'⁆`, depth `j + 1`.

Depth `0` is the conjugate shape `C ⬝ ρ s ⬝ C⁻¹` itself, whose loop is `ν s ∈ N`. A loop of depth
`j` lies in `[N, W, …, W]` with `j` copies of `W`, so in `γ_{j+1}(W)`, the `(j+1)`-st term of the
lower central series with `γ₁(W) = W`.

## Main definitions

* `Words.ShapeLetter.inv`, `Words.shapeInv`: the inverse shape letter and the inverse shape.
* `Words.ShapeLetter.reindex`, `Words.blockWord`: renaming block constants, and the shape of a
  conjugating word.
* `Words.conjugateShape`, `Words.commutatorShape`: the conjugate of a shape by a conjugating word,
  and the commutator of a shape with a generic conjugate loop.
* `Words.MoveSystem.IsCommutatorShape`, `Words.MoveSystem.HasNontrivialLoop`.

## Main results

* `Words.MoveSystem.isCommutatorShape_zero`: depth `0`.
* `Words.MoveSystem.isCommutatorShape_commutatorShape_succ`: one more slot.
* `Words.MoveSystem.isCommutatorShape_conjugateShape`: conjugating keeps depth and nontriviality.
-/

open Set
open scoped commutatorElement

namespace Singularity.Words

variable {I J J' κ : Type*} {N r : ℕ}

/-- The inverse shape letter: a move letter `((i, ε), j)` becomes `((i, !ε), j)`, and `ρ (± s)`
becomes `ρ (∓ s)`. -/
def ShapeLetter.inv : ShapeLetter I J → ShapeLetter I J
  | .inl ((i, ε), j) => .inl ((i, !ε), j)
  | .inr b => .inr !b

/-- The inverse shape: the inverse letters from right to left. -/
def shapeInv (sh : List (ShapeLetter I J)) : List (ShapeLetter I J) :=
  (sh.map ShapeLetter.inv).reverse

/-- Renaming the block constants of a shape letter along `f`. -/
def ShapeLetter.reindex (f : J → J') : ShapeLetter I J → ShapeLetter I J' :=
  Sum.map (fun p => (p.1, f p.2)) id

/-- The shape of a conjugating word: the moves `ℓ j` at the block constants `f j`. -/
def blockWord (ℓ : Fin r → I × Bool) (f : Fin r → J) : List (ShapeLetter I J) :=
  List.ofFn fun j => .inl (ℓ j, f j)

/-- The conjugate shape `C ⬝ sh ⬝ C⁻¹`, where `C` is the conjugating word of the moves `ℓ` at the
new block constants `Sum.inl`, and `sh` keeps its block constants under `Sum.inr`. -/
def conjugateShape (ℓ : Fin r → I × Bool) (sh : List (ShapeLetter I J)) :
    List (ShapeLetter I (Fin r ⊕ J)) :=
  blockWord ℓ Sum.inl ++ (sh.map (ShapeLetter.reindex Sum.inr) ++ shapeInv (blockWord ℓ Sum.inl))

/-- The commutator shape of `sh` with the generic conjugate loop of the move `i` under the
conjugating moves `ℓ`. With `c = C ⬝ (i, true) ⬝ C⁻¹` it is `c⁻¹ ⬝ sh⁻¹ ⬝ c ⬝ sh`, whose loop is
`⁅γ, γ'⁆` for the loops `γ` of `sh` and `γ'` of `c`. The block constants of `sh` sit under
`Sum.inl`, those of `C` under `Sum.inr ∘ Sum.inl`, and the parameter of `(i, true)` is
`Sum.inr (Sum.inr ())`. -/
def commutatorShape (sh : List (ShapeLetter I J)) (ℓ : Fin r → I × Bool) (i : I) :
    List (ShapeLetter I (J ⊕ (Fin r ⊕ Unit))) :=
  shapeInv ((conjugateShape ℓ [.inl ((i, true), ())]).map (ShapeLetter.reindex Sum.inr)) ++
    shapeInv (sh.map (ShapeLetter.reindex Sum.inl)) ++
    (conjugateShape ℓ [.inl ((i, true), ())]).map (ShapeLetter.reindex Sum.inr) ++
    sh.map (ShapeLetter.reindex Sum.inl)

section Instantiate

variable [InvolutiveNeg κ]

theorem instantiate_inv (α : J → Fin N → κ) (s : κ) (t : ShapeLetter I J) :
    instantiate α s t.inv = (instantiate α s t).inv := by
  rcases t with ⟨⟨i, ε⟩, j⟩ | b
  · rfl
  · cases b <;> simp [instantiate, ShapeLetter.inv, Letter.inv]

theorem map_instantiate_shapeInv (α : J → Fin N → κ) (s : κ) (sh : List (ShapeLetter I J)) :
    (shapeInv sh).map (instantiate α s) = wordInv (sh.map (instantiate α s)) := by
  simp [shapeInv, wordInv, List.map_reverse, Function.comp_def, instantiate_inv]

theorem map_instantiate_reindex (α : J' → Fin N → κ) (s : κ) (f : J → J')
    (sh : List (ShapeLetter I J)) :
    (sh.map (ShapeLetter.reindex f)).map (instantiate α s) =
      sh.map (instantiate (fun j => α (f j)) s) := by
  rw [List.map_map]
  congr 1
  funext t
  rcases t with ⟨l, j⟩ | b <;> rfl

theorem map_instantiate_blockWord (α : J → Fin N → κ) (s : κ) (ℓ : Fin r → I × Bool)
    (f : Fin r → J) :
    (blockWord ℓ f).map (instantiate α s) = conjugatingWord ℓ fun j => α (f j) := by
  simp [blockWord, conjugatingWord, List.map_ofFn, Function.comp_def, instantiate]

theorem map_instantiate_conjugateShape (α : Fin r ⊕ J → Fin N → κ) (s : κ)
    (ℓ : Fin r → I × Bool) (sh : List (ShapeLetter I J)) :
    (conjugateShape ℓ sh).map (instantiate α s) = conjugatingWord ℓ (fun j => α (.inl j)) ++
      (sh.map (instantiate (fun j => α (.inr j)) s) ++
        wordInv (conjugatingWord ℓ fun j => α (.inl j))) := by
  simp only [conjugateShape, List.map_append, map_instantiate_shapeInv, map_instantiate_reindex,
    map_instantiate_blockWord]

end Instantiate

namespace MoveSystem

open Charts

variable {F 𝒜 Y Ξ : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y₀ : Y} {x : Ξ} {γ γ' : Equiv.Perm Y} {ℓ : Fin r → I × Bool}
  {i : I}

local notation "𝔸" => AlgebraicIndependent.matroid F κ

variable (R) in
/-- A commutator shape of depth `j`: at every class `y` and for block constants `α` generic over
the defining field of `y`, the loop of `sh(α, s)` is `⁅⁅ν s, z₁⁆, …, zⱼ⁆` for every `s`, with
`ν s` in the generic conjugate subgroup of the additive move, additive in `s`, and the `zₖ` in the
generic conjugate subgroup of all the moves that keep the graded data. -/
def IsCommutatorShape (sh : List (ShapeLetter I J)) (j : ℕ) : Prop :=
  ∀ y (α : J → Fin N → κ), IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) α →
    ∃ (ν : κ → Equiv.Perm Y) (l : List (Equiv.Perm Y)), l.length = j ∧
      (∀ z ∈ l, z ∈ genericConjugateSubgroup R {i | S.MovePreservesIndex i} (S.grade y)) ∧
      (∀ s, ν s ∈ genericConjugateSubgroup R {i₀} (S.grade y)) ∧
      (∀ s t, ν (s + t) = ν s * ν t) ∧
      ∀ s, IsLegalLoop R (S.grade y) (sh.map (instantiate α s)) (iterCommutator (ν s) l)

variable (R) in
/-- At every class and for generic block constants, some value of `s` gives a nontrivial loop. -/
def HasNontrivialLoop (sh : List (ShapeLetter I J)) : Prop :=
  ∀ y (α : J → Fin N → κ), IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) α →
    ∃ s γ, IsLegalLoop R (S.grade y) (sh.map (instantiate α s)) γ ∧ γ ≠ 1

/-- The commutator of two legal loops is the legal loop of `w'⁻¹ ⬝ w⁻¹ ⬝ w' ⬝ w`. -/
theorem IsLegalLoop.commutator {w w' : List (Letter I κ N)} (h : IsLegalLoop R x w γ)
    (h' : IsLegalLoop R x w' γ') :
    IsLegalLoop R x (Words.wordInv w' ++ Words.wordInv w ++ w' ++ w) ⁅γ, γ'⁆ := by
  have := ((h'.inv.append h.inv).append h').append h
  rwa [commutatorElement_def, mul_assoc, mul_assoc]

theorem isLegalLoop_commutatorShape {sh : List (ShapeLetter I J)}
    {α : J ⊕ (Fin r ⊕ Unit) → Fin N → κ} {s : κ}
    (h : IsLegalLoop R x (sh.map (instantiate (fun j => α (.inl j)) s)) γ)
    (h' : IsLegalLoop R x (conjugateWord ℓ (fun j => α (.inr (.inl j)))
      (.inl ((i, true), α (.inr (.inr ()))))) γ') :
    IsLegalLoop R x ((commutatorShape sh ℓ i).map (instantiate α s)) ⁅γ, γ'⁆ := by
  simp only [commutatorShape, List.map_append, map_instantiate_shapeInv, map_instantiate_reindex,
    map_instantiate_conjugateShape]
  exact h.commutator h'

/-- **Depth `0`.** The conjugate shape `C ⬝ ρ s ⬝ C⁻¹`. -/
theorem isCommutatorShape_zero [IsAlgClosed κ] (hinf : ¬ (𝔸).IsRkFinite univ)
    (ℓ : Fin r → I × Bool) :
    IsCommutatorShape R (blockWord ℓ id ++ ([.inr true] ++ shapeInv (blockWord ℓ id))) 0 := by
  sorry

/-- **One more slot.** -/
theorem isCommutatorShape_commutatorShape_succ [Fintype J] {sh : List (ShapeLetter I J)} {j : ℕ}
    (h : IsCommutatorShape R sh j) (hi : S.MovePreservesIndex i) :
    IsCommutatorShape R (commutatorShape sh ℓ i) (j + 1) := by
  sorry

/-- **Conjugating keeps the depth and nontriviality.** -/
theorem isCommutatorShape_conjugateShape [IsAlgClosed κ] [Fintype J]
    (hinf : ¬ (𝔸).IsRkFinite univ) (hG : ∀ i, S.MovesCompose i) {sh : List (ShapeLetter I J)}
    {j : ℕ} (h : IsCommutatorShape R sh j) (h' : HasNontrivialLoop R sh) (ℓ : Fin r → I × Bool) :
    IsCommutatorShape R (conjugateShape ℓ sh) j ∧ HasNontrivialLoop R (conjugateShape ℓ sh) := by
  sorry

/-- One nontrivial loop at one class gives nontrivial loops at every class. -/
theorem hasNontrivialLoop_of_ne_one [IsAlgClosed κ] [Finite J] {sh : List (ShapeLetter I J)}
    {α : J → Fin N → κ} {s : κ} {γ : Equiv.Perm Y}
    (h : IsGenericFamilyOver F (S.defField (S.grade y₀) : Set κ) α)
    (hγ : IsLegalLoop R (S.grade y₀) (sh.map (instantiate α s)) γ) (hne : γ ≠ 1) :
    HasNontrivialLoop R sh := by
  sorry

/-- Renaming the block constants along a bijection keeps the depth and nontriviality. -/
theorem isCommutatorShape_and_hasNontrivialLoop_reindex {sh : List (ShapeLetter I J)} {j : ℕ}
    (h : IsCommutatorShape R sh j) (h' : HasNontrivialLoop R sh) (e : J ≃ J') :
    IsCommutatorShape R (sh.map (ShapeLetter.reindex e)) j ∧
      HasNontrivialLoop R (sh.map (ShapeLetter.reindex e)) := by
  sorry

end MoveSystem

end Singularity.Words

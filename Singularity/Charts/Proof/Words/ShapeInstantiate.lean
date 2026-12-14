/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.Conjugate

/-!
# Inverse, conjugate and commutator shapes

Item Θ2e-2 of issue #1435.

Operations on shapes for the commutator shapes: the inverse shape, renaming the block constants,
the shape of a conjugating word, the conjugate shape `C ⬝ sh ⬝ C⁻¹` and the commutator shape of a
shape with a generic conjugate loop, with their instances. A family of block constants over a sum
is generic exactly when its two parts are generic one after the other.

## Main definitions

* `Words.ShapeLetter.inv`, `Words.shapeInv`: the inverse shape letter and the inverse shape.
* `Words.ShapeLetter.reindex`, `Words.blockWord`: renaming block constants, and the shape of a
  conjugating word.
* `Words.conjugateShape`, `Words.commutatorShape`: the conjugate of a shape by a conjugating word,
  and the commutator of a shape with a generic conjugate loop.

## Main results

* `Words.map_instantiate_conjugateShape`
* `Words.isGenericFamilyOver_sum_iff`

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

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

/-- The shape of a conjugating word: the moves `ℓ k` at the block constants `c k`. -/
def blockWord (ℓ : Fin r → I × Bool) (c : Fin r → J) : List (ShapeLetter I J) :=
  List.ofFn fun k => .inl (ℓ k, c k)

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
    List.map (instantiate α s) (shapeInv sh) = wordInv (List.map (instantiate α s) sh) := by
  simp [shapeInv, wordInv, List.map_reverse, Function.comp_def, instantiate_inv]

theorem map_instantiate_reindex (α : J' → Fin N → κ) (s : κ) (f : J → J')
    (sh : List (ShapeLetter I J)) :
    (sh.map (ShapeLetter.reindex f)).map (instantiate α s) =
      sh.map (instantiate (fun j => α (f j)) s) := by
  rw [List.map_map]
  refine List.map_congr_left fun t _ => ?_
  obtain ⟨⟨_, _⟩, _⟩ | _ := t <;> rfl

theorem map_instantiate_blockWord (α : J → Fin N → κ) (s : κ) (ℓ : Fin r → I × Bool)
    (c : Fin r → J) :
    List.map (instantiate α s) (blockWord ℓ c) = conjugatingWord ℓ fun k => α (c k) := by
  unfold blockWord conjugatingWord
  rw [List.map_ofFn]
  rfl

theorem map_instantiate_conjugateShape (α : Fin r ⊕ J → Fin N → κ) (s : κ)
    (ℓ : Fin r → I × Bool) (sh : List (ShapeLetter I J)) :
    List.map (instantiate α s) (conjugateShape ℓ sh) =
      conjugatingWord ℓ (fun k => α (.inl k)) ++
        (List.map (instantiate (fun k => α (.inr k)) s) sh ++
          wordInv (conjugatingWord ℓ fun k => α (.inl k))) := by
  simp only [conjugateShape, List.map_append, map_instantiate_shapeInv, map_instantiate_reindex,
    map_instantiate_blockWord]

end Instantiate

theorem blockCoordinateRange_sum (α : J ⊕ J' → Fin N → κ) :
    blockCoordinateRange α = blockCoordinateRange (fun j => α (.inl j)) ∪
      blockCoordinateRange fun j => α (.inr j) := by
  ext z
  constructor
  · rintro ⟨⟨k | k, n⟩, rfl⟩
    · exact Or.inl ⟨(k, n), rfl⟩
    · exact Or.inr ⟨(k, n), rfl⟩
  · rintro (⟨⟨k, n⟩, rfl⟩ | ⟨⟨k, n⟩, rfl⟩)
    · exact ⟨(Sum.inl k, n), rfl⟩
    · exact ⟨(Sum.inr k, n), rfl⟩

section Family

variable {F : Type*} [Field F] [Field κ] [Algebra F κ] {B : Set κ}

/-- A family over a sum is generic over `B` exactly when its first part is generic over `B` and
its second part is generic over `B` and the first part. -/
theorem isGenericFamilyOver_sum_iff {α : J ⊕ J' → Fin N → κ} :
    IsGenericFamilyOver F B α ↔ IsGenericFamilyOver F B (fun j => α (.inl j)) ∧
      IsGenericFamilyOver F (B ∪ blockCoordinateRange fun j => α (.inl j)) fun j => α (.inr j) := by
  have e : (fun x : (J ⊕ J') × Fin N => α x.1 x.2) ∘ (Equiv.sumProdDistrib J J' (Fin N)).symm =
      Sum.elim (fun x : J × Fin N => α (.inl x.1) x.2) fun x : J' × Fin N => α (.inr x.1) x.2 := by
    ext (x | x) <;> rfl
  rw [IsGenericFamilyOver, IsGenericTupleOver,
    ← algebraicIndependent_equiv (Equiv.sumProdDistrib J J' (Fin N)).symm, e]
  exact isGenericTupleOver_sumElim_iff

theorem IsGenericFamilyOver.comp {α : J' → Fin N → κ} (h : IsGenericFamilyOver F B α) {f : J → J'}
    (hf : Function.Injective f) : IsGenericFamilyOver F B fun j => α (f j) :=
  AlgebraicIndependent.comp h (Prod.map f id) (hf.prodMap fun _ _ e => e)

end Family

end Singularity.Words

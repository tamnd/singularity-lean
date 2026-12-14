/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.LegalWord

/-!
# Conjugate words and generic conjugate loops

Item Θ2e-2 of issue #1435. A conjugating word runs the moves `ℓ j` with the parameter tuples
`a j` one after the other; the conjugate word of a letter `t` is the conjugating word, then `t`,
then the inverse of the conjugating word. When the parameters are generic over the defining field
of a class, the conjugating word is legal there, and the defining field at its end lies in the
closure of the defining field at its start and the parameters. A generic conjugate loop at graded
data `x` over a set `B` is the legal loop of a conjugate word of a move `(i, true)` whose
parameters are generic over `B` and the conjugating parameters. Two such loops differ by an
element of the group fixing a class over `x` and the closure of `B`.

## Main definitions

* `Words.conjugatingWord`, `Words.conjugateWord`: the conjugating word and the conjugate word.
* `Words.MoveSystem.genericConjugateLoops`: the generic conjugate loops at `x` over `B`.

## Main results

* `Words.MoveSystem.isLegalWord_conjugatingWord`: a conjugating word with generic parameters is
  legal, and controls the defining field at its end.
* `Words.MoveSystem.exists_isLegalLoop_conjugateWord_of_isGenericOver`: a conjugate word of a move
  that keeps the graded data, with generic parameters, gives a legal loop.
* `Words.MoveSystem.genericConjugateLoops_nonempty`: generic conjugate loops exist over a set of
  finite rank.
* `Words.MoveSystem.exists_smul_eq_permConj_of_mem_genericConjugateLoops`: two generic conjugate
  loops are conjugate by an element of the group fixing the class and the closure of `B`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words

variable {I κ : Type*} {N r : ℕ}

/-- The conjugating word: the moves `ℓ j` with the parameter tuples `a j`, from `j = 0` on. -/
def conjugatingWord (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) : List (Letter I κ N) :=
  List.ofFn fun j => .inl (ℓ j, a j)

theorem conjugatingWord_zero (ℓ : Fin 0 → I × Bool) (a : Fin 0 → Fin N → κ) :
    conjugatingWord ℓ a = [] :=
  rfl

theorem conjugatingWord_succ (ℓ : Fin (r + 1) → I × Bool) (a : Fin (r + 1) → Fin N → κ) :
    conjugatingWord ℓ a =
      .inl (ℓ 0, a 0) :: conjugatingWord (fun j => ℓ j.succ) fun j => a j.succ := by
  simp [conjugatingWord, List.ofFn_succ]

/-- The conjugate word of the letter `t`: the conjugating word, then `t`, then the inverse of the
conjugating word. -/
def conjugateWord [Neg κ] (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) (t : Letter I κ N) :
    List (Letter I κ N) :=
  conjugatingWord ℓ a ++ ([t] ++ wordInv (conjugatingWord ℓ a))

section Map

variable {F : Type*} [CommSemiring F] [Ring κ] [Algebra F κ]

theorem map_conjugatingWord (τ : κ ≃ₐ[F] κ) (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ) :
    (conjugatingWord ℓ a).map (Letter.map τ) = conjugatingWord ℓ fun j m => τ (a j m) := by
  simp [conjugatingWord, List.map_ofFn, Function.comp_def, Letter.map]

theorem map_conjugateWord (τ : κ ≃ₐ[F] κ) (ℓ : Fin r → I × Bool) (a : Fin r → Fin N → κ)
    (t : Letter I κ N) :
    (conjugateWord ℓ a t).map (Letter.map τ) =
      conjugateWord ℓ (fun j m => τ (a j m)) (t.map τ) := by
  simp [conjugateWord, map_wordInv, map_conjugatingWord]

end Map

namespace MoveSystem

variable {F 𝒜 Y Ξ : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {n : ℕ} {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {y y₀ : Y} {x : Ξ} {γ γ' γ'' : Equiv.Perm Y} {B B' : Set κ}
  {ℓ : Fin r → I × Bool} {a : Fin r → Fin N → κ} {b : Fin N → κ} {i : I}

local notation "𝔸" => AlgebraicIndependent.matroid F κ

/-- A conjugating word with parameters generic over the defining field of `y` is legal at `y`,
and the defining field at its end lies in the closure of the defining field of `y` and the
parameters. -/
theorem isLegalWord_conjugatingWord
    (h : IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) a) :
    IsLegalWord R (conjugatingWord ℓ a) y ∧
      (S.defField (S.grade (runWord R (conjugatingWord ℓ a) y)) : Set κ) ⊆
        (𝔸).closure (S.defField (S.grade y) ∪ blockCoordinateRange a) := by
  induction r generalizing y with
  | zero =>
    rw [conjugatingWord_zero]
    exact ⟨trivial, subset_union_left.trans ((𝔸).subset_closure _ (subset_univ _))⟩
  | succ r ih =>
    obtain ⟨h1, h2⟩ := S.isLegal_and_isGenericFamilyOver_tail (ℓ 0) h
    obtain ⟨h3, h4⟩ := ih (ℓ := fun j => ℓ j.succ) h2
    rw [conjugatingWord_succ]
    refine ⟨⟨h1, h3⟩, h4.trans ((𝔸).closure_subset_closure_of_subset_closure
      (union_subset ?_ ?_))⟩
    · exact (S.defField_move_subset_closure _ h1).trans ((𝔸).closure_subset_closure
        (union_subset_union_right _ (range_subset_blockCoordinateRange a 0)))
    · rintro _ ⟨p, rfl⟩
      exact (𝔸).subset_closure _ (subset_univ _) (Or.inr ⟨(p.1.succ, p.2), rfl⟩)

theorem runWord_conjugateWord (t : Letter I κ N) (y : Y) :
    runWord R (conjugateWord ℓ a t) y = runWord R (Words.wordInv (conjugatingWord ℓ a))
      (applyLetter R t (runWord R (conjugatingWord ℓ a) y)) := by
  simp only [conjugateWord, runWord_append, runWord]

/-- A conjugate word with generic conjugating parameters, whose middle letter is legal and keeps
the graded data, gives a legal loop. -/
theorem exists_isLegalLoop_conjugateWord {t : Letter I κ N}
    (h : IsGenericFamilyOver F (S.defField (S.grade y₀) : Set κ) a)
    (ht : IsLegalLetter S t (runWord R (conjugatingWord ℓ a) y₀))
    (e : S.grade (applyLetter R t (runWord R (conjugatingWord ℓ a) y₀)) =
      S.grade (runWord R (conjugatingWord ℓ a) y₀)) :
    ∃ γ, IsLegalLoop R (S.grade y₀) (conjugateWord ℓ a t) γ := by
  have hu := (isLegalWord_conjugatingWord (R := R) (ℓ := ℓ) h).1
  obtain ⟨P, hP, -⟩ := exists_agreesOnFiber hu
  obtain ⟨γ, hγ⟩ := exists_isLegalLoop (R := R) (w := [t]) ⟨ht, trivial⟩ e
  exact ⟨_, hγ.conj hu hP⟩

/-- Legal loops of conjugate words with the same conjugating word multiply as their middle
letters. -/
theorem mul_eq_of_isLegalLoop_conjugateWord {t t' t'' : Letter I κ N}
    (h : IsLegalLoop R (S.grade y₀) (conjugateWord ℓ a t) γ)
    (h' : IsLegalLoop R (S.grade y₀) (conjugateWord ℓ a t') γ')
    (h'' : IsLegalLoop R (S.grade y₀) (conjugateWord ℓ a t'') γ'')
    (e : S.grade (applyLetter R t' (runWord R (conjugatingWord ℓ a) y₀)) =
      S.grade (runWord R (conjugatingWord ℓ a) y₀))
    (e' : applyLetter R t (applyLetter R t' (runWord R (conjugatingWord ℓ a) y₀)) =
      applyLetter R t'' (runWord R (conjugatingWord ℓ a) y₀)) :
    γ * γ' = γ'' := by
  refine (h'.append h).eq_of_runWord_base_eq h'' ?_
  have hu : IsLegalWord R (conjugatingWord ℓ a) y₀ := (isLegalWord_append.1 (h.1 y₀ rfl).1).1
  rw [runWord_append, runWord_conjugateWord, runWord_conjugateWord, runWord_conjugateWord,
    (hu.wordInv_of_grade_eq e).2.2, e']

variable (R) in
/-- The generic conjugate loops at `x` over `B`: legal loops of conjugate words of the move
`(i, true)`, with conjugating parameters generic over `B` and middle parameters generic over `B`
and the conjugating parameters. -/
def genericConjugateLoops (x : Ξ) (B : Set κ) (ℓ : Fin r → I × Bool) (i : I) :
    Set (Equiv.Perm Y) :=
  {γ | ∃ a b, IsGenericFamilyOver F B a ∧ IsGenericTupleOver F (B ∪ blockCoordinateRange a) b ∧
    IsLegalLoop R x (conjugateWord ℓ a (.inl ((i, true), b))) γ}

theorem genericConjugateLoops_subset_of_subset_closure (h : B' ⊆ (𝔸).closure B) :
    genericConjugateLoops R x B ℓ i ⊆ genericConjugateLoops R x B' ℓ i := by
  rintro γ ⟨a, b, h1, h2, h3⟩
  exact ⟨a, b, h1.of_subset_closure h, h2.of_subset_closure (union_subset_closure_union h _), h3⟩

/-- The group moves generic conjugate loops. -/
theorem permConj_mem_genericConjugateLoops_smul (g : 𝒜) (h : γ ∈ genericConjugateLoops R x B ℓ i) :
    permConj g γ ∈ genericConjugateLoops R (g • x) (S.res g '' B) ℓ i := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  refine ⟨fun j m => S.res g (a j m), fun m => S.res g (b m), h1.image _, ?_, ?_⟩
  · have := h2.image (S.res g)
    rwa [image_union, blockCoordinateRange, ← range_comp] at this
  · have := h3.smul g
    rwa [map_conjugateWord] at this

theorem algebraicIndependent_defField_runWord_conjugatingWord
    (hL : (S.defField (S.grade y₀) : Set κ) ⊆ (𝔸).closure B) (h1 : IsGenericFamilyOver F B a)
    {ι : Type*} {c : ι → κ} (h2 : IsGenericTupleOver F (B ∪ blockCoordinateRange a) c) :
    AlgebraicIndependent (S.defField (S.grade (runWord R (conjugatingWord ℓ a) y₀))) c :=
  (isGenericTupleOver_intermediateField_iff _).1 (h2.of_subset_closure
    ((isLegalWord_conjugatingWord (h1.of_subset_closure hL)).2.trans
      ((𝔸).closure_subset_closure_of_subset_closure (union_subset_closure_union hL _))))

/-- A conjugate word of a move that keeps the graded data, with conjugating parameters generic
over `B` and middle parameters generic over `B` and the conjugating parameters, gives a legal
loop. -/
theorem exists_isLegalLoop_conjugateWord_of_isGenericOver (hi : S.MovePreservesIndex i)
    (hL : (S.defField (S.grade y₀) : Set κ) ⊆ (𝔸).closure B) (h1 : IsGenericFamilyOver F B a)
    (h2 : IsGenericTupleOver F (B ∪ blockCoordinateRange a) b) :
    ∃ γ, IsLegalLoop R (S.grade y₀) (conjugateWord ℓ a (.inl ((i, true), b))) γ :=
  have h3 := algebraicIndependent_defField_runWord_conjugatingWord (R := R) (ℓ := ℓ) hL h1 h2
  exists_isLegalLoop_conjugateWord (h1.of_subset_closure hL) h3 (hi _ _ h3)

theorem genericConjugateLoops_nonempty (hinf : ¬ (𝔸).IsRkFinite univ)
    (hi : S.MovePreservesIndex i) (hB : (𝔸).IsRkFinite B)
    (hL : (S.defField (S.grade y₀) : Set κ) ⊆ (𝔸).closure B) :
    (genericConjugateLoops R (S.grade y₀) B ℓ i).Nonempty := by
  obtain ⟨a, h1⟩ := exists_isGenericFamilyOver_of_not_isRkFinite hinf hB (Fin r) N
  obtain ⟨b, h2⟩ := exists_isGenericTupleOver_of_not_isRkFinite hinf
    (hB.union (isRkFinite_blockCoordinateRange _ a)) (Fin N)
  obtain ⟨γ, h⟩ := exists_isLegalLoop_conjugateWord_of_isGenericOver (R := R) (ℓ := ℓ) hi hL h1 h2
  exact ⟨γ, a, b, h1, h2, h⟩

/-- Over an algebraically closed field, two generic conjugate loops at the graded data of `y₀`
over `B` are conjugate by an element of the group fixing `y₀` and the closure of `B`. -/
theorem exists_smul_eq_permConj_of_mem_genericConjugateLoops [IsAlgClosed κ]
    (hL : (S.defField (S.grade y₀) : Set κ) ⊆ (𝔸).closure B)
    (h : γ ∈ genericConjugateLoops R (S.grade y₀) B ℓ i)
    (h' : γ' ∈ genericConjugateLoops R (S.grade y₀) B ℓ i) :
    ∃ g : 𝒜, g • y₀ = y₀ ∧ (∀ c ∈ (𝔸).closure B, S.res g c = c) ∧ permConj g γ = γ' := by
  obtain ⟨a, b, h1, h2, h3⟩ := h
  obtain ⟨a', b', h1', h2', h3'⟩ := h'
  obtain ⟨τ, e1, e2⟩ := (isGenericTupleOver_sumElim_iff.2 ⟨h1, h2⟩).exists_algEquiv_map_eq
    (isGenericTupleOver_sumElim_iff.2 ⟨h1', h2'⟩)
  obtain ⟨g, hg, rfl⟩ := S.lift y₀ τ fun c hc => e1 c (hL hc)
  refine ⟨g, hg, e1, ?_⟩
  have := h3.smul g
  rw [map_conjugateWord, ← S.grade_smul, hg] at this
  refine this.eq_of_runWord_eq h3' fun y _ => ?_
  rw [show (fun j m => S.res g (a j m)) = a' from funext₂ fun j m => e2 (.inl (j, m)),
    Letter.map, show (fun m => S.res g (b m)) = b' from funext fun m => e2 (.inr m)]

end MoveSystem

end Singularity.Words

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.EvalShape
import Singularity.Charts.Proof.Words.Generic

/-!
# Good shapes and conjugation-stable shapes

Block B3.2a of route R1 for Statement C, issue #1435, first part: the two properties of a shape
that the balanced-shape statement of the block asserts. Route R1 imports them as definitions;
their proofs come later in the block.

A shape is *good* when, at every class `y` and every family of block constants generic over the
defining field of `y`, its runs behave like a nontrivial action of the additive group of `κ` on
the fibre of `grade` through `y`, which commutes with the runs at other generic families and with
the moves that keep the graded data.

A shape is *conjugation-stable* when a legal move `(i, true)` with parameters `c` conjugates the
runs at one generic family into the runs at another one, on the whole fibre of `grade`. Here
"generic" is taken over a set `B` of finite rank that holds the defining field and the entries of
`c`, and every generic family over `B` has such a partner, in both directions.

## Main definitions

* `Words.Shape I M`: shapes whose block constants are indexed by `Fin M`.
* `Words.IsGoodShapeAt`: the five properties of a shape at one class and one family.
* `Words.IsGoodShape`: good at every class and every generic family.
* `Words.ShapeConjugates`: the move `(i, true)` at `c` carries the runs at `α'` to the runs at `α`
  on the fibre of `grade` through `y`.
* `Words.IsConjugationStable`: every generic family over `B` has a conjugate partner, both ways.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set

namespace Singularity.Words

open MoveSystem

variable {F κ 𝒜 Y Ξ I J : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ} {i₀ : I} {j₀ : Fin N}

/-- A shape with `M` block constants. -/
abbrev Shape (I : Type*) (M : ℕ) : Type _ :=
  List (ShapeLetter I (Fin M))

/-- The shape `sh` is good at the class `y` for the block constants `α`. The first three fields say
that `s ↦ sh(α, s)` runs as an action of the additive group of `κ` on the fibre of `grade` through
`y`. -/
structure IsGoodShapeAt (S : MoveSystem F κ 𝒜 Y Ξ I N n) (R : S.AdditiveFamily i₀ j₀)
    (sh : List (ShapeLetter I J)) (y : Y) (α : J → Fin N → κ) : Prop where
  /-- Each word `sh(α, s)` is legal at `y`. -/
  isLegalShape : ∀ s, IsLegalShape R sh α s y
  /-- Each run of `sh(α, s)` stays in the fibre of `grade` through `y`. -/
  grade_evalShape : ∀ s, S.grade (evalShape R sh α s y) = S.grade y
  /-- The runs add up: `sh(α, s + t)` runs as `sh(α, t)` followed by `sh(α, s)`. -/
  isAdditiveAt : IsAdditiveAt R sh α y
  /-- Some run moves `y`. -/
  exists_evalShape_ne : ∃ s, evalShape R sh α s y ≠ y
  /-- The runs at `α` commute with the runs at any other generic family `β`. -/
  evalShape_comm : ∀ β : J → Fin N → κ,
    IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) β → ∀ s t,
      evalShape R sh α s (evalShape R sh β t y) = evalShape R sh β t (evalShape R sh α s y)
  /-- The runs commute with each legal move `(i, true)` that keeps the graded data. -/
  evalShape_mv : ∀ i, S.MovePreservesIndex i → ∀ b, S.IsLegal y b → ∀ s,
    evalShape R sh α s (S.mv (i, true) b y) = S.mv (i, true) b (evalShape R sh α s y)

/-- The shape `sh` is good: it is good at every class `y` for every family of block constants
generic over the defining field of `y`. -/
def IsGoodShape (S : MoveSystem F κ 𝒜 Y Ξ I N n) (R : S.AdditiveFamily i₀ j₀)
    (sh : List (ShapeLetter I J)) : Prop :=
  ∀ (y : Y) (α : J → Fin N → κ), IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) α →
    IsGoodShapeAt S R sh y α

/-- The move `(i, true)` with parameters `c` conjugates the runs of `sh` at `α'` into its runs at
`α`, at every class of the fibre of `grade` through `y`. -/
def ShapeConjugates (S : MoveSystem F κ 𝒜 Y Ξ I N n) (R : S.AdditiveFamily i₀ j₀)
    (sh : List (ShapeLetter I J)) (i : I) (c : Fin N → κ) (y : Y) (α α' : J → Fin N → κ) :
    Prop :=
  ∀ (s : κ) (y' : Y), S.grade y' = S.grade y →
    evalShape R sh α s (S.mv (i, true) c y') = S.mv (i, true) c (evalShape R sh α' s y')

/-- The shape `sh` is conjugation-stable. Take a set `B` of finite rank, a class `y` whose defining
field lies in `B`, and a tuple `c` legal at `y` with entries in `B`. Then each family `α` generic
over `B` has a partner `α'` generic over `B` with `ShapeConjugates S R sh i c y α α'`, and each
`α'` generic over `B` has such a partner `α`. -/
def IsConjugationStable (S : MoveSystem F κ 𝒜 Y Ξ I N n) (R : S.AdditiveFamily i₀ j₀)
    (sh : List (ShapeLetter I J)) : Prop :=
  ∀ B : Set κ, (AlgebraicIndependent.matroid F κ).IsRkFinite B →
    ∀ y : Y, (S.defField (S.grade y) : Set κ) ⊆ B →
    ∀ (i : I) (c : Fin N → κ), S.IsLegal y c → range c ⊆ B →
      (∀ α, IsGenericFamilyOver F B α →
        ∃ α', IsGenericFamilyOver F B α' ∧ ShapeConjugates S R sh i c y α α') ∧
      (∀ α', IsGenericFamilyOver F B α' →
        ∃ α, IsGenericFamilyOver F B α ∧ ShapeConjugates S R sh i c y α α')

variable {S : MoveSystem F κ 𝒜 Y Ξ I N n} {R : S.AdditiveFamily i₀ j₀}
  {sh : List (ShapeLetter I J)} {y : Y} {α : J → Fin N → κ}

theorem IsGoodShape.isGoodShapeAt (h : IsGoodShape S R sh)
    (hα : IsGenericFamilyOver F (S.defField (S.grade y) : Set κ) α) : IsGoodShapeAt S R sh y α :=
  h y α hα

/-- At a good class, a run of the shape lands in the fibre of `grade`, so legality at its end is
legality at `y`. -/
theorem IsGoodShapeAt.isLegal_evalShape_iff (h : IsGoodShapeAt S R sh y α) (s : κ)
    (c : Fin N → κ) : S.IsLegal (evalShape R sh α s y) c ↔ S.IsLegal y c :=
  ⟨fun hc => hc.of_grade_eq (h.grade_evalShape s).symm,
    fun hc => hc.of_grade_eq (h.grade_evalShape s)⟩

end Singularity.Words

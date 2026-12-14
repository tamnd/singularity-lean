/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.Words.AdditiveFamilyOfMove
import Singularity.Charts.Proof.Words.GoodShapeExists

/-!
# Words: the two statements of block B3.2a

Block B3.2a of round R1 of Statement C (issue #1435). Over an algebraically closed parameter
field of infinite rank:

* `ExistsBalancedCommutingShape`: a connected nilpotent move system with composing moves has, for
  every additive family, a balanced shape that is good and stable under conjugation.
* `NonemptyRhoOfAdditive`: a move that keeps the graded data, adds along `j₀` on jointly generic
  pairs and moves some class gives an additive family.

Both are proved here from `Singularity.Charts.Proof.Words`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Charts.Letter

open Set

universe u v w x

/-- B3.2a. A connected nilpotent system with composable moves has a balanced shape. Evaluated at
generic families, the shape is:
* legal, grade-preserving and additive;
* nontrivial;
* commuting across generic families and with index-preserving moves;
* conjugation-stable under legal moves, up to a generic change of family, in both directions.
It is pure Words: our MoveSystem over (F, κ), with κ algebraically closed of infinite trdeg. -/
def ExistsBalancedCommutingShape : Prop :=
  ∀ (F : Type u) (κ : Type v) (𝒜 Y Ξ : Type w) (I : Type x) [Field F] [Field κ] [Algebra F κ]
    [IsAlgClosed κ] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ)
    (S : Words.MoveSystem F κ 𝒜 Y Ξ I N n),
    ¬ (AlgebraicIndependent.matroid F κ).IsRkFinite univ → (∀ i, S.MovesCompose i) →
    S.ConnectedNilpotent → ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀),
    ∃ (M : ℕ) (sh : Words.Shape I M), Words.IsBalanced sh ∧ Words.IsGoodShape S R sh ∧
      Words.IsConjugationStable S R sh
  -- IsGoodShape: the five generic-family clauses above. IsConjugationStable: the two-way
  -- conjugation clause. Both are defs in B3.2a's first PR. B3.4a and B3.4b import these
  -- two defs, not their proofs.

/-- B3.2a. An index-preserving move that adds along j₀ on independent pairs and moves some point
gives an additive family. -/
def NonemptyRhoOfAdditive : Prop :=
  ∀ (F : Type u) (κ : Type v) (𝒜 Y Ξ : Type w) (I : Type x) [Field F] [Field κ] [Algebra F κ]
    [IsAlgClosed κ] [Group 𝒜] [MulAction 𝒜 Y] [MulAction 𝒜 Ξ] (N n : ℕ)
    (S : Words.MoveSystem F κ 𝒜 Y Ξ I N n), ¬ (AlgebraicIndependent.matroid F κ).IsRkFinite univ →
    ∀ (i₀ : I) (j₀ : Fin N), S.MovePreservesIndex i₀ →
    (∀ y (c c' c'' : Fin N → κ), AlgebraicIndependent (S.defField (S.grade y)) (Sum.elim c c') →
      S.IsLegal y c'' → c'' j₀ = c j₀ + c' j₀ →
      S.mv (i₀, true) c' (S.mv (i₀, true) c y) = S.mv (i₀, true) c'' y) →
    (∃ y c, S.IsLegal y c ∧ S.mv (i₀, true) c y ≠ y) → Nonempty (S.AdditiveFamily i₀ j₀)

/-- **B3.2a, shapes.** Some balanced shape is good and stable under conjugation. -/
theorem existsBalancedCommutingShape : ExistsBalancedCommutingShape.{u, v, w, x} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hinf hG hN _ _ R =>
    Words.MoveSystem.exists_isBalanced_isGoodShape_isConjugationStable (S := S) hinf hG hN R

/-- **B3.2a, additive families.** An additive move that moves some class gives an additive
family. -/
theorem nonemptyRhoOfAdditive : NonemptyRhoOfAdditive.{u, v, w, x} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hinf _ _ hi hA hne =>
    Words.MoveSystem.nonempty_additiveFamily_of_isAdditiveMove (S := S) hinf hi hA hne

end Singularity.Charts.Letter

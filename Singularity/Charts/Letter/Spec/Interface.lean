/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Letter.Spec.Defs
import Singularity.Charts.Proof.Words.GoodShape

/-!
# Word transport bases and the two halves of the specialization

Part D1b of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435). A word transport base is a transport base whose Gauss point has constant
parameters `(α₀, t₀)`, generic over the residues of the base point, and whose transported point
is the class of the shape word run at those constants. The specialization splits into two
statements, proved by the two halves of the block:

* `ExistsSetupWithHenselianInverse`: a word transport base, a second base whose transport inverts
  the first, and a finite generating set of the unit ball whose values at both transported
  points are Hensel values;
* `ExistsLetterOfBaseAtIntegerConstants`: at integer constants where the denominator is a unit,
  such a transport is a Henselian letter in the last parameter.

## Main definitions

* `Singularity.Charts.Letter.WordAtAdjoinConstantsPointwise`: the conclusion of the block, a word
  realised pointwise by two inverse Henselian letters.
* `Singularity.Charts.Letter.WordTransportBase`: the transport base attached to a word.
* `Singularity.Charts.Letter.ExistsSetupWithHenselianInverse` and
  `Singularity.Charts.Letter.ExistsLetterOfBaseAtIntegerConstants`: the two interface statements.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal Singularity.Charts.Bridge

universe u x

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-! ### Words at adjoined constants -/

/-- (frozen) At every tuple α of k[ω]-constants of norm ≤ 1 where u does not vanish, the word h is
realised by a pair of inverse same-graded Henselian letters that fix every semi-invariant f fixed by
T i₀. The types of u and h are those of B3.0's `ExtendsEquivariantly`. -/
def WordAtAdjoinConstantsPointwise {I : Type*} {N n : ℕ} {K : IntermediateField k Ω}
    {E : I → IntermediateField k Ω} (T : ∀ i, GaussFamily (E i) K N) (i₀ : I)
    (S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n)
    (M : ℕ) (u : ∀ y₀ : PointClassOver K, MvPolynomial (Fin (M * N)) (S.defField (S.grade y₀)))
    (h : ∀ y₀ : PointClassOver K, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀)
    (ω : K) : Prop :=
  ∀ α : Fin (M * N) → K, (∀ i, α i ∈ IntermediateField.adjoin k ({ω} : Set K)) →
    (∀ i, absVal (α i : Ω) ≤ 1) →
    (∀ P (hP : P ∈ pointsOver K), aeval (fun i => (P (α i)).coeff 0) (u (mkPointClassOver ⟨P, hP⟩)) ≠ 0) →
    ∃ ℓ ℓi : HenselianPointAction K 1, PreservesSameGraded ℓ ∧ PreservesSameGraded ℓi ∧
      IsInverseAction ℓ ℓi ∧
      (∀ P hP (s : Ω), absVal s ≤ 1 → ∃ hQ,
        ((h (mkPointClassOver ⟨P, hP⟩) (fun i => (P (α i)).coeff 0) (s.coeff 0)).1
          ⟨mkPointClassOver ⟨P, hP⟩, rfl⟩).1 = mkPointClassOver ⟨ℓ.act P ![s], hQ⟩) ∧
      ∀ f : K, IsSemiInvariant T f → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
        ∀ P ∈ pointsOver K, ∀ s, (∀ i, absVal (s i) ≤ 1) → ℓ.act P s f = P f ∧ ℓi.act P s f = P f

/-! ### Word transport bases -/

/-- The transport base attached to a word: constant parameters `(α₀, t₀)` generic over the
residues of `P₀`, and `W₀` is a point of the class of the shape word run at them from `P₀`. -/
structure WordTransportBase {K : IntermediateField k (HahnSeries ℝ κ)} {I : Type*} {N n : ℕ}
    (S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n)
    {i₀ : I} {j₀ : Fin N} (R : S.AdditiveFamily i₀ j₀) {M : ℕ} (sh : Words.Shape I M) where
  /-- The denominator. -/
  Ũ : MvPolynomial (Fin (M * N)) K
  /-- The transport base. -/
  B : TransportBase K (rename Fin.castSucc Ũ)
  /-- The block constants. -/
  α₀ : Fin (M * N) → κ
  /-- The last parameter. -/
  t₀ : κ
  hc₀ : B.c₀ = constParams α₀ t₀
  hP₀ : B.P₀ ∈ pointsOver K
  hW₀ : B.W₀ ∈ pointsOver K
  gen : Words.IsGenericTupleOver k (residueFieldImage B.P₀) (Fin.snoc (α := fun _ => κ) α₀ t₀)
  hev : mkPointClassOver ⟨B.W₀, hW₀⟩ = Words.MoveSystem.evalShape R sh
    (fun i j => α₀ (finProdFinEquiv (i, j))) t₀ (mkPointClassOver ⟨B.P₀, hP₀⟩)

/-! ### The two halves -/

/-- The first half: a word transport base, an integral form `U₀` of its denominator, a second
base `B'` with the same Gauss point whose transport inverts that of the first, and a generating
set `A` of the unit ball whose values at both transported points are Hensel values; both
transported points agree with `P₀` on every semi-invariant `f` fixed by `T i₀`. -/
def ExistsSetupWithHenselianInverse : Prop := StandingHypotheses₁.{u} fun k κ _ =>
  ∀ (K : IntermediateField k (HahnSeries ℝ κ)) [Algebra.EssFiniteType k K]
    (I : Type x) (N n : ℕ) (E : I → IntermediateField k (HahnSeries ℝ κ))
    (T : ∀ i, GaussFamily (E i) K N)
    (S : Words.MoveSystem k κ (isometricAut k κ) (PointClassOver K) (GradedEmbedding K) I N n),
    IsAttachedSystem T S → (∀ i, (T i).IsHenselianGenerated) →
  ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀) (ρ ρi : HenselianPointAction K 1),
    PreservesSameGraded ρ → PreservesSameGraded ρi → (T i₀).RealisedBy j₀ ρ ρi →
  ∀ (M : ℕ) (sh : Words.Shape I M), Words.IsBalanced sh → Words.IsGoodShape S R sh →
    (pointsOver K).Nonempty →
    ∃ (St : WordTransportBase S R sh) (U₀ : MvPolynomial (Fin (M * N)) (unitBall K))
      (_ : St.Ũ = map (unitBall K).subtype U₀) (B' : TransportBase K (rename Fin.castSucc St.Ũ))
      (A : Finset K), B'.P₀ = St.B.P₀ ∧ B'.c₀ = St.B.c₀ ∧ IsUnitBallGenerating K A ∧
      (∀ f ∈ A, IsHenselValue (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (St.B.W₀ f) ∧
        IsHenselValue (rename Fin.castSucc U₀) St.B.P₀ St.B.c₀ (B'.W₀ f)) ∧
      (∀ Q c (h : IsAdmissibleAt (rename Fin.castSucc St.Ũ) Q c),
        (∀ h', B'.transport (Q := St.B.transport h) (c := c) h' = Q) ∧
        ∀ h', St.B.transport (Q := B'.transport h) (c := c) h' = Q) ∧
      ∀ f : K, IsSemiInvariant T f → (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f →
        St.B.W₀ f = St.B.P₀ f ∧ B'.W₀ f = St.B.P₀ f

/-- The second half: at integer constants `α` where `U₀(α)` is a unit, the transport of a base
whose generators have Hensel values is a Henselian letter in the last parameter. -/
def ExistsLetterOfBaseAtIntegerConstants : Prop := StandingHypotheses₁.{u} fun k κ _ =>
  ∀ (K : IntermediateField k (HahnSeries ℝ κ)) [Algebra.EssFiniteType k K],
    (∃ r : K, r ≠ 0 ∧ absVal (r : HahnSeries ℝ κ) < 1) →
  ∀ (n : ℕ) (U₀ : MvPolynomial (Fin n) (unitBall K))
    (B : TransportBase K (rename Fin.castSucc (map (unitBall K).subtype U₀))) (A : Finset K),
    IsUnitBallGenerating K A →
    (∀ f ∈ A, IsHenselValue (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f)) →
  ∀ α : Fin n → unitBall K, absVal (((eval α U₀ : unitBall K) : K) : HahnSeries ℝ κ) = 1 →
    ∃ ℓ : HenselianPointAction K 1, ∀ P (s : Fin 1 → HahnSeries ℝ κ)
      (h : IsAdmissibleAt (rename Fin.castSucc (map (unitBall K).subtype U₀)) P
        (Fin.snoc (α := fun _ => HahnSeries ℝ κ) (fun i => P (α i : K)) (s 0))),
      ℓ.act P s = B.transport h

end Singularity.Charts.Letter

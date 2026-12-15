/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.GaussFamily
import Singularity.Charts.Letter.Words

/-!
# One parameter flows of words: the vocabulary and the statement

This file opens block B3.4a of round R1 of Statement C (issue #1435). A move system `S` comes with
integer constants: for each class `y` a ring map `ι y` from a field `k₀` into the defining field of
`y`. A flow of words is a map `Θ` from `Fin e → κ` to the self maps of the classes that, on each
fibre of `grade`, is the value word of an equivariant extension `(u, h)` of a shape, read at
constants coming from `k₀`.

* `Words.ConstantsCompatible S ι`: the residue of each group element carries the constant `c` at
  `y` to the constant `c` at `g • y`. Two classes with the same graded data then have the same
  constants (`Words.ConstantsCompatible.coe_eq_of_grade_eq`).
* `Words.ExtensionPredicate S`: a property of a shape together with an extension `(u, h)` of it.
* `Words.flowConstants S ι α y`: the constants `α`, read in `κ` at the class `y`.
* `Words.IsFlowOfWords S R ι u h α Θ`: the seven clauses of a flow of words. It forces `1 ≤ e`
  when there is a class (`Words.IsFlowOfWords.one_le`).
* `Words.IsCharacterConjugate S p Θ`: each legal move conjugates `Θ` into itself along the common
  zero locus of `e` characters, with coefficients over the defining field and the parameters, one
  degree bound and invertible top coefficient matrices.
* `ExistsOneParameterFlowOfWords`: the statement of block B3.4a. It is proved in later files.

The zero locus in `Words.IsCharacterConjugate` is a subgroup when `κ` has characteristic `p`,
as a common zero locus of characters. Its connectedness is not part of the definition: no later
step uses it.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Set Polynomial

universe u w x

namespace Singularity.Words

open Singularity.Charts.Letter (CoeffsMem characterEval valueWord)

variable {F κ 𝒜 Y Ξ I : Type*} [Field F] [Field κ] [Algebra F κ] [Group 𝒜] [MulAction 𝒜 Y]
  [MulAction 𝒜 Ξ] {N n : ℕ}

/-- The integer constants `ι` are compatible with the group: the residue of `g` takes the
constant `c` at `y` to the constant `c` at `g • y`. -/
def ConstantsCompatible (S : MoveSystem F κ 𝒜 Y Ξ I N n) {k₀ : Type*} [Field k₀]
    (ι : ∀ y : Y, k₀ →+* S.defField (S.grade y)) : Prop :=
  ∀ (g : 𝒜) (y : Y) (c : k₀), S.res g (ι y c : κ) = (ι (g • y) c : κ)

/-- Compatible constants agree on classes with the same graded data: the two classes differ by
an element of `Gp`, whose residue is trivial. -/
theorem ConstantsCompatible.coe_eq_of_grade_eq {S : MoveSystem F κ 𝒜 Y Ξ I N n} {k₀ : Type*}
    [Field k₀] {ι : ∀ y : Y, k₀ →+* S.defField (S.grade y)} (hι : ConstantsCompatible S ι)
    {y y' : Y} (hy : S.grade y = S.grade y') (c : k₀) : (ι y c : κ) = (ι y' c : κ) := by
  obtain ⟨g, hg, rfl⟩ := S.Gp_trans y y' hy
  rw [← hι g y c, S.Gp_res g hg, AlgEquiv.one_apply]

/-- A property of a shape with `M` block constants and an extension `(u, h)` of it: one
polynomial `u y` over the defining field and one map `h y` into the finite rank support group
per class `y`. -/
def ExtensionPredicate (S : MoveSystem F κ 𝒜 Y Ξ I N n) : Type _ :=
  ∀ M : ℕ, Shape I M → (∀ y : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y))) →
    (∀ y : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y) → Prop

/-- The constants `α`, with entries in `k₀`, read in `κ` through the constants at `y`. -/
abbrev flowConstants (S : MoveSystem F κ 𝒜 Y Ξ I N n) {k₀ : Type*} [Field k₀]
    (ι : ∀ y : Y, k₀ →+* S.defField (S.grade y)) {M e : ℕ} (α : Fin e → Fin (M * N) → k₀)
    (y : Y) : Fin e → Fin (M * N) → κ :=
  fun j i => (ι y (α j i) : κ)

/-- `Θ` is the flow of the value words of `h` at the constants `α`:
* `ne_zero`: no `u y` vanishes at the constants of `y`;
* `apply_eq`: at `y`, `Θ z` is the value word of `h y` at the constants of `y` and at `z`, applied
  to `y` in its own fibre;
* `grade_apply`: `Θ z` keeps the graded data;
* `map_add`: `Θ (z + z')` is `Θ z` after `Θ z'`;
* `exists_ne`: each class is moved by some `Θ z`;
* `smul`: `Θ` is equivariant, the group acting on `z` through `res`;
* `mv_comm`: `Θ z` commutes with each legal move `(i, true)` that keeps the graded data. -/
structure IsFlowOfWords (S : MoveSystem F κ 𝒜 Y Ξ I N n) {i₀ : I} {j₀ : Fin N}
    (R : S.AdditiveFamily i₀ j₀) {k₀ : Type*} [Field k₀]
    (ι : ∀ y : Y, k₀ →+* S.defField (S.grade y)) {M : ℕ}
    (u : ∀ y : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y)))
    (h : ∀ y : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y) {e : ℕ}
    (α : Fin e → Fin (M * N) → k₀) (Θ : (Fin e → κ) → Y → Y) : Prop where
  ne_zero : ∀ y j, MvPolynomial.aeval (flowConstants S ι α y j) (u y) ≠ 0
  apply_eq : ∀ z y, Θ z y =
    (((valueWord (h y) (fun _ => 1) (flowConstants S ι α y) z : S.finiteRankSupportSubgroup y) :
      Equiv.Perm (S.Fiber y)) ⟨y, rfl⟩).1
  grade_apply : ∀ z y, S.grade (Θ z y) = S.grade y
  map_add : ∀ z z' y, Θ (z + z') y = Θ z (Θ z' y)
  exists_ne : ∀ y, ∃ z, Θ z y ≠ y
  smul : ∀ (g : 𝒜) z y, g • Θ z y = Θ (fun l => S.res g (z l)) (g • y)
  mv_comm : ∀ i, S.MovePreservesIndex i → ∀ (b : Fin N → κ) y, S.IsLegal y b → ∀ z,
    Θ z (S.mv (i, true) b y) = S.mv (i, true) b (Θ z y)

/-- Legal moves conjugate `Θ` along characters. For a legal tuple `b` at `y` and a move index `i`
there are `e` characters `ψ l` of `(Fin e ⊕ Fin e → κ)`, one p-polynomial per coordinate, with
coefficients in the field generated by the defining field of `y` and the entries of `b`, a common
degree bound `D` and invertible matrices `A`, `B` whose `p ^ D`-th powers are the coefficients
of index `D` on the left and on the right block. On the common zero locus of the characters, the
move `(i, true)` by `b` takes `Θ` at the right block to `Θ` at the left block, at every class
with the graded data of `y`.

Nothing more is asked of `Θ`: a `Θ` with this property need not be a full flow. The zero locus
is a subgroup when `κ` has characteristic `p`, as a common zero locus of characters; its
connectedness is not stated. -/
def IsCharacterConjugate (S : MoveSystem F κ 𝒜 Y Ξ I N n) (p : ℕ) {e : ℕ}
    (Θ : (Fin e → κ) → Y → Y) : Prop :=
  ∀ (i : I) (y : Y) (b : Fin N → κ), S.IsLegal y b →
    ∃ (D : ℕ) (ψ : Fin e → Fin e ⊕ Fin e → κ[X]) (A B : Matrix (Fin e) (Fin e) κ),
      (∀ l j, CoeffsMem ((S.defField (S.grade y) ⊔ IntermediateField.adjoin F (range b) :
        IntermediateField F κ) : Set κ) (ψ l j)) ∧
      IsUnit A ∧ IsUnit B ∧ (∀ l j, (ψ l j).natDegree ≤ D) ∧
      (∀ l j, (ψ l (.inl j)).coeff D = A l j ^ p ^ D ∧ (ψ l (.inr j)).coeff D = B l j ^ p ^ D) ∧
      ∀ z : Fin e ⊕ Fin e → κ, (∀ l, characterEval p (ψ l) z = 0) →
        ∀ y', S.grade y' = S.grade y →
          S.mv (i, true) b (Θ (fun l => z (.inr l)) y') =
            Θ (fun l => z (.inl l)) (S.mv (i, true) b y')

/-- A flow of words has at least one parameter once there is a class: with no parameter the
value word is empty, so every `Θ z` fixes every class. -/
theorem IsFlowOfWords.one_le {S : MoveSystem F κ 𝒜 Y Ξ I N n} {i₀ : I} {j₀ : Fin N}
    {R : S.AdditiveFamily i₀ j₀} {k₀ : Type*} [Field k₀]
    {ι : ∀ y : Y, k₀ →+* S.defField (S.grade y)} {M : ℕ}
    {u : ∀ y : Y, MvPolynomial (Fin (M * N)) (S.defField (S.grade y))}
    {h : ∀ y : Y, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y} {e : ℕ}
    {α : Fin e → Fin (M * N) → k₀} {Θ : (Fin e → κ) → Y → Y}
    (hΘ : IsFlowOfWords S R ι u h α Θ) [Nonempty Y] : 1 ≤ e := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · obtain ⟨y⟩ := ‹Nonempty Y›
    obtain ⟨z, hz⟩ := hΘ.exists_ne y
    exact absurd (by rw [hΘ.apply_eq z y]; simp [valueWord]; rfl) hz
  · exact he

end Singularity.Words

namespace Singularity.Charts.Letter

/-- B3.4a. For a connected nilpotent system with composable moves, an additive family R and
integer constants ι y : k₀ → defField, plus a predicate X that every balanced equivariant
extension satisfies, there are:
* a shape, an extension (u, h) with X, e ≥ 1 and constants α : Fin e → Fin (M*N) → k₀;
* an e-parameter flow Θ on Y, equal to the value word of h at ι∘α on each fiber;
* Θ additive, nontrivial at every point and commuting with index-preserving legal moves;
* for each legal move: e p-polynomials over defField(y) ⊔ k(b), with top coefficients p^D-th
  powers of invertible matrices, whose zero locus is a subgroup C, and Θ conjugated by the move
  along C.
Imports: B3.2a ExistsBalancedCommutingShape, B3.3 both Props. -/
def ExistsOneParameterFlowOfWords : Prop :=
  ∀ (F : Type u) (κ : Type u) (𝒜 Y Ξ : Type w) (I : Type x) [Field F] [Field κ] [Algebra F κ]
    [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP κ p] [Group 𝒜] [MulAction 𝒜 Y]
    [MulAction 𝒜 Ξ] [Nonempty Y] (N n : ℕ) (S : Words.MoveSystem F κ 𝒜 Y Ξ I N n)
    (k₀ : Type u) [Field k₀] [Infinite k₀] (ι : ∀ y : Y, k₀ →+* S.defField (S.grade y)),
    Words.ConstantsCompatible S ι → ¬ (AlgebraicIndependent.matroid F κ).IsRkFinite univ →
    (∀ i, S.MovesCompose i) → S.ConnectedNilpotent →
    ∀ (i₀ : I) (j₀ : Fin N) (R : S.AdditiveFamily i₀ j₀) (X : Words.ExtensionPredicate S),
    (∀ M sh, Words.IsBalanced sh → Words.IsGoodShape S R sh →
      ∃ u h, ExtendsEquivariantly S R sh u h ∧ X M sh u h) →
    ∃ (M : ℕ) (sh : Words.Shape I M) (u : _) (h : _) (_ : ExtendsEquivariantly S R sh u h)
      (e : ℕ) (α : Fin e → Fin (M * N) → k₀) (Θ : (Fin e → κ) → Y → Y),
      X M sh u h ∧ 1 ≤ e ∧ Words.IsFlowOfWords S R ι u h α Θ ∧ Words.IsCharacterConjugate S p Θ
  -- IsFlowOfWords: the nonvanishing, value-word, additive, nontrivial and move-commuting
  -- clauses. IsCharacterConjugate: the last bullet. Both are defs in B3.4a's first PR; B3.4b
  -- and B3.5b read them as defs.

end Singularity.Charts.Letter

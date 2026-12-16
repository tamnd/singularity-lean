/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Letter.PointAction

/-!
# Pushed-action clauses

A Henselian point action `Θ` with `e` parameters, pushed along a tuple `a` and a list of
isometric families, is used through a few clauses up to nearness: the pushed-action clauses.
This file states them.

The twist system of a family is written with a coefficient family `c i j d`, where `c i j d`
multiplies `X_j ^ (p ^ d)` in the `i`-th polynomial, in the `2e` variables `Fin e ⊕ Fin e`.
The `inl` block carries the parameter applied after the move, the `inr` block the parameter
applied before it. The system is normalized at the top `p`-degree `D`: there the `inr` block is
the identity and the `inl` block has a determinant of absolute value `1`.

## Main definitions

* `Letter.twistPoly p c i`: the `i`-th twist polynomial of the coefficient family `c`.
* `Letter.IsNearLipschitz Θ`: near points and near parameters give near values.
* `Letter.IsNearAdditive Θ`: acting by `s` and then by `s'` is near acting by `s + s'`.
* `Letter.CommutesWithMovesUpToNear Φ Θ`: the moves of `Φ` commute with `Θ` up to nearness.
* `Letter.CommutesWithAllMovesUpToNear Φ Θ`: the same for the moves by every tuple `a'`.
* `Letter.IsLetterCharacterBound K a D c`: the coefficients lie in `K(a)`, have absolute value at
  most `1`, and are normalized at the top `p`-degree `D`.
* `Letter.ConjugatesMovesOnZeroLocus p Φ Θ c`: on the small zero locus of the twist system in the
  closed unit polydisc, `Θ` conjugates the move of the inclusion of `K` up to nearness.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The `i`-th twist polynomial of the coefficient family `c`:
`∑_j ∑_{d ≤ D} c i j d · X_j ^ (p ^ d)` in the variables `Fin e ⊕ Fin e`. -/
def twistPoly (p : ℕ) {e D : ℕ} (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ)
    (i : Fin e) : MvPolynomial (Fin e ⊕ Fin e) (HahnSeries ℝ κ) :=
  ∑ j, ∑ d, C (c i j d) * X j ^ p ^ (d : ℕ)

variable {K : IntermediateField k (HahnSeries ℝ κ)} {e : ℕ}

/-- The action is near-Lipschitz: if `Q` is near the point `P` and `s'` is within distance less
than `1` of `s`, both in the closed unit polydisc, then `Θ.act Q s'` is near `Θ.act P s`.
The form `∃ θ < 1, IsLipschitzWith Θ θ` is not used: at `θ = 0` the hypotheses of
`IsLipschitzWith` force `Q = P` and `s' = s`, so that form holds for every action. -/
def IsNearLipschitz (Θ : HenselianPointAction K e) : Prop :=
  ∀ (P Q : K →ₐ[k] HahnSeries ℝ κ) (s s' : Fin e → HahnSeries ℝ κ), IsPt P →
    (∀ i, absVal (s i) ≤ 1) → (∀ i, absVal (s' i) ≤ 1) → Charts.IsNear K (P : K →+* _) Q →
    (∀ i, absVal (s' i - s i) < 1) → Charts.IsNear K (Θ.act P s : K →+* _) (Θ.act Q s')

/-- The action is additive up to nearness: at a point `P` over `k`, acting by `s` and then by
`s'` is near acting by `s + s'`, for `s` and `s'` in the closed unit polydisc. -/
def IsNearAdditive (Θ : HenselianPointAction K e) : Prop :=
  ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s s' : Fin e → HahnSeries ℝ κ), IsPt P →
    (∀ i, absVal (s i) ≤ 1) → (∀ i, absVal (s' i) ≤ 1) →
    Charts.IsNear K (Θ.act (Θ.act P s) s' : K →+* _) (Θ.act P (s + s'))

variable {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- The moves of `Φ` (in both directions, keeping `a`) commute with `Θ` up to nearness: at a
point `P` over `k` and a tuple `s` of the closed unit polydisc, acting by `s` on the move of `P`
is near the move of `Θ.act P s`. -/
def CommutesWithMovesUpToNear (Φ : Bridge.IsometricFamily K a) (Θ : HenselianPointAction K e) :
    Prop :=
  ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin e → HahnSeries ℝ κ), IsPt P →
    (∀ i, absVal (s i) ≤ 1) → ∀ (b : Bool) (Q₁ Q₂ : K →ₐ[k] HahnSeries ℝ κ), Φ.Moves b a P Q₁ →
      Φ.Moves b a (Θ.act P s) Q₂ → Charts.IsNear K (Θ.act Q₁ s : K →+* _) Q₂

/-- The moves of `Φ` by every tuple `a'` (in both directions) commute with `Θ` up to nearness:
at a point `P` over `k` and a tuple `s` of the closed unit polydisc, acting by `s` on the move of
`P` by `a'` is near the move of `Θ.act P s` by `a'`. -/
def CommutesWithAllMovesUpToNear (Φ : Bridge.IsometricFamily K a)
    (Θ : HenselianPointAction K e) : Prop :=
  ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s : Fin e → HahnSeries ℝ κ), IsPt P →
    (∀ i, absVal (s i) ≤ 1) → ∀ (b : Bool) (a' : Fin N → HahnSeries ℝ κ)
      (Q₁ Q₂ : K →ₐ[k] HahnSeries ℝ κ), Φ.Moves b a' P Q₁ → Φ.Moves b a' (Θ.act P s) Q₂ →
        Charts.IsNear K (Θ.act Q₁ s : K →+* _) Q₂

variable (K a) in
/-- The coefficient family `c` is bounded and top-normalized: every `c i j d` lies in `K(a)` and
has absolute value at most `1`; in the top `p`-degree `D` the `inr` block is the identity and
the `inl` block has a determinant of absolute value `1`. -/
def IsLetterCharacterBound (D : ℕ)
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ) : Prop :=
  (∀ i j d, c i j d ∈ adjoinTuple K a ∧ absVal (c i j d) ≤ 1) ∧
    (∀ i j, c i (Sum.inr j) (Fin.last D) = if i = j then 1 else 0) ∧
    absVal (Matrix.det (Matrix.of fun i j => c i (Sum.inl j) (Fin.last D))) = 1

/-- `Θ` conjugates the moves of `Φ` on the small zero locus of the twist system of `c`: for `z`
in the closed unit polydisc with every twist polynomial of absolute value less than `1` at `z`,
acting by `z ∘ inl` on the move of the inclusion of `K` is near the move of the inclusion acted
on by `z ∘ inr`. -/
def ConjugatesMovesOnZeroLocus (p : ℕ) (Φ : Bridge.IsometricFamily K a)
    (Θ : HenselianPointAction K e) {D : ℕ}
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ) : Prop :=
  ∀ z : Fin e ⊕ Fin e → HahnSeries ℝ κ, (∀ i, absVal (z i) ≤ 1) →
    (∀ i, absVal (eval z (twistPoly p c i)) < 1) →
    ∀ Q₁ Q₂ : K →ₐ[k] HahnSeries ℝ κ, Φ.Moves true a K.val Q₁ →
      Φ.Moves true a (Θ.act K.val (z ∘ Sum.inr)) Q₂ →
        Charts.IsNear K (Θ.act Q₁ (z ∘ Sum.inl) : K →+* _) Q₂

end

end Singularity.Charts.Letter

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# Points and letters for route Θ

Route Θ proves Statement C♭ with no translations by an induction on the corank of `K`. Its pieces talk about points of a field `L ⊆ Ω`, about how the flows of a datum (the letters) move such points, and about the coefficients of the elements of `L`. This file fixes these shared objects (item Θ0-i of Statement C), so that the pieces can be stated against them.

## Main definitions

* `Charts.pointFun`: a point `P : L →+* Ω` as a function on `Ω`, zero off `L`, the shape that `Moves` takes.
* `Charts.PointNear`: the point `P'` is `ϑ`-near the point `P` on `L`.
* `Charts.LetterMoves`: the letter `g` sends the point `P` to the point `P'` and fixes the tuple `a`, through `Moves`.
* `Charts.coeffEquiv`: the coefficientwise action of an automorphism of `κ` on `Ω`.
* `Charts.IsCoeffBase`: a coefficient base of `(L, a)`, an algebraically closed subfield of `κ` that holds every coefficient of `L` and of `a`, with `κ` of infinite transcendence degree over it.

## Main results

* `Charts.coeffEquiv_coeff`: `coeffEquiv σ` acts on each coefficient by `σ`.

## The choices

Points are ring homs `L →+* Ω`, not `k`-algebra homs, so that `g ∘ P` is a point for every automorphism `g` of `Ω`. Letters act on points through `Moves`, and nothing here speaks of the group that the letters generate inside the automorphisms of `Ω`. Nearness is relative, `|P' f - P f| ≤ ϑ |P f|`, as in `AreNear`, but with the constant `ϑ` explicit, so that several nearness statements can share it.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- A point `P : L →+* Ω` of `L` as a function on `Ω`, zero off `L`. This is the shape that `Moves` and `AreNear` take. -/
noncomputable def pointFun (L : IntermediateField k (HahnSeries ℝ κ)) (P : L →+* HahnSeries ℝ κ) :
    HahnSeries ℝ κ → HahnSeries ℝ κ :=
  fun x => P (ofAmbient L x)

/-- The point `P'` is `ϑ`-near the point `P` on `L`: `|P' f - P f| ≤ ϑ |P f|` for every `f ∈ L`. -/
def PointNear (L : IntermediateField k (HahnSeries ℝ κ)) (ϑ : ℝ≥0)
    (P P' : L →+* HahnSeries ℝ κ) : Prop :=
  ∀ f : L, absVal (P' f - P f) ≤ ϑ * absVal (P f)

/-- The letter `g` sends the point `P` to the point `P'` and fixes the tuple `a`: the action of `g` on points of `L`, through `Moves`. -/
def LetterMoves (L : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ} (a : Fin N → HahnSeries ℝ κ)
    (g : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ) (P P' : L →+* HahnSeries ℝ κ) : Prop :=
  Moves L a g (pointFun L P) a (pointFun L P')

omit [Algebra k κ] in
/-- The coefficientwise action of an automorphism `σ` of `κ` on `Ω = HahnSeries ℝ κ`. -/
noncomputable def coeffEquiv (σ : κ ≃+* κ) : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ where
  toFun x := x.map (σ : κ →+* κ)
  invFun x := x.map (σ.symm : κ →+* κ)
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := HahnSeries.map_mul (σ : κ →+* κ).toNonUnitalRingHom (x := x) (y := y)
  map_add' x y := HahnSeries.map_add (σ : κ →+* κ).toAddMonoidHom (x := x) (y := y)

omit [Algebra k κ] in
/-- `coeffEquiv σ` acts on each coefficient by `σ`. -/
@[simp]
theorem coeffEquiv_coeff (σ : κ ≃+* κ) (x : HahnSeries ℝ κ) (r : ℝ) :
    (coeffEquiv σ x).coeff r = σ (x.coeff r) :=
  rfl

/-- A coefficient base `κ₀` of `(L, a)`: an algebraically closed subfield of `κ` that contains every coefficient of every element of `L` and of every `a_i`, and over which `κ` has infinite transcendence degree. -/
structure IsCoeffBase (L : IntermediateField k (HahnSeries ℝ κ)) {N : ℕ}
    (a : Fin N → HahnSeries ℝ κ) (κ₀ : IntermediateField k κ) : Prop where
  /-- `κ₀` is algebraically closed. -/
  algClosed : IsAlgClosed κ₀
  /-- Every coefficient of every element of `L` lies in `κ₀`. -/
  coeff_mem : ∀ f ∈ L, ∀ r, f.coeff r ∈ κ₀
  /-- Every coefficient of every `a_i` lies in `κ₀`. -/
  coeff_a : ∀ i r, (a i).coeff r ∈ κ₀
  /-- `κ` has infinite transcendence degree over `κ₀`. -/
  codim : Cardinal.aleph0 ≤ Algebra.trdeg κ₀ κ

end Singularity.Charts

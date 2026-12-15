/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Bridge.Defs
import Singularity.Charts.Letter.PointAction

/-!
# Additive action data of an isometric family

An isometric family `Φ` over `K` and a tuple `a` moves the points of `K` by tuples `a'`. Along
an axis `j`, these moves can be read through one-parameter Henselian point actions. For a letter
`ℓ` of `Φ` along `j`, `Φ` is graded trivial on `K`, `ℓ` keeps the graded data, and the move of a
point `Q` over `k` by a tuple `a'` that agrees with `a` off `j`, in the direction of `Φ`, is
`ℓ.act Q ![a' j]`. Additive action data at `j₀` is a pair of inverse letters `ℓ`, `ℓi` for the
two directions of `Φ` and every tuple `a'`, additive up to nearness, whose move of the
inclusion of `K` by `a_{j₀}` is not near the inclusion.

## Main definitions

* `Letter.IsLetterOfFamily Φ j ℓ`.
* `Letter.AdditiveActionData Φ j₀`.

## Main results

* `Letter.AdditiveActionData.isLetterOfFamily`: the letter `ℓ` of the data is a letter of `Φ`
  when `Φ` is graded trivial.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts.Letter

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ}

/-- `ℓ` is a letter of the isometric family `Φ` along the axis `j`: `Φ` is graded trivial on
`K`, `ℓ` keeps the graded data, and at each point `Q` over `k` the move of `Q` by a tuple `a'`
that agrees with `a` off `j`, in the direction of `Φ`, is `ℓ.act Q ![a' j]`. -/
def IsLetterOfFamily (Φ : Bridge.IsometricFamily K a) (j : Fin N)
    (ℓ : HenselianPointAction K 1) : Prop :=
  Φ.IsGradedTrivial ∧ PreservesSameGraded ℓ ∧
    ∀ (a' : Fin N → HahnSeries ℝ κ) (Q Q' : K →ₐ[k] HahnSeries ℝ κ), IsPt Q →
    (∀ i, i ≠ j → a' i = a i) → Φ.Moves true a' Q Q' → Q' = ℓ.act Q ![a' j]

/-- Additive action data of the isometric family `Φ` at the axis `j₀`: one-parameter Henselian
point actions `ℓ` and `ℓi` such that
* (`act_eq`) at each point `Q` over `k`, the move of `Q` by `a'` in the direction `b` is
  `ℓ.act Q ![a' j₀]` for `b = true` and `ℓi.act Q ![a' j₀]` for `b = false`;
* (`gr`, `inv`) `ℓ` keeps the graded data and `ℓi` is its inverse;
* (`add`) acting by `t` and then by `s` is near acting by `s + t`, for `|s|, |t| ≤ 1`;
* (`ne`) acting on the inclusion of `K` by `a_{j₀}` gives a point that is not near it. -/
structure AdditiveActionData (Φ : Bridge.IsometricFamily K a) (j₀ : Fin N) where
  /-- The letter in the direction of `Φ`. -/
  ℓ : HenselianPointAction K 1
  /-- The letter in the direction of `Φ⁻¹`. -/
  ℓi : HenselianPointAction K 1
  act_eq : ∀ (b : Bool) (a' : Fin N → HahnSeries ℝ κ) (Q Q' : K →ₐ[k] HahnSeries ℝ κ),
    IsPt Q → Φ.Moves b a' Q Q' →
    Q' = (if b then ℓ else ℓi).act Q ![a' j₀]
  gr : PreservesSameGraded ℓ
  inv : IsInverseAction ℓ ℓi
  add : ∀ (P : K →ₐ[k] HahnSeries ℝ κ) (s t : HahnSeries ℝ κ), IsPt P → absVal s ≤ 1 →
    absVal t ≤ 1 →
    Charts.IsNear K (ℓ.act (ℓ.act P ![t]) ![s] : K →+* HahnSeries ℝ κ) (ℓ.act P ![s + t])
  ne : ¬ Charts.IsNear K (K.val : K →+* HahnSeries ℝ κ) (ℓ.act K.val ![a j₀])

/-- The letter `ℓ` of additive action data at `j₀` of a graded-trivial family is a letter of
the family along `j₀`. -/
theorem AdditiveActionData.isLetterOfFamily {Φ : Bridge.IsometricFamily K a} {j₀ : Fin N}
    (D : AdditiveActionData Φ j₀) (hΦ : Φ.IsGradedTrivial) : IsLetterOfFamily Φ j₀ D.ℓ :=
  ⟨hΦ, D.gr, fun a' Q Q' hQ _ h => by simpa using D.act_eq true a' Q Q' hQ h⟩

end

end Singularity.Charts.Letter

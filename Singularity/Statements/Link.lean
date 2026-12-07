/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Valuation.Basic
import Singularity.Statements.Embedded

/-!
# The normalized link of a boundary pair

This file defines the points of a scheme over a trivially valued field in the sense of Thuillier, and the normalized link of a pair `(X, π)`: the points at which the boundary ideal `π` has norm `e⁻¹`. Control (`Singularity.Statements.Control`), frames and global property (R) (`Singularity.Statements.Frame` and `Singularity.Statements.GlobalR`) are stated on the link.

## Main definitions

* `BethPoint X`: a point of `X` with a multiplicative seminorm on its local ring, bounded by `1` and smaller than `1` on the maximal ideal. The point is the centre.
* `BethPoint.idealNorm w J`: the norm `|J|_w` of an ideal sheaf `J` at `w`.
* `BethPoint.LiesOver f w' w`: the point `w'` of `Y` lies over the point `w` of `X` for `f : Y ⟶ X`.
* `BethPoint.IsValuative w`: the seminorm of `w` is a norm.
* `BethPoint.NormLE w q c`: `|q|_w ≤ c` for a rational function `q`.
* `LinkPoint X π`: a point of the normalized link `L(X, π)`, with the topology given by the norms of ideal sheaves.

## The choices

Let `X` be a scheme of finite type over a field `k` with the trivial absolute value. A point of the space `X^beth` of Thuillier is a point `ξ` of `X` with an absolute value on `κ(ξ)`, trivial on `k`, whose valuation ring has a centre on `X`. The centre `x` is a specialization of `ξ`, and the point is the same thing as a multiplicative seminorm on the local ring `𝒪_{X,x}` that is bounded by `1` and smaller than `1` on the maximal ideal: its kernel is the prime of `ξ`. `BethPoint X` records the centre and this seminorm. Such a seminorm is trivial on `k`, because `k` is a field inside `𝒪_{X,x}` and the seminorm is at most `1`; it is non-archimedean, because it is bounded on the image of `ℤ`.

The norm of an ideal sheaf `J` at `w` is `|J|_w = sup {|f|_w : f ∈ J_x}` for the centre `x`. It is the maximum of `|f_i|_w` over generators `f_i` of `J_x`, which is the definition of the book.

The normalized link `L(X, π)` is the set of points with `|π|_w = e⁻¹`. Its topology is the coarsest one for which every function `w ↦ |J|_w` is continuous. When `X` is of finite type over `k` this is the topology of `X^beth`: the space `L(X, π)` is compact for the topology of `X^beth`, the norms of ideal sheaves are continuous there, and they separate the points (a germ `f` at the centre extends to an ideal sheaf with stalk `(f)` there), so the identity is a continuous bijection from a compact space onto a Hausdorff space.

A point `w` is valuative if its seminorm is a norm on `𝒪_{X,x}`, that is if `ξ` is the generic point. Then `w` extends to the function field. For a rational function `q` and a real `c`, `NormLE w q c` says `|q|_w ≤ c`; it is stated without an extension, as `q = a / b` with `|b|_w > 0` and `|a|_w ≤ c |b|_w`. This also makes sense at a point that is not valuative: it asks that `q` lies in the local ring of `ξ`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing NNReal

universe u

namespace Singularity

/-- The norm of the ideal `I` for the seminorm `v`: the supremum of `v f` over `f ∈ I`. -/
noncomputable def seminormIdeal {R : Type*} [CommRing R] (v : MulRingSeminorm R) (I : Ideal R) : ℝ :=
  ⨆ f : I, v f

/-- A point of the space `X^beth` of Thuillier, for a scheme `X` over a trivially valued field: the centre `x` with a multiplicative seminorm on `𝒪_{X,x}` that is at most `1` and smaller than `1` on the maximal ideal. -/
structure BethPoint (X : Scheme.{u}) where
  /-- The centre of the point. -/
  centre : X
  /-- The multiplicative seminorm on the local ring at the centre. -/
  seminorm : MulRingSeminorm (X.presheaf.stalk centre)
  le_one : ∀ f, seminorm f ≤ 1
  lt_one : ∀ f ∈ maximalIdeal (X.presheaf.stalk centre), seminorm f < 1

namespace BethPoint

variable {X Y : Scheme.{u}}

/-- The norm `|I|_w` of an ideal `I` of the local ring at the centre of `w`. -/
noncomputable def norm (w : BethPoint X) (I : Ideal (X.presheaf.stalk w.centre)) : ℝ :=
  seminormIdeal w.seminorm I

/-- The norm `|J|_w` of the ideal sheaf `J` at the point `w`: the norm of the stalk of `J` at the centre. -/
noncomputable def idealNorm (w : BethPoint X) (J : X.IdealSheafData) : ℝ :=
  w.norm (stalkIdeal J w.centre)

/-- The point `w'` of `Y` lies over the point `w` of `X` for `f : Y ⟶ X`: `f` maps the centre of `w'` to the centre of `w`, and the seminorm of `w` is the seminorm of `w'` composed with `f`, on the germs of sections at the centre. -/
def LiesOver (f : Y ⟶ X) (w' : BethPoint Y) (w : BethPoint X) : Prop :=
  ∃ h : f w'.centre = w.centre, ∀ (U : X.Opens) (hU : w.centre ∈ U) (s : Γ(X, U)),
    w'.seminorm (Y.presheaf.germ (f ⁻¹ᵁ U) w'.centre (show f w'.centre ∈ U by rw [h]; exact hU)
      (f.app U s)) = w.seminorm (X.presheaf.germ U w.centre hU s)

/-- The point `w` is valuative: its seminorm is a norm on the local ring at the centre. -/
def IsValuative (w : BethPoint X) : Prop :=
  ∀ f, w.seminorm f = 0 → f = 0

variable [IsIntegral X]

/-- `|q|_w ≤ c` for a rational function `q`: `q = a / b` for `a` and `b` in the local ring at the centre, with `|b|_w > 0` and `|a|_w ≤ c |b|_w`. -/
def NormLE (w : BethPoint X) (q : X.functionField) (c : ℝ) : Prop :=
  ∃ a b : X.presheaf.stalk w.centre, 0 < w.seminorm b ∧
    q * algebraMap _ X.functionField b = algebraMap _ X.functionField a ∧
      w.seminorm a ≤ c * w.seminorm b

/-- The valuation `v` of the function field is equivalent to the valuative point `w`: `v = |·|_w ^ s` on the local ring at the centre, for some `s > 0`. -/
def IsEquivalentValuation (w : BethPoint X) (v : Valuation X.functionField ℝ≥0) : Prop :=
  ∃ s : ℝ, 0 < s ∧ ∀ a : X.presheaf.stalk w.centre,
    (v (algebraMap _ X.functionField a) : ℝ) = w.seminorm a ^ s

end BethPoint

/-- A point of the normalized link `L(X, π)`: a point of `X^beth` at which the ideal sheaf `π` has norm `e⁻¹`. -/
structure LinkPoint (X : Scheme.{u}) (π : X.IdealSheafData) extends BethPoint X where
  idealNorm_boundary : toBethPoint.idealNorm π = Real.exp (-1)

namespace LinkPoint

variable {X : Scheme.{u}} {π : X.IdealSheafData}

/-- The topology of the normalized link: the coarsest topology for which the norm `w ↦ |J|_w` of every ideal sheaf `J` is continuous. -/
noncomputable instance : TopologicalSpace (LinkPoint X π) :=
  TopologicalSpace.induced (fun w J => w.idealNorm J) inferInstance

end LinkPoint

end Singularity

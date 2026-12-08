/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Monomial
import Singularity.Statements.Basic
import Singularity.Statements.Blowup
import Singularity.Statements.Link

/-!
# The skeleton and the retraction of an snc pair

This file formalizes Definitions 7.5.1 and 7.5.2 of Volume 10. An snc pair `(X, π)` is a regular scheme `X` with an invertible ideal sheaf `π` whose support `D = V(π)` is a divisor with simple normal crossings. Let `D_1, ..., D_N` be the irreducible components of `D`. A stratum is a connected component `S` of an intersection `D_T = ⋂_{i ∈ T} D_i`, `T` nonempty, and `T(S)` is the set of components through its generic point `η_S`.

For a stratum `S` with local equations `z_i` of the `D_i`, `i ∈ T(S)`, at `η_S`, the cell `Φ_S(Δ_S)` consists of the monomial points of `𝒪_{X,η_S}` with weights `α` in the `z_i`, for `α ≥ 0` with `∑ m_i α_i = 1`. The skeleton is the union of the cells. The retraction sends `w` to the monomial point at the stratum through the centre of `w` with the weights `α_i(w) = -log |I_{D_i}|_w`.

## Formalization choices

* A monomial point is a predicate (`BethPoint.IsMonomialAt`): its centre is a generization of `η_S` and its seminorm on `𝒪_{X,η_S}` is the monomial seminorm of Definition 7.2.1. That this predicate is satisfied by a point of the link for each `α ∈ Δ_S` is Theorem 7.2.3(2) and the computation after Definition 7.5.1. Theorem 7.2.3(1) and (2) are proved in `Singularity/Link/MonomialValuation.lean`: the monomial seminorm of a regular system of parameters is a valuation of the local ring (`monomialAbsoluteValue`); the definitions here do not use it. For the same reason the retraction is a relation (`LinkPoint.IsRetraction`): `u` is `r(w)`.
* A stratum is given by its generic point (`IsStratumPoint`): the closure of `η` is the connected component through `η` of the intersection of the components through `η`. The book shows that every stratum is irreducible, so this gives all strata, with `T(S)` the set of components through `η`.
* The multiplicity `m_i = ord_{D_i}(π)` is read at `η_S`: it is the largest `n` with `π ⊆ (z_i)^n` in `𝒪_{X,η_S}` (`boundaryMultiplicity`). Since `π = (∏ z_i^{m_i})` at `η_S`, this is the multiplicity at the generic point of `D_i` of the book.
* The book assumes that `X` is separated and of finite type over `k`. The definitions do not use this.

## Main definitions

* `Singularity.IsSncPair`: an snc pair.
* `Singularity.boundaryComponents`, `Singularity.componentIdeal`, `Singularity.componentsThrough`: the components `D_i`, their ideals and the set `T_x`.
* `Singularity.IsStratumPoint`: the generic point of a stratum.
* `Singularity.boundaryMultiplicity`, `Singularity.stratumSimplex`: the multiplicities and the simplex `Δ_S`.
* `Singularity.BethPoint.IsMonomialAt`: the point `Φ_S(α)`.
* `Singularity.skeleton`: Definition 7.5.1.
* `Singularity.LinkPoint.componentWeight`, `Singularity.LinkPoint.IsRetraction`: Definition 7.5.2.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X : Scheme.{u}} (π : X.IdealSheafData)

/-- An snc pair `(X, π)` (Section 7.5): `X` is regular, the ideal sheaf `π` is invertible, and its support `D = V(π)`, with the reduced structure, is a divisor with simple normal crossings. -/
structure IsSncPair : Prop where
  isRegularScheme : IsRegularScheme X
  invertible : IsInvertibleInverseImage (𝟙 X) π
  isSncDivisor : IsSncDivisor (Scheme.IdealSheafData.vanishingIdeal π.support)

/-- The irreducible components `D_i` of the boundary `D = V(π)`: the maximal irreducible subsets of `D`. -/
def boundaryComponents : Set (Set X) :=
  {Z | Maximal (fun Z => IsIrreducible Z ∧ Z ⊆ π.support) Z}

/-- The ideal sheaf `I_Z` of the reduced closed subscheme on the closure of `Z`. -/
noncomputable def componentIdeal (Z : Set X) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure Z, isClosed_closure⟩

/-- The set `T_x` of the components of the boundary through `x`. -/
def componentsThrough (x : X) : Set (Set X) :=
  {Z | Z ∈ boundaryComponents π ∧ x ∈ Z}

/-- The point `η` is the generic point of a stratum: some component of the boundary passes through `η`, and the closure of `η` is the connected component through `η` of the intersection `D_T` of the components through `η`. -/
def IsStratumPoint (η : X) : Prop :=
  (componentsThrough π η).Nonempty ∧
    closure {η} = connectedComponentIn (⋂₀ componentsThrough π η) η

/-- The elements `z_i ∈ 𝒪_{X,x}`, indexed by a finite set `T` of components, are local equations at `x` of the components through `x`: `T = T_x` and `z_i` generates the stalk of the ideal of `D_i` at `x`. -/
def IsLocalEquations (x : X) (T : Finset (Set X)) (z : T → X.presheaf.stalk x) : Prop :=
  (T : Set (Set X)) = componentsThrough π x ∧
    ∀ i, stalkIdeal (componentIdeal i.1) x = Ideal.span {z i}

/-- The multiplicity `m_Z = ord_Z(π)` of `π` along the component `Z`, read at a point `x` of `Z`: the largest `n` with `π_x ⊆ (I_{Z,x})^n`. -/
noncomputable def boundaryMultiplicity (x : X) (Z : Set X) : ℕ :=
  sSup {n | stalkIdeal π x ≤ stalkIdeal (componentIdeal Z) x ^ n}

/-- The simplex `Δ_S = {α ∈ ℝ_{≥ 0}^T : ∑ m_i α_i = 1}` of a stratum with generic point `η` and `T = T(S)`. -/
def stratumSimplex (η : X) (T : Finset (Set X)) : Set (T → ℝ) :=
  {α | (∀ i, 0 ≤ α i) ∧ ∑ i, (boundaryMultiplicity π η i.1 : ℝ) * α i = 1}

/-- The point `w` of `X^beth` is the monomial point of `𝒪_{X,x}` with weights `α` in the elements `z_i` (Definition 7.2.1): its centre is a generization of `x`, and its seminorm on `𝒪_{X,x}` is the monomial seminorm `|·|_α`. -/
def BethPoint.IsMonomialAt (w : BethPoint X) (x : X) {ι : Type*} [Fintype ι]
    (z : ι → X.presheaf.stalk x) (α : ι → ℝ) : Prop :=
  ∃ h : w.centre ⤳ x, ∀ f,
    w.seminorm ((X.presheaf.stalkSpecializes h).hom f) = monomialNorm z α f

/-- Definition 7.5.1: the skeleton `Sk(X, π)` of an snc pair, the union over the strata `S` of the cells `Φ_S(Δ_S)`. A point of the link is in the skeleton if it is the monomial point `Φ_S(α)` at the generic point of a stratum `S`, with weights `α ∈ Δ_S` in local equations of the components through `S`. -/
def skeleton : Set (LinkPoint X π) :=
  {u | ∃ η, IsStratumPoint π η ∧ ∃ (T : Finset (Set X)) (z : T → X.presheaf.stalk η),
    IsLocalEquations π η T z ∧ ∃ α ∈ stratumSimplex π η T, u.IsMonomialAt η z α}

namespace LinkPoint

variable {π}

/-- The coordinate `α_Z(w) = -log |I_Z|_w` of a point of the link along a component `Z` of the boundary. -/
noncomputable def componentWeight (w : LinkPoint X π) (Z : Set X) : ℝ :=
  -Real.log (w.idealNorm (componentIdeal Z))

/-- Definition 7.5.2: the point `u` is the image `r(w)` of `w` under the retraction onto the skeleton. With `x` the centre of `w`, `u` is the monomial point `Φ_{S_x}(α(w)|_{T_x})` at the generic point `η` of the stratum `S_x` through `x` of `D_{T_x}`, with the weights `α_i(w)` in local equations of the components through `x`. -/
def IsRetraction (w u : LinkPoint X π) : Prop :=
  ∃ η, IsStratumPoint π η ∧ η ⤳ w.centre ∧ componentsThrough π η = componentsThrough π w.centre ∧
    ∃ (T : Finset (Set X)) (z : T → X.presheaf.stalk η), IsLocalEquations π η T z ∧
      u.IsMonomialAt η z fun i => w.componentWeight i.1

end LinkPoint

end Singularity

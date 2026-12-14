/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Skeleton

/-!
# The dual complex of an snc pair

This file defines the dual complex `Δ(D)` of the boundary `D` of an snc pair `(X, π)`, which appears in Theorem 7.5.3(1) of Volume 10. It has one simplex `Δ_S` for each stratum `S` of `D`, and for a subset `T'` of `T(S)` the face `{α_i = 0 for i ∉ T'}` of `Δ_S` is identified with the simplex `Δ_{S_{T'}}` of the stratum `S_{T'}` of `D_{T'}` that contains `S`.

## Formalization choices

* A point of the simplex `Δ_S` of the stratum with generic point `η` is a function `α` on the subsets of `X`: it is nonnegative, it vanishes off the set `T_η` of the components through `η`, and `∑ m_Z α_Z = 1`, with `m_Z` the multiplicity of the boundary along `Z` read at `η` (`Singularity.dualCell`). On `T_η` this is the simplex `Δ_S` of `Singularity.stratumSimplex`. With all simplices inside one space, the face `{α_i = 0 for i ∉ T'}` of `Δ_S` and the simplex `Δ_{S_{T'}}` are glued by identifying equal functions.
* The strata containing `S` are the strata whose generic point is a generization of `η`. So the dual complex is the quotient of the disjoint union of the simplices `Δ_S` by the relation that identifies the point `α` of `Δ_S` with the same function `α` in the simplex of a stratum containing `S` (`Singularity.DualComplex`), with the quotient topology.

## Main definitions

* `Singularity.dualCell`: the simplex `Δ_S` of a stratum, as a set of functions on the subsets of `X`.
* `Singularity.DualComplex`: the dual complex of the boundary.
* `Singularity.DualComplex.mk`: the point of the dual complex given by a point of the simplex of a stratum.
-/

open AlgebraicGeometry

universe u

namespace Singularity

variable {X : Scheme.{u}} (π : X.IdealSheafData)

/-- The simplex `Δ_S` of the stratum with generic point `η`, as a set of functions on the subsets of `X`: the functions `α ≥ 0` that vanish off the set `T_η` of the components through `η` and satisfy `∑ m_Z α_Z = 1`, with `m_Z` the multiplicity of the boundary along `Z`. -/
def dualCell (η : X) : Set (Set X → ℝ) :=
  {α | (∀ Z, 0 ≤ α Z) ∧ (∀ Z ∉ componentsThrough π η, α Z = 0) ∧
    ∑ᶠ Z, (boundaryMultiplicity π η Z : ℝ) * α Z = 1}

namespace DualComplex

/-- The disjoint union of the simplices `Δ_S` of the strata of the boundary. -/
abbrev Cells : Type u :=
  Σ η : {η : X // IsStratumPoint π η}, dualCell π η.1

/-- The gluing relation of the dual complex: the point `α` of the simplex of the stratum `S` with generic point `η` is related to the same function `α` in the simplex of a stratum `S'` that contains `S`, that is, whose generic point is a generization of `η`. -/
def Rel (a b : Cells π) : Prop :=
  b.1.1 ⤳ a.1.1 ∧ (a.2 : Set X → ℝ) = b.2

end DualComplex

/-- The dual complex `Δ(D)` of the boundary of an snc pair: the disjoint union of the simplices `Δ_S` of the strata, glued along their faces, with the quotient topology. -/
def DualComplex : Type u :=
  Quot (DualComplex.Rel π)

instance : TopologicalSpace (DualComplex π) :=
  inferInstanceAs (TopologicalSpace (Quot (DualComplex.Rel π)))

/-- The point of the dual complex given by the point `α` of the simplex of the stratum with generic point `η`. -/
def DualComplex.mk (η : X) (hη : IsStratumPoint π η) (α : dualCell π η) : DualComplex π :=
  Quot.mk _ ⟨⟨η, hη⟩, α⟩

end Singularity

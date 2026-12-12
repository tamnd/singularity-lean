/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.WallClassZero

/-!
# Homogeneous charts with a monomial of class one at the centres

This file states the condition of item 8.5 of the class correction step DS.4c of the plan for Statement P(a) (item PC.5c.2 of issue #1432). Let `q : X_T ⟶ X_S` restrict a cube frame `A_T` to `A_S` with `T = S ∪ {v}`, `Ξ` an ideal sheaf of `X_T` and `u` a point of the link of `A_T`. The condition `LinkFrame.CubeFrame.CentreHasHomChart κ v Ξ u N` says that at the centre of every point over `û` of every normalized blowup along `Ξ`, every wall model `D_y` has `H_y = e ℤ` for some `e > 0` with `e ∣ N`, and a homogeneous chart for `π_T` with a monomial whose degree is `1` mod `e`.

## Main definitions

* `LinkFrame.CubeFrame.CentreHasHomChart`: the condition of item 8.5 of the plan at a point `u`.
-/

open AlgebraicGeometry CategoryTheory
open scoped LaurentPolynomial

universe u

namespace Singularity

namespace LinkFrame

namespace CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S T : Finset Patching.Var}
  {C : A.CubeFrame T} {C₀ : A.CubeFrame S}

/-- The condition of item 8.5 of the plan for DS.4c. At the centre of every point over `û` of every normalized blowup along `Ξ`, every wall model `D_y` has `H_y = e ℤ` with `e > 0` and `e ∣ N`, and a homogeneous chart for `π_T` with a monomial of class `1` mod `e`. -/
def CentreHasHomChart (κ : C₀.frame.X.functionField →+* C.frame.X.functionField) (v : T)
    (Ξ : C.frame.X.IdealSheafData) (u : C.frame.Link) (N : ℕ) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ ⦃ρ : Z ⟶ C.frame.X⦄, IsNormalizedBlowup ρ Ξ →
    ∀ w' : BethPoint Z, w'.LiesOver ρ (C.rescale u) →
      ∀ (D : Subring C₀.frame.X.functionField[T;T⁻¹]) (y : Ideal D) [y.IsPrime]
        (e : Localization.AtPrime y ≃+* Z.presheaf.stalk w'.centre),
        IsWallModel κ v ρ w'.centre D y e →
        ∃ e₀ : ℕ, 0 < e₀ ∧ e₀ ∣ N ∧
          WallQuotient.unitDegrees D y = AddSubgroup.zmultiples (e₀ : ℤ) ∧
          ∃ Ch : WallQuotient.HomChart D y
              ((pullbackIdealAt ρ C.cubeBoundary w'.centre).comap e),
            ∃ a ∈ Ch.chart.monoid, ((Ch.deg a : ℤ) : ZMod e₀) = 1

end CubeFrame

end LinkFrame

end Singularity

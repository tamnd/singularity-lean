/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.Frame

/-!
# The domain switches read the statements of today

Checks by `rfl` that the switches `InDom` and `OnDomain` read every point, and that
condition (C3), the bound of `IsStable`, `LinkFrame.Dom` and `LinkFrame.chainAt` are the texts
they had before the switches.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

/- The switch `InDom` reads every flow at every point. -/
example {X : Type*} {n : ℕ} (D : Fin n → Set X) (i : Fin n) (z : X) : InDom D i z = True :=
  rfl

/- The switch `OnDomain` asks for the condition at every flow and every point of the link. -/
example {X : Scheme.{u}} {π : X.IdealSheafData} {n : ℕ} (D : Fin n → Set X)
    (P : Fin n → LinkPoint X π → Prop) : OnDomain D P = (∀ i w, P i w) :=
  rfl

namespace LinkFrame

variable {k : Type u} [Field k] (A : LinkFrame.{u} k)

/- Condition (C3): the type of the field `flow_boundary` is the old statement. -/
example : OnDomain A.flowDomain (fun i (w : LinkPoint A.X A.boundary) =>
      ∀ g ∈ stalkIdeal A.boundary w.centre, ∀ m : ℕ, 0 < m →
        w.NormLE (coeff m (A.flow i (algebraMap _ _ g)))
          (w.idealNorm A.boundary / A.radius i ^ m)) ↔
    (∀ i (w : LinkPoint A.X A.boundary), ∀ g ∈ stalkIdeal A.boundary w.centre,
      ∀ m : ℕ, 0 < m → w.NormLE (coeff m (A.flow i (algebraMap _ _ g)))
        (w.idealNorm A.boundary / A.radius i ^ m)) :=
  Iff.rfl

/- Condition (C3): the field `flow_boundary` proves the old statement. -/
example : (∀ i (w : LinkPoint A.X A.boundary), ∀ g ∈ stalkIdeal A.boundary w.centre,
    ∀ m : ℕ, 0 < m → w.NormLE (coeff m (A.flow i (algebraMap _ _ g)))
      (w.idealNorm A.boundary / A.radius i ^ m)) :=
  A.flow_boundary

/- The bound of a stable ideal: `IsStable` is the old definition. -/
example (J : A.X.IdealSheafData) : A.IsStable J ↔
    (A.IsInvariant J ∧ (J.support : Set A.X) ⊆ A.boundary.support ∧
      ∀ i (w : A.Link), ∀ f ∈ stalkIdeal J w.centre, ∀ m : ℕ, 0 < m →
        w.NormLE (coeff m (A.flow i (algebraMap _ _ f))) (w.idealNorm J / A.radius i ^ m)) :=
  Iff.rfl

/- Every flow is read at every point. -/
example (i : Fin A.chainLength) : A.Dom i = Set.univ :=
  rfl

/- The chain as the frame reads it at a point is the chain. -/
example (z : A.X) : A.chainAt z = A.flow :=
  rfl

end LinkFrame

end Singularity

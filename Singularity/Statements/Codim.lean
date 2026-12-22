/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.Topology.KrullDimension
import Singularity.Statements.Frame

/-!
# The orbit rank and the codimension of a link frame

This file states the orbit rank and the codimension of a link frame (Definition 11.1.10) and the invariant `μ(A) = (n(A), m(A), j(A))` of Chapter 11 (Definition 11.2.2).

## Main definitions

* `LinkFrame.toStalk A z`: the map from `k` to the local ring of `X` at `z`.
* `LinkFrame.IsInvariantClosed A θ Y`: the closed subset `Y` of `X` is invariant: it is stable under the torus and under the flows `θ`.
* `LinkFrame.invariantHull A θ z`: the set `Y_z`, the intersection of the invariant closed subsets that contain `z`.
* `LinkFrame.orbitDim A θ z`: the dimension `o_c(z) = dim 𝒪_{Y_z,z}`.
* `LinkFrame.boundaryUnits A z`: the rational functions that are units on `Spec 𝒪_{X,z} ∖ V(π)`.
* `LinkFrame.boundaryRank A z`: the rank `b(z)` of the boundary character group `B_z`.
* `LinkFrame.orbitRank A θ z`: the orbit rank `ω_c(z) = dim {z}‾ + o_c(z) + b(z)`.
* `LinkFrame.codim A z`: the codimension `cod_c(z) = max(0, trdeg_k K - ω_c(z))`.
* `LinkFrame.m A`: the codimension `m(A)`, the largest codimension at a point of the support of the boundary.
* `LinkFrame.mu A`: the invariant `μ(A) = (n(A), m(A), j(A))` in `ℕ ×ₗ ℕ ×ₗ ℕ`.

## Implementation notes

The flows are a parameter of `IsInvariantClosed`, `invariantHull`, `orbitDim` and `orbitRank`, so that clause (R3) of property (R) at a point can compare the chain with the chain extended by a new flow. A closed subset `Y` carries its reduced structure: its ideal sheaf is the vanishing ideal of `Y`, and `𝒪_{Y_z,z}` is the quotient of `𝒪_{X,z}` by the stalk of that ideal. The flows act on `K`, so the condition on `θ_{i,m}(f)` says that it is the image of a germ of the ideal of `Y`.

The book defines `B_z` as a quotient of `K^×` and shows that it is free of finite rank. Here a rational function is a unit on `Spec 𝒪_{X,z} ∖ V(π)` if it is a unit of the localization of `𝒪_{X,z}` at every prime that does not contain the stalk of `π`. The rank `b(z)` is the rank over `ℤ` of `B_z`, written additively.

Dimensions are natural numbers: an infinite dimension counts as `0`. On a variety all of them are finite. The book gives two expressions for the codimension, `max(0, trdeg_k K - ω_c(z))` and `max(0, dim 𝒪_{X,z} - o_c(z) - b(z))`, which agree because `dim {z}‾ + dim 𝒪_{X,z} = trdeg_k K`. The first one is used here, as a truncated subtraction in `ℕ`. So the codimension is at most `trdeg_k K`, and `m(A)` is the largest codimension on the support of the boundary, and `0` if the boundary is the unit ideal.
-/

open AlgebraicGeometry CategoryTheory PowerSeries TopologicalSpace

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {md : DomMode} (A : LinkFrame.{u} k md)

/-- The map from `k` to the local ring of `X` at `z`. -/
noncomputable def toStalk (z : A.X) : k →+* A.X.presheaf.stalk z :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ A.toBase.appTop ≫ A.X.presheaf.germ ⊤ z trivial).hom

/-- The closed subset `Y` of `X` is invariant under the torus and the flows `θ` (Definition 11.1.10): the ideal sheaf of `Y` is stable under the torus, and for every point `y` of `Y`, every germ `f` of the ideal `I_{Y,y}` of `Y` in `𝒪_{X,y}`, every flow `θ_i` and every `m ≥ 1`, the coefficient `θ_{i,m}(f)` lies in `I_{Y,y}`. -/
def IsInvariantClosed {q : ℕ} (θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField))
    (Y : Closeds A.X) : Prop :=
  A.IsInvariant (Scheme.IdealSheafData.vanishingIdeal Y) ∧
    ∀ y ∈ Y, ∀ f ∈ stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Y) y,
      ∀ (i : Fin q) (m : ℕ), 0 < m → coeff m (θ i (algebraMap _ _ f)) ∈
        algebraMap _ A.X.functionField ''
          (stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Y) y : Set (A.X.presheaf.stalk y))

/-- The set `Y_z` for the flows `θ` (Definition 11.1.10): the intersection of all invariant closed subsets of `X` that contain `z`. -/
def invariantHull {q : ℕ} (θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField))
    (z : A.X) : Closeds A.X :=
  sInf {Y | A.IsInvariantClosed θ Y ∧ z ∈ Y}

/-- The dimension `o_c(z) = dim 𝒪_{Y_z,z}` for the flows `θ` (Definition 11.1.10): the Krull dimension of the quotient of `𝒪_{X,z}` by the ideal of `Y_z`. -/
noncomputable def orbitDim {q : ℕ}
    (θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)) (z : A.X) : ℕ :=
  ((ringKrullDim (A.X.presheaf.stalk z ⧸
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (A.invariantHull θ z)) z)).unbotD 0).toNat

/-- The rational functions `f ∈ K^×` that are units on `Spec 𝒪_{X,z} ∖ V(π)`: `f` is a unit of the localization of `𝒪_{X,z}` at every prime that does not contain the stalk of `π` (Definition 11.1.10). -/
noncomputable def boundaryUnits (z : A.X) : Subgroup A.X.functionFieldˣ :=
  ⨅ (p : PrimeSpectrum (A.X.presheaf.stalk z)) (_ : ¬stalkIdeal A.boundary z ≤ p.asIdeal),
    (Units.map (Localization.subalgebra A.X.functionField p.asIdeal.primeCompl
      p.asIdeal.primeCompl_le_nonZeroDivisors).val.toMonoidHom).range

/-- The rank `b(z)` of the boundary character group `B_z` (Definition 11.1.10): the rank over `ℤ` of the quotient of `boundaryUnits A z` by the units of `𝒪_{X,z}`. -/
noncomputable def boundaryRank (z : A.X) : ℕ :=
  let N := (Units.map (algebraMap (A.X.presheaf.stalk z) A.X.functionField).toMonoidHom).range
  letI := QuotientGroup.Quotient.commGroup (N.subgroupOf (A.boundaryUnits z))
  Module.finrank ℤ (Additive (A.boundaryUnits z ⧸ N.subgroupOf (A.boundaryUnits z)))

/-- The orbit rank `ω_c(z) = dim {z}‾ + o_c(z) + b(z)` for the flows `θ` (Definition 11.1.10). -/
noncomputable def orbitRank {q : ℕ}
    (θ : Fin q → (A.X.functionField →+* PowerSeries A.X.functionField)) (z : A.X) : ℕ :=
  ((topologicalKrullDim (closure {z} : Set A.X)).unbotD 0).toNat + A.orbitDim θ z +
    A.boundaryRank z

/-- The function field `K` of a link frame as an algebra over `k`. -/
noncomputable abbrev algebraFunctionField : Algebra k A.X.functionField :=
  (toFunctionField A.toBase).toAlgebra

/-- The codimension `cod_c(z) = max(0, trdeg_k K - ω_c(z))` of the frame at the point `z` (Definition 11.1.10), where `ω_c` is the orbit rank for the chain of `A`. -/
noncomputable def codim (z : A.X) : ℕ :=
  letI := A.algebraFunctionField
  (Algebra.trdeg k A.X.functionField).toNat - A.orbitRank A.flow z

/-- The codimension `m(A)` of the frame: the largest codimension at a point of the support of the boundary (Definition 11.1.10). It is `0` if the boundary is the unit ideal. -/
noncomputable def m : ℕ :=
  sSup (A.codim '' (A.boundary.support : Set A.X))

/-- The invariant `μ(A) = (n(A), m(A), j(A))` of the frame, ordered lexicographically (Definition 11.2.2). -/
noncomputable def mu : ℕ ×ₗ ℕ ×ₗ ℕ :=
  toLex (A.n, toLex (A.m, A.j))

end LinkFrame

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting

/-!
# Hensel roots and unit Hensel data

Definition 13.3.1 of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`. Let `K ⊆ Ω` be a subfield and `A ⊆ K` a finitely generated `k`-subalgebra with `|a| ≤ 1` for all `a ∈ A`. A Hensel root over `A` is the root `θ` of a monic `G ∈ A[X]` near some `θ₀ ∈ A` with `|G(θ₀)| < |G'(θ₀)|^2`, the root in the open disc `D^-(θ₀, |G'(θ₀)|)`. A unit Hensel datum over `A` is a polynomial `H ∈ A[X]`, not necessarily monic, with `|H(0)| < 1` and `|H'(0)| = 1`, and its root is the root of `H` in `D^-(0, 1)`.

## Main definitions

* `IsHenselBase K A`: Definition 13.3.1, `A ⊆ K` is a finitely generated `k`-subalgebra with `|a| ≤ 1` for all `a ∈ A`.
* `IsHenselRootNear A G θ₀ θ`: Definition 13.3.1(a), `θ` is the Hensel root of `G` near `θ₀` over `A`.
* `IsHenselRoot A θ`: Definition 13.3.1(a), `θ` is a Hensel root over `A`.
* `IsUnitHenselDatum A H`: Definition 13.3.1(b), `H` is a unit Hensel datum over `A`.
* `IsUnitHenselDatumRoot A H Z`: Definition 13.3.1(b), `Z` is the root of the unit Hensel datum `H`.

## Choices

The book names the Hensel root as the limit of the Newton iterates `θ_{n + 1} = θ_n - G(θ_n) / G'(θ_n)` from `θ₀`, and the root of a unit Hensel datum as the root given by Newton's lemma. Newton's lemma, stated before the definition, shows that this limit is the only root of the polynomial in the open disc `D^-(θ₀, |G'(θ₀)|)`, or `D^-(0, 1)` for a unit Hensel datum. The definitions here name the root by this property: a root of the polynomial in the open disc.

A polynomial over `A` is a polynomial over `Ω` whose coefficients lie in `A`, as in `Singularity.Charts.IsHenselClosed`. The conditions on `A` are the separate predicate `IsHenselBase`, since the book fixes `A` before parts (a) and (b).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Definition 13.3.1, the ring of coefficients: `A ⊆ K` is a finitely generated `k`-subalgebra of `Ω` with `|a| ≤ 1` for all `a ∈ A`. -/
def IsHenselBase (K : IntermediateField k (HahnSeries ℝ κ)) (A : Subalgebra k (HahnSeries ℝ κ)) :
    Prop :=
  A ≤ K.toSubalgebra ∧ A.FG ∧ ∀ a ∈ A, absVal a ≤ 1

/-- Definition 13.3.1(a), `θ` is the Hensel root of `G` near `θ₀` over `A`: the polynomial `G` is monic with coefficients in `A`, `θ₀ ∈ A`, `|G(θ₀)| < |G'(θ₀)|^2`, and `θ` is the root of `G` in the open disc `D^-(θ₀, |G'(θ₀)|)`. By Newton's lemma it is the limit of the Newton iterates from `θ₀`. -/
def IsHenselRootNear (A : Subalgebra k (HahnSeries ℝ κ)) (G : (HahnSeries ℝ κ)[X])
    (θ₀ θ : HahnSeries ℝ κ) : Prop :=
  (∀ i, G.coeff i ∈ A) ∧ G.Monic ∧ θ₀ ∈ A ∧
    absVal (G.eval θ₀) < absVal (G.derivative.eval θ₀) ^ 2 ∧
    G.eval θ = 0 ∧ absVal (θ - θ₀) < absVal (G.derivative.eval θ₀)

/-- Definition 13.3.1(a), `θ` is a Hensel root over `A`: it is the Hensel root of a monic `G ∈ A[X]` near some `θ₀ ∈ A`. -/
def IsHenselRoot (A : Subalgebra k (HahnSeries ℝ κ)) (θ : HahnSeries ℝ κ) : Prop :=
  ∃ (G : (HahnSeries ℝ κ)[X]) (θ₀ : HahnSeries ℝ κ), IsHenselRootNear A G θ₀ θ

/-- Definition 13.3.1(b), `H` is a unit Hensel datum over `A`: a polynomial with coefficients in `A`, not necessarily monic, with `|H(0)| < 1` and `|H'(0)| = 1`. -/
def IsUnitHenselDatum (A : Subalgebra k (HahnSeries ℝ κ)) (H : (HahnSeries ℝ κ)[X]) : Prop :=
  (∀ i, H.coeff i ∈ A) ∧ absVal (H.eval 0) < 1 ∧ absVal (H.derivative.eval 0) = 1

/-- Definition 13.3.1(b), `Z` is the root of the unit Hensel datum `H` over `A`: the root of `H` in the open disc `D^-(0, 1)`. By Newton's lemma it is the limit of the Newton iterates from `0`. -/
def IsUnitHenselDatumRoot (A : Subalgebra k (HahnSeries ℝ κ)) (H : (HahnSeries ℝ κ)[X])
    (Z : HahnSeries ℝ κ) : Prop :=
  IsUnitHenselDatum A H ∧ H.eval Z = 0 ∧ absVal Z < 1

end Singularity.Monomialization

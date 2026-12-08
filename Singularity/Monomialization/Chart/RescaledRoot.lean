/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Relrank
import Singularity.Monomialization.Basic.Setting

/-!
# Descent along a rescaled root

Proposition 13.3.4(c) of Volume 10 of the handbook, in the big field `Ω = κ((t^ℝ))`. Let `K ⊆ Ω` be a function field, `f` a monic polynomial over a finitely generated `k`-subalgebra `D ⊆ K`, `a` a root of `f` of degree `deg f` over `K` and `τ ∈ D`. A monomial chart of `K(a)` in which the Hasse ratios of `f` at `a` and `τ` are multiples of the full monomial comes down to a monomial chart of `K`, through the rescaled root `Z = f'(τ)(τ - a)/f(τ)`.

## Main definitions

* `rescaledRoot f a τ`: the rescaled root `Z` of Proposition 13.3.4(c).
* `RescaledRootDescent k κ`: Proposition 13.3.4(c), descent along a rescaled root.

## What is not proved

Proposition 13.3.4(c) is a named input, and the book proves it, by local flatness, faithful flatness and the descent of regularity. Lemma 15.5.2 (`Singularity.Monomialization.resolvingChartsExist_of_adjoin`) takes it as a hypothesis.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

open scoped Classical in
variable {κ} in
/-- The rescaled root of Proposition 13.3.4(c): `Z = 1` if `a = τ`, and `Z = f'(τ)(τ - a)/f(τ)` otherwise. -/
noncomputable def rescaledRoot (f : (HahnSeries ℝ κ)[X]) (a τ : HahnSeries ℝ κ) : HahnSeries ℝ κ :=
  if a = τ then 1 else f.derivative.eval τ * (τ - a) / f.eval τ

/-- **Proposition 13.3.4(c)**, descent along a rescaled root, in the big field `Ω = κ((t^ℝ))`. Let `K ⊆ Ω` be a function field, `D ⊆ K` a finitely generated `k`-subalgebra, `f ∈ D[X]` monic, `a ∈ Ω` a root of `f` with `deg f = [K(a) : K]`, and `τ ∈ D`. Let `C'` be a monomial chart of `K(a)` with monomial denominators over `D[a]` in which `f'(a)` is a monomial and the Hasse ratios `η_i = (τ - a)^(i-1) f^[i](a) / f'(a)`, `2 ≤ i ≤ deg f`, are multiples of the full monomial. Put `Z = 1` if `a = τ`, and `Z = f'(τ)(τ - a)/f(τ)` otherwise. Then `f(τ) f'(τ) ≠ 0` if `a ≠ τ`, `K(Z) = K(a)`, and there is a monomial chart `C` of `K` with monomial denominators over `D` such that `R_{C'}` is the local ring at the centre of `R_C[Z]`, `R_C[Z]` contains `R_C[a]`, and an element of `K` is a monomial, an adapted monomial, or a multiple of the full monomial of `C` if and only if it is one of `C'`. The book proves it, and the main line does not prove it yet. -/
def RescaledRootDescent : Prop :=
  ∀ K : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn K →
    ∀ D : Subalgebra k (HahnSeries ℝ κ), D.FG → (D : Set (HahnSeries ℝ κ)) ⊆ K →
    ∀ f : (HahnSeries ℝ κ)[X], f.Monic → (∀ i, f.coeff i ∈ D) →
    ∀ a : HahnSeries ℝ κ, f.IsRoot a → f.natDegree = K.relfinrank (adjoinOne K a) →
    ∀ τ ∈ D, ∀ C' : Chart k κ, IsMonomialChart (adjoinOne K a) C' →
      HasMonomialDenominators C' (Algebra.adjoin k (insert a (D : Set (HahnSeries ℝ κ)))) →
      IsMonomial C' (f.derivative.eval a) →
      (∀ i, 2 ≤ i → i ≤ f.natDegree →
        (τ - a) ^ (i - 1) * (hasseDeriv i f).eval a / f.derivative.eval a / ∏ j, C'.z j ∈
          C'.ring) →
      (a ≠ τ → f.eval τ * f.derivative.eval τ ≠ 0) ∧
        adjoinOne K (rescaledRoot f a τ) = adjoinOne K a ∧
        ∃ C : Chart k κ, IsMonomialChart K C ∧ HasMonomialDenominators C D ∧
          C'.ring = localRing
            (Algebra.adjoin k (insert (rescaledRoot f a τ) (C.ring : Set (HahnSeries ℝ κ)))) ∧
          Algebra.adjoin k (insert a (C.ring : Set (HahnSeries ℝ κ))) ≤
            Algebra.adjoin k (insert (rescaledRoot f a τ) (C.ring : Set (HahnSeries ℝ κ))) ∧
          ∀ g ∈ K, (IsMonomial C g ↔ IsMonomial C' g) ∧ (IsAdapted C g ↔ IsAdapted C' g) ∧
            (g / ∏ j, C.z j ∈ C.ring ↔ g / ∏ j, C'.z j ∈ C'.ring)

end Singularity.Monomialization

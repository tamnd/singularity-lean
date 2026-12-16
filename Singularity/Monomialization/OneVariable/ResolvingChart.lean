/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Basic.Setting

/-!
# Resolving charts and the property RC

Definitions 15.2.1 and 15.2.2 of Volume 10 of the handbook. For a function field `l` in `Ω`, an element `U` transcendental over `l` with `|U| ≤ 1`, a non-zero `ψ ∈ l[Y]`, an affine model `A` of `l` and a finite `Ψ ⊆ l^×`, a resolving chart is a monomial chart of `l(U)` with monomial denominators over `A[U]` in which the elements of `Ψ` are adapted monomials, `ψ(U)` is a monomial and, if `|U| < 1`, `U` is a monomial. The property `RC(l, U, ψ)` asks for resolving charts that are moreover small for every polynomial small integral at `U`.

Charts, monomials, adapted monomials and monomial denominators are those of `Singularity/Statements/StableChart.lean`. The ring `A[U]` is `Algebra.adjoin k (insert U A)`. The full monomial of a chart `C` is `∏ i, C.z i`, and a multiple of it is an element `f` with `f / ∏ i, C.z i ∈ R_C` (Definition 13.1.5).

## Main definitions

* `IsResolvingChart l U ψ A Ψ C`: Definition 15.2.1, `C` is a resolving chart for `(l, U, ψ; A, Ψ)`.
* `IsSmallIntegral l U h`: Definition 15.2.2(a), `h ∈ l[Y]` is small integral at `U`.
* `IsSmallFor C f`: Definition 15.2.2(b), applied to `f = h(U)`: `f` is a multiple of the full monomial of `C`.
* `ResolvingChartsExist l U ψ`: Definition 15.2.2(c), the property `RC(l, U, ψ)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Definition 15.2.1, a resolving chart `C` for `(l, U, ψ; A, Ψ)`: a monomial chart of `l(U)` such that (i) `C` has monomial denominators over `A[U]`, (ii) every element of `Ψ` is an adapted monomial of `C`, (iii) `ψ(U)` is a monomial of `C`, and (iv) if `|U| < 1`, some monomial `β` of `C` has `|β| = |U|` and `U / β ∈ R_C`. -/
structure IsResolvingChart (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (ψ : Polynomial l) (A : Subalgebra k (HahnSeries ℝ κ)) (Ψ : Finset (HahnSeries ℝ κ))
    (C : Chart k κ) : Prop where
  isMonomialChart : IsMonomialChart (adjoinOne l U) C
  hasMonomialDenominators :
    HasMonomialDenominators C (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))))
  isAdapted : ∀ f ∈ Ψ, IsAdapted C f
  isMonomial_aeval : IsMonomial C (Polynomial.aeval U ψ)
  exists_monomial : absVal U < 1 →
    ∃ β, IsMonomial C β ∧ absVal β = absVal U ∧ U / β ∈ C.ring

/-- Definition 15.2.2(a), the polynomial `h ∈ l[Y]` is small integral at `U`: its coefficients have absolute value at most `1` and `|h(U)| < 1`. The polynomial `h = 0` is allowed. -/
def IsSmallIntegral (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (h : Polynomial l) : Prop :=
  (∀ i, absVal (h.coeff i : HahnSeries ℝ κ) ≤ 1) ∧ absVal (Polynomial.aeval U h) < 1

/-- Definition 15.2.2(b), for `f = h(U)`: the chart `C` is small for `h` if `h(U)` is a multiple of the full monomial `z_1 ⋯ z_r` of `C`, that is, `h(U) / (z_1 ⋯ z_r) ∈ R_C`. -/
def IsSmallFor (C : Chart k κ) (f : HahnSeries ℝ κ) : Prop :=
  f / ∏ i, C.z i ∈ C.ring

/-- Definition 15.2.2(c), the property `RC(l, U, ψ)`: for every `h ∈ l[Y]` small integral at `U`, every affine model `A` of `l` and every finite `Ψ ⊆ l^×` there is a resolving chart for `(l, U, ψ; A, Ψ)` that is small for `h`. -/
def ResolvingChartsExist (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ)
    (ψ : Polynomial l) : Prop :=
  ∀ h : Polynomial l, IsSmallIntegral l U h →
    ∀ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A →
      ∀ Ψ : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) →
        ∃ C : Chart k κ, IsResolvingChart l U ψ A Ψ C ∧ IsSmallFor C (Polynomial.aeval U h)

end Singularity.Monomialization

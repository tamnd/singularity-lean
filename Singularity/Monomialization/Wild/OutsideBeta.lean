/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleAscent
import Singularity.Monomialization.OneVariable.ResolvingChart

/-!
# Resolving charts that also factor `U^q - a`

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook, the charts up and
down of the outside case, "with the factorization of `U^q - a`". Statement O asks for a monomial
`β` of the resolving chart with `|β| < δ^q` and `(U^q - a) / β ∈ R_C`. With `u = U - c` and the
monomial `x^m` of `S` with `|x^m| = δ^q`, one has `U^q - a = x^m (ζ^{q/e} - α)` with
`α = (a - c^q) / x^m ∈ l`. The element `α` need not lie in the exchanged field `l'`: for
`l = k(x_1)`, `U^p = x_1 (1 + x_1) w` and `a = x_1 + x_1^2`, one gets `α = 1 + x_1`, while
`x_1 = x'^a ζ^b` with `b ≠ 0` is not in `l' = k(x')`. So `ζ^{q/e} - α` cannot be read as a
polynomial over `l'`, and the resolving property over `l'` does not by itself make it a monomial.

This file names the needed input as a Prop: the resolving charts over `l'` can be chosen so that
`U^q - a` is also a monomial of the chart lifted along the étale generator. The lifted chart
`rootChart C' Z`, with `Z = θ - θ₁`, has the monomial coordinates of `C'` and the field
`l'(U')(θ)`, which contains `l(U)`; in `C'` itself the condition could not hold once `θ` is not
trivial, since `U^q - a` need not lie in `l'(U')`.

## Main definitions

* `ResolvingChartsExistMonomial l' U' ψ' Z g`: `RC(l', U', ψ')` with charts `C'` for which `g` is
  also a monomial of `rootChart C' Z`.

## Main results

* `ResolvingChartsExistMonomial.resolvingChartsExist`: the input gives `RC(l', U', ψ')`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The factorization of `U^q - a` in the charts up and down of the outside case (the fourth claim
after Statement 16.5.6), as an input: `RC(l', U', ψ')` holds with resolving charts `C'` in which
`g` is also a monomial of the chart `rootChart C' Z` lifted along the étale generator. It is used
with `l'` the exchanged field, `U'` the recentred `ζ`, `ψ'` the reduced polynomial,
`Z = θ - θ₁` and `g = U^q - a`. -/
def ResolvingChartsExistMonomial (l' : IntermediateField k (HahnSeries ℝ κ))
    (U' : HahnSeries ℝ κ) (ψ' : Polynomial l') (Z g : HahnSeries ℝ κ) : Prop :=
  ∀ h : Polynomial l', IsSmallIntegral l' U' h →
    ∀ A' : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l' A' →
      ∀ Ψ' : Finset (HahnSeries ℝ κ), (∀ f ∈ Ψ', f ∈ l' ∧ f ≠ 0) →
        ∃ C' : Chart k κ, IsResolvingChart l' U' ψ' A' Ψ' C' ∧
          IsSmallFor C' (Polynomial.aeval U' h) ∧ IsMonomial (rootChart C' Z) g

/-- Resolving charts that also factor `g` are resolving charts: the input gives
`RC(l', U', ψ')`. -/
theorem ResolvingChartsExistMonomial.resolvingChartsExist
    {l' : IntermediateField k (HahnSeries ℝ κ)} {U' : HahnSeries ℝ κ} {ψ' : Polynomial l'}
    {Z g : HahnSeries ℝ κ} (h : ResolvingChartsExistMonomial l' U' ψ' Z g) :
    ResolvingChartsExist l' U' ψ' := fun h' hh' A' hA' Ψ' hΨ' =>
  (h h' hh' A' hA' Ψ' hΨ').imp fun _ hC => ⟨hC.1, hC.2.1⟩

end Singularity.Monomialization

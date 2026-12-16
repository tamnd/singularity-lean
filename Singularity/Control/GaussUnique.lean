/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussLink

/-!
# The Gauss point is independent of the choices

This file proves Proposition 9.2.2(2) of Volume 10 of the handbook for the Gauss point itself: the point `η = η_I(w)` of `X^beth` does not depend on the normalized blowup along `I`, the point over `w`, the log chart, the lifts of a `p`-basis or the log Taylor map.

The book argues on one local ring `R`: by Lemma 9.1.6(1) two log Taylor maps `τ`, `τ'` differ by a substitution, so every coefficient of `τ'(f)` is an `R`-combination of the coefficients of `τ(f)`, hence `max_α |∂'^(α) f|_w ≤ max_α |∂^(α) f|_w`, and equality follows by symmetry. Here the coefficients of `τ(f)` lie in `Tc_τ(f R)`, whose value is `|f|_η` (Proposition 9.2.2(4) and the multiplicativity of `η`), and `Tc_τ(f R) = Tc_{τ'}(f R)` by Lemma 9.1.6(1). For two choices of normalized blowup and point over `w`, the values `|J|_η` agree for every ideal sheaf `J` (`norm_taylorCoeffIdeal_eq_of_liesOver`), and the ideal sheaves separate the points of `X^beth` (Theorem 7.4.1).

## Main results

* `gaussValue_eq_seminormIdeal`: `|f|_η = |Tc_τ(f R)|_v`.
* `gaussValue_eq_of_isLogTaylorMap`: Proposition 9.2.2(2) on one local ring, `|f|_η` does not depend on the log chart, the lifts of a `p`-basis or the log Taylor map.
* `GaussChoice.gaussBeth_eq`: Proposition 9.2.2(2), the Gauss point `η_I(w)` does not depend on any of the choices.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory IsLocalRing MvPowerSeries

universe u

namespace Singularity

section Local

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {σ : Type*} [Finite σ]
  {v : MulRingSeminorm R}

/-- The Gauss value of `f` is the value of the Taylor coefficient ideal of `f R`: `|f|_η = |Tc_τ(f R)|_v`. By Proposition 9.2.2(4) the right side is `|f R|_η`, and `|f R|_η = |f|_η` because `η ≤ 1` is multiplicative. -/
theorem gaussValue_eq_seminormIdeal (hv : ∀ f, v f ≤ 1) {τ : R →+* MvPowerSeries σ R}
    (hτ : ∀ f, constantCoeff (τ f) = f) (f : R) :
    gaussValue v τ f = seminormIdeal v (taylorCoeffIdeal τ (Ideal.span {f})) := by
  rw [← seminormIdeal_taylorGaussSeminorm hv hτ,
    seminormIdeal_span_singleton (taylorGaussSeminorm_le_one hv hτ), taylorGaussSeminorm_apply]

/-- Two Taylor maps with the same Taylor coefficient ideals give the same Gauss value. -/
theorem gaussValue_eq_of_taylorCoeffIdeal_eq (hv : ∀ f, v f ≤ 1) {σ' : Type*} [Finite σ']
    {τ : R →+* MvPowerSeries σ R} {τ' : R →+* MvPowerSeries σ' R}
    (hτ : ∀ f, constantCoeff (τ f) = f) (hτ' : ∀ f, constantCoeff (τ' f) = f) (f : R)
    (h : taylorCoeffIdeal τ (Ideal.span {f}) = taylorCoeffIdeal τ' (Ideal.span {f})) :
    gaussValue v τ f = gaussValue v τ' f := by
  rw [gaussValue_eq_seminormIdeal hv hτ, gaussValue_eq_seminormIdeal hv hτ', h]

end Local

variable {p : ℕ} {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {P : Ideal R}

/-- Proposition 9.2.2(2) of Volume 10 of the handbook on one local ring: the Gauss value `|f|_η = max_α |∂^(α) f|_v` does not depend on the log chart, the lifts of a `p`-basis or the log Taylor map. For two log charts of a Noetherian local ring `R` of characteristic `p` for the same ideal `P`, lifts `b₁`, `b₂` of `p`-bases and log Taylor maps `τ₁`, `τ₂`, if `R` has the lifting property for both data, then `Tc_{τ₁}(f R) = Tc_{τ₂}(f R)` by Lemma 9.1.6(1), and both Gauss values are the value of this ideal (`gaussValue_eq_seminormIdeal`). -/
theorem gaussValue_eq_of_isLogTaylorMap [Fact p.Prime] {C₁ C₂ : LogChart R P}
    {s₁ s₂ : ℕ} {b₁ : Fin s₁ → R} {b₂ : Fin s₂ → R}
    {τ₁ : R →+* MvPowerSeries (Fin C₁.rank ⊕ Fin C₁.dim ⊕ Fin s₁) R}
    {τ₂ : R →+* MvPowerSeries (Fin C₂.rank ⊕ Fin C₂.dim ⊕ Fin s₂) R}
    (hL₁ : C₁.HasLogLifting p b₁) (hL₂ : C₂.HasLogLifting p b₂) (hp : (p : R) = 0)
    (hτ₁ : IsLogTaylorMap C₁ b₁ τ₁) (hτ₂ : IsLogTaylorMap C₂ b₂ τ₂) {v : MulRingSeminorm R}
    (hv : ∀ f, v f ≤ 1) (f : R) : gaussValue v τ₁ f = gaussValue v τ₂ f :=
  gaussValue_eq_of_taylorCoeffIdeal_eq hv hτ₁.constantCoeff_eq hτ₂.constantCoeff_eq f
    (taylorCoeffIdeal_eq_of_isLogTaylorMap hL₁ hL₂ hp hτ₁ hτ₂ _)

namespace GaussChoice

variable {X : Scheme.{u}}

/-- Proposition 9.2.2(2) of Volume 10 of the handbook: the Gauss point `η_I(w)` does not depend on the choices. Let `X` be an integral normal locally Noetherian scheme of finite type over an F-finite field `k` of characteristic `p`, `π` an ideal sheaf whose support is nowhere dense, `I` admissible for `π` and `w` a point of `L(X, π)`. Any two choices of a normalized blowup along `I`, a point over `w`, a log chart, lifts of an absolute `p`-basis and a log Taylor map give the same point of `X^beth`. The values `|J|_η` of the two points agree for every ideal sheaf `J` (`norm_taylorCoeffIdeal_eq_of_liesOver`), and ideal sheaves separate the points of `X^beth` (`BethPoint.eq_of_idealNorm_eq`). -/
theorem gaussBeth_eq [Fact p.Prime] [IsIntegral X] [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (k : Type u) [Field k] [CharP k p] (hk : IsFFiniteField k p)
    (h : X ⟶ Spec (.of k)) [LocallyOfFiniteType h] [QuasiCompact h] {π I : X.IdealSheafData}
    (hπ : IsNowhereDense (π.support : Set X)) (hI : IsAdmissible π I) {w : LinkPoint X π}
    (c₁ c₂ : GaussChoice p π I w.toBethPoint) : c₁.gaussBeth = c₂.gaussBeth :=
  BethPoint.eq_of_idealNorm_eq fun J => by
    rw [c₁.idealNorm_gaussBeth, c₂.idealNorm_gaussBeth]
    exact norm_taylorCoeffIdeal_eq_of_liesOver hX k hk h hπ hI c₁.isNormalizedBlowup
      c₂.isNormalizedBlowup c₁.liesOver c₂.liesOver c₁.chart c₁.isAbsolutePBasis
      c₁.isLogTaylorMap c₂.chart c₂.isAbsolutePBasis c₂.isLogTaylorMap J

end GaussChoice

end Singularity

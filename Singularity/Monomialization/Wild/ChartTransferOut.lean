/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.EtaleDescent
import Singularity.Monomialization.Wild.ExchangedFieldOut

/-!
# Monomial denominators across the exchange of the outside case

Part of the fourth claim after Statement 16.5.6 of Volume 10 of the handbook, the charts up and
down of the outside case. The chart `D` built over the exchanged field `l'` has monomial
denominators over `A''[U', θ - θ_1]`, where `A''` is an affine model of `l'`, while the descent
(`exists_isResolvingChart_of_henselDescent_of_chart`) asks for monomial denominators over a ring
`E = D₀[U, θ_1 - θ]` built from `l`. By Lemma 13.2.1(a) it is enough that every generator of
`A''[U', θ - θ_1]` has a monomial multiplier in `E` (`HasMonomialMultiple`).

The generators of the exchanged field `l' = k(θ_1, x', x_2, …, x_r, y, W)` are handled once and
for all: if `u = U - c_0` is a monomial of `D` with a monomial multiplier in `E`, and the
coordinates of the chart `S` of `l` lie in `E` with the monomial coordinates monomials of `D`,
then every `u^a x^b`, in particular `ζ` and `x' = u^A x_m^B`, has a monomial multiplier in `E`,
even for negative exponents. Quotients `p / q` with `q` a monomial are handled the same way;
they give the recentring constant `c'`.

## Main results

* `HasMonomialMultiple.sub'` and `HasMonomialMultiple.div`: differences, and quotients by
  monomials.
* `hasMonomialMultiple_adjMonomial`: the monomials `u^a x^b` in `u` and the coordinates of `S`.
* `hasMonomialMultiple_exchangedCoord`: the generators `x', x_2, …, x_r, y, W` of `l'_0`.
* `hasMonomialMultiple_of_mem_adjoin_exchangedCoord`: every element of
  `k[θ_1, x', x_2, …, x_r, y, W]`.
* `hasMonomialDenominators_of_hasMonomialMultiple`: monomial denominators over `E` from
  monomial denominators over `A''[U', Z]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {D S : Chart k κ} {E : Subalgebra k (HahnSeries ℝ κ)}

section

variable (hz : ∀ i, D.z i ≠ 0)
include hz

/-- Elements with monomial multipliers are closed under differences. -/
theorem HasMonomialMultiple.sub' {d d' : HahnSeries ℝ κ} (hd : HasMonomialMultiple D E d)
    (hd' : HasMonomialMultiple D E d') : HasMonomialMultiple D E (d - d') := by
  rw [sub_eq_add_neg, neg_eq_neg_one_mul]
  exact hd.add hz ((HasMonomialMultiple.of_mem (neg_mem (one_mem E))).mul hz hd')

/-- A quotient `p / q` by a nonzero monomial `q`, where `p` and `q` have monomial multipliers,
has a monomial multiplier. -/
theorem HasMonomialMultiple.div {p q : HahnSeries ℝ κ} (hp : HasMonomialMultiple D E p)
    (hq : HasMonomialMultiple D E q) (hqm : Charts.IsMonomial D q) (hq0 : q ≠ 0) :
    HasMonomialMultiple D E (p / q) := by
  rw [div_eq_mul_inv]
  exact hp.mul hz (hq.inv hz hqm hq0)

/-- A Laurent monomial in the monomial coordinates of `S` has a monomial multiplier in `E`, when
these coordinates are nonzero monomials of `D` lying in `E`. -/
theorem hasMonomialMultiple_zMonomial (hSE : ∀ i, S.z i ∈ E)
    (hSm : ∀ i, Charts.IsMonomial D (S.z i)) (hS0 : ∀ i, S.z i ≠ 0) (b : Fin S.r → ℤ) :
    HasMonomialMultiple D E (zMonomial S b) :=
  HasMonomialMultiple.prod hz Finset.univ fun i _ =>
    (HasMonomialMultiple.of_mem (hSE i)).zpow hz
      ((HasMonomialMultiple.of_mem (hSE i)).inv hz (hSm i) (hS0 i)) (b i)

/-- The monomials `u^a x^b` have monomial multipliers in `E`, when `u` is a nonzero monomial of
`D` with a monomial multiplier in `E` and the monomial coordinates of `S` are nonzero monomials
of `D` lying in `E`. -/
theorem hasMonomialMultiple_adjMonomial {u : HahnSeries ℝ κ} (hu : HasMonomialMultiple D E u)
    (hum : Charts.IsMonomial D u) (hu0 : u ≠ 0) (hSE : ∀ i, S.z i ∈ E)
    (hSm : ∀ i, Charts.IsMonomial D (S.z i)) (hS0 : ∀ i, S.z i ≠ 0) (a : ℤ × (Fin S.r → ℤ)) :
    HasMonomialMultiple D E (adjMonomial S u a) := by
  rw [adjMonomial]
  exact (hu.zpow hz (hu.inv hz hum hu0) a.1).mul hz
    (hasMonomialMultiple_zMonomial hz hSE hSm hS0 a.2)

/-- The generators `x', x_2, …, x_r, y, W` of the exchanged field `l'_0` have monomial
multipliers in `E`, under the hypotheses of `hasMonomialMultiple_adjMonomial`, when also the
residue coordinates `y, W` of `S` lie in `E`. -/
theorem hasMonomialMultiple_exchangedCoord {u : HahnSeries ℝ κ} (hu : HasMonomialMultiple D E u)
    (hum : Charts.IsMonomial D u) (hu0 : u ≠ 0) (hSE : ∀ i, S.z i ∈ E)
    (hSm : ∀ i, Charts.IsMonomial D (S.z i)) (hS0 : ∀ i, S.z i ≠ 0) (hyE : ∀ j, S.y j ∈ E)
    (hwE : ∀ j, S.w j ∈ E) (g : Fin S.r → ℤ) (e : ℕ) (m : Fin S.r) (i : S.Idx) :
    HasMonomialMultiple D E (exchangedCoord S u g e m i) := by
  rcases i with i | i | i
  · by_cases h : i = m
    · subst h
      simp only [exchangedCoord, Sum.elim_inl, Function.update_self, newCoord]
      exact (hu.zpow hz (hu.inv hz hum hu0) _).mul hz ((HasMonomialMultiple.of_mem (hSE i)).zpow
        hz ((HasMonomialMultiple.of_mem (hSE i)).inv hz (hSm i) (hS0 i)) _)
    · simp only [exchangedCoord, Sum.elim_inl, Function.update_of_ne h]
      exact .of_mem (hSE i)
  · exact .of_mem (hyE i)
  · exact .of_mem (hwE i)

/-- Every element of `k[θ_1, x', x_2, …, x_r, y, W]` has a monomial multiplier in `E`, under the
hypotheses of `hasMonomialMultiple_exchangedCoord`, when `θ_1` has one. -/
theorem hasMonomialMultiple_of_mem_adjoin_exchangedCoord {u θ₁ : HahnSeries ℝ κ}
    (hu : HasMonomialMultiple D E u) (hum : Charts.IsMonomial D u) (hu0 : u ≠ 0)
    (hSE : ∀ i, S.z i ∈ E) (hSm : ∀ i, Charts.IsMonomial D (S.z i)) (hS0 : ∀ i, S.z i ≠ 0)
    (hyE : ∀ j, S.y j ∈ E) (hwE : ∀ j, S.w j ∈ E) (hθ₁ : HasMonomialMultiple D E θ₁)
    (g : Fin S.r → ℤ) (e : ℕ) (m : Fin S.r) {a : HahnSeries ℝ κ}
    (ha : a ∈ Algebra.adjoin k (insert θ₁ (Set.range (exchangedCoord S u g e m)))) :
    HasMonomialMultiple D E a :=
  HasMonomialMultiple.of_mem_adjoin hz (fun s hs => by
    rcases hs with rfl | ⟨i, rfl⟩
    · exact hθ₁
    · exact hasMonomialMultiple_exchangedCoord hz hu hum hu0 hSE hSm hS0 hyE hwE g e m i) ha

/-- Lemma 13.2.1(a) for the charts up and down of the outside case: if `D` has monomial
denominators over `A''[U', Z]`, `E ⊆ R_D`, and `U'`, `Z` and every element of `A''` have
monomial multipliers in `E`, then `D` has monomial denominators over `E`. -/
theorem hasMonomialDenominators_of_hasMonomialMultiple {A'' : Subalgebra k (HahnSeries ℝ κ)}
    {Z U' : HahnSeries ℝ κ} (hE : E ≤ D.ring) (hA'' : ∀ a ∈ A'', HasMonomialMultiple D E a)
    (hZ : HasMonomialMultiple D E Z) (hU' : HasMonomialMultiple D E U')
    (hD : HasMonomialDenominators D (Algebra.adjoin k (insert Z
      (Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))) : Set (HahnSeries ℝ κ))))) :
    HasMonomialDenominators D E := by
  have h1 : ∀ a ∈ Algebra.adjoin k (insert U' (A'' : Set (HahnSeries ℝ κ))),
      HasMonomialMultiple D E a := fun a ha =>
    HasMonomialMultiple.of_mem_adjoin hz (fun s hs => by
      rcases hs with rfl | hs
      · exact hU'
      · exact hA'' s hs) ha
  exact hasMonomialDenominators_trans (A := E.toSubring) hz (fun x hx => hE hx) hD fun d hd =>
    HasMonomialMultiple.of_mem_adjoin hz (fun s hs => by
      rcases hs with rfl | hs
      · exact hZ
      · exact h1 s hs) hd

end

end Singularity.Monomialization

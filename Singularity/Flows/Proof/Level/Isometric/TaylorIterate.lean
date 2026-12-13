/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.TaylorMap

/-!
# Deleting exponents does not decrease a Taylor coefficient

This file is part of item F36 of the plan for Statement F (issue #1434). Let `x` be a finite
`p`-basis of a field `K` of characteristic `p`, with Taylor map `T`, and let `f : K →+* E` be a ring
map into a valued field such that `x` is orthonormal for the pulled back absolute value. Write
`T_f = f ∘ T` for the Taylor map followed by `f`. For an exponent `u` and a set `J` of indices, let
`u|J` keep the exponents of `u` at the indices in `J` and set the others to `0`. Lemma H says

  `|coeff_u T_f(g)| ≤ |coeff_(u|J) T_f(g)|`,

so deleting exponents never decreases the absolute value of a Taylor coefficient.

## Main results

* `Singularity.IsRingPBasis.coeff_taylor_eq_coeff_taylor_coeff_filter`: the coefficient of `T(g)`
  at `u` is the coefficient at `u|(not J)` of `T` applied to the coefficient of `T(g)` at `u|J`.
* `Singularity.IsRingPBasis.valuation_coeff_taylorMap_le_filter`: Lemma H.
* `Singularity.IsRingPBasis.valuation_coeff_taylorMap_le_single`: Lemma H for a single index `j`,
  `|coeff_u T_f(g)| ≤ |coeff_(u_j e_j) T_f(g)|`.

## Proof

By iterativity, `coeff_b T(coeff_a T(g)) = binom(a + b, a) coeff_(a + b) T(g)`, with the binomial
coefficient taken index by index. For `a = u|J` and `b = u|(not J)` one of `a i`, `b i` is `0` at
every index `i`, so the binomial coefficient is `1` and `a + b = u`. The coefficient bound
`|coeff_b T_f(y)| ≤ |f(y)|` for an orthonormal `p`-basis, applied to `y = coeff_a T(g)`, gives
Lemma H.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

section LemmaH

variable {K E : Type*} [Field K] [Field E] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → K}

/-- The coefficient of `T(g)` at `u` is the coefficient at `u|(not J)` of `T` applied to the
coefficient of `T(g)` at `u|J`. -/
theorem IsRingPBasis.coeff_taylor_eq_coeff_taylor_coeff_filter (hx : IsRingPBasis p x)
    (J : ι → Prop) [DecidablePred J] (g : K) (u : ι →₀ ℕ) :
    coeff u (hx.taylor g) =
      coeff (u.filter fun i => ¬ J i) (hx.taylor (coeff (u.filter J) (hx.taylor g))) := by
  have hprod : (∏ i, (((u.filter J) i + (u.filter fun i => ¬ J i) i).choose
      ((u.filter J) i) : K)) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Finsupp.filter_apply, Finsupp.filter_apply]
    by_cases h : J i <;> simp [h]
  rw [hx.coeff_taylor_coeff_taylor, hprod, one_mul, Finsupp.filter_pos_add_filter_neg]

/-- Lemma H: for an orthonormal `p`-basis, deleting the exponents outside `J` does not decrease the
absolute value of a coefficient of the Taylor map followed by `f`. -/
theorem IsRingPBasis.valuation_coeff_taylorMap_le_filter (hx : IsRingPBasis p x) (f : K →+* E)
    {v : Valuation E ℝ≥0} (hτ : IsOrthonormalPBasis p (v.comap f) x) (J : ι → Prop)
    [DecidablePred J] (g : K) (u : ι →₀ ℕ) :
    v (coeff u (hx.taylorMap f g)) ≤ v (coeff (u.filter J) (hx.taylorMap f g)) := by
  have h := hx.valuation_coeff_taylorMap_le f hτ (coeff (u.filter J) (hx.taylor g))
    (u.filter fun i => ¬ J i)
  rwa [hx.coeff_taylorMap, ← hx.coeff_taylor_eq_coeff_taylor_coeff_filter J,
    ← hx.coeff_taylorMap f g u, ← hx.coeff_taylorMap f g (u.filter J)] at h

/-- Lemma H for a single index: the coefficient at `u` is at most the coefficient at `u_j e_j`. -/
theorem IsRingPBasis.valuation_coeff_taylorMap_le_single (hx : IsRingPBasis p x) (f : K →+* E)
    {v : Valuation E ℝ≥0} (hτ : IsOrthonormalPBasis p (v.comap f) x) (g : K) (u : ι →₀ ℕ)
    (j : ι) :
    v (coeff u (hx.taylorMap f g)) ≤ v (coeff (Finsupp.single j (u j)) (hx.taylorMap f g)) := by
  have hu : (u.filter fun i => i = j) = Finsupp.single j (u j) := by
    ext i
    rw [Finsupp.filter_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have h := hx.valuation_coeff_taylorMap_le_filter f hτ (fun i => i = j) g u
  rwa [hu] at h

end LemmaH

end Singularity

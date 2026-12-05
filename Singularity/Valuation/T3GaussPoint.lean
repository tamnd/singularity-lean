/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3OneVariableBound
import Singularity.Valuation.T3SplitCoordinate
import Singularity.Valuation.T3OrthogonalPerturb

/-!
# The Gauss function at a point

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box K3 of the proof tree, module 2 of the route C plan. It proves the facts on an element `z` at a positive distance from the algebraic closure of a field `k` that Theorem A of route C uses: Lemma 7.13.17 (the Gauss bound, [Tem3, Lemma 6.2.7]), Lemma 7.13.19 (density) and Lemma 7.13.20 (no `p`-th root nearby, [Tem3, Lemma 6.2.8]) of Volume 9 of the handbook, with the fact of Lemma 7.4.36 that Step 0 of the proof of Theorem 7.13.29 uses. In the route C report these are Lemmas 1.3 to 1.7.

The fields are subfields of one algebraically closed valued field `Ω` with values in `ℝ≥0`. The values are multiplicative: the condition `dist(z, k̃) ≥ ρ` of the handbook is `r ≤ v (z - c)` for each `c` algebraic over `k`, and the bound `ν(x ^ p - z) ≤ ρ` is `r ≤ v (x ^ p - z)`. The closure of `k(z)` is the set of the limits `IsLimit W (Subfield.closure (insert z k))` of `T3QuotedInputs`, for the valuation ring `W` of `Valued.v`.

## Main results

* `Singularity.T3GaussPoint.valuation_taylor_coeff_mul_le` and `valuation_hasseDeriv_mul_le`: Lemma 7.13.17, part 1, and Lemma 1.3 of the report. If `r ≤ v (z - c)` for each `c` algebraic over `k`, then each polynomial `f` over `k` has `v (f^[i](z)) r ^ i ≤ v (f(z))`. The case `i = 0` is an equality, so the Gauss function of `f` at `z` with the radius `r` is `v (f(z))`.
* `Singularity.T3GaussPoint.leadingCoeff_mul_pow_le_valuation_aeval` and `leadingCoeff_mul_pow_lt_valuation_aeval`: Lemma 7.13.17, part 2, which is [Tem3, Lemma 6.2.7], and Lemma 1.4 of the report. A polynomial `f` over `k` of degree `m` with the leading coefficient `b_m` has `v (b_m) r ^ m ≤ v (f(z))`. The inequality is strict if `m ≥ 1` and `r < v (z - c)` for each `c` algebraic over `k`.
* `Singularity.T3GaussPoint.isLimit_polynomial`: Lemma 7.13.19 and Lemma 1.5 of the report. If `z` is a split coordinate at the distance `r` (`T3SplitCoordinate.IsSplitAt`), then each element of the closure of `k(z)` is a limit of the values `f(z)` of polynomials `f` over `k`.
* `Singularity.T3GaussPoint.le_valuation_pow_sub` and `pow_ne_of_isLimit`: Lemma 7.13.20, which is [Tem3, Lemma 6.2.8], and Lemma 1.6 of the report. If `r ≤ v (z - c)` for each `c` algebraic over `k`, then `r ≤ v (x ^ p - z)` for each `x` in the closure of `k(z)`. If `r > 0`, then `z` has no `p`-th root in the closure of `k(z)`.
* `Singularity.T3GaussPoint.lt_valuation_sub_of_isAlgApprox` and `lt_valuation_sub_of_isOneDimTypeFour`: Lemma 1.7 of the report, the fact of Lemma 7.4.36 that Step 0 of the proof of Theorem 7.13.29 uses. Let `K` be one-dimensional of type 4 over `k`, or more generally algebraically approximated over `k` (`T3QuotedInputs.IsAlgApprox`). If `x ∈ K` and `0 < r ≤ v (x - c)` for each `c` algebraic over `k`, then `r < v (x - c)` for each such `c`. So no algebraic element attains the distance.

## The proof

For Lemma 7.13.17, part 1, write `f = b_m ∏ (X - a)` over the roots `a` of `f` in `Ω`. Each root is algebraic over `k`, so `r ≤ v (z - a)`. Then `T3OneVariableBound.valuation_coeff_taylor_mul_le` gives the bound on the coefficients of `f (X + z)`. The coefficient of `X ^ i` is the Hasse derivative `f^[i](z)` (`Polynomial.taylor_coeff`). Part 2 with `≤` is part 1 for the leading coefficient, because `f (X + z)` and `f` have the same degree and the same leading coefficient. For the strict form, `v (f(z)) = v (b_m) ∏ v (z - a)`, and each of the `m ≥ 1` factors is larger than `r`.

Lemma 7.13.19 is Proposition 7.4.40, part 3 (`T3SplitCoordinate.IsSplitAt.exists_aeval_lt_of_mem_closure`), written with limits.

For Lemma 7.13.20, let `x = P(z) / Q(z)` with `P, Q` over `k`, and put `F = P ^ p - X Q ^ p`. In characteristic `p` the derivative of `P ^ p` is `0`, so the derivative of `F` is `-Q ^ p`, and `F'(z) = -Q(z) ^ p`. Part 1 of Lemma 7.13.17 with `i = 1` gives `v (Q(z)) ^ p r ≤ v (F(z)) = v (Q(z)) ^ p v (x ^ p - z)`. If `Q(z) = 0`, then `x = 0` and `v (x ^ p - z) = v (z - 0) ≥ r`. For `x` in the closure, take `y ∈ k(z)` with `v (y - x) < min 1 (r / 2)`. In characteristic `p` we have `y ^ p - x ^ p = (y - x) ^ p`, so `v (y ^ p - x ^ p) < r`, and `v (x ^ p - z) < r` would give `v (y ^ p - z) < r`.

Lemma 1.7 is `T3SplitCoordinate.valuation_sub_ne_of_isAlgApprox` (Lemma 7.4.36, Steps 2 to 4).

## The scope

* Lemma 7.13.17 is stated for polynomials over `k`, and not for polynomials over the algebraic closure `k̃` of `k`. Lemmas 7.13.20 and 7.13.24 use it only for polynomials over `k`. For a polynomial over `Ω` whose roots are algebraic over `k`, the bound is `T3OneVariableBound.valuation_coeff_taylor_mul_le`.
* The Gauss function `w_{z,ρ}` of Definition 7.13.16 is not defined in this file. Its value at `f` is the minimum of the values `v (f^[i](z)) r ^ i`, and part 1 says that this minimum is `v (f(z))`. The weighted form is `T3OneVariableBound.IsWeightedBounded` (`isWeightedBounded_taylor_map`).
* Lemma 7.13.19 also says that `z` is transcendental over `k`. This is `T3SplitCoordinate.IsSplitAt.transcendental`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.13: Definition 7.13.16, Lemma 7.13.17, Lemma 7.13.19, Lemma 7.13.20 and Step 0 of the proof of Theorem 7.13.29.
* The handbook, Volume 9, Section 7.4: Lemma 7.4.36 and Proposition 7.4.40, part 3.
* The route C report, Part 1, Section 2.2: Lemmas 1.3 to 1.7.
* [Tem3] M. Temkin, Stable modification of relative curves, J. Algebraic Geom. 19 (2010), arXiv:0707.3953, Section 6.2: Lemmas 6.2.7 and 6.2.8.
-/

open scoped NNReal Polynomial

open Polynomial IntermediateField

namespace Singularity

namespace T3GaussPoint

open T3QuotedInputs T3SplitCoordinate

/-! ### The Gauss bound -/

section Gauss

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] {k : Subfield Ω} {z : Ω} {r : ℝ≥0}

omit [Valued Ω ℝ≥0] in
/-- **The roots of a polynomial over `k` are algebraic over `k`.** -/
theorem isAlgebraic_of_mem_roots_map (f : k[X]) {a : Ω} (ha : a ∈ (f.map (algebraMap k Ω)).roots) :
    IsAlgebraic k a := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero, roots_zero] at ha
    exact Multiset.notMem_zero a ha
  refine ⟨f, hf, ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]
  exact (mem_roots'.1 ha).2.eq_zero

/-- **A strict bound for a product.** If `s` is not empty and each element of `s` is larger than `r`, then `r ^ card s < ∏ s`. -/
theorem pow_card_lt_prod {r : ℝ≥0} :
    ∀ s : Multiset ℝ≥0, s ≠ 0 → (∀ x ∈ s, r < x) → r ^ Multiset.card s < s.prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty => exact fun h => absurd rfl h
  | cons a s ih =>
    intro _ h
    rw [Multiset.card_cons, Multiset.prod_cons, pow_succ, mul_comm]
    rcases eq_or_ne s 0 with rfl | hs
    · simpa using h a (Multiset.mem_cons_self a 0)
    · exact mul_lt_mul'' (h a (Multiset.mem_cons_self a s))
        (ih hs fun x hx => h x (Multiset.mem_cons_of_mem hx)) zero_le zero_le

variable [IsAlgClosed Ω]

/-- **The Gauss bound, in the weighted form** (Volume 9, Lemma 7.13.17, part 1, of the handbook, and Lemma 1.3 of the route C report). Let `r ≤ v (z - c)` for each `c` algebraic over `k`. For a polynomial `f` over `k`, the polynomial `f (X + z)` satisfies the weighted condition of `T3OneVariableBound`: `v (coeff i) r ^ i ≤ v (coeff 0)` for each `i`. -/
theorem isWeightedBounded_taylor_map (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c))
    (f : k[X]) :
    T3OneVariableBound.IsWeightedBounded Valued.v r (taylor z (f.map (algebraMap k Ω))) :=
  T3OneVariableBound.isWeightedBounded_taylor fun a ha => hr a (isAlgebraic_of_mem_roots_map f ha)

/-- **The Gauss bound** (Volume 9, Lemma 7.13.17, part 1, of the handbook, and Lemma 1.3 of the route C report). Let `r ≤ v (z - c)` for each `c` algebraic over `k`. Then each polynomial `f` over `k` has `v (coeff i) r ^ i ≤ v (f(z))` for the coefficients of `f (X + z)`. In additive notation, the coefficient of `(X - z) ^ i` in `f` has `ν(f^[i](z)) + i ρ ≥ ν(f(z))`. -/
theorem valuation_taylor_coeff_mul_le (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c))
    (f : k[X]) (i : ℕ) :
    Valued.v ((taylor z (f.map (algebraMap k Ω))).coeff i) * r ^ i ≤ Valued.v (aeval z f) := by
  rw [aeval_def, eval₂_eq_eval_map]
  exact T3OneVariableBound.valuation_coeff_taylor_mul_le
    (fun a ha => hr a (isAlgebraic_of_mem_roots_map f ha)) i

/-- **The Gauss bound for the Hasse derivatives** (Volume 9, Lemma 7.13.17, part 1, of the handbook). Let `r ≤ v (z - c)` for each `c` algebraic over `k`. Then each polynomial `f` over `k` has `v (f^[i](z)) r ^ i ≤ v (f(z))`. -/
theorem valuation_hasseDeriv_mul_le (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c))
    (f : k[X]) (i : ℕ) :
    Valued.v ((hasseDeriv i (f.map (algebraMap k Ω))).eval z) * r ^ i ≤ Valued.v (aeval z f) := by
  rw [← taylor_coeff]
  exact valuation_taylor_coeff_mul_le hr f i

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] in
/-- **The leading coefficient of `f (X + z)`.** It is the leading coefficient of `f`, at the index `deg f`. -/
theorem taylor_coeff_natDegree_map (f : k[X]) :
    (taylor z (f.map (algebraMap k Ω))).coeff f.natDegree = (f.leadingCoeff : Ω) := by
  rw [← natDegree_map (algebraMap k Ω) (p := f), ← natDegree_taylor _ z, coeff_natDegree,
    leadingCoeff_taylor, leadingCoeff_map]
  rfl

/-- **The leading coefficient bound** (Volume 9, Lemma 7.13.17, part 2, of the handbook, which is [Tem3, Lemma 6.2.7], and Lemma 1.4 of the route C report). Let `r ≤ v (z - c)` for each `c` algebraic over `k`. Then a polynomial `f` over `k` of degree `m` with the leading coefficient `b_m` has `v (b_m) r ^ m ≤ v (f(z))`. In additive notation, `ν(f(z)) ≤ ν(b_m) + m ρ`. -/
theorem leadingCoeff_mul_pow_le_valuation_aeval
    (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c)) (f : k[X]) :
    Valued.v (f.leadingCoeff : Ω) * r ^ f.natDegree ≤ Valued.v (aeval z f) := by
  have h := valuation_taylor_coeff_mul_le hr f f.natDegree
  rwa [taylor_coeff_natDegree_map] at h

/-- **The value at `z` as a product over the roots.** For a polynomial `f` over `k`, the value `v (f(z))` is `v (b_m)` times the product of the values `v (z - a)` over the roots `a` of `f` in `Ω`. -/
theorem valuation_aeval_eq_prod (f : k[X]) :
    Valued.v (aeval z f) = Valued.v (f.leadingCoeff : Ω) *
      ((f.map (algebraMap k Ω)).roots.map fun a => Valued.v (z - a)).prod := by
  set g := f.map (algebraMap k Ω) with hg
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := g)
    IsAlgClosed.card_roots_eq_natDegree
  have hev : aeval z f = (f.leadingCoeff : Ω) * (g.roots.map fun a => z - a).prod := by
    rw [aeval_def, eval₂_eq_eval_map, ← hg]
    conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, hg, leadingCoeff_map]
    congr 2
    exact Multiset.map_congr rfl fun a _ => by simp
  rw [hev, map_mul, map_multiset_prod, Multiset.map_map]
  rfl

/-- **The strict leading coefficient bound** (Volume 9, Lemma 7.13.17, part 2, of the handbook, the strict case of [Tem3, Lemma 6.2.7], and Lemma 1.4 of the route C report). Let `r < v (z - c)` for each `c` algebraic over `k`, so the distance from `z` to `k̃` is at least `r` and no algebraic element attains `r`. Then a polynomial `f` over `k` of degree `m ≥ 1` with the leading coefficient `b_m` has `v (b_m) r ^ m < v (f(z))`. -/
theorem leadingCoeff_mul_pow_lt_valuation_aeval
    (hr : ∀ c : Ω, IsAlgebraic k c → r < Valued.v (z - c)) (f : k[X]) (hf : f.natDegree ≠ 0) :
    Valued.v (f.leadingCoeff : Ω) * r ^ f.natDegree < Valued.v (aeval z f) := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hf natDegree_zero
  have hlc : (f.leadingCoeff : Ω) ≠ 0 := by
    intro h
    exact leadingCoeff_ne_zero.2 hf0 (Subtype.ext h)
  have hcard : Multiset.card (f.map (algebraMap k Ω)).roots = f.natDegree := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map]
  rw [valuation_aeval_eq_prod]
  refine mul_lt_mul_of_pos_left ?_ (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hlc))
  have hs : ((f.map (algebraMap k Ω)).roots.map fun a => Valued.v (z - a)) ≠ 0 := by
    intro h
    have := congrArg Multiset.card h
    rw [Multiset.card_map, hcard, Multiset.card_zero] at this
    exact hf this
  have h := pow_card_lt_prod _ hs fun x hx => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
    exact hr a (isAlgebraic_of_mem_roots_map f ha)
  rwa [Multiset.card_map, hcard] at h

end Gauss

/-! ### Density -/

section Density

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω]
  [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial] {k : Subfield Ω} {z : Ω} {r : ℝ≥0}

/-- **Density** (Volume 9, Lemma 7.13.19 of the handbook, and Lemma 1.5 of the route C report). Let `z` be a split coordinate over `k` at the distance `r` (`T3SplitCoordinate.IsSplitAt`): `r > 0`, `r < v (z - c)` for each `c` algebraic over `k`, and for each `ε > r` some `c ∈ k` has `v (z - c) < ε`. In additive notation, `ρ = dist(z, k) = dist(z, k̃)` is a real number that no `c ∈ k̃` attains. Then each element `y` of the closure of `k(z)` is a limit of the values `f(z)` of the polynomials `f` over `k`. So `k[z]` is dense in the closure of `k(z)`. -/
theorem isLimit_polynomial (hz : IsSplitAt k z r) {y : Ω}
    (hy : IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) y) :
    IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Set.range fun f : k[X] => aeval z f) y := by
  rw [T3BaseChangeHR.isLimit_iff_mem_closure, ← T3OrthogonalPerturb.coe_adjoin_simple] at hy
  rw [T3BaseChangeHR.isLimit_iff_mem_closure, T3PDegreeAtMostM.mem_closure_iff_valuation]
  intro ε hε
  obtain ⟨f, hf⟩ := hz.exists_aeval_lt_of_mem_closure hy hε
  exact ⟨aeval z f, ⟨f, rfl⟩, hf⟩

end Density

/-! ### No `p`-th root nearby -/

section PthRoot

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] (p : ℕ) [hp : Fact p.Prime]
  [CharP Ω p] {k : Subfield Ω} {z : Ω} {r : ℝ≥0}

omit [Valued Ω ℝ≥0] [IsAlgClosed Ω] hp in
/-- **The derivative of `P ^ p - X Q ^ p`.** In characteristic `p` the derivative of a `p`-th power is `0`, so the derivative of `P ^ p - X Q ^ p` at `z` is `-Q(z) ^ p`. -/
theorem taylor_coeff_one_pow_sub (P Q : k[X]) :
    (taylor z ((P ^ p - X * Q ^ p).map (algebraMap k Ω))).coeff 1 = -(aeval z Q) ^ p := by
  rw [taylor_coeff_one, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_pow, Polynomial.map_X, derivative_sub, derivative_mul, derivative_X,
    derivative_pow, derivative_pow, CharP.cast_eq_zero, C_0]
  simp [eval_map_algebraMap]

/-- **No `p`-th root nearby, in `k(z)`** (Volume 9, Lemma 7.13.20 of the handbook, the first case of its proof). Let `r ≤ v (z - c)` for each `c` algebraic over `k`. Then `r ≤ v (x ^ p - z)` for each `x` in the field `k(z)`. -/
theorem le_valuation_pow_sub_of_mem (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c)) {x : Ω}
    (hx : x ∈ Subfield.closure (insert z (k : Set Ω))) : r ≤ Valued.v (x ^ p - z) := by
  rw [← SetLike.mem_coe, ← T3OrthogonalPerturb.coe_adjoin_simple, SetLike.mem_coe] at hx
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k x).1 hx
  by_cases hQ : aeval z Q = 0
  · rw [hQ, div_zero, zero_pow hp.out.ne_zero, zero_sub, Valuation.map_neg]
    simpa using hr 0 isAlgebraic_zero
  have h1 := valuation_taylor_coeff_mul_le hr (P ^ p - X * Q ^ p) 1
  rw [taylor_coeff_one_pow_sub, Valuation.map_neg, pow_one] at h1
  have hev : aeval z (P ^ p - X * Q ^ p) =
      (aeval z Q) ^ p * ((aeval z P / aeval z Q) ^ p - z) := by
    rw [map_sub, map_mul, map_pow, map_pow, aeval_X, div_pow]
    field_simp
  rw [hev, map_mul] at h1
  have hpos : 0 < Valued.v (aeval z Q ^ p) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hQ))
  exact le_of_mul_le_mul_left h1 hpos

variable [(Valued.v : Valuation Ω ℝ≥0).IsNontrivial]

/-- **No `p`-th root nearby** (Volume 9, Lemma 7.13.20 of the handbook, which is [Tem3, Lemma 6.2.8] with a bound, and Lemma 1.6 of the route C report). Let `r ≤ v (z - c)` for each `c` algebraic over `k`. Then `r ≤ v (x ^ p - z)` for each `x` in the closure of `k(z)`. In additive notation, `ν(x ^ p - z) ≤ ρ = dist(z, k̃)`. -/
theorem le_valuation_pow_sub (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c)) {x : Ω}
    (hx : IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) x) : r ≤ Valued.v (x ^ p - z) := by
  by_contra hlt
  rw [not_le] at hlt
  have hr0 : 0 < r := lt_of_le_of_lt zero_le hlt
  set ε : ℝ≥0 := min 1 (r / 2) with hεdef
  have hε : 0 < ε := lt_min one_pos (half_pos hr0)
  have hεr : ε ^ p < r :=
    (pow_le_of_le_one zero_le (min_le_left _ _) hp.out.ne_zero).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self_iff.2 hr0))
  rw [T3BaseChangeHR.isLimit_iff_mem_closure, T3PDegreeAtMostM.mem_closure_iff_valuation] at hx
  obtain ⟨y, hy, hxy⟩ := hx ε hε
  have h1 := le_valuation_pow_sub_of_mem p hr hy
  have h2 : Valued.v (y ^ p - x ^ p) < r := by
    rw [← sub_pow_char, map_pow, Valuation.map_sub_swap]
    exact (pow_le_pow_left₀ zero_le hxy.le p).trans_lt hεr
  have h3 : Valued.v (y ^ p - z) < r := by
    rw [show y ^ p - z = (y ^ p - x ^ p) + (x ^ p - z) by ring]
    exact Valuation.map_add_lt _ h2 hlt
  exact absurd h1 (not_le.2 h3)

/-- **No `p`-th root** (Volume 9, Lemma 7.13.20 of the handbook, the last claim, which is [Tem3, Lemma 6.2.8]). Let `0 < r ≤ v (z - c)` for each `c` algebraic over `k`. Then no element `x` of the closure of `k(z)` has `x ^ p = z`. -/
theorem pow_ne_of_isLimit (hr0 : 0 < r) (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (z - c))
    {x : Ω} (hx : IsLimit (Valued.v : Valuation Ω ℝ≥0).valuationSubring
      (Subfield.closure (insert z (k : Set Ω))) x) : x ^ p ≠ z := fun h => by
  have := le_valuation_pow_sub p hr hx
  rw [h, sub_self, map_zero] at this
  exact absurd this (not_le.2 hr0)

end PthRoot

/-! ### Distances in a field of type 4 -/

section TypeFour

variable {Ω : Type*} [Field Ω] [Valued Ω ℝ≥0] [IsAlgClosed Ω] {k K : Subfield Ω} {x : Ω}
  {r : ℝ≥0}

/-- **The distance is not attained** (Lemma 1.7 of the route C report, the fact of Volume 9, Lemma 7.4.36 of the handbook that Step 0 of the proof of Theorem 7.13.29 uses). Let `K ⊇ k` be algebraically approximated over `k` (`T3QuotedInputs.IsAlgApprox`, the condition `E = F = 0` of a field of type 4). Let `x ∈ K` with `0 < r ≤ v (x - c)` for each `c` algebraic over `k`. Then `r < v (x - c)` for each `c` algebraic over `k`. In additive notation, no `c ∈ k̃` attains `dist(x, k̃)`. -/
theorem lt_valuation_sub_of_isAlgApprox
    (happrox : IsAlgApprox (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K) (hkK : k ≤ K)
    (hx : x ∈ K) (hr0 : 0 < r) (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (x - c)) {c : Ω}
    (hc : IsAlgebraic k c) : r < Valued.v (x - c) :=
  lt_of_le_of_ne (hr c hc) (valuation_sub_ne_of_isAlgApprox happrox hkK hx hr0 hr hc).symm

/-- **The distance is not attained in a field of type 4** (Lemma 1.7 of the route C report, the fact of Volume 9, Lemma 7.4.36 of the handbook that Step 0 of the proof of Theorem 7.13.29 uses). Let `K` be one-dimensional of type 4 over `k` (`T3QuotedInputs.IsOneDimTypeFour`). Let `x ∈ K` with `0 < r ≤ v (x - c)` for each `c` algebraic over `k`. Then `r < v (x - c)` for each `c` algebraic over `k`. -/
theorem lt_valuation_sub_of_isOneDimTypeFour
    (hT : IsOneDimTypeFour (Valued.v : Valuation Ω ℝ≥0).valuationSubring k K) (hx : x ∈ K)
    (hr0 : 0 < r) (hr : ∀ c : Ω, IsAlgebraic k c → r ≤ Valued.v (x - c)) {c : Ω}
    (hc : IsAlgebraic k c) : r < Valued.v (x - c) :=
  lt_valuation_sub_of_isAlgApprox hT.approx hT.le hx hr0 hr hc

end TypeFour

end T3GaussPoint

end Singularity

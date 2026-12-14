/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T9Rules

/-!
# Steps 3 to 5 of the proof of Theorem 3.58.7

This file is part of the Lean work on Target T9 (milestone S13, issue #677). It proves boxes E3 to E5 of the proof tree of Theorem 3.58.7 of the handbook (Volume 9, Section 3.58): Steps 3, 4 and 5 of the proof, for a fixed center `c₀`, a fixed scale `μ` and a fixed pair of states.

Let `k ⊆ E ⊆ F` be fields, let `W` be a valuation subring of `F`, and let `φ = algebraMap E F`. Let `Z` be a finite set of polynomials over `E`, let `c₀, μ ∈ E`, and let `t, t' ∈ F`. The set `Σ_E` of Step 1 is the set of the nonzero elements `g^[i](c₀) μ^i` with `g ∈ Z` and `0 ≤ i ≤ deg g` (`Singularity.T9Steps.taylorCoeffs`). Let `(R, D)` be a state of `E` for `W.comap φ` in which the elements of `Σ_E` are monomials and `Σ_E` is totally ordered by divisibility. Let `(R', D')` be a state of `F` such that `R` maps into `R'`, `t' ∈ R'` and `D` maps into `D'`. This is the state of Lemma 3.45.17 for `s = 1`, with `D' = D ∪ {t'}`.

## Main results

* `Singularity.T9Steps.div_mem_of_taylor` (Step 3): if `g(t) = Σ_i φ(g^[i](c₀) μ^i) t'^i`, `g(c₀) ≠ 0` and `v(φ(g^[i](c₀) μ^i)) ≤ v(φ(g(c₀)))` for each `i`, then `g(t) / φ(g(c₀)) ∈ R'`.
* `Singularity.T9Steps.inv_div_mem_of_taylor` (Step 3, the unit): if also `v(φ(g(c₀))) = v(g(t))`, then the inverse of `g(t) / φ(g(c₀))` lies in `R'`. So `g(t)` is `φ(g(c₀))` times a unit of `R'`.
* `Singularity.T9Steps.isMonomial_and_isTotallyOrdered` (Steps 4 and 5): if each element of a finite set `S` of `F` is a quotient `a(t) / b(t)` with `a`, `b` and the products `a b'` in `Z`, and each `g ∈ Z` has the properties of Step 3, then each element of `S` is a monomial of `(R', D')`, and `S` is totally ordered by divisibility in `R'`.

## The proof

Step 3. Put `a = g(c₀)` and `b_i = g^[i](c₀) μ^i`. Then `b_0 = a`. If `b_i ≠ 0`, then `a` and `b_i` lie in `Σ_E`, so they are comparable for divisibility in `R`. Rule (C) and `v(b_i) ≤ v(a)` give `b_i / a ∈ R`. So `g(t) / φ(a) = Σ_i φ(b_i / a) t'^i` lies in `R'`. It has the value `1`, so rule (U) gives its inverse in `R'`.

Step 4. For `g, g' ∈ Z` the elements `g(c₀)` and `g'(c₀)` are comparable in `R`, so their images are comparable in `R'`. By Step 3 the elements `g(t)` and `g'(t)` are comparable in `R'`.

Step 5. Let `s = a(t) / b(t)` and `s' = a'(t) / b'(t)`. Then `s / s' = (a b')(t) / (a' b)(t)`, and Step 4 for `a b'` and `a' b` gives that `s` and `s'` are comparable. The element `g(t)` is `φ(g(c₀))` times a unit of `R'`, and `g(c₀)` is a monomial of `(R, D)`. Rule (D), and the fact that `D` maps into `D'`, make `g(t)` a monomial of `(R', D')`. So `s` is a quotient of two monomials of `(R', D')`.

The handbook compares the values of `s` and `s'` in Step 5 and then uses rule (C). The proof here does not need the values: comparability in `R` of the constant terms already gives comparability of `s` and `s'` in `R'`, in one of the two directions.

The inclusion `A₀ ⊆ R'` for a given state `(A₀, D₀)` of `F` is not proved here. It is `Singularity.T2Transfer.hasPropertyM_of_forall_finset`, applied in `T9Assembly.lean`.

## References

* The handbook, Volume 9, Section 3.58 (Theorem 3.58.7, Steps 3 to 5), Lemma 3.45.17, and Definition 3.45.2 with the rules (U), (C) and (D).
-/

open Polynomial

namespace Singularity

namespace T9Steps

open T9Rules

open Classical in
/-- **The set `Σ_E` of Step 1.** The nonzero elements `g^[i](c₀) μ^i` with `g ∈ Z` and `0 ≤ i ≤ deg g`. Here `g^[i]` is the `i`-th Hasse derivative of `g`. For `i = 0` the element is `g(c₀)`. -/
noncomputable def taylorCoeffs {E : Type*} [Field E] (Z : Finset E[X]) (c₀ μ : E) : Finset E :=
  {x ∈ Z.biUnion fun g => (Finset.range (g.natDegree + 1)).image fun i =>
    (hasseDeriv i g).eval c₀ * μ ^ i | x ≠ 0}

section TaylorCoeffs

open Classical

variable {E : Type*} [Field E]

/-- The elements of `Σ_E` are not zero. -/
theorem ne_zero_of_mem_taylorCoeffs {Z : Finset E[X]} {c₀ μ x : E} (hx : x ∈ taylorCoeffs Z c₀ μ) :
    x ≠ 0 :=
  (Finset.mem_filter.mp hx).2

/-- A nonzero coefficient `g^[i](c₀) μ^i` with `g ∈ Z` and `i ≤ deg g` lies in `Σ_E`. -/
theorem mem_taylorCoeffs {Z : Finset E[X]} {c₀ μ : E} {g : E[X]} (hg : g ∈ Z) {i : ℕ}
    (hi : i ∈ Finset.range (g.natDegree + 1)) (h0 : (hasseDeriv i g).eval c₀ * μ ^ i ≠ 0) :
    (hasseDeriv i g).eval c₀ * μ ^ i ∈ taylorCoeffs Z c₀ μ :=
  Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩, h0⟩

/-- For `g ∈ Z` with `g(c₀) ≠ 0`, the constant term `g(c₀)` lies in `Σ_E`. -/
theorem eval_mem_taylorCoeffs {Z : Finset E[X]} {c₀ μ : E} {g : E[X]} (hg : g ∈ Z)
    (h0 : g.eval c₀ ≠ 0) : g.eval c₀ ∈ taylorCoeffs Z c₀ μ := by
  have h := mem_taylorCoeffs (μ := μ) hg (i := 0) (Finset.mem_range.mpr (Nat.succ_pos _))
    (by rwa [hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one])
  rwa [hasseDeriv_zero, LinearMap.id_apply, pow_zero, mul_one] at h

end TaylorCoeffs

variable {k E F : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] [Algebra E F]
  {W : ValuationSubring F} {R : Subalgebra k E} {D : Finset R} {R' : Subalgebra k F}
  {D' : Finset R'}

/-! ### Step 3 -/

section Step3

omit [Algebra k F] in
/-- **Rule (C) in the state of `E`.** Let `a, b ∈ E` be nonzero and comparable for divisibility in the ring `R` of a state of `E` for `W.comap φ`, with `v(φ(b)) ≤ v(φ(a))`. Then `b / a ∈ R`. -/
theorem div_mem_of_valuation_le (hE : IsState (W.comap (algebraMap E F)) R D) {a b : E}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : W.valuation (algebraMap E F b) ≤ W.valuation (algebraMap E F a))
    (hc : DividesIn R a b ∨ DividesIn R b a) : b / a ∈ R := by
  refine isState_dividesIn_of_div_mem hE ha hb ?_ hc
  rw [ValuationSubring.mem_comap, map_div₀, ← W.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ hab zero_le

/-- **Step 3, the membership.** Let `t, t' ∈ F` and `g ∈ Z` with `g(t) = Σ_i φ(g^[i](c₀) μ^i) t'^i`, `g(c₀) ≠ 0` and `v(φ(g^[i](c₀) μ^i)) ≤ v(φ(g(c₀)))` for each nonzero term. Let `Σ_E` be totally ordered by divisibility in `R`, let `R` map into `R'`, and let `t' ∈ R'`. Then `g(t) / φ(g(c₀)) ∈ R'`. -/
theorem div_mem_of_taylor (hE : IsState (W.comap (algebraMap E F)) R D)
    (hR : ∀ a ∈ R, algebraMap E F a ∈ R') {t t' : F} (ht' : t' ∈ R') {Z : Finset E[X]}
    {c₀ μ : E} (hord : IsTotallyOrderedByDivisibility R (taylorCoeffs Z c₀ μ)) {g : E[X]}
    (hg : g ∈ Z)
    (hexp : aeval t g = ∑ i ∈ Finset.range (g.natDegree + 1),
      algebraMap E F ((hasseDeriv i g).eval c₀ * μ ^ i) * t' ^ i)
    (ha : g.eval c₀ ≠ 0)
    (hle : ∀ i ∈ Finset.range (g.natDegree + 1), (hasseDeriv i g).eval c₀ * μ ^ i ≠ 0 →
      W.valuation (algebraMap E F ((hasseDeriv i g).eval c₀ * μ ^ i)) ≤
        W.valuation (algebraMap E F (g.eval c₀))) :
    aeval t g / algebraMap E F (g.eval c₀) ∈ R' := by
  rw [hexp, Finset.sum_div]
  refine sum_mem fun i hi => ?_
  set b := (hasseDeriv i g).eval c₀ * μ ^ i
  have hb : b / g.eval c₀ ∈ R := by
    rcases eq_or_ne b 0 with hb0 | hb0
    · rw [hb0, zero_div]
      exact zero_mem R
    · exact div_mem_of_valuation_le hE ha hb0 (hle i hi hb0)
        (hord _ (eval_mem_taylorCoeffs hg ha) _ (mem_taylorCoeffs hg hi hb0))
  rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, ← map_div₀]
  exact mul_mem (hR _ hb) (pow_mem ht' i)

omit [Algebra k E] in
/-- **Step 3, the unit.** If moreover `v(φ(g(c₀))) = v(g(t))`, then the inverse of `g(t) / φ(g(c₀))` lies in `R'`. This is rule (U) in the state `(R', D')`. -/
theorem inv_div_mem_of_taylor (hF : IsState W R' D') {t : F} {g : E[X]} {c₀ : E}
    (ha : g.eval c₀ ≠ 0) (hmem : aeval t g / algebraMap E F (g.eval c₀) ∈ R')
    (hval : W.valuation (algebraMap E F (g.eval c₀)) = W.valuation (aeval t g)) :
    (aeval t g / algebraMap E F (g.eval c₀))⁻¹ ∈ R' := by
  refine inv_mem_of_mem_of_valuation_eq_one hF hmem ?_
  have ha' : W.valuation (algebraMap E F (g.eval c₀)) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero]
    exact ha
  rw [map_div₀, hval.symm, div_self ha']

end Step3

/-! ### Steps 4 and 5 -/

section Step5

variable {t : F} {Z : Finset E[X]} {c₀ : E}

/-- **The data of Step 3 for a set `Z`.** For each `g ∈ Z`: `g(c₀) ≠ 0`, `g(t) ≠ 0`, and `g(t) / φ(g(c₀))` and its inverse lie in `R'`. -/
def IsUnitFactor (R' : Subalgebra k F) (t : F) (Z : Finset E[X]) (c₀ : E) : Prop :=
  ∀ g ∈ Z, g.eval c₀ ≠ 0 ∧ aeval t g ≠ 0 ∧ aeval t g / algebraMap E F (g.eval c₀) ∈ R' ∧
    (aeval t g / algebraMap E F (g.eval c₀))⁻¹ ∈ R'

/-- **Each `g(t)` is a monomial** (the end of Step 3). Let `g ∈ Z`, let `g(c₀)` be a monomial of `(R, D)`, let `R` map into `R'`, and let `D` map into `D'`. Then `g(t)` is a monomial of `(R', D')`. -/
theorem isMonomial_aeval (hF : IsState W R' D') (hR : ∀ a ∈ R, algebraMap E F a ∈ R')
    (hD : ∀ x ∈ D, ∃ y ∈ D', (y : F) = algebraMap E F x)
    (hU : IsUnitFactor R' t Z c₀) {g : E[X]} (hg : g ∈ Z)
    (hmono : IsMonomial R D (g.eval c₀)) : IsMonomial R' D' (aeval t g) := by
  obtain ⟨ha, -, hmem, hinv⟩ := hU g hg
  have hD' : ∀ y ∈ D', (y : F) ≠ 0 := fun y hy => hF.ne_zero hy
  have hDm : ∀ x ∈ D, IsMonomial R' D' (algebraMap E F x) := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := hD x hx
    rw [← hyx]
    exact isMonomial_of_mem hy
  have h1 : IsMonomial R' D' (algebraMap E F (g.eval c₀)) := hmono.map hR hD' hDm
  have h2 : IsMonomial R' D' (aeval t g / algebraMap E F (g.eval c₀)) :=
    isMonomial_of_inv_mem hmem hinv
      (div_ne_zero (hU g hg).2.1 ((_root_.map_ne_zero _).mpr ha))
  have heq : aeval t g = algebraMap E F (g.eval c₀) * (aeval t g / algebraMap E F (g.eval c₀)) :=
    (mul_div_cancel₀ _ ((_root_.map_ne_zero _).mpr ha)).symm
  rw [heq]
  exact h1.mul hD' h2

/-- **Step 4: the comparison.** Let `g, g' ∈ Z`, let `R` map into `R'`, and let `g'(c₀)` divide `g(c₀)` in `R`. Then `g'(t)` divides `g(t)` in `R'`. -/
theorem dividesIn_aeval (hR : ∀ a ∈ R, algebraMap E F a ∈ R') (hU : IsUnitFactor R' t Z c₀)
    {g g' : E[X]} (hg : g ∈ Z) (hg' : g' ∈ Z) (h : DividesIn R (g'.eval c₀) (g.eval c₀)) :
    DividesIn R' (aeval t g') (aeval t g) := by
  obtain ⟨ha, -, hmem, -⟩ := hU g hg
  obtain ⟨ha', hg'0, -, hinv'⟩ := hU g' hg'
  have hφ : algebraMap E F (g.eval c₀ / g'.eval c₀) ∈ R' := hR _ h
  show aeval t g / aeval t g' ∈ R'
  have hφa : algebraMap E F (g.eval c₀) ≠ 0 := (_root_.map_ne_zero _).mpr ha
  have hφa' : algebraMap E F (g'.eval c₀) ≠ 0 := (_root_.map_ne_zero _).mpr ha'
  have heq : aeval t g / aeval t g' = algebraMap E F (g.eval c₀ / g'.eval c₀) *
      (aeval t g / algebraMap E F (g.eval c₀)) *
        (aeval t g' / algebraMap E F (g'.eval c₀))⁻¹ := by
    rw [map_div₀]
    field_simp
  rw [heq]
  exact mul_mem (mul_mem hφ hmem) hinv'

/-- **Steps 4 and 5: monomials and the total order.** Let `S` be a finite set of elements of `F`. Let each `s ∈ S` be `a_s(t) / b_s(t)` with `a_s, b_s ∈ Z`, and let `a_s b_{s'} ∈ Z` for `s, s' ∈ S`. Let each `g ∈ Z` have the data of Step 3, and let the constant terms `g(c₀)` with `g ∈ Z` be monomials of `(R, D)` that are totally ordered by divisibility in `R`. Then each element of `S` is a monomial of `(R', D')`, and `S` is totally ordered by divisibility in `R'`. -/
theorem isMonomial_and_isTotallyOrdered (hF : IsState W R' D')
    (hR : ∀ a ∈ R, algebraMap E F a ∈ R')
    (hD : ∀ x ∈ D, ∃ y ∈ D', (y : F) = algebraMap E F x)
    (hU : IsUnitFactor R' t Z c₀) (hmono : ∀ g ∈ Z, IsMonomial R D (g.eval c₀))
    (hcomp : ∀ g ∈ Z, ∀ g' ∈ Z,
      DividesIn R (g.eval c₀) (g'.eval c₀) ∨ DividesIn R (g'.eval c₀) (g.eval c₀))
    {S : Finset F} (num den : F → E[X]) (hS : ∀ s ∈ S, s = aeval t (num s) / aeval t (den s))
    (hnum : ∀ s ∈ S, num s ∈ Z) (hden : ∀ s ∈ S, den s ∈ Z)
    (hprod : ∀ s ∈ S, ∀ s' ∈ S, num s * den s' ∈ Z) :
    (∀ s ∈ S, IsMonomial R' D' s) ∧ IsTotallyOrderedByDivisibility R' S := by
  have hD' : ∀ y ∈ D', (y : F) ≠ 0 := fun y hy => hF.ne_zero hy
  refine ⟨fun s hs => ?_, fun s hs s' hs' => ?_⟩
  · rw [hS s hs]
    exact (isMonomial_aeval hF hR hD hU (hnum s hs) (hmono _ (hnum s hs))).div hD'
      (isMonomial_aeval hF hR hD hU (hden s hs) (hmono _ (hden s hs)))
  · have hquot : ∀ x ∈ S, ∀ y ∈ S, y / x =
        aeval t (num y * den x) / aeval t (num x * den y) := by
      intro x hx y hy
      calc y / x = aeval t (num y) / aeval t (den y) / (aeval t (num x) / aeval t (den x)) := by
            rw [← hS x hx, ← hS y hy]
        _ = aeval t (num y * den x) / aeval t (num x * den y) := by
            rw [map_mul, map_mul, div_div_div_eq, mul_comm (aeval t (den y))]
    have hp := hprod s' hs' s hs
    have hq := hprod s hs s' hs'
    rcases hcomp _ hq _ hp with h | h
    · left
      show s' / s ∈ R'
      rw [hquot s hs s' hs']
      exact dividesIn_aeval hR hU hp hq h
    · right
      show s / s' ∈ R'
      rw [hquot s' hs' s hs]
      exact dividesIn_aeval hR hU hq hp h

end Step5

end T9Steps

end Singularity

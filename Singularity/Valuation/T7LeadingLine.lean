/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T7StepDerivation
import Singularity.Valuation.T7ObstructedCharts
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The leading line of the step (Target T7)

This module is part of the work on Target T7 (issue #685), Level 7, box B7, case D. It formalizes more of Section 11.38 of Volume 9 of the handbook, "The derivation of the step and the leading line". The module `Singularity.Valuation.T7StepDerivation` has the derivation of the step and the Taylor projection `π`. This module adds the parts of Lemma 11.38.2 and Proposition 11.38.3 that are not in that module, and the algebraic parts of the leading line (Definition 11.38.7, Lemma 11.38.6 and Theorem 11.38.8).

## Main definitions

* `IsStepCoeff δ S c`: the derivation `c δ` is the derivation `D_S` of the step on the ring `S` (Definition 11.38.1, part 1, in the form of Exercise 1). The derivations of `S` that are multiples of `δ` are the multiples of `c δ` by the elements of `S`.

## Main results

* `taylorProj_mul_self`, `taylorProj_pow_mul` and `taylorProj_pow_apply_sum` (Exercise 2 of Section 11.38): `π(y s) = y (-y) ^ (p - 1) / (p - 1)! D ^ (p - 1) (s)`, so `π(y ^ n b) = 0` for `1 ≤ n < p` and `D b = 0`.
* `eq_sum_taylorProj` and `eq_taylorCoeff` (Proposition 11.38.3, part 1): if `D ^ p = 0` and `D y = 1`, then `s = ∑_{i < p} y ^ i a_i` with `a_i = π(D ^ i s) / i!` in the kernel of `D`, and these coefficients are unique.
* `span_insert_taylorProj` and `maximalIdeal_eq_span_taylorProj` (Lemma 11.38.2, part 2, the last claim): the elements `y, π(y_2), ..., π(y_{m+1})` generate the same ideal as `y, y_2, ..., y_{m+1}`.
* `isStepCoeff_inv` and `isUnit_of_isStepCoeff` (Lemma 11.38.2, part 1): if `y` is a `p`-basis of `S` and all its elements except `y_{o₀}` lie in `K`, then `D_S = u ∂_{o₀}` with a unit `u` of `S`, and `D_S (y_{o₀})` is a unit.
* `step_of_apply_ne_zero` (Lemma 11.38.2, part 3): if a derivation of `L` over `K` does not kill `y`, then `y ∉ K`, `y ^ p ∈ K ^ p (a) \ K ^ p` and `L = K[y]`.
* `exists_leadingLine` (Definition 11.38.7, part 2): the exponents of smallest weight lie on one line `α₀ + ℕ r₀`.
* `forall_dvd_repr_iff` and `not_dvd_repr_none` (proof of Theorem 11.38.8): in a basis `(β, r₀)` of `ℤ ^ (m + 1)`, the coordinates `e₀` of `α₀` at `β` are in `p ℤ ^ m` if and only if `α₀ ∈ ℤ r₀ + p ℤ ^ (m + 1)`.
* `span_range_mulVec_eq` (Lemma 11.38.6, part 1, the last step): an invertible integer matrix and units do not change the ideal that a family generates.
* `memPthAdjoin_sum_filter` (Theorem 11.38.8, part 3, the first claim): if `f ∈ K ^ p (a)` is a polynomial in `y` with coefficients in the perfect field `k`, then the part `f'` of `f` with exponents outside `p ℕ ^ (m + 1)` is in `K ^ p (a)` too.

## The proof

For the Taylor formula, `D ^ (n + 1) (y s) = y D ^ (n + 1) (s) + (n + 1) D ^ n (s)`. So the terms of `π(y s)` give a telescoping sum. For Lemma 11.38.2, part 1, the elements `s` with `δ s / δ (y_{o₀}) ∈ S` form a subring that contains the `p`-th powers and the `p`-basis. So it is `S`.

## What is not proved

* Definition 11.38.1 asks that the coefficients of `D_S` have no common prime factor. This module uses the equivalent form of Exercise 1, `Der_k(S) ∩ L δ = S D_S`. Lean does not have the factoriality of regular local rings.
* Proposition 11.38.3, part 2, is the direction from 2 to 1 of Theorem 11.38.4 in `Singularity.Valuation.T7StepDerivation`. The direction from 1 to 2 of Theorem 11.38.4 and Corollary 11.38.5, part 2, are not in Lean.
* Lemma 11.38.6 uses the module of differentials and Corollary 11.35.4, and Theorem 11.38.8, parts 1 and 2, uses the monomial chart of Lemma 3.50.2 for a larger set of exponents. This module has only their algebraic steps. The chart of one full monomial is `Singularity.T7ObstructedCharts.exists_chart_of_isFullMonomial`, and Corollary 11.38.9 for one term is `Singularity.T7ObstructedCharts.isUnobstructedStep_iff_exists_isFullMonomial`.
* The claim `f' ∉ K ^ p` of Theorem 11.38.8, part 3, uses that `y` is a separating transcendence basis of `K`. It is not in this module. Definition 11.38.10, Example 11.38.11 and Problem 11.38.13 are not in Lean. So box B7 stays open.

## References

* The handbook, Volume 9, Section 11.38, and Lemma 4.4.13 of Volume 5.
-/

open IsLocalRing Finset

namespace Singularity

namespace T7LeadingLine

open T7StepDerivation T7UnobstructedStep

/-! ### The Taylor formula with the projection -/

section Taylor

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] {p : ℕ} [hp : Fact p.Prime]
  (D : Derivation k R R)

omit hp in
/-- If `D y = 1`, then `D ^ (n + 1) (y s) = y D ^ (n + 1) (s) + (n + 1) D ^ n (s)`. -/
theorem pow_succ_apply_mul_self {y : R} (hy : D y = 1) (n : ℕ) (s : R) :
    (D.toLinearMap ^ (n + 1)) (y * s) =
      y * (D.toLinearMap ^ (n + 1)) s + ((n + 1 : ℕ) : R) * (D.toLinearMap ^ n) s := by
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Module.End.one_apply, Nat.cast_one, one_mul]
    change D (y * s) = y * D s + s
    rw [D.leibniz, hy, smul_eq_mul, smul_eq_mul, mul_one]
  | succ n ih =>
    rw [← apply_pow_apply D (n + 1) (y * s), ih, map_add, D.leibniz y, apply_natCast_mul,
      apply_pow_apply, apply_pow_apply, hy, smul_eq_mul, smul_eq_mul]
    push_cast
    ring

/-- **Exercise 2 of Section 11.38, the key step.** If `D y = 1`, then `π(y s) = y (-y) ^ (p - 1) / (p - 1)! D ^ (p - 1) (s)`. -/
theorem taylorProj_mul_self [CharP R p] {y : R} (hy : D y = 1) (s : R) :
    taylorProj p D y (y * s) =
      y * ((-y) ^ (p - 1) * (invFact p (p - 1) : R) * (D.toLinearMap ^ (p - 1)) s) := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.out.one_le).symm⟩
  set g : ℕ → R := fun i => (-y) ^ i * (invFact p i : R) * (D.toLinearMap ^ i) s
  have hterm : ∀ i ∈ range n, (-y) ^ (i + 1) * (invFact p (i + 1) : R) *
      (D.toLinearMap ^ (i + 1)) (y * s) = y * (g (i + 1) - g i) := by
    intro i hi
    have hi' : i + 1 < p := by rw [hn]; simpa using mem_range.1 hi
    have hc := natCast_invFact_mul (R := R) (p := p) hi'
    simp only [g]
    rw [pow_succ_apply_mul_self D hy, ← hc]
    push_cast
    ring
  unfold taylorProj
  rw [show range p = range (n + 1) by rw [hn], sum_range_succ', sum_congr rfl hterm, ← mul_sum,
    sum_range_sub, pow_zero, one_mul, invFact_zero, one_mul, pow_zero, Module.End.one_apply]
  simp only [g, pow_zero, invFact_zero, one_mul, Module.End.one_apply, show p - 1 = n by omega]
  ring

omit hp in
/-- If `D y = 1`, then `D ^ j (y ^ (j + n)) = c y ^ n` for a natural number `c`. -/
theorem exists_pow_apply_pow {y : R} (hy : D y = 1) (j n : ℕ) :
    ∃ c : ℕ, (D.toLinearMap ^ j) (y ^ (j + n)) = (c : R) * y ^ n := by
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (j + n + 1), ?_⟩
    rw [pow_succ, Module.End.mul_apply]
    change (D.toLinearMap ^ j) (D (y ^ (j + 1 + n))) = _
    rw [D.leibniz_pow, hy, show j + 1 + n - 1 = j + n by omega, nsmul_eq_mul, smul_eq_mul,
      mul_one, mul_comm, derivation_pow_apply_mul_of_eq_zero D _ _ (D.map_natCast _), hc]
    push_cast
    ring

/-- **Exercise 2 of Section 11.38.** If `D y = 1`, `D b = 0` and `1 ≤ n < p`, then `π(y ^ n b) = 0`. -/
theorem taylorProj_pow_mul [CharP R p] {y : R} (hy : D y = 1) {b : R} (hb : D b = 0) {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n < p) : taylorProj p D y (y ^ n * b) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [mul_comm, taylorProj_mul D hb, pow_succ', taylorProj_mul_self D hy,
    derivation_pow_apply_pow_of_lt D hy (by omega : j < p - 1)]
  simp

theorem taylorProj_add (y s t : R) :
    taylorProj p D y (s + t) = taylorProj p D y s + taylorProj p D y t := by
  unfold taylorProj
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_add, mul_add]

theorem taylorProj_sum {ι : Type*} (y : R) (I : Finset ι) (f : ι → R) :
    taylorProj p D y (∑ i ∈ I, f i) = ∑ i ∈ I, taylorProj p D y (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    unfold taylorProj
    simp
  | insert a I ha ih => rw [sum_insert ha, sum_insert ha, taylorProj_add, ih]

/-- If `D ^ p = 0`, `D y = 1` and `D b_i = 0`, then `π(D ^ j (∑_{i < p} y ^ i b_i)) = j! b_j` for `j < p`. -/
theorem taylorProj_pow_apply_sum [CharP R p] {y : R} (hy : D y = 1) {b : ℕ → R} (hb : ∀ i, D (b i) = 0)
    {j : ℕ} (hj : j < p) :
    taylorProj p D y ((D.toLinearMap ^ j) (∑ i ∈ range p, y ^ i * b i)) =
      (j.factorial : R) * b j := by
  rw [map_sum, taylorProj_sum, sum_eq_single j]
  · rw [derivation_pow_apply_mul_of_eq_zero D _ _ (hb j), derivation_pow_apply_pow_self D hy]
    refine taylorProj_eq_self D ?_ y
    rw [apply_natCast_mul, hb, mul_zero]
  · intro i hi hij
    rw [derivation_pow_apply_mul_of_eq_zero D _ _ (hb i)]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [derivation_pow_apply_pow_of_lt D hy h, zero_mul]
      exact taylorProj_eq_self D (map_zero D) y
    · obtain ⟨n, rfl⟩ : ∃ n, i = j + n := ⟨i - j, by omega⟩
      obtain ⟨c, hc⟩ := exists_pow_apply_pow D hy j n
      rw [hc, mul_assoc, taylorProj_mul D (D.map_natCast c),
        taylorProj_pow_mul D hy (hb _) (by omega) (by have := mem_range.1 hi; omega),
        mul_zero]
  · intro h
    exact absurd (mem_range.2 hj) h

variable [CharP R p]

omit [CharP R p] in
theorem invFact_mul_factorial [CharP R p] {i : ℕ} (hi : i < p) :
    (invFact p i : R) * (i.factorial : R) = 1 := by
  rw [natCast_eq_zmod (p := p) (invFact p i), natCast_eq_zmod (p := p) i.factorial, ← map_mul]
  have hne : ((i.factorial : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, hp.out.dvd_factorial]
    omega
  simp only [invFact, ZMod.natCast_val, ZMod.cast_id', id]
  rw [inv_mul_cancel₀ hne, map_one]

/-- **Proposition 11.38.3, part 1** (Volume 9 of the handbook, and Lemma 4.4.13 with `s = 1`). Let `D ^ p = 0` and `D y = 1`. Then each `s` is `∑_{i < p} y ^ i a_i` with `a_i = π(D ^ i s) / i!`, and `D a_i = 0`. For `R = S` and `D = D_S / D_S(y_1)` the kernel of `D` is `A = S ∩ K`, so `S = A[y_1]`. -/
theorem eq_sum_taylorProj (hD : D.toLinearMap ^ p = 0) {y : R} (hy : D y = 1) (s : R) :
    s = ∑ i ∈ range p, y ^ i * ((invFact p i : R) * taylorProj p D y ((D.toLinearMap ^ i) s)) ∧
      ∀ i, D ((invFact p i : R) * taylorProj p D y ((D.toLinearMap ^ i) s)) = 0 := by
  refine ⟨?_, fun i => by rw [apply_natCast_mul, apply_taylorProj D hD hy, mul_zero]⟩
  obtain ⟨b, hb, hs⟩ := exists_taylor D p hD hy s
  conv_lhs => rw [hs]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  rw [hs, taylorProj_pow_apply_sum D hy hb hi', ← mul_assoc (invFact p i : R),
    invFact_mul_factorial hi', one_mul]

/-- **Proposition 11.38.3, part 1, the uniqueness.** Let `D ^ p = 0` and `D y = 1`. If `s = ∑_{i < p} y ^ i b_i` with `D b_i = 0`, then `b_i = π(D ^ i s) / i!` for `i < p`. -/
theorem eq_taylorCoeff (hD : D.toLinearMap ^ p = 0) {y : R} (hy : D y = 1) {s : R} {b : ℕ → R}
    (hb : ∀ i, D (b i) = 0) (hs : s = ∑ i ∈ range p, y ^ i * b i) {i : ℕ} (hi : i < p) :
    b i = (invFact p i : R) * taylorProj p D y ((D.toLinearMap ^ i) s) := by
  obtain ⟨h1, h2⟩ := eq_sum_taylorProj D hD hy s
  exact taylor_coeff_unique D p hy hb h2 (hs.symm.trans h1) i hi

omit [CharP R p] in
/-- If `X_j - Y_j ∈ (y)` for each `j`, then `(y, X)` and `(y, Y)` generate the same ideal. -/
theorem span_insert_range_eq {ι : Type*} {y : R} {X Y : ι → R}
    (h : ∀ j, X j - Y j ∈ Ideal.span {y}) :
    Ideal.span (insert y (Set.range X)) = Ideal.span (insert y (Set.range Y)) := by
  have key : ∀ {X Y : ι → R}, (∀ j, X j - Y j ∈ Ideal.span {y}) →
      Ideal.span (insert y (Set.range X)) ≤ Ideal.span (insert y (Set.range Y)) := by
    intro X Y h
    have hy : Ideal.span {y} ≤ Ideal.span (insert y (Set.range Y)) :=
      Ideal.span_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    refine Ideal.span_le.2 fun x hx => ?_
    rcases hx with rfl | ⟨j, rfl⟩
    · exact Ideal.subset_span (Set.mem_insert _ _)
    · rw [← sub_add_cancel (X j) (Y j)]
      exact Ideal.add_mem _ (hy (h j))
        (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))
  exact le_antisymm (key h) (key fun j => by rw [← neg_sub]; exact neg_mem (h j))

omit [CharP R p] in
/-- **Lemma 11.38.2, part 2, the ideal.** The elements `y, π(Y_j)` generate the same ideal as `y, Y_j`. -/
theorem span_insert_taylorProj {ι : Type*} (y : R) (Y : ι → R) :
    Ideal.span (insert y (Set.range fun j => taylorProj p D y (Y j))) =
      Ideal.span (insert y (Set.range Y)) :=
  span_insert_range_eq fun j => taylorProj_sub_mem D y (Y j)

/-- **Lemma 11.38.2, part 2** (Volume 9 of the handbook). Let `R` be a local ring of characteristic `p`, and let `D ^ p = 0` and `D y = 1`. If `y, Y_2, ..., Y_{m+1}` generate the maximal ideal, then so do `y, π(Y_2), ..., π(Y_{m+1})`, and `D` kills each `π(Y_j)`. So the new family is adapted to the step. -/
theorem maximalIdeal_eq_span_taylorProj [IsLocalRing R] (hD : D.toLinearMap ^ p = 0) {y : R}
    (hy : D y = 1) {ι : Type*} {Y : ι → R} (hm : maximalIdeal R = Ideal.span (insert y (Set.range Y))) :
    maximalIdeal R = Ideal.span (insert y (Set.range fun j => taylorProj p D y (Y j))) ∧
      ∀ j, D (taylorProj p D y (Y j)) = 0 :=
  ⟨by rw [span_insert_taylorProj, hm], fun j => apply_taylorProj D hD hy (Y j)⟩

end Taylor

/-! ### The derivation of the step on a ring with adapted parameters -/

section StepCoeff

variable {k K L : Type*} [CommRing k] [Field K] [Field L] [Algebra K L] [Algebra k L]

/-- **The derivation of the step on a ring** (Volume 9, Definition 11.38.1, part 1, of the handbook, in the form of Exercise 1). Let `δ` be a derivation of `L` over `K`, and let `S` be a subring of `L`. Then `c δ` is the derivation `D_S` of the step on `S` if the multiples `d δ` that map `S` into `S` are the multiples of `c δ` by the elements of `S`. So `Der_k(S) ∩ L δ = S D_S`. The handbook asks that the coefficients of `D_S` have no common prime factor, which is the same condition on a factorial ring. -/
def IsStepCoeff (δ : Derivation K L L) (S : Subalgebra k L) (c : L) : Prop :=
  ∀ d : L, (∀ s ∈ S, d * δ s ∈ S) ↔ ∃ u ∈ S, d = c * u

variable {p : ℕ} [hp : Fact p.Prime] [CharP L p] {S : Subalgebra k L} [CharP S p] {ι : Type*}
  [Fintype ι] [DecidableEq ι]

omit hp in
/-- Let `y` be a `p`-basis of `S` with `y_o ∈ K` for `o ≠ o₀`, and let `δ (y_{o₀}) ≠ 0`. Then `δ s / δ (y_{o₀}) ∈ S` for each `s ∈ S`. This is the derivation `∂_{o₀}` of `S` with `∂_{o₀} (y_{o₀}) = 1` and `∂_{o₀} (y_o) = 0` for `o ≠ o₀`. -/
theorem div_mem_of_isRingPBasis [Fact p.Prime] (δ : Derivation K L L) {y : ι → S}
    (hB : IsRingPBasis p y) {o₀ : ι} (hyK : ∀ o, o ≠ o₀ → (y o : L) ∈ Set.range (algebraMap K L))
    (hδ : δ (y o₀) ≠ 0) {s : L} (hs : s ∈ S) : δ s / δ (y o₀) ∈ S := by
  let P : Subsemiring S :=
    { carrier := {s | δ (s : L) / δ (y o₀) ∈ S}
      mul_mem' := fun {u v} hu hv => by
        change δ ((u : L) * v) / δ (y o₀) ∈ S
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_assoc, mul_div_assoc]
        exact S.add_mem (S.mul_mem u.2 hv) (S.mul_mem v.2 hu)
      one_mem' := by
        change δ ((1 : S) : L) / δ (y o₀) ∈ S
        rw [Subalgebra.coe_one, Derivation.map_one_eq_zero, zero_div]
        exact S.zero_mem
      add_mem' := fun {u v} hu hv => by
        change δ ((u : L) + v) / δ (y o₀) ∈ S
        rw [map_add, add_div]
        exact S.add_mem hu hv
      zero_mem' := by
        change δ ((0 : S) : L) / δ (y o₀) ∈ S
        rw [Subalgebra.coe_zero, map_zero, zero_div]
        exact S.zero_mem }
  have h := mem_of_isRingPBasis hB P (fun t => by
    change δ ((t ^ p : S) : L) / δ (y o₀) ∈ S
    rw [Subalgebra.coe_pow, T3StepKernelRegular.apply_pow_char_eq_zero δ, zero_div]
    exact S.zero_mem) (fun o => by
      change δ (y o : L) / δ (y o₀) ∈ S
      by_cases ho : o = o₀
      · rw [ho, div_self hδ]
        exact S.one_mem
      · obtain ⟨c, hc⟩ := hyK o ho
        rw [← hc, δ.map_algebraMap, zero_div]
        exact S.zero_mem) ⟨s, hs⟩
  exact h

omit hp in
/-- **Lemma 11.38.2, part 1, the existence** (Volume 9 of the handbook). Let `y` be a `p`-basis of `S` (for example a regular system of parameters, by `Singularity.regularParametersArePBasis`), with `y_o ∈ K` for `o ≠ o₀`, and let `δ (y_{o₀}) ≠ 0`. Then `δ / δ (y_{o₀})` is the derivation of the step on `S`. -/
theorem isStepCoeff_inv [Fact p.Prime] (δ : Derivation K L L) {y : ι → S}
    (hB : IsRingPBasis p y) {o₀ : ι} (hyK : ∀ o, o ≠ o₀ → (y o : L) ∈ Set.range (algebraMap K L))
    (hδ : δ (y o₀) ≠ 0) : IsStepCoeff δ S (δ (y o₀))⁻¹ := by
  intro d
  constructor
  · intro h
    refine ⟨d * δ (y o₀), h _ (y o₀).2, ?_⟩
    rw [← mul_assoc, mul_comm _ d, mul_assoc, inv_mul_cancel₀ hδ, mul_one]
  · rintro ⟨u, hu, rfl⟩ s hs
    have h := div_mem_of_isRingPBasis δ hB hyK hδ hs
    rw [mul_comm, ← mul_assoc, mul_comm _ (δ (y o₀))⁻¹, ← div_eq_inv_mul]
    exact S.mul_mem h hu

omit hp in
/-- **Lemma 11.38.2, part 1** (Volume 9 of the handbook). Let `y` be a `p`-basis of `S` with `y_o ∈ K` for `o ≠ o₀`, and let `δ (y_{o₀}) ≠ 0`. Let `c δ` be the derivation `D_S` of the step on `S`. Then `D_S = u ∂_{o₀}` with a unit `u = D_S (y_{o₀})` of `S`, where `∂_{o₀} = δ / δ (y_{o₀})` maps `S` into `S`. So `D_S` is regular at the closed point. -/
theorem isUnit_of_isStepCoeff [Fact p.Prime] (δ : Derivation K L L) {y : ι → S}
    (hB : IsRingPBasis p y) {o₀ : ι} (hyK : ∀ o, o ≠ o₀ → (y o : L) ∈ Set.range (algebraMap K L))
    (hδ : δ (y o₀) ≠ 0) {c : L} (hc : IsStepCoeff δ S c) :
    ∃ u : S, IsUnit u ∧ (u : L) = c * δ (y o₀) ∧
      ∀ s ∈ S, δ s / δ (y o₀) ∈ S ∧ c * δ s = u * (δ s / δ (y o₀)) := by
  obtain ⟨v, hv, hcv⟩ := (hc (δ (y o₀))⁻¹).1 ((isStepCoeff_inv δ hB hyK hδ _).2
    ⟨1, S.one_mem, (mul_one _).symm⟩)
  have hcS : c * δ (y o₀) ∈ S := (hc c).2 ⟨1, S.one_mem, (mul_one c).symm⟩ _ (y o₀).2
  have h1 : (⟨_, hcS⟩ : S) * ⟨v, hv⟩ = 1 := Subtype.ext (by
    change c * δ (y o₀) * v = 1
    rw [mul_right_comm, ← hcv, inv_mul_cancel₀ hδ])
  refine ⟨⟨_, hcS⟩, ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩, rfl, fun s hs =>
    ⟨div_mem_of_isRingPBasis δ hB hyK hδ hs, ?_⟩⟩
  change c * δ s = c * δ (y o₀) * (δ s / δ (y o₀))
  field_simp

end StepCoeff

/-! ### The first parameter of an adapted family -/

section Generator

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {p : ℕ} [hp : Fact p.Prime] [CharP L p]

/-- **Lemma 11.38.2, part 3** (Volume 9 of the handbook). Let `L = K[z]` with `z ^ p = a`, where `a ∈ K` is not a `p`-th power. Let `δ` be a derivation of `L` over `K` with `δ y ≠ 0`. Then `y ∉ K`, `y ^ p` is an element `g ∈ K ^ p (a)` that is not a `p`-th power in `K`, and `L = K[y]`. -/
theorem step_of_apply_ne_zero {a : K} (ha : ∀ b : K, b ^ p ≠ a) {z : L}
    (hz : z ^ p = algebraMap K L a) (hL : Algebra.adjoin K {z} = ⊤) (δ : Derivation K L L)
    {y : L} (hy : δ y ≠ 0) :
    y ∉ Set.range (algebraMap K L) ∧ ∃ g : K, algebraMap K L g = y ^ p ∧ MemPthAdjoin p a g ∧
      (∀ b : K, b ^ p ≠ g) ∧ Algebra.adjoin K {y} = ⊤ := by
  have : ExpChar L p := ExpChar.prime hp.out
  have hθ : y ∉ Set.range (algebraMap K L) := by
    rintro ⟨c, rfl⟩
    exact hy (δ.map_algebraMap c)
  obtain ⟨g, hg⟩ := (isPStep_of_adjoin_eq_top ha hz hL).exists_pow y
  have hng := T3StepDerivationAlgebra.not_pow_eq hθ hg
  exact ⟨hθ, g, hg, memPthAdjoin_of_pow_eq hp.out.ne_zero hz hL hg.symm, hng,
    adjoin_eq_top_of_pow_eq hp.out ha hz hL hng hg.symm⟩

end Generator

/-! ### The leading line -/

section Line

variable {ι Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]

/-- **Definition 11.38.7, part 2** (Volume 9 of the handbook). Let `w` be an additive map on `ℤ ^ ι` whose kernel is `ℤ r₀`, and let `F` be a finite nonempty set of exponents. There is an exponent `α₀ ∈ F` of smallest weight, such that each exponent `α ∈ F` of the same weight is `α₀ + n r₀` with `n ∈ ℕ`. So the leading line `F₀` lies in `α₀ + ℕ r₀`. -/
theorem exists_leadingLine (w : (ι → ℤ) →+ Γ) (r₀ : ι → ℤ)
    (hker : ∀ c, w c = 0 → ∃ n : ℤ, c = n • r₀) {F : Finset (ι → ℤ)} (hF : F.Nonempty) :
    ∃ α₀ ∈ F, (∀ α ∈ F, w α₀ ≤ w α) ∧ ∀ α ∈ F, w α = w α₀ → ∃ n : ℕ, α = α₀ + n • r₀ := by
  classical
  obtain ⟨α₁, h₁, hmin⟩ := F.exists_min_image w hF
  have hline : ∀ α, ∃ n : ℤ, w α = w α₁ → α - α₁ = n • r₀ := fun α => by
    by_cases h : w α = w α₁
    · obtain ⟨n, hn⟩ := hker (α - α₁) (by rw [map_sub, h, sub_self])
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose n hn using hline
  set F₀ := F.filter fun α => w α = w α₁
  obtain ⟨α₀, h₀, hmin₀⟩ := F₀.exists_min_image n ⟨α₁, mem_filter.2 ⟨h₁, rfl⟩⟩
  obtain ⟨h₀F, hw₀⟩ := mem_filter.1 h₀
  refine ⟨α₀, h₀F, fun α hα => hw₀ ▸ hmin α hα, fun α hα hw => ?_⟩
  have hα₀ : α₀ ∈ F₀ := h₀
  have hαF : α ∈ F₀ := mem_filter.2 ⟨hα, hw.trans hw₀⟩
  refine ⟨(n α - n α₀).toNat, ?_⟩
  have h1 := hn α (hw.trans hw₀)
  have h2 := hn α₀ hw₀
  have h3 : ((n α - n α₀).toNat : ℤ) = n α - n α₀ := Int.toNat_of_nonneg (by
    have := hmin₀ α hαF
    omega)
  rw [← natCast_zsmul r₀, h3, sub_smul, ← h1, ← h2]
  abel

end Line

section Lattice

variable {ι κ : Type*} [Fintype κ]

/-- **The proof of Theorem 11.38.8, the exponent `e₀`, one direction.** Let `(β, r₀)` be a basis of `ℤ ^ ι`, with `r₀` at the index `none`. If the coordinates of `α` at `β` are divisible by `p`, then `α = s r₀ + p γ`, where `s` is the coordinate of `α` at `r₀`. -/
theorem eq_repr_smul_add_of_dvd (bs : Module.Basis (Option κ) ℤ (ι → ℤ)) (p : ℕ) {α : ι → ℤ}
    (h : ∀ i, (p : ℤ) ∣ bs.repr α (some i)) :
    ∃ γ : ι → ℤ, α = bs.repr α none • bs none + (p : ℤ) • γ := by
  choose q hq using h
  refine ⟨∑ i, q i • bs (some i), ?_⟩
  conv_lhs => rw [← bs.sum_repr α]
  rw [Fintype.sum_option, smul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [hq, mul_smul]

/-- **The proof of Theorem 11.38.8, the exponent `e₀`** (Volume 9 of the handbook). Let `(β, r₀)` be a basis of `ℤ ^ ι`, with `r₀` at the index `none`. The coordinates `e₀` of `α` at `β` lie in `p ℤ ^ m` if and only if `α ∈ ℤ r₀ + p ℤ ^ ι`. -/
theorem forall_dvd_repr_iff (bs : Module.Basis (Option κ) ℤ (ι → ℤ)) (p : ℕ) (α : ι → ℤ) :
    (∀ i, (p : ℤ) ∣ bs.repr α (some i)) ↔ ∃ (s : ℤ) (γ : ι → ℤ), α = s • bs none + (p : ℤ) • γ := by
  constructor
  · intro h
    obtain ⟨γ, hγ⟩ := eq_repr_smul_add_of_dvd bs p h
    exact ⟨_, γ, hγ⟩
  · rintro ⟨s, γ, rfl⟩ i
    have h0 : bs.repr (bs none) (some i) = 0 := by simp [bs.repr_self]
    rw [map_add, map_zsmul, map_zsmul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      h0, smul_zero, zero_add, smul_eq_mul]
    exact dvd_mul_right _ _

/-- **The kinds of the leading line** (Volume 9, Definition 11.38.7, parts 3 and 4, and the proof of Theorem 11.38.8). Let `(β, r₀)` be a basis of `ℤ ^ ι`, and let `α ∉ p ℤ ^ ι`. If the coordinates of `α` at `β` are divisible by `p`, then the coordinate `s` of `α` at `r₀` is not divisible by `p`. -/
theorem not_dvd_repr_none (bs : Module.Basis (Option κ) ℤ (ι → ℤ)) (p : ℕ) {α : ι → ℤ}
    (hα : ¬ ∀ j, (p : ℤ) ∣ α j) (h : ∀ i, (p : ℤ) ∣ bs.repr α (some i)) :
    ¬ (p : ℤ) ∣ bs.repr α none := by
  rintro ⟨s, hs⟩
  obtain ⟨γ, hγ⟩ := eq_repr_smul_add_of_dvd bs p h
  refine hα fun j => ⟨s * bs none j + γ j, ?_⟩
  rw [hγ, hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Lattice

section Span

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- The entries of `M v` lie in the ideal that the entries of `v` generate. -/
theorem span_range_mulVec_le (M : Matrix n n R) (v : n → R) :
    Ideal.span (Set.range (M.mulVec v)) ≤ Ideal.span (Set.range v) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, rfl⟩
  exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- **Lemma 11.38.6, part 1, the last step** (Volume 9 of the handbook). Let `M` be an integer matrix with an inverse with integer entries, and let `w` be a family of units. Then the entries `(M A)_i w_i` generate the same ideal as the entries of `A`. In the lemma, `A_j = y_j ∂_j f`, the matrix `M` changes the basis `d log y` into the basis `d log x', d t'`, and the unit is `ζ⁻¹`. -/
theorem span_range_mulVec_eq (M : Matrix n n ℤ) (hM : IsUnit M.det) (w : n → R)
    (hw : ∀ i, IsUnit (w i)) (A : n → R) :
    Ideal.span (Set.range fun i => (M.map (Int.castRingHom R)).mulVec A i * w i) =
      Ideal.span (Set.range A) := by
  rw [T3StepDerivationAlgebra.span_range_mul_eq _ _ hw]
  set M' := M.map (Int.castRingHom R)
  have hM' : IsUnit M'.det := by
    rw [show M' = (Int.castRingHom R).mapMatrix M from rfl, ← RingHom.map_det]
    exact hM.map _
  refine le_antisymm (span_range_mulVec_le M' A) ?_
  have h : A = M'⁻¹.mulVec (M'.mulVec A) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM', Matrix.one_mulVec]
  conv_lhs => rw [h]
  exact span_range_mulVec_le _ _

end Span

/-! ### The part of an expansion outside the `p`-th powers -/

section Expansion

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {p : ℕ} [hp : Fact p.Prime] [CharP K p]
  [CharP k p] [PerfectRing k p] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- A sum `∑_α u_α y ^ α` over exponents `α ∈ p ℕ ^ ι` with coefficients `u_α` in the perfect field `k` is a `p`-th power. -/
theorem exists_pow_eq_sum [Fintype ι] (y : ι → K) (F : Finset (ι → ℕ)) (u : (ι → ℕ) → k)
    (hF : ∀ α ∈ F, ∀ j, p ∣ α j) :
    ∃ e : K, e ^ p = ∑ α ∈ F, algebraMap k K (u α) * ∏ j, y j ^ α j := by
  have : ExpChar K p := ExpChar.prime hp.out
  refine ⟨∑ α ∈ F, algebraMap k K ((frobeniusEquiv k p).symm (u α)) * ∏ j, y j ^ (α j / p), ?_⟩
  rw [sum_pow_char]
  refine sum_congr rfl fun α hα => ?_
  rw [mul_pow, ← map_pow, ← prod_pow]
  congr 1
  · congr 1
    exact frobenius_apply_frobeniusEquiv_symm k p (u α)
  · refine prod_congr rfl fun j _ => ?_
    rw [← pow_mul, Nat.div_mul_cancel (hF α hα j)]

/-- **Theorem 11.38.8, part 3, the first claim** (Volume 9 of the handbook). Let `f ∈ K ^ p (a)` be a polynomial `∑_{α ∈ F} u_α y ^ α` in `y` with coefficients in the perfect field `k`. Let `f'` be the sum of the terms with `α ∉ p ℕ ^ ι`. Then `f' ∈ K ^ p (a)`, because `f - f'` is a `p`-th power. -/
theorem memPthAdjoin_sum_filter [DecidablePred fun α : ι → ℕ => ∀ j, p ∣ α j] {a : K}
    (y : ι → K) (F : Finset (ι → ℕ)) (u : (ι → ℕ) → k)
    (hf : MemPthAdjoin p a (∑ α ∈ F, algebraMap k K (u α) * ∏ j, y j ^ α j)) :
    MemPthAdjoin p a (∑ α ∈ F.filter (fun α => ¬ ∀ j, p ∣ α j),
      algebraMap k K (u α) * ∏ j, y j ^ α j) := by
  have : ExpChar K p := ExpChar.prime hp.out
  obtain ⟨e, he⟩ := exists_pow_eq_sum (p := p) y (F.filter fun α => ∀ j, p ∣ α j) u
    fun α hα => (mem_filter.1 hα).2
  have h := T7ObstructedCharts.memPthAdjoin_div_pow_sub_pow hp.out.pos hf 1 e
  rwa [one_pow, div_one, he, ← sum_filter_add_sum_filter_not F (fun α => ∀ j, p ∣ α j),
    add_sub_cancel_left] at h

end Expansion

end T7LeadingLine

end Singularity

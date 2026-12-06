/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5AssemblyDischarged
import Singularity.Valuation.T5Termination
import Singularity.Valuation.T5HenselDescent
import Singularity.Valuation.T4TaylorBound
import Singularity.Valuation.MonomialPBasisValues

/-!
# The approximate Frobenius grading (Target T5, box H6)

This file is a step to Target T5 of the milestone HR3 (milestone S13, issue #678). It proves the named hypothesis `Singularity.T5Assembly.ApproximateFrobeniusGrading p` (HR3c of the plan, box H6). So this statement is no longer a hypothesis of Target T5.

Let `(x, t₁, t₂)` be the data of Part T5-R (`Singularity.IsRationalSecondLevel`), let `K₀ = k(x)`, `E = k(x, t₁)`, and let the distance `λ₁` of `t₁` from `K₀` be finite: some `e ≠ 0` has `v(e) ≤ v(t₁ - c)` for each `c ∈ K₀` (`Singularity.HasFiniteDistance`). Let `N₁` be the henselization of `E` in `Ω`. The statement is: there is `y₀ ≠ 0` such that each component `c_{a,j}^p x^a t₁^j` of a sum `g = ∑ c_{a,j}^p x^a t₁^j` with `c_{a,j} ∈ N₁` has `v(c_{a,j}^p x^a t₁^j) · v(y₀) ≤ v(g)`. The values are in multiplicative notation. The witness is explicit: `y₀ = (e / t₁)^(p - 1)`. In additive notation the loss is `(p - 1)(ν(e) - ν(t₁))`, and the least loss is `(p - 1)(λ₁ - ν(t₁))`.

The handbook has the statement as Proposition 9.6.13 for `q = p` and `a = 0`, after the Frobenius map `u ↦ u^p`. The proof here is the second proof of the research note on box H6. It uses only the Taylor bound for polynomials (Volume 9, Lemma 3.57.3, part 3, `Singularity.T4TaylorBound.taylorBound`), the grading by the cosets of the values of `x` (Lemma 4.3.5, part 1, and Lemma 9.6.12, part 2), and the density of `E` in `N₁`.

## Main results

* `Singularity.T5FrobeniusGrading.hasseDeriv_expand`: the Hasse derivatives of order `0 < i < p` of a polynomial in `X^p` are zero in characteristic `p`.
* `Singularity.T5FrobeniusGrading.valuation_mul_pow_le_of_choose`: the descending induction. If each sum `S_l = ∑_j binom(j, l) β_j` has `v(S_l) ρ^l ≤ G` and `ρ ≤ 1`, then each `β_l` has `v(β_l) ρ^(p - 1) ≤ G`.
* `Singularity.T5FrobeniusGrading.valuation_le_of_polynomial`: the grading in the direction of `t₁` for the values of polynomials over `K₀` at `t₁`.
* `Singularity.T5FrobeniusGrading.valuation_le_of_mem_adjoin`: the grading for a family in `E = k(x, t₁)`.
* `Singularity.T5FrobeniusGrading.valuation_le_of_mem_henselization`: the grading for a family in `N₁`.
* `Singularity.T5FrobeniusGrading.approximateFrobeniusGrading_holds`: the statement `Singularity.T5Assembly.ApproximateFrobeniusGrading p`, for each `p`.
* `Singularity.T5FrobeniusGrading.T5OpenHypotheses`, `propertyMSecondLevel_of_hypotheses` and `henselianRationalSecondLevel_of_hypotheses`: the main assembly of Target T5 from live statements only, with no hypothesis for the grading. The hypotheses are WSLE (`Singularity.T5CellThree.WeakSecondLevelExchange`), (TERM) on cell 4 with `τ = 2` (`Singularity.T5HenselDescent.AlgebraicTypeTerminationTauTwo`), (TERM) on the fields of (O) with `τ = 1` (`Singularity.T5ClassO.AlgebraicTypeTerminationClassOTauOne`), HR5 and the restricted skeleton (`Singularity.T5HenselDescent.RestrictedHenselianSkeleton`), with the open hypotheses of the descent.
* `Singularity.T5FrobeniusGrading.henselianRationalSecondLevel_of_restrictedSkeleton`: the restricted skeleton with the grading removed.
* `Singularity.T5FrobeniusGrading.t5Hypotheses_of_secondLevelExchange`, `t5OpenHypotheses_of_secondLevelExchange` and `henselianRationalSecondLevel_of_secondLevelExchange`: the main theorems of `Singularity.T5Termination` with no hypothesis for the grading. The last one has the false hypothesis SLE (handbook Theorem 9.71.8), so it is vacuous, and so is `henselianRationalSecondLevel_of_skeleton`.

## The proof

1. **The polynomial case.** Let `P_{a,j}` be polynomials over `K₀`, let `G_j = ∑_a P_{a,j}^p x^a` and `P = ∑_j G_j X^j`. In characteristic `p` the polynomial `P_{a,j}^p` is a polynomial in `X^p`, so its Hasse derivatives of order `0 < i < p` are zero. The Leibniz rule gives `P^{[l]} = ∑_j binom(j, l) G_j X^(j - l)` for `l < p`. The Taylor bound gives `v(P^{[l]}(t₁)) v(e)^l ≤ v(P(t₁))`. If `P(t₁) = 0`, then `P = 0`, because `t₁` is transcendental over `K₀`. Put `β_j = G_j(t₁) t₁^j`. Then `t₁^l P^{[l]}(t₁) = ∑_j binom(j, l) β_j`, and with `ρ = v(e / t₁) ≤ 1` the descending induction from `l = p - 1` gives `v(β_l) ρ^(p - 1) ≤ v(P(t₁))`.
2. **The field `E`.** Each element of `E = K₀(t₁)` is a quotient of two values of polynomials at `t₁`. Multiply the family by the product `h` of the denominators. This multiplies each component and the sum by `h^p`.
3. **The grading by `x`.** Each nonzero element of `F` has the value of a Laurent monomial in `x`, because `F/E` and `E/K₀` are immediate. So the values of the nonzero terms `c_a^p x^a` lie in different cosets of `p` times the value group, and the value of `∑_a c_a^p x^a` is the largest value of a term (`Singularity.valuation_monomial_mul_pow_ne`).
4. **The density.** `E` is dense in `N₁`, because the valuation has rank one (`Singularity.exists_valuation_sub_lt_of_mem_henselization`). Let a family in `N₁` give a counterexample. Replace each `c_{a,j}` by an element of `E` so near that each component changes by less than `v(u₀) v(y₀)`, where `u₀` is the bad component. Then the bad component keeps its value, and the new sum has a value less than `v(u₀) v(y₀)`. This contradicts step 2.

## Comparison with the handbook

The handbook (Proposition 9.6.13) uses the Taylor map on `N₁` and the analytic bound of Lemma 3.57.3, part 3. This file uses the Taylor bound only for polynomials over `K₀`, and it passes from `E` to `N₁` by density. The witness `y₀ = (e / t₁)^(p - 1)` gives the loss `(p - 1)(ν(e) - ν(t₁))`. The plan of the issue expected the loss `(p - 1)λ₁`. The two agree only if `ν(t₁) = 0`.

## What is not proved

* The file does not prove the general form with `q = p^r` and a moved centre `t₁ - b` (Proposition H6.9 of the research note), which box H7 needs.
* The file does not prove that the constant is the least one.
* The other hypotheses of `Singularity.T5FrobeniusGrading.T5OpenHypotheses` are not proved here. Target T5 is not proved here.

## References

* The handbook, Volume 9, Section 3.57 (Lemma 3.57.3), Section 4.3 (Lemma 4.3.5) and Part 9, Section 9.6 (Lemma 9.6.12 and Proposition 9.6.13).
* The plan of Target T5 (issue #678): HR3c and box H6.
-/

open Finset Polynomial IntermediateField

namespace Singularity

namespace T5FrobeniusGrading

universe u

/-! ### Hasse derivatives in characteristic `p` -/

section Hasse

/-- If `p` divides `N` and `0 < i < p`, then `p` divides `binom(N, i)`. -/
theorem prime_dvd_choose {p : ℕ} (hp : p.Prime) {N i : ℕ} (hN : p ∣ N) (hi0 : 0 < i)
    (hip : i < p) : p ∣ N.choose i := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · rw [Nat.choose_eq_zero_of_lt hi0]
    exact dvd_zero p
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have h2 : p ∣ (N' + 1).choose (i' + 1) * (i' + 1) := by
    rw [← Nat.add_one_mul_choose_eq]
    exact dvd_mul_of_dvd_left hN _
  rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
  · exact h3
  · exact absurd (Nat.le_of_dvd (by omega) h3) (by omega)

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- **The Hasse derivatives of a polynomial in `X^p`.** In characteristic `p`, the Hasse derivative of order `0 < i < p` of `f(X^p)` is zero. -/
theorem hasseDeriv_expand {i : ℕ} (hi0 : 0 < i) (hip : i < p) (f : R[X]) :
    hasseDeriv i (expand R p f) = 0 := by
  ext n
  rw [hasseDeriv_coeff, coeff_expand (Fact.out : p.Prime).pos, coeff_zero]
  split_ifs with h
  · rw [(CharP.cast_eq_zero_iff R p _).2 (prime_dvd_choose Fact.out h hi0 hip), zero_mul]
  · rw [mul_zero]

/-- In characteristic `p`, the Hasse derivative of order `0 < i < p` of `c f^p` is zero. -/
theorem hasseDeriv_C_mul_pow {i : ℕ} (hi0 : 0 < i) (hip : i < p) (c : R) (f : R[X]) :
    hasseDeriv i (C c * f ^ p) = 0 := by
  have : ExpChar R p := ExpChar.prime Fact.out
  rw [← map_frobenius_expand p f, map_expand, C_mul', map_smul, hasseDeriv_expand p hi0 hip,
    smul_zero]

omit [Fact p.Prime] [CharP R p] in
/-- **The Leibniz rule with a constant factor.** If the Hasse derivatives of `f` of the orders `0 < i ≤ l` are zero, then `(f g)^{[l]} = f g^{[l]}`. -/
theorem hasseDeriv_mul_of_forall {l : ℕ} {f : R[X]}
    (hf : ∀ i, 0 < i → i ≤ l → hasseDeriv i f = 0) (g : R[X]) :
    hasseDeriv l (f * g) = f * hasseDeriv l g := by
  rw [hasseDeriv_mul, Finset.sum_eq_single (0, l)]
  · simp only [hasseDeriv_zero']
  · rintro ⟨i, j⟩ hij hne
    have hij' : i + j = l := Finset.HasAntidiagonal.mem_antidiagonal.1 hij
    have hi : 0 < i := Nat.pos_of_ne_zero fun h0 => hne (by
      subst h0
      rw [zero_add] at hij'
      rw [hij'])
    simp only [hf i hi (by omega), zero_mul]
  · intro h
    exact (h (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add l))).elim

/-- **The Hasse derivatives of the sum.** Let `P = ∑_{a, j} c_a P_{a,j}^p X^j` with `j < p`. Then for `l < p` the value of `P^{[l]}` at `t` is `∑_j binom(j, l) G_j(t) t^(j - l)` with `G_j = ∑_a c_a P_{a,j}^p`. -/
theorem aeval_hasseDeriv_sum {ι A : Type*} [Fintype ι] [CommRing A] [Algebra R A] (t : A)
    (c : ι → R) (P : ι → Fin p → R[X]) (l : Fin p) :
    aeval t (hasseDeriv l (∑ a, ∑ j : Fin p, C (c a) * P a j ^ p * X ^ (j : ℕ))) =
      ∑ j : Fin p, ((j : ℕ).choose l : A) *
        (∑ a, algebraMap R A (c a) * aeval t (P a j) ^ p) * t ^ ((j : ℕ) - l) := by
  have hterm : ∀ a (j : Fin p), hasseDeriv l (C (c a) * P a j ^ p * X ^ (j : ℕ)) =
      C (c a) * P a j ^ p * monomial ((j : ℕ) - l) (((j : ℕ).choose l : R) * 1) := by
    intro a j
    rw [hasseDeriv_mul_of_forall (fun i hi0 hil => hasseDeriv_C_mul_pow p hi0
      (lt_of_le_of_lt hil l.isLt) (c a) (P a j)), X_pow_eq_monomial, hasseDeriv_monomial]
  simp only [map_sum, hterm, map_mul, map_pow, aeval_C, aeval_monomial, mul_one, map_natCast]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

end Hasse

/-! ### The descending induction -/

section Descend

variable {F : Type*} [Field F] (V : ValuationSubring F)

/-- **The descending induction** (Step 4 of the proof of Theorem H6.5 of the research note). Let `ρ ≤ 1`, and let each sum `S_l = ∑_j binom(j, l) β_j` with `l < p` have `v(S_l) ρ^l ≤ G`. Then each `β_l` has `v(β_l) ρ^(p - 1) ≤ G`. The top term is `β_{p-1} = S_{p-1}`, and `β_l = S_l - ∑_{j > l} binom(j, l) β_j`. -/
theorem valuation_mul_pow_le_of_choose {p : ℕ} (β : Fin p → F) {ρ G : V.ValueGroup}
    (hρ : ρ ≤ 1)
    (h : ∀ l : Fin p, V.valuation (∑ j : Fin p, ((j : ℕ).choose l : F) * β j) * ρ ^ (l : ℕ) ≤ G) :
    ∀ l : Fin p, V.valuation (β l) * ρ ^ (p - 1) ≤ G := by
  classical
  intro l
  obtain ⟨n, hn⟩ : ∃ n, n = p - 1 - (l : ℕ) := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
  have hl := l.isLt
  set S := ∑ j : Fin p, ((j : ℕ).choose l : F) * β j with hS
  set T := ∑ j ∈ univ.erase l, ((j : ℕ).choose (l : ℕ) : F) * β j with hT
  have hsplit : β l = S - T := by
    rw [hS, hT, ← Finset.add_sum_erase _ _ (mem_univ l)]
    simp
  have hρl : ρ ^ (p - 1) ≤ ρ ^ (l : ℕ) := pow_le_pow_right_of_le_one' hρ (by omega)
  have h1 : V.valuation S * ρ ^ (p - 1) ≤ G := le_trans (mul_le_mul_right hρl _) (h l)
  have h2 : V.valuation T * ρ ^ (p - 1) ≤ G := by
    rcases eq_or_ne (ρ ^ (p - 1)) 0 with h0 | h0
    · rw [h0, mul_zero]
      exact zero_le
    rw [← le_div_iff₀ (zero_lt_iff.2 h0)]
    refine Valuation.map_sum_le _ fun j hj => ?_
    rw [le_div_iff₀ (zero_lt_iff.2 h0)]
    have hjl : j ≠ l := Finset.ne_of_mem_erase hj
    have hjp := j.isLt
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hjl) with hlt | hgt
    · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_mul, map_zero, zero_mul]
      exact zero_le
    · have hj' := ih (p - 1 - (j : ℕ)) (by omega) j rfl
      refine le_trans (mul_le_mul_left ?_ _) hj'
      rw [map_mul]
      calc V.valuation ((j : ℕ).choose l : F) * V.valuation (β j)
          ≤ 1 * V.valuation (β j) :=
            mul_le_mul_left ((V.valuation_le_one_iff _).2 (_root_.natCast_mem V _)) _
        _ = V.valuation (β j) := one_mul _
  rw [hsplit]
  have hsub := V.valuation.map_sub S T
  rcases max_choice (V.valuation S) (V.valuation T) with hm | hm
  · rw [hm] at hsub
    exact le_trans (mul_le_mul_left hsub _) h1
  · rw [hm] at hsub
    exact le_trans (mul_le_mul_left hsub _) h2

end Descend

/-! ### The grading over `k(x, t₁)` -/

section Field

variable {k F : Type*} [Field k] [Field F] [Algebra k F] (p : ℕ) [Fact p.Prime] [IsAlgClosed k]
  [CharP k p] {V : ValuationSubring F} {m : ℕ} {x : Fin m → F} {t₁ : F}

/-- **The grading in the direction of `t₁` for polynomials** (Steps 3 and 4 of Proof B of Theorem H6.5 of the research note). Let `P_{a,j}` be polynomials over `K₀ = k(x)`, let `γ_j = ∑_a P_{a,j}(t₁)^p x^a`, and let `g = ∑_{a, j} P_{a,j}(t₁)^p x^a t₁^j`. Then `v(γ_j t₁^j) v(e / t₁)^(p - 1) ≤ v(g)` for each `j`. -/
theorem valuation_le_of_polynomial (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    (hx : IsValueIndependent V x)
    (hnb : ∀ a ∈ adjoin k (Set.range x), ∃ a' ∈ adjoin k (Set.range x),
      V.valuation (t₁ - a') < V.valuation (t₁ - a))
    {e : F} (he : e ≠ 0) (hfin : ∀ c ∈ adjoin k (Set.range x), V.valuation e ≤ V.valuation (t₁ - c))
    (P : (Fin m → Fin p) → Fin p → (adjoin k (Set.range x))[X]) (j : Fin p) :
    V.valuation ((∑ a, aeval t₁ (P a j) ^ p * ∏ i, x i ^ (a i : ℕ)) * t₁ ^ (j : ℕ)) *
        V.valuation (e / t₁) ^ (p - 1) ≤
      V.valuation (∑ a, ∑ j' : Fin p, aeval t₁ (P a j') ^ p * (∏ i, x i ^ (a i : ℕ)) *
        t₁ ^ (j' : ℕ)) := by
  classical
  have : CharP (adjoin k (Set.range x)) p :=
    charP_of_injective_algebraMap (algebraMap k (adjoin k (Set.range x))).injective p
  -- `t₁ ≠ 0` and `v(e / t₁) ≤ 1`
  have hev : V.valuation e ≤ V.valuation t₁ := by
    simpa using hfin 0 (zero_mem _)
  have ht0 : t₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at hev
    exact he hev
  have hρ : V.valuation (e / t₁) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))]
    exact hev
  -- the polynomial
  set cK : (Fin m → Fin p) → (adjoin k (Set.range x)) := fun a =>
    ∏ i, (⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩ : (adjoin k (Set.range x))) ^ (a i : ℕ) with hcK
  have hcKF : ∀ a, algebraMap (adjoin k (Set.range x)) F (cK a) = ∏ i, x i ^ (a i : ℕ) :=
    fun a => by simp [hcK, map_prod]
  set Pol : (adjoin k (Set.range x))[X] :=
    ∑ a, ∑ j : Fin p, C (cK a) * P a j ^ p * X ^ (j : ℕ) with hPol
  set g := ∑ a, ∑ j' : Fin p, aeval t₁ (P a j') ^ p * (∏ i, x i ^ (a i : ℕ)) * t₁ ^ (j' : ℕ)
    with hg
  set γ : Fin p → F := fun j => ∑ a, aeval t₁ (P a j) ^ p * ∏ i, x i ^ (a i : ℕ) with hγ
  have hPolg : aeval t₁ Pol = g := by
    simp only [hPol, hg, map_sum, map_mul, map_pow, aeval_C, aeval_X, hcKF]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hD : ∀ l : Fin p, aeval t₁ (hasseDeriv l Pol) =
      ∑ j : Fin p, ((j : ℕ).choose l : F) * γ j * t₁ ^ ((j : ℕ) - l) := by
    intro l
    rw [hPol, aeval_hasseDeriv_sum p t₁ cK P l]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hγ, hcKF]
    congr 2
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  -- the Taylor bound
  have htay := T4TaylorBound.taylorBound V p hk hV hx hnb he hfin
  have hT : ∀ l : Fin p, V.valuation (aeval t₁ (hasseDeriv l Pol)) * V.valuation e ^ (l : ℕ) ≤
      V.valuation g := by
    intro l
    by_cases hP0 : Pol = 0
    · rw [hP0, map_zero, map_zero, map_zero, zero_mul]
      exact zero_le
    rcases Nat.eq_zero_or_pos (l : ℕ) with hl | hl
    · rw [hl, hasseDeriv_zero', pow_zero, mul_one, hPolg]
    · rw [← hPolg]
      exact le_of_lt (htay.2 Pol hP0 l hl)
  -- the descending induction
  have hS : ∀ l : Fin p, V.valuation (∑ j : Fin p, ((j : ℕ).choose l : F) * (γ j * t₁ ^ (j : ℕ))) *
      V.valuation (e / t₁) ^ (l : ℕ) ≤ V.valuation g := by
    intro l
    have hsum : ∑ j : Fin p, ((j : ℕ).choose l : F) * (γ j * t₁ ^ (j : ℕ)) =
        t₁ ^ (l : ℕ) * aeval t₁ (hasseDeriv l Pol) := by
      rw [hD, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjl : (l : ℕ) ≤ j
      · rw [← pow_mul_pow_sub t₁ hjl]
        ring
      · rw [Nat.choose_eq_zero_of_lt (not_le.1 hjl), Nat.cast_zero]
        ring
    have hval : V.valuation (t₁ ^ (l : ℕ) * aeval t₁ (hasseDeriv l Pol)) *
        V.valuation (e / t₁) ^ (l : ℕ) =
        V.valuation (aeval t₁ (hasseDeriv l Pol)) * V.valuation e ^ (l : ℕ) := by
      rw [← map_pow, ← map_mul, ← map_pow, ← map_mul]
      congr 1
      rw [mul_comm (t₁ ^ (l : ℕ)) _, mul_assoc, ← mul_pow, mul_div_cancel₀ e ht0]
    rw [hsum, hval]
    exact hT l
  exact valuation_mul_pow_le_of_choose V (fun j => γ j * t₁ ^ (j : ℕ)) hρ hS j

omit [IsAlgClosed k] in
/-- Each element of `k(x, t₁)` is `r(t₁) / s(t₁)` with polynomials `r, s` over `k(x)` and `s(t₁) ≠ 0`. -/
theorem exists_mul_eq_aeval {c : F} (hc : c ∈ adjoin k (insert t₁ (Set.range x))) :
    ∃ r s : (adjoin k (Set.range x))[X], aeval t₁ s ≠ 0 ∧ c * aeval t₁ s = aeval t₁ r := by
  have hE : adjoin k (insert t₁ (Set.range x)) =
      (adjoin (adjoin k (Set.range x)) {t₁}).restrictScalars k := by
    rw [adjoin_adjoin_left, Set.insert_eq, Set.union_comm]
  rw [hE, mem_restrictScalars, mem_adjoin_simple_iff] at hc
  obtain ⟨r, s, hrs⟩ := hc
  by_cases hs : aeval t₁ s = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hrs, hs, div_zero, zero_mul, map_zero]
  · exact ⟨r, s, hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩

omit [IsAlgClosed k] [CharP k p] in
/-- **The grading by `x`** (Volume 9, Lemma 4.3.5, part 1, and Lemma 9.6.12, part 2). Let each nonzero element of `F` have the value of a Laurent monomial in `x`, and let these values be free. Then each term of `∑_a b_a^p x^a` has a value at most the value of the sum. -/
theorem valuation_pow_mul_le_sum (hx0 : ∀ i, x i ≠ 0)
    (hgen : ∀ y : F, y ≠ 0 → ∃ n : Fin m → ℤ, V.valuation y = ∏ i, V.valuation (x i) ^ n i)
    (hinj : ∀ n n' : Fin m → ℤ, ∏ i, V.valuation (x i) ^ n i = ∏ i, V.valuation (x i) ^ n' i →
      n = n')
    (b : (Fin m → Fin p) → F) (a : Fin m → Fin p) :
    V.valuation (b a ^ p * ∏ i, x i ^ (a i : ℕ)) ≤
      V.valuation (∑ a', b a' ^ p * ∏ i, x i ^ (a' i : ℕ)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hne := valuation_monomial_mul_pow_ne (p := p) V.valuation x hx0 hgen hinj
  rw [valuation_sum_eq_sup' V.valuation Finset.univ_nonempty]
  · exact Finset.le_sup' (fun a' => V.valuation (b a' ^ p * ∏ i, x i ^ (a' i : ℕ))) (mem_univ a)
  · intro a₁ _ a₂ _ heq h0
    by_contra hne12
    have hb1 : b a₁ ≠ 0 := fun h => h0 (by rw [h, zero_pow (Fact.out : p.Prime).ne_zero,
      zero_mul, map_zero])
    have hb2 : b a₂ ≠ 0 := fun h => h0 (by rw [heq, h, zero_pow (Fact.out : p.Prime).ne_zero,
      zero_mul, map_zero])
    apply hne a₁ a₂ hne12 (b a₁) (b a₂) hb1 hb2
    rw [map_mul, map_mul, map_pow, map_pow] at heq
    rw [mul_comm, heq, mul_comm]

/-- **The grading over `k(x, t₁)`** (Proof B of Theorem H6.5 of the research note, Steps 2 to 4). In the data of Part T5-R, let `e ≠ 0` have `v(e) ≤ v(t₁ - c)` for each `c ∈ K₀`. Let each `c_{a,j}` lie in `E = k(x, t₁)`. Then each component of `g = ∑_{a, j} c_{a,j}^p x^a t₁^j` has `v(c_{a,j}^p x^a t₁^j) v(e / t₁)^(p - 1) ≤ v(g)`. -/
theorem valuation_le_of_mem_adjoin (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1)
    {t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) {e : F} (he : e ≠ 0)
    (hfin : ∀ c ∈ adjoin k (Set.range x), V.valuation e ≤ V.valuation (t₁ - c))
    (c : (Fin m → Fin p) → Fin p → F)
    (hc : ∀ a j, c a j ∈ adjoin k (insert t₁ (Set.range x))) (a : Fin m → Fin p) (j : Fin p) :
    V.valuation (c a j ^ p * (∏ i, x i ^ (a i : ℕ)) * t₁ ^ (j : ℕ)) *
        V.valuation (e / t₁) ^ (p - 1) ≤
      V.valuation (∑ a', ∑ j' : Fin p, c a' j' ^ p * (∏ i, x i ^ (a' i : ℕ)) *
        t₁ ^ (j' : ℕ)) := by
  classical
  obtain ⟨hx, himm, htr, himmF, -⟩ := hd
  set K₀ := adjoin k (Set.range x) with hK₀
  -- no best approximation in `K₀`
  have hnb : ∀ a ∈ K₀, ∃ a' ∈ K₀, V.valuation (t₁ - a') < V.valuation (t₁ - a) := by
    intro a ha
    refine T4TaylorBound.exists_valuation_sub_lt_of_isImmediateOver V himm ha ?_
    intro h0
    apply htr
    rw [sub_eq_zero.1 h0, show a = algebraMap K₀ F ⟨a, ha⟩ from rfl]
    exact isAlgebraic_algebraMap _
  -- the values of `F`
  have hgen : ∀ y : F, y ≠ 0 → ∃ n : Fin m → ℤ, V.valuation y = ∏ i, V.valuation (x i) ^ n i := by
    intro y hy
    obtain ⟨c₁, hc₁, hv₁⟩ := himmF.1 y mem_top
    obtain ⟨c₂, hc₂, hv₂⟩ := himm.1 c₁ hc₁
    have hc₂0 : c₂ ≠ 0 := by
      rintro rfl
      rw [map_zero, Valuation.zero_iff] at hv₂
      rw [hv₂, map_zero, Valuation.zero_iff] at hv₁
      exact hy hv₁
    obtain ⟨n, hn⟩ := T5Bridge.IsValueIndependent.exists_valuation_eq hk hx hc₂ hc₂0
    refine ⟨n, ?_⟩
    rw [hv₁, hv₂, hn, map_prod]
    exact Finset.prod_congr rfl fun i _ => map_zpow₀ _ _ _
  have hinj : ∀ n n' : Fin m → ℤ, ∏ i, V.valuation (x i) ^ n i = ∏ i, V.valuation (x i) ^ n' i →
      n = n' := by
    intro n n' h
    have hg : ∀ i, V.valuation (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).2 (hx.1 i)
    have h0 : ∏ i, V.valuation (x i) ^ n' i ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hg i)
    have h1 : V.valuation (∏ i, x i ^ (n - n') i) = 1 := by
      rw [map_prod]
      simp only [map_zpow₀, Pi.sub_apply, zpow_sub₀ (hg _), Finset.prod_div_distrib, h,
        div_self h0]
    have h2 := hx.2 _ h1
    funext i
    have h3 := congrFun h2 i
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h3
    exact h3
  -- reduction to the sums `γ_j`
  set g := ∑ a', ∑ j' : Fin p, c a' j' ^ p * (∏ i, x i ^ (a' i : ℕ)) * t₁ ^ (j' : ℕ) with hg
  have hxgr : V.valuation (c a j ^ p * (∏ i, x i ^ (a i : ℕ)) * t₁ ^ (j : ℕ)) ≤
      V.valuation ((∑ a', c a' j ^ p * ∏ i, x i ^ (a' i : ℕ)) * t₁ ^ (j : ℕ)) := by
    calc V.valuation (c a j ^ p * (∏ i, x i ^ (a i : ℕ)) * t₁ ^ (j : ℕ))
        = V.valuation (c a j ^ p * ∏ i, x i ^ (a i : ℕ)) * V.valuation (t₁ ^ (j : ℕ)) :=
          map_mul _ _ _
      _ ≤ V.valuation (∑ a', c a' j ^ p * ∏ i, x i ^ (a' i : ℕ)) * V.valuation (t₁ ^ (j : ℕ)) :=
          mul_le_mul_left (valuation_pow_mul_le_sum p hx.1 hgen hinj (fun a' => c a' j) a) _
      _ = _ := (map_mul _ _ _).symm
  refine le_trans (mul_le_mul_left hxgr _) ?_
  -- clearing the denominators
  have hrs : ∀ q : (Fin m → Fin p) × Fin p, ∃ r s : K₀[X], aeval t₁ s ≠ 0 ∧
      c q.1 q.2 * aeval t₁ s = aeval t₁ r := fun q => exists_mul_eq_aeval (hc q.1 q.2)
  choose r s hs0 hrs using hrs
  set h : F := ∏ q, aeval t₁ (s q) with hh
  have hh0 : h ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => hs0 q
  set P : (Fin m → Fin p) → Fin p → K₀[X] := fun a j =>
    r (a, j) * ∏ q ∈ univ.erase (a, j), s q with hP
  have hPc : ∀ a j, aeval t₁ (P a j) = h * c a j := by
    intro a j
    rw [hP, map_mul, map_prod, hh, ← Finset.mul_prod_erase univ _ (mem_univ (a, j)), ← hrs (a, j)]
    ring
  have key := valuation_le_of_polynomial p hk hV hx hnb he hfin P j
  simp only [hPc, mul_pow] at key
  have e1 : (∑ a', h ^ p * c a' j ^ p * ∏ i, x i ^ (a' i : ℕ)) * t₁ ^ (j : ℕ) =
      h ^ p * ((∑ a', c a' j ^ p * ∏ i, x i ^ (a' i : ℕ)) * t₁ ^ (j : ℕ)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    ring
  have e2 : ∑ a', ∑ j' : Fin p, h ^ p * c a' j' ^ p * (∏ i, x i ^ (a' i : ℕ)) * t₁ ^ (j' : ℕ) =
      h ^ p * g := by
    rw [hg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    ring
  rw [e1, e2, map_mul V.valuation (h ^ p), map_mul V.valuation (h ^ p), mul_assoc] at key
  have hv0 : 0 < V.valuation (h ^ p) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ hh0))
  exact le_of_mul_le_mul_left key hv0

end Field

/-! ### The grading over the henselization -/

section Henselization

variable {k F Ω : Type*} [Field k] [Field F] [Algebra k F] [Field Ω] [Algebra k Ω] [Algebra F Ω]
  [IsScalarTower k F Ω] (p : ℕ) [Fact p.Prime] [IsAlgClosed k] [CharP k p] [IsAlgClosed Ω]
  [Algebra.IsAlgebraic F Ω] {V : ValuationSubring F} {W : ValuationSubring Ω}

open T1DescentAssembly in
/-- **The grading over `N₁`** (Step 1 of Proof B of Theorem H6.5 of the research note). In the data of Part T5-R, let `e ≠ 0` have `v(e) ≤ v(t₁ - c)` for each `c ∈ K₀`, and put `y₀ = (e / t₁)^(p - 1)`. Let each `c_{a,j}` lie in the henselization `N₁` of `k(x, t₁)` in `Ω`. Then each component of `g = ∑_{a, j} c_{a,j}^p x^a t₁^j` has `v(c_{a,j}^p x^a t₁^j) v(y₀) ≤ v(g)`. -/
theorem valuation_le_of_mem_henselization (hW : W.comap (algebraMap F Ω) = V)
    (hk : ∀ a : k, algebraMap k F a ∈ V) (hV : ringKrullDim V = 1) {m : ℕ} {x : Fin m → F}
    {t₁ t₂ : F} (hd : IsRationalSecondLevel k V x t₁ t₂) {e : F} (he : e ≠ 0)
    (hfin : ∀ c ∈ adjoin k (Set.range x), V.valuation e ≤ V.valuation (t₁ - c))
    (c : (Fin m → Fin p) → Fin p → Ω)
    (hc : ∀ a j, c a j ∈ henselization W.valuation (T5Assembly.baseIn k Ω x t₁))
    (a : Fin m → Fin p) (j : Fin p) :
    W.valuation (c a j ^ p * (∏ i, algebraMap F Ω (x i) ^ (a i : ℕ)) *
        algebraMap F Ω t₁ ^ (j : ℕ)) *
        W.valuation ((algebraMap F Ω e / algebraMap F Ω t₁) ^ (p - 1)) ≤
      W.valuation (∑ a', ∑ j' : Fin p, c a' j' ^ p * (∏ i, algebraMap F Ω (x i) ^ (a' i : ℕ)) *
        algebraMap F Ω t₁ ^ (j' : ℕ)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  set ι := algebraMap F Ω with hι
  set y₀ : Ω := (ι e / ι t₁) ^ (p - 1) with hy₀
  have hyF : y₀ = ι ((e / t₁) ^ (p - 1)) := by
    rw [hy₀, map_pow, map_div₀]
  -- `t₁ ≠ 0` and `v(y₀) ≤ 1`
  have hev : V.valuation e ≤ V.valuation t₁ := by
    simpa using hfin 0 (zero_mem _)
  have ht0 : t₁ ≠ 0 := by
    intro h0
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at hev
    exact he hev
  have hy0 : y₀ ≠ 0 := by
    rw [hyF]
    exact (map_ne_zero ι).2 (pow_ne_zero _ (div_ne_zero he ht0))
  have hy1 : W.valuation y₀ ≤ 1 := by
    have h1 : V.valuation ((e / t₁) ^ (p - 1)) ≤ V.valuation 1 := by
      rw [map_pow, map_one]
      refine pow_le_one' ?_ _
      rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))]
      exact hev
    rw [valuation_le_iff_of_comap_eq hW, map_one, map_one, ← hyF] at h1
    exact h1
  set X : (Fin m → Fin p) → Fin p → Ω := fun a j =>
    (∏ i, ι (x i) ^ (a i : ℕ)) * ι t₁ ^ (j : ℕ) with hX
  have hX0 : ∀ a j, X a j ≠ 0 := by
    intro a j
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ?_)
      (pow_ne_zero _ ((map_ne_zero ι).2 ht0))
    exact (map_ne_zero ι).2 (hd.1.1 i)
  set g := ∑ a', ∑ j' : Fin p, c a' j' ^ p * (∏ i, ι (x i) ^ (a' i : ℕ)) * ι t₁ ^ (j' : ℕ)
    with hg
  set u₀ := c a j ^ p * (∏ i, ι (x i) ^ (a i : ℕ)) * ι t₁ ^ (j : ℕ) with hu₀
  by_contra hlt
  rw [not_le] at hlt
  have hu0 : u₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hlt
    exact lt_irrefl _ (lt_of_le_of_lt zero_le hlt)
  set r := u₀ * y₀ with hr
  have hr0 : r ≠ 0 := mul_ne_zero hu0 hy0
  have hwr0 : W.valuation r ≠ 0 := (Valuation.ne_zero_iff _).2 hr0
  -- the approximations in `E`
  have harch : ∀ e y : Ω, W.valuation e < 1 → y ≠ 0 → ∃ n : ℕ, W.valuation e ^ n < W.valuation y :=
    fun _ _ he hy => exists_valuation_pow_lt_of_comap_eq hW hV he hy
  choose s hs using fun a j => IsAlgClosed.exists_pow_nat_eq (r / X a j)
    (Fact.out : p.Prime).pos
  have hs0 : ∀ a j, s a j ≠ 0 := by
    intro a j h0
    have := hs a j
    rw [h0, zero_pow (Fact.out : p.Prime).ne_zero, eq_comm, div_eq_zero_iff] at this
    exact this.elim hr0 (hX0 a j)
  have happrox : ∀ a j, ∃ d : F, d ∈ adjoin k (insert t₁ (Set.range x)) ∧
      W.valuation (c a j - ι d) < W.valuation (s a j) := by
    intro a j
    obtain ⟨d, hd, hlt⟩ := exists_valuation_sub_lt_of_mem_henselization W harch _ (hc a j) (hs0 a j)
    obtain ⟨d₀, hd₀, rfl⟩ := (IntermediateField.mem_map _).1 hd
    exact ⟨d₀, hd₀, hlt⟩
  choose d hdE hdlt using happrox
  -- each component changes by less than `v(r)`
  have herr : ∀ a j, W.valuation ((c a j ^ p - ι (d a j) ^ p) * X a j) < W.valuation r := by
    intro a j
    rw [← sub_pow_char, map_mul, map_pow]
    calc W.valuation (c a j - ι (d a j)) ^ p * W.valuation (X a j)
        < W.valuation (s a j) ^ p * W.valuation (X a j) := by
          have hX : 0 < W.valuation (X a j) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hX0 a j))
          refine mul_lt_mul_of_pos_right ?_ hX
          exact pow_lt_pow_left₀ (hdlt a j) zero_le (Fact.out : p.Prime).ne_zero
      _ = W.valuation r := by
          rw [← map_pow, hs a j, ← map_mul, div_mul_cancel₀ _ (hX0 a j)]
  -- the new sum and the new component come from `F`
  set g₀ : F := ∑ a', ∑ j' : Fin p, d a' j' ^ p * (∏ i, x i ^ (a' i : ℕ)) * t₁ ^ (j' : ℕ) with hg₀
  set u₁ : F := d a j ^ p * (∏ i, x i ^ (a i : ℕ)) * t₁ ^ (j : ℕ) with hu₁
  have hE : W.valuation (ι u₁) * W.valuation y₀ ≤ W.valuation (ι g₀) := by
    have h := valuation_le_of_mem_adjoin p hk hV hd he hfin d hdE a j
    rw [← map_pow, ← map_mul, valuation_le_iff_of_comap_eq hW] at h
    rw [← map_mul, hyF, ← map_mul]
    exact h
  have hιg₀ : ι g₀ = ∑ a', ∑ j' : Fin p, ι (d a' j') ^ p * X a' j' := by
    simp only [hg₀, hX, map_sum, map_mul, map_pow, map_prod]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  have hιu₁ : ι u₁ = ι (d a j) ^ p * X a j := by
    simp only [hu₁, hX, map_mul, map_pow, map_prod]
    ring
  have hgX : g = ∑ a', ∑ j' : Fin p, c a' j' ^ p * X a' j' := by
    simp only [hg, hX]
    refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  have hu₀X : u₀ = c a j ^ p * X a j := by
    simp only [hu₀, hX]
    ring
  -- `v(g₀) < v(r)`
  have hwg : W.valuation g < W.valuation r := by
    rw [hr, map_mul]
    exact hlt
  have hdiff : W.valuation (g - ι g₀) < W.valuation r := by
    rw [hgX, hιg₀, ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ hwr0 fun a' _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ hwr0 fun j' _ => ?_
    rw [← sub_mul]
    exact herr a' j'
  have hwg₀ : W.valuation (ι g₀) < W.valuation r := by
    have h := W.valuation.map_sub g (g - ι g₀)
    rw [sub_sub_cancel] at h
    exact lt_of_le_of_lt h (max_lt hwg hdiff)
  -- `v(u₁) = v(u₀)`
  have hru : W.valuation r ≤ W.valuation u₀ := by
    rw [hr, map_mul]
    calc W.valuation u₀ * W.valuation y₀ ≤ W.valuation u₀ * 1 := by gcongr
      _ = W.valuation u₀ := mul_one _
  have hwu : W.valuation (ι u₁) = W.valuation u₀ := by
    refine Valuation.map_eq_of_sub_lt _ ?_
    have h : ι u₁ - u₀ = -((c a j ^ p - ι (d a j) ^ p) * X a j) := by
      rw [hιu₁, hu₀X]
      ring
    rw [h, Valuation.map_neg]
    exact lt_of_lt_of_le (herr a j) hru
  -- the contradiction
  have : W.valuation r < W.valuation r := by
    calc W.valuation r = W.valuation (ι u₁) * W.valuation y₀ := by rw [hwu, hr, map_mul]
      _ ≤ W.valuation (ι g₀) := hE
      _ < W.valuation r := hwg₀
  exact lt_irrefl _ this

end Henselization

/-! ### The statement of box H6 -/

/-- **The approximate Frobenius grading holds** (HR3c of the plan, box H6, Theorem H6.5 of the research note, Proposition 9.6.13 of the handbook for `q = p` and `a = 0`). For each `p`, `Singularity.T5Assembly.ApproximateFrobeniusGrading p` holds, with the witness `y₀ = (e / t₁)^(p - 1)`, where `e` is the element of `Singularity.HasFiniteDistance`. -/
theorem approximateFrobeniusGrading_holds (p : ℕ) :
    T5Assembly.ApproximateFrobeniusGrading.{u} p := by
  intro hp k F Ω _ _ _ _ _ _ _ _ _ _ _ V W hW hk hV m x t₁ t₂ hd hlam
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hfin⟩ := hlam
  have ht0 : t₁ ≠ 0 := by
    intro h0
    have h := hfin 0 (zero_mem _)
    rw [h0, sub_zero, map_zero, le_zero_iff, Valuation.zero_iff] at h
    exact he h
  refine ⟨(algebraMap F Ω e / algebraMap F Ω t₁) ^ (p - 1), ?_, ?_⟩
  · exact pow_ne_zero _ (div_ne_zero ((_root_.map_ne_zero _).2 he) ((_root_.map_ne_zero _).2 ht0))
  · intro c hc a j
    exact valuation_le_of_mem_henselization p hW hk hV hd he hfin c hc a j

/-! ### The main theorems with no hypothesis for the grading -/

section Main

variable {p : ℕ}

/-- **The skeleton with the grading removed.** The skeleton of T5-HR, the termination of the algebraic type and the purely inseparable step give T5-HR, because the grading is proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The hypothesis `AlgebraicTypeTermination p` fails at `τ = 1`. The live form is `henselianRationalSecondLevel_of_restrictedSkeleton`. -/
theorem henselianRationalSecondLevel_of_skeleton (hS : T5Assembly.HenselianSkeleton.{u} p)
    (hT : T5Assembly.AlgebraicTypeTermination.{u} p)
    (hI : T5Assembly.PurelyInseparableSecondLevel.{u} p) :
    T5Assembly.HenselianRationalSecondLevel.{u} p :=
  hS (approximateFrobeniusGrading_holds p) hT hI

/-- **The restricted skeleton with the grading removed.** The restricted skeleton of T5-HR, (TERM) on cell 4 with `τ = 2`, (TERM) on the fields of (O) with `τ = 1` and the purely inseparable step give T5-HR, because the grading is proved. This is not a proof of T5-HR: the hypotheses are not proved. -/
theorem henselianRationalSecondLevel_of_restrictedSkeleton
    (hS : T5HenselDescent.RestrictedHenselianSkeleton.{u} p)
    (hT2 : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p)
    (hT1 : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p)
    (hI : T5Assembly.PurelyInseparableSecondLevel.{u} p) :
    T5Assembly.HenselianRationalSecondLevel.{u} p :=
  hS (approximateFrobeniusGrading_holds p) hT2 hT1 hI

/-- **The open hypotheses of Target T5 without the grading.** The open hypotheses of the descent, the weak second level exchange (WSLE), (TERM) on cell 4 with `τ = 2`, (TERM) on the fields of (O) with `τ = 1`, the purely inseparable step (HR5) and the restricted skeleton of T5-HR. The grading (HR3c) is not here, because `approximateFrobeniusGrading_holds` proves it.

Each field is a live statement: none is known to be false. The field `terminationClassOTauOne` follows from the field `exchange` (`Singularity.T5GoodPairPDegree.terminationClassOTauOne_of_exchange`). The structure had the fields `SecondLevelExchange p`, `AlgebraicTypeTermination p` and `HenselianSkeleton p`. The first two are false at `τ = 1` (handbook Theorem 9.71.8), and the third is true with no content. The fields `exchange`, `terminationTauTwo`, `terminationClassOTauOne` and `skeleton` replace them. The restricted skeleton is a new named open statement: the paper route does not prove it at `τ = 1`. -/
structure T5OpenHypotheses (p : ℕ) : Prop
    extends T5AssemblyDischarged.T5DescentOpenHypotheses.{u} p where
  /-- The statement WSLE (`Singularity.T5CellThree.WeakSecondLevelExchange`). It is equivalent to "(O) is empty". -/
  exchange : T5CellThree.WeakSecondLevelExchange.{u} p
  /-- HR4 on cell 4 with `τ = 2`. -/
  terminationTauTwo : T5HenselDescent.AlgebraicTypeTerminationTauTwo.{u} p
  /-- HR4 on the fields of (O) with `τ = 1`. This field follows from the field `exchange`: WSLE is equivalent to "(O) is empty", and an empty class (O) makes this statement true with no content (`Singularity.T5GoodPairPDegree.terminationClassOTauOne_of_exchange`). Under Theorem 9.8.4, the negative answer to Question 9.11.21 and Theorem B of the referee report on the henselian good pairs, it is equivalent to "(O) has no field with `τ = 1`" (`Singularity.T5GoodPairPDegree.algebraicTypeTerminationClassOTauOne_iff_classOTauOneEmpty`). -/
  terminationClassOTauOne : T5ClassO.AlgebraicTypeTerminationClassOTauOne.{u} p
  /-- HR5. -/
  inseparable : T5Assembly.PurelyInseparableSecondLevel.{u} p
  /-- The restricted skeleton of T5-HR. -/
  skeleton : T5HenselDescent.RestrictedHenselianSkeleton.{u} p

/-- **The open hypotheses with the grading.** The hypotheses `T5OpenHypotheses p` give the hypotheses of `Singularity.T5AssemblyDischarged`. -/
theorem T5OpenHypotheses.toT5OpenHypotheses (h : T5OpenHypotheses.{u} p) :
    T5AssemblyDischarged.T5OpenHypotheses.{u} p where
  toT5DescentOpenHypotheses := h.toT5DescentOpenHypotheses
  grading := approximateFrobeniusGrading_holds p
  inseparable := h.inseparable

/-- **The statement of Part T5-R from the open hypotheses** (box A1 of the plan), with no hypothesis for the grading. WSLE gives the case of algebraic type (`Singularity.T5CellThree.propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange`), and the case of transcendental type is proved (`Singularity.T5Transcendental.propertyMSecondLevelTranscendental_holds`). This is not a proof of Part T5-R: WSLE is not proved. -/
theorem propertyMSecondLevel_of_hypotheses (h : T5OpenHypotheses.{u} p) :
    PropertyMSecondLevel.{u} p :=
  propertyMSecondLevel_of_cases
    (T5CellThree.propertyMSecondLevelAlgebraic_of_weakSecondLevelExchange h.exchange)
    (T5Transcendental.propertyMSecondLevelTranscendental_holds p)

/-- **The statement T5-HR from the open hypotheses** (box A4 of the plan), with no hypothesis for the grading. The restricted skeleton applies to the grading, the two live forms of (TERM) and the purely inseparable step. This is not a proof of T5-HR: the hypotheses are not proved. -/
theorem henselianRationalSecondLevel_of_hypotheses (h : T5OpenHypotheses.{u} p) :
    T5Assembly.HenselianRationalSecondLevel.{u} p :=
  henselianRationalSecondLevel_of_restrictedSkeleton h.skeleton h.terminationTauTwo
    h.terminationClassOTauOne h.inseparable

/-- **The hypotheses of Target T5 from HR5.** The form of `Singularity.T5Termination.t5Hypotheses_of_secondLevelExchange` with no hypothesis for the grading. The name stays, because other files cite it. The hypotheses SLE and the skeleton are not needed any more, because `Singularity.T5Assembly.T5Hypotheses` has no field for them. -/
theorem t5Hypotheses_of_secondLevelExchange (hI : T5Assembly.PurelyInseparableSecondLevel.{u} p) :
    T5Assembly.T5Hypotheses.{u} p :=
  T5Termination.t5Hypotheses_of_secondLevelExchange (approximateFrobeniusGrading_holds p) hI

/-- **The open hypotheses of Target T5 from HR5.** The form of `Singularity.T5Termination.t5OpenHypotheses_of_secondLevelExchange` with no hypothesis for the grading. -/
theorem t5OpenHypotheses_of_secondLevelExchange
    (hI : T5Assembly.PurelyInseparableSecondLevel.{u} p) :
    T5AssemblyDischarged.T5OpenHypotheses.{u} p :=
  T5Termination.t5OpenHypotheses_of_secondLevelExchange (approximateFrobeniusGrading_holds p) hI

/-- **The statement T5-HR from SLE, HR5 and the skeleton** (box A4 of the plan in a conditional form). The form of `Singularity.T5Termination.henselianRationalSecondLevel_of_secondLevelExchange` with no hypothesis for the grading. This is not a proof of T5-HR: SLE, HR5 and the skeleton are not proved.

vacuous: the hypothesis is false (handbook Theorem 9.71.8). The live form is `henselianRationalSecondLevel_of_hypotheses`. -/
theorem henselianRationalSecondLevel_of_secondLevelExchange
    (hE : T5Assembly.SecondLevelExchange.{u} p) (hI : T5Assembly.PurelyInseparableSecondLevel.{u} p)
    (hS : T5Assembly.HenselianSkeleton.{u} p) : T5Assembly.HenselianRationalSecondLevel.{u} p :=
  T5Termination.henselianRationalSecondLevel_of_secondLevelExchange hE
    (approximateFrobeniusGrading_holds p) hI hS

end Main

end T5FrobeniusGrading

end Singularity

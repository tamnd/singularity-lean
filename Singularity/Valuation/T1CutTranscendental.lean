/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.KaplanskyAlgebraic
import Singularity.Valuation.T1MonomialAlgMax
import Singularity.Valuation.T1CaseOneOddDominant

/-!
# The values near a cut over an algebraically maximal base

This file is part of the Lean proof of Target T1 (milestone S10, issue #509). It proves the two named hypotheses `Singularity.T1CaseOneOddDominant.CutValueConstant` (Volume 9, Corollary 4.2.24 in cut form) and `Singularity.T1CaseOneOddDominant.CutTaylorBound` (Lemma 4.2.26, the lower half, in cut form) for a prime `p`. Then `OddDominantRepresentative` and `CaseOneIrrational` follow from `RadicalComponentDistance` alone.

## The setting

Let `K` be a field, let `Ω` be an algebraically closed field over `K`, and let `u` be a valuation of `Ω`. The valuations are multiplicative, so a smaller value means a nearer element. Let `K` be algebraically maximal in `Ω` (`Singularity.IsAlgebraicallyMaximalIn`), and let `t ∈ Ω`. Assume that no value `u(t - b)` with `b ∈ K` is the smallest. This holds if the values have no greatest lower bound in the value group (`Singularity.exists_lt_of_not_isGLB_range`). The rank of `u` is arbitrary. In Target T1, `K` is the base `B = k(z)^h` and `t` is the coordinate `θ₀`.

## The proof

1. The element `t` is transcendental over `K`. If `t` is algebraic over `K`, then `t` has a best approximation in `K` (Kaplansky, `Singularity.exists_bestApprox_of_isAlgebraicallyMaximalIn`).
2. No root `γ ∈ Ω` of a nonzero `P ∈ K[X]` is a limit, that is, no root has `u(γ - t) < u(t - a)` for each `a ∈ K`. Otherwise `u(γ - a) = u(t - a)` for each `a`, so `γ` is algebraic over `K` with no best approximation in `K`.
3. So the value of each polynomial over `K` is constant near `t` (Kaplansky, Lemma 5, `Singularity.exists_eventually_valuation_eval_eq`). By the lemma of Kaplansky on the Taylor expansion (Lemma 8, `Singularity.eventually_valuation_eval₂_eq_of_hasseDeriv`), the constant is `u(P(t))`, and this is not `0` by step 1. This is Corollary 4.2.24 in cut form.
4. The Taylor bound. Let `P ∈ Ω[X]`, let `u(P(t)) ≠ 0`, and let the value of `P` be constant near `t` on the points `x a`. Near `t` the nonzero Taylor terms `u(P^[i](t)) u(t - x a) ^ i` with `i ≥ 1` are pairwise different (`Singularity.CutEventually.mul_pow_ne`). Take `a₁` near `t` and `a₂` nearer to `t` than `a₁`. If some term at `a₂` is at least `u(P(t))`, then the largest term `T` at `a₁` is larger than `u(P(t))`, so `u(P(x a₁)) = T`. Each term at `a₂` is less than `T`, so `u(P(x a₂)) < T`. This contradicts the constant value.
5. The coefficients of a polynomial `G` over `K_E = B(y)` with `y ^ (p ^ n) = z` are not in `B`. But in characteristic `p` the `p ^ n`-th power of each element of `K_E` lies in `B` (`Singularity.T1DominanceAtValue.pow_mem_of_mem_sup`). So `G(s) ^ (p ^ n) = H(s)` for each `s ∈ Ω` and some `H ∈ B[X]` (`Singularity.exists_aeval_eq_eval_pow`). The value of `H` is constant near `t` by step 3, and the `p ^ n`-th power is injective on the values. So the value of `G` is constant near `t` on the points of `B`, and step 4 applies to `G - e`.

## Main results

* `Singularity.transcendental_of_isAlgebraicallyMaximalIn`: step 1.
* `Singularity.cutEventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn`: Corollary 4.2.24 in cut form over a general algebraically maximal base.
* `Singularity.exists_valuation_hasseDeriv_mul_pow_lt_of_cutEventually`: the Taylor bound of step 4 for a general cut.
* `Singularity.exists_valuation_hasseDeriv_mul_pow_lt_sub_of_isAlgebraicallyMaximalIn`: Lemma 4.2.26, the lower half, in cut form, for the polynomials whose coefficients have their `p ^ n`-th powers in an algebraically maximal base.
* `Singularity.T1CutTranscendental.cutValueConstant_holds`: `CutValueConstant p r` for a prime `p`.
* `Singularity.T1CutTranscendental.cutTaylorBound_holds`: `CutTaylorBound p r` for a prime `p`.
* `Singularity.T1CutTranscendental.oddDominantRepresentative_of_radicalComponentDistance`: `RadicalComponentDistance p r` implies `OddDominantRepresentative p r`.
* `Singularity.T1CutTranscendental.caseOneIrrational_of_radicalComponentDistance`: `RadicalComponentDistance p r` implies `CaseOneIrrational p r`.
* `Singularity.T1CutTranscendental.localUniformizationDefectOneFinitelyGenerated_of_radicalComponentDistance`: for a prime `p`, `RadicalComponentDistance p r` and `CaseOneRational p r` give the statement of Target T1.

## What is not proved

* `CutValueConstant p r` and `CutTaylorBound p r` are proved for a prime `p` only. The algebraic maximality of the base comes from `Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting`, which needs a prime `p`. The two statements do not assume a defect step. The reductions to `RadicalComponentDistance` hold for each `p`, because a defect step makes `p` prime.
* `RadicalComponentDistance` is proved in `Singularity/Valuation/T2RadicalBase.lean` (`Singularity.T2RadicalBase.radicalComponentDistance_holds`). `CaseOneRational` is not proved.
* Target T1 of the milestone S10 is not proved. Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Corollary 4.2.24, Lemma 4.2.26 and Theorem 4.4.4, the proof, Case 1.
* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), Lemmas 5 and 8 and Theorem 3.
-/

open Finset Polynomial

namespace Singularity

/-! ### The values near `t` over an algebraically maximal base -/

section ValueConstant

variable {K Ω Γ₀ : Type*} [Field K] [Field Ω] [Algebra K Ω] [LinearOrderedCommGroupWithZero Γ₀]
  {u : Valuation Ω Γ₀} {t : Ω}

/-- **No minimum.** If the values `u(t - b)` with `b ∈ K` have no greatest lower bound, then none of them is the smallest. -/
theorem exists_lt_of_not_isGLB_range
    (hirr : ∀ ℓ : Γ₀, ¬ IsGLB (Set.range fun b : K => u (t - algebraMap K Ω b)) ℓ) (b : K) :
    ∃ a : K, u (t - algebraMap K Ω a) < u (t - algebraMap K Ω b) := by
  by_contra hno
  push Not at hno
  exact hirr _ (IsLeast.isGLB ⟨⟨b, rfl⟩, by rintro _ ⟨a, rfl⟩; exact hno a⟩)

/-- A property that holds for the filter of the approximations holds near `t` in the cut form. -/
theorem cutEventually_of_eventually_approxFilter
    (hno : ∀ b : K, ∃ a : K, u (t - algebraMap K Ω a) < u (t - algebraMap K Ω b)) {Q : K → Prop}
    (h : ∀ᶠ a in approxFilter (fun a : K => u (t - algebraMap K Ω a)), Q a) :
    CutEventually u t (algebraMap K Ω) Set.univ Q := by
  obtain ⟨a₀, h₀⟩ := eventually_approxFilter_iff.1 h
  obtain ⟨a₁, ha₁⟩ := hno a₀
  exact ⟨a₁, Set.mem_univ _, fun a _ ha => h₀ a (ha.trans_lt ha₁)⟩

variable [IsAlgClosed Ω]

/-- **The element is transcendental.** Let `K` be algebraically maximal in `Ω`, and let no value `u(t - b)` with `b ∈ K` be the smallest. Then `t` is transcendental over `K`, because an algebraic element has a best approximation in `K`. -/
theorem transcendental_of_isAlgebraicallyMaximalIn (hK : IsAlgebraicallyMaximalIn K u)
    (hno : ∀ b : K, ∃ a : K, u (t - algebraMap K Ω a) < u (t - algebraMap K Ω b)) :
    Transcendental K t := by
  intro ht
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn u hK ht
  obtain ⟨a, ha⟩ := hno b
  exact absurd ha (not_lt.2 (hb a))

/-- **No root is a limit.** Let `K` be algebraically maximal in `Ω`, and let no value `u(t - b)` with `b ∈ K` be the smallest. Let `γ` be a root of a nonzero `P ∈ K[X]`. Then some `a ∈ K` has `u(t - a) ≤ u(γ - t)`. Otherwise `u(γ - a) = u(t - a)` for each `a ∈ K`, and the algebraic element `γ` has no best approximation in `K`. -/
theorem exists_valuation_sub_le_of_isAlgebraicallyMaximalIn (hK : IsAlgebraicallyMaximalIn K u)
    (hno : ∀ b : K, ∃ a : K, u (t - algebraMap K Ω a) < u (t - algebraMap K Ω b)) {P : K[X]}
    (hP : P ≠ 0) {γ : Ω} (hγ : aeval γ P = 0) :
    ∃ a : K, u (t - algebraMap K Ω a) ≤ u (γ - t) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb⟩ := exists_bestApprox_of_isAlgebraicallyMaximalIn u hK ⟨P, hP, hγ⟩
  obtain ⟨a, ha⟩ := hno b
  have hab := hb a
  rw [valuation_sub_eq_of_lt u (hcon b), valuation_sub_eq_of_lt u (hcon a)] at hab
  exact absurd ha (not_lt.2 hab)

/-- **The value near `t`** (Kaplansky, Lemmas 5 and 8). Let `K` be algebraically maximal in `Ω`, and let no value `u(t - b)` with `b ∈ K` be the smallest. Then for each `P ∈ K[X]` the value `u(P(a))` is `u(P(t))` for each `a ∈ K` near `t`. -/
theorem eventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn
    (hK : IsAlgebraicallyMaximalIn K u)
    (hno : ∀ b : K, ∃ a : K, u (t - algebraMap K Ω a) < u (t - algebraMap K Ω b)) (P : K[X]) :
    ∀ᶠ a in approxFilter (fun a : K => u (t - algebraMap K Ω a)),
      u (algebraMap K Ω (P.eval a)) = u (aeval t P) := by
  have h := eventually_valuation_eval₂_eq_of_hasseDeriv (v := u.comap (algebraMap K Ω)) u
    (algebraMap K Ω) (fun _ => rfl) (d := fun a : K => u (t - algebraMap K Ω a)) (s := t)
    (fun _ => rfl) hno P fun j =>
      exists_eventually_valuation_eval_eq u _ fun hP _ hγ =>
        exists_valuation_sub_le_of_isAlgebraicallyMaximalIn hK hno hP hγ
  exact h.mono fun a ha => by simpa only [aeval_def, Valuation.comap_apply] using ha.1.symm

/-- **The values near `t` are constant** (Volume 9, Corollary 4.2.24 in cut form). Let `K` be algebraically maximal in `Ω`, and let no value `u(t - b)` with `b ∈ K` be the smallest. Then the value of each nonzero `P ∈ K[X]` is constant and nonzero near `t`: some `U ≠ 0` has `u(P(a)) = U` for each `a ∈ K` near `t`. The constant is `u(P(t))`. -/
theorem cutEventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn
    (hK : IsAlgebraicallyMaximalIn K u)
    (hno : ∀ b : K, ∃ a : K, u (t - algebraMap K Ω a) < u (t - algebraMap K Ω b)) {P : K[X]}
    (hP : P ≠ 0) :
    ∃ U ≠ 0, CutEventually u t (algebraMap K Ω) Set.univ fun a =>
      u (algebraMap K Ω (P.eval a)) = U :=
  ⟨u (aeval t P), fun h => transcendental_of_isAlgebraicallyMaximalIn hK hno
    ⟨P, hP, (Valuation.zero_iff u).1 h⟩,
    cutEventually_of_eventually_approxFilter hno
      (eventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn hK hno P)⟩

end ValueConstant

/-! ### The Taylor bound near `t` -/

section TaylorBound

variable {L Γ₀ ι : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] {w : Valuation L Γ₀}
  {t : L} {x : ι → L} {A : Set ι}

/-- **The Taylor bound in the cut form** (Volume 9, Lemma 4.2.26, the lower half). Let no value `w(t - x a)` with `a ∈ A` be the smallest, let `w(P(t)) ≠ 0`, and let the value of `P` at the points `x a` be constant near `t`. Then some `a ∈ A` has `w(P^[i](t)) w(t - x a) ^ i < w(P(t))` for each `1 ≤ i ≤ deg P`. -/
theorem exists_valuation_hasseDeriv_mul_pow_lt_of_cutEventually
    (hmin : ∀ a₀ ∈ A, ∃ a ∈ A, w (t - x a) < w (t - x a₀)) (P : L[X]) (hP : w (P.eval t) ≠ 0)
    (hval : ∃ U, CutEventually w t x A fun a => w (P.eval (x a)) = U) :
    ∃ a ∈ A, ∀ i ∈ Icc 1 P.natDegree,
      w ((hasseDeriv i P).eval t) * w (t - x a) ^ i < w (P.eval t) := by
  classical
  obtain ⟨U, hU⟩ := hval
  have hA : A.Nonempty := by
    obtain ⟨a, ha, -⟩ := hU
    exact ⟨a, ha⟩
  have hx0 : ∀ a ∈ A, w (t - x a) ≠ 0 := fun a ha h => by
    obtain ⟨a', _, h'⟩ := hmin a ha
    rw [h] at h'
    exact not_lt.2 zero_le h'
  -- Near `t` the nonzero Taylor terms at `t` are pairwise different.
  have hdom : CutEventually w t x A fun a => ∀ i ∈ Icc 1 P.natDegree,
      ∀ j ∈ Icc 1 P.natDegree, i ≠ j → w ((hasseDeriv i P).eval t) ≠ 0 →
        w ((hasseDeriv j P).eval t) ≠ 0 →
          w ((hasseDeriv i P).eval t) * w (t - x a) ^ i ≠
            w ((hasseDeriv j P).eval t) * w (t - x a) ^ j := by
    refine CutEventually.forall_finset hA _ fun i _ =>
      CutEventually.forall_finset hA _ fun j _ => ?_
    by_cases hij : i = j
    · exact CutEventually.of_forall hA fun _ _ h => absurd hij h
    · exact (CutEventually.mul_pow_ne hmin hx0 (u := fun _ => w ((hasseDeriv i P).eval t))
        (u' := fun _ => w ((hasseDeriv j P).eval t)) (CutEventually.of_forall hA fun _ _ => rfl)
        (CutEventually.of_forall hA fun _ _ => rfl) hij).mono fun _ _ h _ => h
  obtain ⟨a₁, ha₁, h₁⟩ := hdom.and hU
  obtain ⟨a₂, ha₂, h₂₁⟩ := hmin a₁ ha₁
  refine ⟨a₂, ha₂, fun i hi => ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hi1 : i ≠ 0 := by have := (mem_Icc.1 hi).1; omega
  have hβi : w ((hasseDeriv i P).eval t) ≠ 0 := fun h => by
    rw [h, zero_mul] at hle
    exact hP (le_antisymm hle zero_le)
  -- The largest term `T` at `a₁`.
  obtain ⟨k, hk, hmax⟩ := (Icc 1 P.natDegree).exists_max_image
    (fun k => w ((hasseDeriv k P).eval t) * w (t - x a₁) ^ k) ⟨i, hi⟩
  have hPT : w (P.eval t) < w ((hasseDeriv k P).eval t) * w (t - x a₁) ^ k :=
    hle.trans_lt ((mul_pow_lt_mul_pow hβi hi1 h₂₁).trans_le (hmax i hi))
  have hT0 : w ((hasseDeriv k P).eval t) * w (t - x a₁) ^ k ≠ 0 := (zero_le.trans_lt hPT).ne'
  have hβk : w ((hasseDeriv k P).eval t) ≠ 0 := fun h => hT0 (by rw [h, zero_mul])
  -- At `a₁` the term of index `k` dominates, so `w(P(x a₁)) = T`.
  have hs : w (x a₁ - t) = w (t - x a₁) := Valuation.map_sub_swap _ _ _
  have hsub1 : w (P.eval (x a₁) - P.eval t) =
      w ((hasseDeriv k P).eval t) * w (t - x a₁) ^ k := by
    rw [valuation_eval_sub_eval_eq_of_dominant w P t (x a₁) hk fun j hj hjk => ?_, hs]
    rw [hs]
    refine lt_of_le_of_ne (hmax j hj) fun heq => ?_
    by_cases hβj : w ((hasseDeriv j P).eval t) = 0
    · exact hT0 (by rw [← heq, hβj, zero_mul])
    · exact (h₁ a₁ ha₁ le_rfl).1 j hj k hk hjk hβj hβk heq
  have hval1 : w (P.eval (x a₁)) = w ((hasseDeriv k P).eval t) * w (t - x a₁) ^ k := by
    rw [show P.eval (x a₁) = (P.eval (x a₁) - P.eval t) + P.eval t by ring,
      Valuation.map_add_eq_of_lt_left _ (by rwa [hsub1]), hsub1]
  -- At `a₂` each term is less than `T`, so `w(P(x a₂)) < T`.
  have hsub2 : w (P.eval (x a₂) - P.eval t) <
      w ((hasseDeriv k P).eval t) * w (t - x a₁) ^ k := by
    rw [eval_sub_eval_eq_sum_hasseDeriv P le_rfl t (x a₂)]
    refine Valuation.map_sum_lt w hT0 fun j hj => ?_
    rw [map_mul, map_pow, Valuation.map_sub_swap]
    by_cases hβj : w ((hasseDeriv j P).eval t) = 0
    · rw [hβj, zero_mul]
      exact zero_lt_iff.2 hT0
    · exact (mul_pow_lt_mul_pow hβj (by have := (mem_Icc.1 hj).1; omega) h₂₁).trans_le
        (hmax j hj)
  have hval2 : w (P.eval (x a₂)) < w ((hasseDeriv k P).eval t) * w (t - x a₁) ^ k := by
    rw [show P.eval (x a₂) = (P.eval (x a₂) - P.eval t) + P.eval t by ring]
    exact (Valuation.map_add w _ _).trans_lt (max_lt hsub2 hPT)
  rw [← hval1, (h₁ a₁ ha₁ le_rfl).2, (h₁ a₂ ha₂ h₂₁.le).2] at hval2
  exact lt_irrefl _ hval2

end TaylorBound

/-! ### Coefficients with `p ^ n`-th powers in the base -/

section Frobenius

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} [ExpChar Ω p]

/-- **The `p ^ n`-th power of a polynomial value.** Let the `p ^ n`-th power of each coefficient of `P ∈ Ω[X]` lie in `K`. Then some `H ∈ K[X]` has `H(s) = P(s) ^ (p ^ n)` for each `s ∈ Ω`. -/
theorem exists_aeval_eq_eval_pow {n : ℕ} (P : Polynomial Ω)
    (hP : ∀ j, ∃ b : K, P.coeff j ^ p ^ n = algebraMap K Ω b) :
    ∃ H : K[X], ∀ s : Ω, aeval s H = P.eval s ^ p ^ n := by
  classical
  choose b hb using hP
  refine ⟨∑ j ∈ P.support, monomial (j * p ^ n) (b j), fun s => ?_⟩
  rw [eval_eq_sum, sum_def, sum_pow_char_pow, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [aeval_monomial, mul_pow, hb, ← pow_mul]

variable [IsAlgClosed Ω] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {u : Valuation Ω Γ₀}
  {t : Ω}

/-- **The Taylor bound over an algebraically maximal base** (Volume 9, Lemma 4.2.26, the lower half, in cut form). Let `K` be algebraically maximal in `Ω`, and let no value `u(t - b)` with `b ∈ K` be the smallest. Let the `p ^ n`-th power of each coefficient of `P ∈ Ω[X]` lie in `K`. Then some `a ∈ K` has `u(P^[i](t)) u(t - a) ^ i < u(P(t))` for each `1 ≤ i ≤ deg P`. -/
theorem exists_valuation_hasseDeriv_mul_pow_lt_of_isAlgebraicallyMaximalIn
    (hK : IsAlgebraicallyMaximalIn K u)
    (hno : ∀ b : K, ∃ a : K, u (t - algebraMap K Ω a) < u (t - algebraMap K Ω b)) {n : ℕ}
    (P : Polynomial Ω) (hP : ∀ j, ∃ b : K, P.coeff j ^ p ^ n = algebraMap K Ω b) :
    ∃ a : K, ∀ i ∈ Icc 1 P.natDegree,
      u ((hasseDeriv i P).eval t) * u (t - algebraMap K Ω a) ^ i < u (P.eval t) := by
  have hq : p ^ n ≠ 0 := pow_ne_zero _ (expChar_ne_zero Ω p)
  rcases eq_or_ne P.natDegree 0 with hd | hd
  · exact ⟨0, fun i hi => by have := mem_Icc.1 hi; omega⟩
  have hP0 : P ≠ 0 := fun h => hd (by rw [h, natDegree_zero])
  obtain ⟨H, hH⟩ := exists_aeval_eq_eval_pow P hP
  have hH0 : H ≠ 0 := by
    rintro rfl
    refine hP0 (Polynomial.funext fun s => ?_)
    have h := hH s
    rw [map_zero, eq_comm, pow_eq_zero_iff hq] at h
    rw [h, eval_zero]
  have hPt : u (P.eval t) ≠ 0 := fun h => by
    refine transcendental_of_isAlgebraicallyMaximalIn hK hno ⟨H, hH0, ?_⟩
    rw [hH, (Valuation.zero_iff u).1 h, zero_pow hq]
  have hval : CutEventually u t (algebraMap K Ω) Set.univ fun a =>
      u (P.eval (algebraMap K Ω a)) = u (P.eval t) :=
    cutEventually_of_eventually_approxFilter hno
      ((eventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn hK hno H).mono fun a ha => by
        rw [← aeval_algebraMap_apply_eq_algebraMap_eval, hH, hH, map_pow, map_pow] at ha
        exact (pow_left_inj₀ zero_le zero_le hq).1 ha)
  obtain ⟨a, -, ha⟩ := exists_valuation_hasseDeriv_mul_pow_lt_of_cutEventually
    (fun a₀ _ => (hno a₀).imp fun _ h => ⟨Set.mem_univ _, h⟩) P hPt ⟨_, hval⟩
  exact ⟨a, ha⟩

/-- **The Taylor bound for `G - e`** (Volume 9, Lemma 4.2.26, the lower half, in cut form). Let `K` be algebraically maximal in `Ω`, and let no value `u(t - b)` with `b ∈ K` be the smallest. Let the `p ^ n`-th powers of `e` and of each coefficient of `G ∈ Ω[X]` lie in `K`. Then some `a ∈ K` has `u(G^[i](t)) u(t - a) ^ i < u(G(t) - e)` for each `1 ≤ i ≤ deg G`. For a purely inseparable extension `K(y)` with `y ^ (p ^ n) ∈ K`, this is the bound for `G` and `e` over `K(y)` with the points `a` in `K`. -/
theorem exists_valuation_hasseDeriv_mul_pow_lt_sub_of_isAlgebraicallyMaximalIn
    (hK : IsAlgebraicallyMaximalIn K u)
    (hno : ∀ b : K, ∃ a : K, u (t - algebraMap K Ω a) < u (t - algebraMap K Ω b)) {n : ℕ}
    (G : Polynomial Ω) (hG : ∀ j, ∃ b : K, G.coeff j ^ p ^ n = algebraMap K Ω b) (e : Ω)
    (he : ∃ b : K, e ^ p ^ n = algebraMap K Ω b) :
    ∃ a : K, ∀ i ∈ Icc 1 G.natDegree,
      u ((hasseDeriv i G).eval t) * u (t - algebraMap K Ω a) ^ i < u (G.eval t - e) := by
  have hq : p ^ n ≠ 0 := pow_ne_zero _ (expChar_ne_zero Ω p)
  have hc : ∀ j, ∃ b : K, (G - C e).coeff j ^ p ^ n = algebraMap K Ω b := by
    intro j
    obtain ⟨b, hb⟩ := hG j
    rw [coeff_sub, coeff_C, sub_pow_expChar_pow, hb]
    split_ifs
    · obtain ⟨c, hc⟩ := he
      exact ⟨b - c, by rw [hc, map_sub]⟩
    · exact ⟨b, by rw [zero_pow hq, sub_zero]⟩
  obtain ⟨a, ha⟩ := exists_valuation_hasseDeriv_mul_pow_lt_of_isAlgebraicallyMaximalIn hK hno
    (G - C e) hc
  refine ⟨a, fun i hi => ?_⟩
  have h := ha i (by rwa [natDegree_sub_C])
  have h0 : hasseDeriv i (C e) = 0 := hasseDeriv_C (k := i) e (mem_Icc.1 hi).1
  rwa [map_sub, h0, sub_zero, eval_sub, eval_C] at h

end Frobenius

/-! ### Target T1 -/

namespace T1CutTranscendental

open IntermediateField T1DescentAssembly T1DefectStep T1DominanceAtValue T1CaseOneOddDominant

universe u

/-- **The values near `θ₀`** (Volume 9, Corollary 4.2.24 in cut form). For a prime `p`, the hypothesis `CutValueConstant p r` holds. The base `B = k(z)^h` is algebraically maximal (`Singularity.isAlgebraicallyMaximalIn_henselization_of_isT1Setting`), and the values `w(θ₀ - b)` have no smallest element. So `Singularity.cutEventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn` applies. -/
theorem cutValueConstant_holds (p r : ℕ) [Fact p.Prime] : CutValueConstant.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ hz hC hirr G hG
  exact cutEventually_valuation_eval_eq_of_isAlgebraicallyMaximalIn
    (isAlgebraicallyMaximalIn_henselization_of_isT1Setting p hS
      (hC.algebraicIndependent.comp some (Option.some_injective _)) hz)
    (exists_lt_of_not_isGLB_range hirr) hG

/-- **The Taylor weights near `θ₀`** (Volume 9, Lemma 4.2.26, the lower half, in cut form). For a prime `p`, the hypothesis `CutTaylorBound p r` holds. The `p ^ n`-th power of each element of `K_E = B(y)` lies in `B`, so `Singularity.exists_valuation_hasseDeriv_mul_pow_lt_sub_of_isAlgebraicallyMaximalIn` applies with the algebraically maximal base `B`. -/
theorem cutTaylorBound_holds (p r : ℕ) [Fact p.Prime] : CutTaylorBound.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ hz hC hirr n y hy G hG e he
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime Fact.out
  have hpow : ∀ c ∈ henselization W.valuation (adjoin k (Set.range z)) ⊔ adjoin k (Set.range y),
      ∃ b : henselization W.valuation (adjoin k (Set.range z)),
        c ^ p ^ n = algebraMap _ Ω b := fun c hc =>
    ⟨⟨_, pow_mem_of_mem_sup (by rintro _ ⟨i, rfl⟩; rw [hy i]; exact mem_base i) hc⟩, rfl⟩
  obtain ⟨a, ha⟩ := exists_valuation_hasseDeriv_mul_pow_lt_sub_of_isAlgebraicallyMaximalIn
    (isAlgebraicallyMaximalIn_henselization_of_isT1Setting p hS
      (hC.algebraicIndependent.comp some (Option.some_injective _)) hz)
    (exists_lt_of_not_isGLB_range hirr) G (fun j => hpow _ (hG j)) e (hpow e he)
  exact ⟨_, ⟨a, rfl⟩, ha⟩

/-- **An odd dominant representative from the component distance.** `RadicalComponentDistance p r` implies `Singularity.T1CaseOneIrrational.OddDominantRepresentative p r`. A defect step makes `p` prime, so `CutValueConstant p r` and `CutTaylorBound p r` hold (`cutValueConstant_holds`, `cutTaylorBound_holds`), and `Singularity.T1CaseOneOddDominant.oddDominantRepresentative_of_cutValueConstant` applies. -/
theorem oddDominantRepresentative_of_radicalComponentDistance {p r : ℕ}
    (hA : RadicalComponentDistance.{u} p r) :
    T1CaseOneIrrational.OddDominantRepresentative.{u} p r := by
  intro k K Ω _ _ _ _ _ _ _ _ _ _ _ V _ _ W hS z L θ₀ θ hz hC hD hirr
  have : Fact p.Prime := ⟨prime_of_isDefectStep hD⟩
  exact oddDominantRepresentative_of_cutValueConstant (cutValueConstant_holds p r) hA
    (cutTaylorBound_holds p r) k K Ω V W hS z L θ₀ θ hz hC hD hirr

/-- **The irrational case from the component distance.** `RadicalComponentDistance p r` implies `Singularity.T1CaseOne.CaseOneIrrational p r`. -/
theorem caseOneIrrational_of_radicalComponentDistance {p r : ℕ}
    (hA : RadicalComponentDistance.{u} p r) : T1CaseOne.CaseOneIrrational.{u} p r :=
  T1CaseOneIrrational.caseOneIrrational_of_oddDominantRepresentative
    (oddDominantRepresentative_of_radicalComponentDistance hA)

/-- **Target T1 from the component distance.** For a prime `p`, the hypotheses `RadicalComponentDistance p r` and `Singularity.T1CaseOne.CaseOneRational p r` give the statement of Target T1 for the rational rank `r` (`Singularity.LocalUniformizationDefectOneFinitelyGenerated`). This is not a proof of Target T1, because the two hypotheses are not proved. -/
theorem localUniformizationDefectOneFinitelyGenerated_of_radicalComponentDistance (p r : ℕ)
    [Fact p.Prime] (hA : RadicalComponentDistance.{u} p r)
    (hR : T1CaseOne.CaseOneRational.{u} p r) :
    LocalUniformizationDefectOneFinitelyGenerated.{u} p r :=
  localUniformizationDefectOneFinitelyGenerated_of_cutValueConstant p r
    (cutValueConstant_holds p r) hA (cutTaylorBound_holds p r) hR

end T1CutTranscendental

end Singularity

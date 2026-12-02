/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Taylor
import Singularity.Valuation.ArtinSchreierReducedForm
import Singularity.Valuation.DominantIndexPower

/-!
# Endpoint weights and the Frobenius reduction

This file is part of the Lean proof of Target T1 (milestone S10). Target T1 is a case of local uniformization in characteristic `p`: a function field of transcendence degree `m + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ m`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`. The file gives the language of the dominant index theorem (DI) and proves the Frobenius reduction, kernel 10 of the Lean plan.

## The setting

In Target T1, `t` is an element of an immediate extension of the base `K = k(x_1, ..., x_m)^h`, and `λ = sup_{a ∈ K} ν(t - a)` is the endpoint of `t`. For a polynomial `f` let `f^[j]` be its Hasse derivative of order `j`, and let `β_j = ν(f^[j](t))`. The number `β_j + j λ` is the endpoint weight of the index `j`. The set `M(f)` is the set of the indices `j ≥ 1` where the weight is smallest. DI says that a good representative `f` has `M(f) = {1}`.

The valuations are multiplicative, as in the other files of the repository. A large additive value is a small multiplicative value. So the endpoint `λ` is an element `ℓ` of the value group with zero, the weight of `j` is `w (f^[j](t)) * ℓ ^ j`, and `M(f) = {1}` means that the weight of `1` is strictly larger than the weight of each `j ≥ 2`. All polynomials of this file have coefficients in the field `L` that contains `t`, or in a subfield through `Polynomial.map`.

## Main definitions

* `Singularity.endpointWeight w t ℓ f j`: the weight `w (f^[j](t)) * ℓ ^ j`.
* `Singularity.IsLinearlyDominant w t ℓ f`: the weight of each `j ≥ 2` is strictly smaller than the weight of `1`. In additive notation, `M(f) = {1}`.
* `Singularity.frobeniusReducedCoeff p f s n`: the coefficient `b_n` of `(X - a)^n` in the Frobenius reduction of `f` at `a`.

## Main results

* `Singularity.eval_hasseDeriv_X_sub_C_pow`: the Hasse derivative of order `j` of `(X - a)^q` at `t` is `C(q, j) (t - a)^(q - j)`.
* `Singularity.exists_top_reducedForm`: let `F = A + ∑_{q ∈ Q} b_q (X - a)^q` with each `q ∈ Q` prime to `p`, and let the nonzero values `w (b_q) * w (t - a) ^ q` be pairwise different. Then the largest of them is `w (F'(t)) * w (t - a)`, and it bounds `w (F^[j](t)) * w (t - a) ^ j` for each `j ≥ 1`.
* `Singularity.isLinearlyDominant_reducedForm`: with these hypotheses and `0 ≠ ℓ < w (t - a)`, the polynomial `F` has `M(F) = {1}`.
* `Singularity.exists_frobeniusReduction_isLinearlyDominant`: the Frobenius reduction (kernel 10). Let `f` have coefficients in a field `K`, let `a ∈ K`, and let the iterated `p`-th roots of the Taylor coefficients of `f` at `a` lie in `K`. If the nonzero values of the reduced terms are pairwise different, then there is `r ∈ K[X]` such that `f - (r ^ p - r)` has `M = {1}`.
* `Singularity.exists_rootFamily`: if `deg f < p ^ (E + 1)` and each Taylor coefficient of `f` at `a` is a `p ^ E`-th power in `K`, then the family of iterated roots exists. In Target T1 the field `K` is the radical base `K_E = K(x^(1 / p^E))`.

## The proof

The Hasse derivative of order `j` of `(X - a)^q` at `t` is the coefficient of `X^j` in the Taylor shift `(X + (t - a))^q`. So `F^[j](t) = ∑_q C(q, j) b_q (t - a)^(q - j)`. For `j = 1` the factor `C(q, 1) = q` has value `1`, because `p ∤ q`. The terms have the pairwise different values `w (b_q) * g ^ q / g` with `g = w (t - a)`, so the value of the sum is the largest value. For `j ≥ 2` each term is at most `w (b_q) * g ^ q / g ^ j`. With `W` the largest value, the weight of `j` is at most `W * ℓ ^ j / g ^ j`, and the weight of `1` is `W * ℓ / g`. Since `ℓ < g`, `ℓ ^ (j - 1) < g ^ (j - 1)`, and the weight of `j` is strictly smaller. This is the argument of Corollary 4.3.11 (3) of the handbook. The Frobenius reduction itself is `Singularity.exists_artinSchreier_reducedForm_fiberwise`.

## What is not proved

* The file does not choose the centre `a`. The hypothesis that the nonzero values `w (b_q) * w (t - a) ^ q` are pairwise different is an input. In the handbook (Definition 4.3.10) a good centre exists because `b_q ^ (p ^ E)` is the value at `a` of a fixed polynomial `G_q` (`Singularity.artinSchreierInvariant`), whose value at `a` is constant for `a` near `t` when `t` has a transcendental approximation type. That stability is Level 1 of the Lean plan.
* The endpoint `ℓ` is an element of the value group with zero. The file does not prove that the supremum `λ` exists. In rank one, `Γ₀` can be the nonnegative real numbers.
* Target T1 is not proved here. This file proves one lemma of its proof. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.3, Lemma 4.3.9, Definition 4.3.10 and Corollary 4.3.11.
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
-/

open Finset Polynomial

namespace Singularity

section Weights

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]

/-- **The endpoint weight.** The weight of the index `j` of the polynomial `f` at `t` for the endpoint `ℓ` is `w (f^[j](t)) * ℓ ^ j`, where `f^[j]` is the Hasse derivative of order `j`. In additive notation it is `β_j + j λ`. -/
noncomputable def endpointWeight (w : Valuation L Γ₀) (t : L) (ℓ : Γ₀) (f : L[X]) (j : ℕ) : Γ₀ :=
  w ((hasseDeriv j f).eval t) * ℓ ^ j

/-- **Strict linear dominance.** The weight of each index `j ≥ 2` is strictly smaller than the weight of the index `1`. In additive notation, the set `M(f)` of the dominant indices is `{1}`. -/
def IsLinearlyDominant (w : Valuation L Γ₀) (t : L) (ℓ : Γ₀) (f : L[X]) : Prop :=
  ∀ j, 2 ≤ j → endpointWeight w t ℓ f j < endpointWeight w t ℓ f 1

end Weights

section Taylor

variable {R : Type*} [CommRing R]

/-- The Hasse derivative of order `j` of `(X - a)^q` at `t` is `C(q, j) (t - a)^(q - j)`. -/
theorem eval_hasseDeriv_X_sub_C_pow (a t : R) (q j : ℕ) :
    (hasseDeriv j ((X - C a) ^ q)).eval t = (q.choose j : R) * (t - a) ^ (q - j) := by
  rw [← taylor_coeff, taylor_pow]
  have h : taylor t (X - C a) = X + C (t - a) := by
    rw [map_sub, taylor_X, taylor_C, C_sub]
    ring
  rw [h, coeff_X_add_C_pow, mul_comm]

/-- The Hasse derivatives of a reduced form. For `j ≥ 1`, the Hasse derivative of order `j` of `A + ∑_{q ∈ Q} b_q (X - a)^q` at `t` is `∑_{q ∈ Q} b_q C(q, j) (t - a)^(q - j)`. -/
theorem eval_hasseDeriv_reducedForm (A : R) (Q : Finset ℕ) (b : ℕ → R) (a t : R) {j : ℕ}
    (hj : 0 < j) :
    (hasseDeriv j (C A + ∑ q ∈ Q, C (b q) * (X - C a) ^ q)).eval t =
      ∑ q ∈ Q, b q * ((q.choose j : R) * (t - a) ^ (q - j)) := by
  rw [map_add, hasseDeriv_C j A hj, zero_add, map_sum, eval_finsetSum]
  refine sum_congr rfl fun q _ => ?_
  rw [← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul, eval_hasseDeriv_X_sub_C_pow]

end Taylor

section Reduced

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (w : Valuation L Γ₀)

/-- **The top term of a reduced form.** Let `F = A + ∑_{q ∈ Q} b_q (X - a)^q` with `1 ≤ q` and `p ∤ q` for `q ∈ Q`, let some `b_q` be nonzero, let `g = w (t - a) ≠ 0`, and let the nonzero values `w (b_q) * g ^ q` be pairwise different. Then there is `q₀ ∈ Q` with `b_{q₀} ≠ 0` such that `w (F'(t)) * g = w (b_{q₀}) * g ^ q₀`, and `w (F^[j](t)) * g ^ j ≤ w (b_{q₀}) * g ^ q₀` for each `j ≥ 1`. -/
theorem exists_top_reducedForm {p : ℕ} [Fact p.Prime] [CharP L p] (A : L) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, 1 ≤ q ∧ ¬ p ∣ q) (b : ℕ → L) (a t : L) (hg0 : w (t - a) ≠ 0)
    (hne : ∃ q ∈ Q, b q ≠ 0)
    (hdist : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → b q ≠ 0 → b q' ≠ 0 →
      w (b q) * w (t - a) ^ q ≠ w (b q') * w (t - a) ^ q') :
    ∃ q₀ ∈ Q, b q₀ ≠ 0 ∧
      w ((hasseDeriv 1 (C A + ∑ q ∈ Q, C (b q) * (X - C a) ^ q)).eval t) * w (t - a) =
        w (b q₀) * w (t - a) ^ q₀ ∧
      ∀ j, 1 ≤ j → w ((hasseDeriv j (C A + ∑ q ∈ Q, C (b q) * (X - C a) ^ q)).eval t) *
        w (t - a) ^ j ≤ w (b q₀) * w (t - a) ^ q₀ := by
  classical
  set g := w (t - a) with hg
  set s : ℕ → Γ₀ := fun q => w (b q) * g ^ q with hs
  obtain ⟨q₁, hq₁, hb₁⟩ := hne
  obtain ⟨q₀, hq₀, hmax⟩ := exists_max_image Q s ⟨q₁, hq₁⟩
  have hspos : ∀ q, b q ≠ 0 → s q ≠ 0 := fun q hq =>
    mul_ne_zero ((Valuation.ne_zero_iff w).2 hq) (pow_ne_zero _ hg0)
  have hb₀ : b q₀ ≠ 0 := by
    intro h
    have h1 : s q₀ = 0 := by simp only [hs, h, map_zero, zero_mul]
    exact hspos q₁ hb₁ (le_antisymm (h1 ▸ hmax q₁ hq₁) zero_le)
  have hlt : ∀ q ∈ Q, q ≠ q₀ → s q < s q₀ := by
    intro q hq hne
    refine lt_of_le_of_ne (hmax q hq) fun h => ?_
    by_cases hbq : b q = 0
    · exact hspos q₀ hb₀ (by rw [← h]; simp only [hs, hbq, map_zero, zero_mul])
    · exact hdist q hq q₀ hq₀ hne hbq hb₀ h
  have hterm : ∀ q ∈ Q, w (b q * ((q.choose 1 : L) * (t - a) ^ (q - 1))) * g = s q := by
    intro q hq
    rw [Nat.choose_one_right, map_mul, map_mul,
      valuation_natCast_eq_one w (Fact.out : p.Prime) (hQ q hq).2, one_mul, map_pow, mul_assoc,
      ← pow_succ, Nat.sub_add_cancel (hQ q hq).1]
  refine ⟨q₀, hq₀, hb₀, ?_, ?_⟩
  · rw [eval_hasseDeriv_reducedForm A Q b a t one_pos, Valuation.map_sum_eq_of_lt w hq₀ ?_,
      hterm q₀ hq₀]
    intro q hq
    rw [mem_sdiff, mem_singleton] at hq
    have h := hlt q hq.1 hq.2
    rw [← hterm q hq.1, ← hterm q₀ hq₀] at h
    exact lt_of_mul_lt_mul_right' h
  · intro j hj
    rw [eval_hasseDeriv_reducedForm A Q b a t hj, hg, ← map_pow, ← map_mul, sum_mul]
    refine Valuation.map_sum_le w fun q hq => ?_
    rcases lt_or_ge q j with hqj | hqj
    · rw [Nat.choose_eq_zero_of_lt hqj, Nat.cast_zero, zero_mul, mul_zero, zero_mul, map_zero]
      exact zero_le
    · have h1 : w (b q * ((q.choose j : L) * (t - a) ^ (q - j)) * (t - a) ^ j) =
          w (b q) * w (q.choose j : L) * g ^ q := by
        rw [map_mul, map_mul, map_mul, map_pow, map_pow, ← hg, mul_assoc (w (b q)),
          mul_assoc (w (q.choose j : L)), ← pow_add, Nat.sub_add_cancel hqj, mul_assoc]
      rw [h1]
      calc w (b q) * w (q.choose j : L) * g ^ q ≤ w (b q) * 1 * g ^ q := by
            gcongr
            exact valuation_natCast_le_one w _
        _ = s q := by rw [mul_one]
        _ ≤ s q₀ := hmax q hq

/-- **A reduced form is linearly dominant.** Let `F = A + ∑_{q ∈ Q} b_q (X - a)^q` with `1 ≤ q` and `p ∤ q` for `q ∈ Q`, and let some `b_q` be nonzero. Let the nonzero values `w (b_q) * w (t - a) ^ q` be pairwise different, and let `0 ≠ ℓ < w (t - a)`. Then the weight of each `j ≥ 2` is strictly smaller than the weight of `1`. In additive notation, `M(F) = {1}`, because `λ > γ = ν(t - a)`. -/
theorem isLinearlyDominant_reducedForm {p : ℕ} [Fact p.Prime] [CharP L p] (A : L)
    {Q : Finset ℕ} (hQ : ∀ q ∈ Q, 1 ≤ q ∧ ¬ p ∣ q) (b : ℕ → L) (a t : L) {ℓ : Γ₀}
    (hℓ : ℓ ≠ 0) (hℓa : ℓ < w (t - a)) (hne : ∃ q ∈ Q, b q ≠ 0)
    (hdist : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → b q ≠ 0 → b q' ≠ 0 →
      w (b q) * w (t - a) ^ q ≠ w (b q') * w (t - a) ^ q') :
    IsLinearlyDominant w t ℓ (C A + ∑ q ∈ Q, C (b q) * (X - C a) ^ q) := by
  set F := C A + ∑ q ∈ Q, C (b q) * (X - C a) ^ q with hF
  set g := w (t - a) with hg
  have hg0 : g ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hℓa)
  obtain ⟨q₀, _, hb₀, h1, hj⟩ := exists_top_reducedForm w A hQ b a t hg0 hne hdist
  rw [← hF, ← hg] at h1 hj
  have hW0 : w (b q₀) * g ^ q₀ ≠ 0 :=
    mul_ne_zero ((Valuation.ne_zero_iff w).2 hb₀) (pow_ne_zero _ hg0)
  set d := w ((hasseDeriv 1 F).eval t) with hd
  have hd0 : d ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact hW0 h1.symm
  intro j hj2
  have hpos : ∀ x : Γ₀, x ≠ 0 → 0 < x := fun x hx => zero_lt_iff.2 hx
  have key : endpointWeight w t ℓ F j * g ^ j < endpointWeight w t ℓ F 1 * g ^ j := by
    have hjj : j = (j - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    calc endpointWeight w t ℓ F j * g ^ j
        = (w ((hasseDeriv j F).eval t) * g ^ j) * ℓ ^ j := by
          rw [endpointWeight, mul_right_comm]
      _ ≤ (w (b q₀) * g ^ q₀) * ℓ ^ j := mul_le_mul_left (hj j (by omega)) _
      _ = d * ℓ * (g * ℓ ^ (j - 1)) := by
          rw [← h1, hjj, pow_succ, Nat.add_sub_cancel]
          ac_rfl
      _ < d * ℓ * (g * g ^ (j - 1)) := by
          refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left ?_ (hpos g hg0))
            (hpos _ (mul_ne_zero hd0 hℓ))
          exact pow_lt_pow_left₀ hℓa zero_le (by omega)
      _ = endpointWeight w t ℓ F 1 * g ^ j := by
          rw [endpointWeight, pow_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
  exact lt_of_mul_lt_mul_right' key

end Reduced

section Frobenius

variable {K : Type*} [CommRing K]

/-- **The coefficient of the Frobenius reduction.** For the family `s` of iterated `p`-th roots of the Taylor coefficients of `f`, the coefficient of `(X - a)^n` in the reduced form is `b_n = ∑ s_{k, v_k}`, where the sum is over the indices `1 ≤ k ≤ deg f` with `k = p ^ v_k * n` and `p ∤ n`. -/
def frobeniusReducedCoeff (p : ℕ) (f : K[X]) (s : ℕ → ℕ → K) (n : ℕ) : K :=
  ∑ k ∈ Icc 1 f.natDegree with ordCompl[p] k = n, s k (k.factorization p)

variable {p : ℕ} [Fact p.Prime]

/-- **The iterated roots exist.** Let `deg f < p ^ (E + 1)`, and let `d k` be a `p ^ E`-th root of the Taylor coefficient `f^[k](a)` for each `1 ≤ k ≤ deg f`. Then the family `s k i = d k ^ p ^ (E - i)` satisfies `s k 0 = f^[k](a)` and `s k (i + 1) ^ p = s k i` for `i < v_p(k)`. -/
theorem exists_rootFamily (f : K[X]) (a : K) {E : ℕ} (hdeg : f.natDegree < p ^ (E + 1))
    (d : ℕ → K) (hd : ∀ k ∈ Icc 1 f.natDegree, d k ^ p ^ E = (hasseDeriv k f).eval a) :
    ∃ s : ℕ → ℕ → K, (∀ k ∈ Icc 1 f.natDegree, s k 0 = (hasseDeriv k f).eval a) ∧
      ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s k (i + 1) ^ p = s k i := by
  refine ⟨fun k i => d k ^ p ^ (E - i), fun k hk => by simpa using hd k hk, ?_⟩
  intro k hk i hi
  have hk0 : k ≠ 0 := by have := (mem_Icc.mp hk).1; omega
  have hle : p ^ k.factorization p ≤ k := Nat.ordProj_le p hk0
  have hvE : k.factorization p < E + 1 := by
    have h := lt_of_le_of_lt (hle.trans (mem_Icc.mp hk).2) hdeg
    exact (pow_lt_pow_iff_right₀ (Fact.out : p.Prime).one_lt).1 h
  dsimp only
  rw [← pow_mul, ← pow_succ]
  congr 2
  omega

end Frobenius

section Reduction

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]
  (w : Valuation L Γ₀) {p : ℕ} [Fact p.Prime] [CharP K p] [CharP L p]

/-- **The Frobenius reduction (kernel 10).** Let `f ∈ K[X]`, `a ∈ K` and `t ∈ L`, and let `s` be a family of iterated `p`-th roots in `K` of the Taylor coefficients of `f` at `a`. Let `b_n = frobeniusReducedCoeff p f s n` for the exponents `n = ordCompl[p] k` with `1 ≤ k ≤ deg f`. Assume that some `b_n` is nonzero and that the nonzero values `w (b_n) * w (t - a) ^ n` are pairwise different. Let `0 ≠ ℓ < w (t - a)`. Then there is `r ∈ K[X]` such that `F = f - (r ^ p - r)` has `M(F) = {1}`: the weight of each `j ≥ 2` of `F` is strictly smaller than the weight of `1`. -/
theorem exists_frobeniusReduction_isLinearlyDominant (f : K[X]) (a : K) (t : L)
    (s : ℕ → ℕ → K) (hs0 : ∀ k ∈ Icc 1 f.natDegree, s k 0 = (hasseDeriv k f).eval a)
    (hs : ∀ k ∈ Icc 1 f.natDegree, ∀ i < k.factorization p, s k (i + 1) ^ p = s k i)
    {ℓ : Γ₀} (hℓ : ℓ ≠ 0) (hℓa : ℓ < w (t - algebraMap K L a))
    (hne : ∃ n ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      frobeniusReducedCoeff p f s n ≠ 0)
    (hdist : ∀ n ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k),
      ∀ n' ∈ (Icc 1 f.natDegree).image (fun k => ordCompl[p] k), n ≠ n' →
      frobeniusReducedCoeff p f s n ≠ 0 → frobeniusReducedCoeff p f s n' ≠ 0 →
      w (algebraMap K L (frobeniusReducedCoeff p f s n)) * w (t - algebraMap K L a) ^ n ≠
        w (algebraMap K L (frobeniusReducedCoeff p f s n')) * w (t - algebraMap K L a) ^ n') :
    ∃ r : K[X], IsLinearlyDominant w t ℓ ((f - (r ^ p - r)).map (algebraMap K L)) := by
  obtain ⟨hndvd, r, hr⟩ := exists_artinSchreier_reducedForm_fiberwise f a s hs0 hs
  refine ⟨r, ?_⟩
  set Q := (Icc 1 f.natDegree).image (fun k => ordCompl[p] k) with hQdef
  have hQ : ∀ q ∈ Q, 1 ≤ q ∧ ¬ p ∣ q := by
    intro q hq
    refine ⟨?_, hndvd q hq⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hq
    exact Nat.ordCompl_pos p (by have := (mem_Icc.mp hk).1; omega)
  have hmap : (f - (r ^ p - r)).map (algebraMap K L) =
      C (algebraMap K L (f.eval a)) +
        ∑ q ∈ Q, C (algebraMap K L (frobeniusReducedCoeff p f s q)) *
          (X - C (algebraMap K L a)) ^ q := by
    rw [hr]
    simp only [Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, map_C, map_X, frobeniusReducedCoeff]
  rw [hmap]
  have hinj : ∀ c : K, algebraMap K L c ≠ 0 ↔ c ≠ 0 := fun c =>
    not_congr (map_eq_zero_iff _ (algebraMap K L).injective)
  refine isLinearlyDominant_reducedForm w _ hQ _ _ t hℓ hℓa ?_ ?_
  · obtain ⟨n, hn, hn0⟩ := hne
    exact ⟨n, hn, (hinj _).2 hn0⟩
  · intro q hq q' hq' hqq' hb hb'
    exact hdist q hq q' hq' hqq' ((hinj _).1 hb) ((hinj _).1 hb')

end Reduction

end Singularity

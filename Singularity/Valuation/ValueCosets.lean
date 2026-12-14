/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Valuation.Basic

/-!
# Elements with values in different cosets of the value group

Let `L/K` be an extension of fields and let `v` be a valuation on `L`. Let `y i` be nonzero elements of `L` whose values lie in different cosets of the value group of `K`. This file proves that the `y i` are linearly independent over `K`, and that the value of a combination `∑ a i • y i` is the largest value of a term. This is the classical lemma behind the inequality between the ramification index and the degree (Engler and Prestel, Valued Fields, Section 3.2; Zariski and Samuel, Commutative Algebra II, Chapter VI).

This is the case of the independence lemma of the handbook (Volume 3, Lemma 2.1.2) with no residue part. The declarations `Singularity.exists_valuation_sum_eq_max` and `Singularity.linearIndependent_of_valuation_mul_eq` state that lemma for the valuation of a valuation subring and a finite index type. This file states the case with no residue part for a valuation with values in any linearly ordered group with zero and for any index type, and it adds the case of the powers of one element.

The lemma is used for a ramified extension of prime degree $p$: if $\nu(y) \notin \Gamma_K$, $p\,\nu(y) \in \Gamma_K$ and $[L : K] = p$, then $1, y, \dots, y^{p-1}$ is a basis of $L$ over $K$ and $\nu(\sum a_i y^i) = \min \nu(a_i y^i)$.

The valuations are multiplicative, as in the other files of the repository. So the minimum of the additive values is the maximum of the multiplicative values, and the value group of `K` is the set of the values `v (algebraMap K L c)` with `c ≠ 0`. The hypothesis that `v (y i)` and `v (y j)` lie in different cosets is stated as: `v (y i) ≠ v (algebraMap K L c) * v (y j)` for each `i ≠ j` and each nonzero `c : K`.

## Main results

* `Singularity.valuation_sum_eq_sup'`: in a ring, if two different terms of a nonempty finite sum never have the same nonzero value, then the value of the sum is the largest value of a term.
* `Singularity.valuation_sum_smul_eq_sup'`: the value formula `v (∑ i ∈ s, a i • y i) = s.sup' hs (fun i => v (a i • y i))` for `y` with values in different cosets.
* `Singularity.valuation_sum_smul_ne_zero`: this value is not zero if some `a i` with `i ∈ s` is not zero.
* `Singularity.eq_zero_of_sum_smul_eq_zero` and `Singularity.linearIndependent_of_valuation`: the `y i` are linearly independent over `K`.
* `Singularity.linearIndependent_pow_of_valuation` and `Singularity.valuation_sum_smul_pow_eq_sup'`: if `y ≠ 0` and `v y ^ i` is not the value of an element of `K` for `0 < i < n`, then `1, y, ..., y ^ (n - 1)` are linearly independent over `K` and `v (∑ i, a i • y ^ i)` is the largest of the `v (a i) * v y ^ i`.
* `Singularity.le_finrank_of_valuation_pow` and `Singularity.exists_eq_sum_smul_pow`: then `n ≤ [L : K]`, and if `n = [L : K]`, each element of `L` is a combination `∑ i, a i • y ^ i`.
* `Singularity.valuation_pow_ne_of_prime`, `Singularity.exists_eq_sum_smul_pow_of_prime` and `Singularity.valuation_sum_smul_pow_eq_sup'_of_prime`: the case of prime degree. If `p` is prime, `v y` is not the value of an element of `K` and `v y ^ p` is the value of an element of `K`, then `v y ^ i` is not the value of an element of `K` for `0 < i < p`. So if `[L : K] = p`, the powers `1, y, ..., y ^ (p - 1)` span `L` over `K`, and the value formula holds.

## The proof

Let `c` be an index in `s` with the largest value `v (f c)`. If `v (f c) = 0`, then each term has value zero, and so has the sum. Otherwise each other term has a smaller value, because it does not have the same nonzero value. So the sum of the other terms has a smaller value than `f c`, and the ultrametric inequality gives `v (∑ f i) = v (f c)`. If two terms `a i • y i` and `a j • y j` with `i ≠ j` have the same nonzero value, then `v (y i) = v (a j / a i) * v (y j)`, and this contradicts the hypothesis. For the powers, `v y ^ i = v c * v y ^ j` with `i ≠ j` gives `v y ^ (i - j) = v c` or `v y ^ (j - i) = v c⁻¹`. For the prime case, choose `m` with `i * m ≡ 1` modulo `p`. Then `v y = (v y ^ i) ^ m / (v y ^ p) ^ q` with `q = i * m / p`, and this is a value of an element of `K`.

## What is not proved

* The module has no statement on the residue degree or on the defect. It does not prove the fundamental inequality `e f ≤ [L : K]` with the residue degree. It proves only the part `e ≤ [L : K]` in the form `n ≤ [L : K]` for the powers of one element.
* The prime case needs the hypothesis that `v y ^ p` is the value of an element of `K`. The file does not derive this hypothesis from `[L : K] = p`. Without more hypotheses (for example that `v` is the only extension of its restriction to `K`), the order of `v y` modulo the value group of `K` can be smaller than `p`.
* The valuation is a valuation on `L`. The file does not use `Valuation.HasExtension`, and the value group of `K` is the image of `K` under `v`.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 3, Lemma 2.1.2 (the independence lemma).
* A. J. Engler and A. Prestel, Valued Fields, Springer (2005), Section 3.2.
* O. Zariski and P. Samuel, Commutative Algebra II, Van Nostrand (1960), Chapter VI.
-/

namespace Singularity

section Sum

variable {R Γ₀ ι : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]

/-- Let `s` be a nonempty finset and let two different terms `f i`, `f j` with `i, j ∈ s` never have the same nonzero value. Then the value of the sum is the largest value of a term. -/
theorem valuation_sum_eq_sup' (v : Valuation R Γ₀) {s : Finset ι} (hs : s.Nonempty)
    {f : ι → R} (hf : ∀ i ∈ s, ∀ j ∈ s, v (f i) = v (f j) → v (f i) ≠ 0 → i = j) :
    v (∑ i ∈ s, f i) = s.sup' hs fun i => v (f i) := by
  classical
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image s (fun i => v (f i)) hs
  have hsup : (s.sup' hs fun i => v (f i)) = v (f c) :=
    le_antisymm (Finset.sup'_le _ _ hmax) (Finset.le_sup' (fun i => v (f i)) hc)
  rw [hsup, ← Finset.add_sum_erase s f hc]
  rcases eq_or_ne (v (f c)) 0 with h0 | h0
  · refine le_antisymm ?_ (by rw [h0]; simp)
    exact v.map_add_le le_rfl (v.map_sum_le fun i hi => hmax i (Finset.mem_of_mem_erase hi))
  refine v.map_add_eq_of_lt_left (v.map_sum_lt h0 fun i hi => ?_)
  refine lt_of_le_of_ne (hmax i (Finset.mem_of_mem_erase hi)) fun h => ?_
  exact Finset.ne_of_mem_erase hi (hf i (Finset.mem_of_mem_erase hi) c hc h (h ▸ h0))

end Sum

section Cosets

variable {K L Γ₀ ι : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- Two terms `a i • y i` and `a j • y j` with `i ≠ j` and the same nonzero value give a nonzero `c : K` with `v (y i) = v (algebraMap K L c) * v (y j)`. -/
theorem eq_of_valuation_smul_eq {y : ι → L}
    (hy : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → v (y i) ≠ v (algebraMap K L c) * v (y j))
    {a : ι → K} {i j : ι} (h : v (a i • y i) = v (a j • y j)) (h0 : v (a i • y i) ≠ 0) :
    i = j := by
  by_contra hij
  have hai : a i ≠ 0 := by
    rintro hai
    simp [hai] at h0
  have hvi : v (algebraMap K L (a i)) ≠ 0 := by simpa using hai
  apply hy i j hij (a j / a i) (div_ne_zero (fun haj => by simp [haj, h] at h0) hai)
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul] at h
  rw [map_div₀, map_div₀, div_mul_eq_mul_div, ← h, mul_div_cancel_left₀ _ hvi]

/-- The value formula. If the values of the `y i` lie in different cosets of the values of the nonzero elements of `K`, then for each nonempty finset `s` and each `a : ι → K` the value of `∑ i ∈ s, a i • y i` is the largest value of a term. -/
theorem valuation_sum_smul_eq_sup' {y : ι → L}
    (hy : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → v (y i) ≠ v (algebraMap K L c) * v (y j))
    {s : Finset ι} (hs : s.Nonempty) (a : ι → K) :
    v (∑ i ∈ s, a i • y i) = s.sup' hs fun i => v (a i • y i) :=
  valuation_sum_eq_sup' v hs fun _ _ _ _ h h0 => eq_of_valuation_smul_eq hy h h0

/-- If the values of the nonzero `y i` lie in different cosets of the values of `K` and `a i ≠ 0` for some `i ∈ s`, then `∑ i ∈ s, a i • y i` has a nonzero value. -/
theorem valuation_sum_smul_ne_zero {y : ι → L} (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → v (y i) ≠ v (algebraMap K L c) * v (y j))
    {s : Finset ι} (a : ι → K) {i : ι} (hi : i ∈ s) (hai : a i ≠ 0) :
    v (∑ i ∈ s, a i • y i) ≠ 0 := by
  rw [valuation_sum_smul_eq_sup' hy ⟨i, hi⟩ a]
  refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.le_sup' (fun i => v (a i • y i)) hi))
  rw [zero_lt_iff, Valuation.ne_zero_iff]
  exact smul_ne_zero hai (hy0 i)

/-- If the values of the nonzero `y i` lie in different cosets of the values of `K` and `∑ i ∈ s, a i • y i = 0`, then `a i = 0` for each `i ∈ s`. -/
theorem eq_zero_of_sum_smul_eq_zero {y : ι → L} (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → v (y i) ≠ v (algebraMap K L c) * v (y j))
    {s : Finset ι} {a : ι → K} (h : ∑ i ∈ s, a i • y i = 0) {i : ι} (hi : i ∈ s) :
    a i = 0 := by
  by_contra hai
  exact valuation_sum_smul_ne_zero hy0 hy a hi hai (by rw [h, map_zero])

/-- Nonzero elements of `L` with values in different cosets of the values of `K` are linearly independent over `K`. -/
theorem linearIndependent_of_valuation {y : ι → L} (hy0 : ∀ i, y i ≠ 0)
    (hy : ∀ i j, i ≠ j → ∀ c : K, c ≠ 0 → v (y i) ≠ v (algebraMap K L c) * v (y j)) :
    LinearIndependent K y :=
  linearIndependent_iff'.2 fun _ _ h _ hi => eq_zero_of_sum_smul_eq_zero hy0 hy h hi

end Cosets

section Powers

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L Γ₀}

/-- Let `y ≠ 0` and let `v y ^ i` be no value of an element of `K` for `0 < i < n`. Then for `i ≠ j` below `n` and each `c : K`, the value `v y ^ i` is not `v (algebraMap K L c) * v y ^ j`. -/
theorem valuation_pow_ne_mul_pow {y : L} (hy0 : y ≠ 0) {n : ℕ}
    (hn : ∀ i : ℕ, 0 < i → i < n → ∀ c : K, v y ^ i ≠ v (algebraMap K L c))
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (c : K) :
    v y ^ i ≠ v (algebraMap K L c) * v y ^ j := by
  have hv : v y ≠ 0 := (Valuation.ne_zero_iff v).2 hy0
  intro h
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine hn (k + 1) k.succ_pos (by omega) c⁻¹ ?_
    rw [map_inv₀, map_inv₀]
    refine eq_inv_of_mul_eq_one_right (mul_left_cancel₀ (pow_ne_zero i hv) ?_)
    rw [mul_one]
    conv_rhs => rw [h]
    rw [add_assoc, pow_add (v y) i (k + 1), mul_left_comm]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine hn (k + 1) k.succ_pos (by omega) c (mul_left_cancel₀ (pow_ne_zero j hv) ?_)
    rw [← pow_add, ← add_assoc, h, mul_comm]

/-- The hypothesis of the coset lemmas for the family `fun i : Fin n => y ^ (i : ℕ)`. -/
theorem valuation_pow_coset {y : L} (hy0 : y ≠ 0) {n : ℕ}
    (hn : ∀ i : ℕ, 0 < i → i < n → ∀ c : K, v y ^ i ≠ v (algebraMap K L c)) :
    ∀ i j : Fin n, i ≠ j → ∀ c : K, c ≠ 0 →
      v (y ^ (i : ℕ)) ≠ v (algebraMap K L c) * v (y ^ (j : ℕ)) := by
  intro i j hij c _
  rw [map_pow, map_pow]
  exact valuation_pow_ne_mul_pow hy0 hn i.2 j.2 (fun h => hij (Fin.ext h)) c

/-- The value formula for powers. If `y ≠ 0` and `v y ^ i` is no value of an element of `K` for `0 < i < n`, then the value of `∑ i, a i • y ^ i` is the largest of the values `v (a i) * v y ^ i`. -/
theorem valuation_sum_smul_pow_eq_sup' {y : L} (hy0 : y ≠ 0) {n : ℕ}
    (hn : ∀ i : ℕ, 0 < i → i < n → ∀ c : K, v y ^ i ≠ v (algebraMap K L c))
    (hs : (Finset.univ : Finset (Fin n)).Nonempty) (a : Fin n → K) :
    v (∑ i, a i • y ^ (i : ℕ)) =
      Finset.univ.sup' hs fun i => v (algebraMap K L (a i)) * v y ^ (i : ℕ) := by
  rw [valuation_sum_smul_eq_sup' (valuation_pow_coset hy0 hn) hs a]
  simp only [Algebra.smul_def, map_mul, map_pow]

/-- If `y ≠ 0` and `v y ^ i` is no value of an element of `K` for `0 < i < n`, then `1, y, ..., y ^ (n - 1)` are linearly independent over `K`. -/
theorem linearIndependent_pow_of_valuation {y : L} (hy0 : y ≠ 0) {n : ℕ}
    (hn : ∀ i : ℕ, 0 < i → i < n → ∀ c : K, v y ^ i ≠ v (algebraMap K L c)) :
    LinearIndependent K fun i : Fin n => y ^ (i : ℕ) :=
  linearIndependent_of_valuation (fun _ => pow_ne_zero _ hy0) (valuation_pow_coset hy0 hn)

/-- If `L` is finite dimensional over `K`, `y ≠ 0` and `v y ^ i` is no value of an element of `K` for `0 < i < n`, then `n ≤ [L : K]`. -/
theorem le_finrank_of_valuation_pow [FiniteDimensional K L] {y : L} (hy0 : y ≠ 0) {n : ℕ}
    (hn : ∀ i : ℕ, 0 < i → i < n → ∀ c : K, v y ^ i ≠ v (algebraMap K L c)) :
    n ≤ Module.finrank K L := by
  simpa using (linearIndependent_pow_of_valuation hy0 hn).fintype_card_le_finrank

/-- If moreover `n = [L : K]`, then each element of `L` is a combination `∑ i, a i • y ^ i` with `a : Fin n → K`. So `1, y, ..., y ^ (n - 1)` is a basis of `L` over `K`. -/
theorem exists_eq_sum_smul_pow [FiniteDimensional K L] {y : L} (hy0 : y ≠ 0) {n : ℕ}
    (hn : ∀ i : ℕ, 0 < i → i < n → ∀ c : K, v y ^ i ≠ v (algebraMap K L c))
    (hdeg : n = Module.finrank K L) (z : L) :
    ∃ a : Fin n → K, ∑ i, a i • y ^ (i : ℕ) = z := by
  have hspan := (linearIndependent_pow_of_valuation hy0 hn).span_eq_top_of_card_eq_finrank'
    (by simpa using hdeg)
  exact (Submodule.mem_span_range_iff_exists_fun K).1 (hspan ▸ Submodule.mem_top)

/-- Let `p` be a prime, `y ≠ 0`, let `v y` be no value of an element of `K` and let `v y ^ p` be a value of an element of `K`. Then `v y ^ i` is no value of an element of `K` for `0 < i < p`. -/
theorem valuation_pow_ne_of_prime {y : L} (hy0 : y ≠ 0) {p : ℕ} (hp : p.Prime)
    (h1 : ∀ c : K, v y ≠ v (algebraMap K L c)) (hpow : ∃ b : K, v y ^ p = v (algebraMap K L b))
    {i : ℕ} (hi0 : 0 < i) (hip : i < p) (c : K) : v y ^ i ≠ v (algebraMap K L c) := by
  intro h
  obtain ⟨b, hb⟩ := hpow
  have hv : v y ≠ 0 := (Valuation.ne_zero_iff v).2 hy0
  obtain ⟨m, -, hm⟩ :=
    Nat.exists_mul_mod_eq_one_of_coprime (Nat.coprime_of_lt_prime hi0.ne' hip hp).symm hp.one_lt
  have hdiv := Nat.div_add_mod (i * m) p
  rw [hm] at hdiv
  apply h1 (c ^ m / b ^ (i * m / p))
  simp only [map_div₀, map_pow]
  rw [← h, ← hb, ← pow_mul, ← pow_mul, eq_div_iff (pow_ne_zero _ hv),
    ← pow_succ', hdiv]

/-- The case of prime degree. Let `p` be a prime with `[L : K] = p`, let `y ≠ 0`, let `v y` be no value of an element of `K` and let `v y ^ p` be a value of an element of `K`. Then each element of `L` is a combination `∑ i, a i • y ^ i` with `a : Fin p → K`. -/
theorem exists_eq_sum_smul_pow_of_prime [FiniteDimensional K L] {y : L} (hy0 : y ≠ 0) {p : ℕ}
    (hp : p.Prime) (hdeg : Module.finrank K L = p)
    (h1 : ∀ c : K, v y ≠ v (algebraMap K L c)) (hpow : ∃ b : K, v y ^ p = v (algebraMap K L b))
    (z : L) : ∃ a : Fin p → K, ∑ i, a i • y ^ (i : ℕ) = z :=
  exists_eq_sum_smul_pow hy0 (fun _ hi0 hip => valuation_pow_ne_of_prime hy0 hp h1 hpow hi0 hip)
    hdeg.symm z

/-- The value formula in the case of prime degree. Let `p` be a prime, let `y ≠ 0`, let `v y` be no value of an element of `K` and let `v y ^ p` be a value of an element of `K`. Then the value of `∑ i, a i • y ^ i` with `a : Fin p → K` is the largest of the values `v (a i) * v y ^ i`. -/
theorem valuation_sum_smul_pow_eq_sup'_of_prime {y : L} (hy0 : y ≠ 0) {p : ℕ} (hp : p.Prime)
    (h1 : ∀ c : K, v y ≠ v (algebraMap K L c)) (hpow : ∃ b : K, v y ^ p = v (algebraMap K L b))
    (a : Fin p → K) :
    v (∑ i, a i • y ^ (i : ℕ)) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨⟨0, hp.pos⟩⟩)
        fun i => v (algebraMap K L (a i)) * v y ^ (i : ℕ) :=
  valuation_sum_smul_pow_eq_sup' hy0
    (fun _ hi0 hip => valuation_pow_ne_of_prime hy0 hp h1 hpow hi0 hip) _ a

end Powers

end Singularity

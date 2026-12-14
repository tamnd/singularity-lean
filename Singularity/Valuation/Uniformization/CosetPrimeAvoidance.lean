/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.Operations

/-!
# Prime avoidance for cosets

Target T8, milestone S16, issue #686. This file proves the coset form of prime avoidance (Kaplansky, Commutative Rings, Theorem 124). The proof of Lemma 3.9 of the research note "LU^reg for Abhyankar valuations of rank 3 and rank 4" (`plans/research-lureg-rank34.md`) uses it, and so does the proof of Lemma 12.18.66 of the handbook (Volume 9, Section 12.18). Lemma 3.9 itself is not stated here.

## The statement

Let `R` be a commutative ring, `x ∈ R`, `I` an ideal and `P_1, ..., P_n` prime ideals. If the coset `x + I` lies in `P_1 ∪ ... ∪ P_n`, then the ideal `(x) + I` lies in one `P_i`. Mathlib has the ideal form (`Ideal.subset_union_prime`), which is the case `x = 0`; the coset form is not in Mathlib.

## Main results

* `Singularity.CosetPrimeAvoidance.exists_mem_and_le_of_forall_add_mem`: if `x + y ∈ P_1 ∪ ... ∪ P_n` for each `y ∈ I`, then `x ∈ P_i` and `I ⊆ P_i` for some `i`.
* `Singularity.CosetPrimeAvoidance.exists_span_sup_le_of_forall_add_mem`: the same with the conclusion `(x) + I ⊆ P_i`, as in Kaplansky.
* `Singularity.CosetPrimeAvoidance.exists_add_not_mem`: if `(x) + I` lies in no `P_i`, then some element of `x + I` lies in no `P_i`.
* `Singularity.CosetPrimeAvoidance.exists_add_not_mem_of_not_le`: if `I` lies in no `P_i`, then some element of `x + I` lies in no `P_i`. This is the form used in Lemma 3.9 of the note, with `I = P_{ℓ(i)}^{N_i}`, `x = c t_i`, and the minimal primes `𝔮_λ` of `(T_1, ..., T_{i-1})`.

## The proof

The proof is by strong induction on the finite set of primes. If the coset already lies in the union of fewer primes, the induction hypothesis applies. Otherwise, for each `j` some `x + y_j` lies in `P_j` and in no other `P_i`, and no `P_i` with `i ≠ n` lies in `P_n`. If `I ⊆ P_n`, then `x = (x + y_n) - y_n ∈ P_n`. If not, take `d ∈ I ∖ P_n` and `c ∈ ∏_{i ≠ n} P_i ∖ P_n`. The element `x + y_n + c d` of `x + I` lies in no `P_i`: not in `P_n`, since `c d ∉ P_n`, and not in `P_i` for `i ≠ n`, since `c d ∈ P_i`. The primes need not be distinct, and the ring need not have an infinite residue field.

## References

* I. Kaplansky, Commutative Rings, Theorem 124.
* The research note `plans/research-lureg-rank34.md`, Lemma 3.9, and the referee report on it, Section 6, File 5.
* The handbook, Volume 9, Section 12.18, Lemma 12.18.66.
-/

namespace Singularity.CosetPrimeAvoidance

variable {R : Type*} [CommRing R] {ι : Type*}

/-- **Prime avoidance for cosets** (Kaplansky, Theorem 124). If each element of the coset `x + I` lies in one of the prime ideals `P i`, `i ∈ s`, then `x ∈ P i` and `I ⊆ P i` for one `i ∈ s`. -/
theorem exists_mem_and_le_of_forall_add_mem (s : Finset ι) (P : ι → Ideal R)
    (hP : ∀ i ∈ s, (P i).IsPrime) (x : R) (I : Ideal R)
    (h : ∀ y ∈ I, ∃ i ∈ s, x + y ∈ P i) : ∃ i ∈ s, x ∈ P i ∧ I ≤ P i := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
  by_cases hsmall : ∃ j ∈ s, ∀ y ∈ I, ∃ i ∈ s.erase j, x + y ∈ P i
  · obtain ⟨j, hj, hj'⟩ := hsmall
    obtain ⟨i, hi, hxi⟩ := ih (s.erase j) (Finset.erase_ssubset hj)
      (fun i hi => hP i (Finset.mem_of_mem_erase hi)) hj'
    exact ⟨i, Finset.mem_of_mem_erase hi, hxi⟩
  -- For each `j`, some element of `x + I` lies in no `P i` with `i ≠ j`.
  have key : ∀ j ∈ s, ∃ y ∈ I, ∀ i ∈ s.erase j, x + y ∉ P i := by
    intro j hj
    by_contra hc
    refine hsmall ⟨j, hj, fun y hy => ?_⟩
    by_contra hc'
    exact hc ⟨y, hy, fun i hi hxi => hc' ⟨i, hi, hxi⟩⟩
  obtain ⟨n, hn, -⟩ := h 0 I.zero_mem
  obtain ⟨yn, hyn, hyn'⟩ := key n hn
  have hxn : x + yn ∈ P n := by
    obtain ⟨k, hk, hxk⟩ := h yn hyn
    by_cases hkn : k = n
    · rwa [hkn] at hxk
    · exact absurd hxk (hyn' k (Finset.mem_erase.2 ⟨hkn, hk⟩))
  by_cases hIn : I ≤ P n
  · refine ⟨n, hn, ?_, hIn⟩
    have := (P n).sub_mem hxn (hIn hyn)
    rwa [add_sub_cancel_right] at this
  exfalso
  obtain ⟨d, hdI, hdn⟩ := IsConcreteLE.not_le_iff_exists.1 hIn
  -- No `P i` with `i ≠ n` lies in `P n`, or `P i` could be left out.
  have hc : ∀ i ∈ s.erase n, ∃ c ∈ P i, c ∉ P n := by
    intro i hi
    by_contra hc
    have hle : P i ≤ P n := fun c hc' => by
      by_contra hcn
      exact hc ⟨c, hc', hcn⟩
    obtain ⟨hin, his⟩ := Finset.mem_erase.1 hi
    refine hsmall ⟨i, his, fun y hy => ?_⟩
    obtain ⟨k, hk, hxk⟩ := h y hy
    by_cases hki : k = i
    · rw [hki] at hxk
      exact ⟨n, Finset.mem_erase.2 ⟨Ne.symm hin, hn⟩, hle hxk⟩
    · exact ⟨k, Finset.mem_erase.2 ⟨hki, hk⟩, hxk⟩
  choose! c hcP hcn using hc
  have := hP n hn
  obtain ⟨c0, hc0n, hc0⟩ : ∃ c0 : R, c0 ∉ P n ∧ ∀ i ∈ s.erase n, c0 ∈ P i := by
    refine ⟨∏ j ∈ s.erase n, c j, ?_, fun i hi => ?_⟩
    · rw [Ideal.IsPrime.prod_mem_iff]
      rintro ⟨i, hi, hci⟩
      exact hcn i hi hci
    · obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem c hi
      rw [hq]
      exact Ideal.mul_mem_right _ _ (hcP i hi)
  obtain ⟨k, hk, hxk⟩ := h (yn + c0 * d) (I.add_mem hyn (I.mul_mem_left _ hdI))
  by_cases hkn : k = n
  · rw [hkn] at hxk
    have hcd := (P n).sub_mem hxk hxn
    rw [show x + (yn + c0 * d) - (x + yn) = c0 * d by ring] at hcd
    rcases (hP n hn).mem_or_mem hcd with h1 | h1
    · exact hc0n h1
    · exact hdn h1
  · have hk' : k ∈ s.erase n := Finset.mem_erase.2 ⟨hkn, hk⟩
    have hxk' := (P k).sub_mem hxk ((P k).mul_mem_right d (hc0 k hk'))
    rw [show x + (yn + c0 * d) - c0 * d = x + yn by ring] at hxk'
    exact hyn' k hk' hxk'

/-- **Prime avoidance for cosets, in the form of Kaplansky.** If the coset `x + I` lies in the union of the prime ideals `P i`, `i ∈ s`, then the ideal `(x) + I` lies in one `P i`. -/
theorem exists_span_sup_le_of_forall_add_mem (s : Finset ι) (P : ι → Ideal R)
    (hP : ∀ i ∈ s, (P i).IsPrime) (x : R) (I : Ideal R)
    (h : ∀ y ∈ I, ∃ i ∈ s, x + y ∈ P i) : ∃ i ∈ s, Ideal.span {x} ⊔ I ≤ P i := by
  obtain ⟨i, hi, hx, hI⟩ := exists_mem_and_le_of_forall_add_mem s P hP x I h
  exact ⟨i, hi, sup_le ((Ideal.span_singleton_le_iff_mem _).2 hx) hI⟩

/-- **Prime avoidance for cosets, the avoidance form.** If for no `i ∈ s` both `x ∈ P i` and `I ⊆ P i` hold, then some element `x + y` of the coset `x + I` lies in no `P i`. -/
theorem exists_add_not_mem (s : Finset ι) (P : ι → Ideal R) (hP : ∀ i ∈ s, (P i).IsPrime)
    (x : R) (I : Ideal R) (h : ∀ i ∈ s, ¬ (x ∈ P i ∧ I ≤ P i)) :
    ∃ y ∈ I, ∀ i ∈ s, x + y ∉ P i := by
  by_contra hc
  obtain ⟨i, hi, hxi⟩ := exists_mem_and_le_of_forall_add_mem s P hP x I fun y hy => by
    by_contra hc'
    exact hc ⟨y, hy, fun i hi hxi => hc' ⟨i, hi, hxi⟩⟩
  exact h i hi hxi

/-- **Prime avoidance for cosets, as used in Lemma 3.9 of the note.** If the ideal `I` lies in none of the prime ideals `P i`, `i ∈ s`, then for each `x` some element `x + y` of the coset `x + I` lies in no `P i`. -/
theorem exists_add_not_mem_of_not_le (s : Finset ι) (P : ι → Ideal R)
    (hP : ∀ i ∈ s, (P i).IsPrime) (x : R) (I : Ideal R) (h : ∀ i ∈ s, ¬ I ≤ P i) :
    ∃ y ∈ I, ∀ i ∈ s, x + y ∉ P i :=
  exists_add_not_mem s P hP x I fun i hi hxi => h i hi hxi.2

end Singularity.CosetPrimeAvoidance

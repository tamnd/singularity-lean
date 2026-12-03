/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Order.Archimedean.Basic
import Singularity.Valuation.Temkin.ArtinSchreierClass

/-!
# A graded `p`-basis, the Frobenius cut and the Artin-Schreier endpoint

This file is part of the Lean proof of Target T1 (milestone S10). Target T1 is a case of local uniformization in characteristic `p`: a function field of transcendence degree `m + 1` over an algebraically closed field `k` with a valuation of rank 1, residue field `k` and value group `ℤ ^ m`. The statement is `Singularity.LocalUniformizationDefectOneFinitelyGenerated`. The file proves two lemmas of the proof. They concern a valued field `K` with a graded `p`-basis and an immediate extension `L` of `K`.

The setting of Target T1 is `K = k(x_1, ..., x_m)^h` with `v(x_1), ..., v(x_m)` a basis of the value group `Γ`. The monomials `x^a` with `a ∈ {0, ..., p - 1}^m` form a basis of `K` over `K^p`, and their values lie in different classes modulo `pΓ` (Volume 9, Lemma 4.2.18 of the handbook). This file takes these two facts as the hypothesis `GradedPBasis`. It does not prove them for the henselization.

For `u ∈ L`, the distance of `u` from `K` is the supremum of the additive values `ν(u - a)` with `a ∈ K`. The supremum need not exist in the value group, so the file states each result in cut form: the statement "the distance is larger than `-log r`" is the statement `∃ a : K, w (u - a) < r`. The valuations are multiplicative, as in the other files of the repository.

## Main definitions

* `Singularity.GradedPBasis v p x`: the family `x : ι → K` is finite, nonzero and contains `1`. Each `c ∈ K` is a sum `∑ i, b i ^ p * x i`, and the values `v (x i) * v a ^ p` and `v (x j) * v b ^ p` with `i ≠ j` and nonzero `a, b` are different. In additive notation, the values `ν(x_i)` lie in different classes modulo `p` times the value group.
* `Singularity.ImmediateOver v w`: the valuation `w` of `L` extends the valuation `v` of `K`, each nonzero element of `L` has the value of an element of `K`, and each element of `L` of value `1` has the residue of an element of `K`.

## Main results

* `Singularity.GradedPBasis.valuation_sum_eq_sup'`: in an immediate extension, `w (∑ i, d i ^ p * x i)` is the largest of the values `w (d i ^ p * x i)`.
* `Singularity.GradedPBasis.eq_of_sum_eq`: the coefficients of a sum `∑ i, b i ^ p * x i` are unique.
* `Singularity.GradedPBasis.exists_valuation_sub_pow_le`: for `y ∈ L` and `c ∈ K` there is `a ∈ K` with `w (y - a) ^ p ≤ w (y ^ p - c)`.
* `Singularity.frobenius_cut_iff`: the Frobenius cut. For each `r`, `(∃ c : K, w (u ^ p - c) < r ^ p) ↔ ∃ a : K, w (u - a) < r`. In additive notation, the distance of `u^p` is `p` times the distance of `u`.
* `Singularity.artinSchreier_cut_iff`: the Artin-Schreier endpoint. Let `u ^ p - u = g` and `1 < r`, and let the value group be archimedean. Then `(∃ a : K, w (u - a) < r) ↔ ∃ c : K, w (g - c) < r ^ p`. In additive notation, if the distance `μ` of `g` is at most `0`, then the distance of `u` is `μ / p`.

## The proof

Write `c = ∑ i, b i ^ p * x i` with `x i₀ = 1`. Then `y ^ p - c = ∑ i, d i ^ p * x i` with `d i₀ = y - b i₀` and `d i = -b i` for `i ≠ i₀`. In the immediate extension `L`, each `w (d i)` is the value of an element of `K`. So the terms have values in different classes, and the value of the sum is the largest value of a term (`Singularity.valuation_sum_eq_sup'`). In particular `w (y - b i₀) ^ p ≤ w (y ^ p - c)`. This gives the Frobenius cut. The other direction of the cut is `u ^ p - a ^ p = (u - a) ^ p`.

For the Artin-Schreier endpoint, one direction is the value of `℘(e) = e ^ p - e` for `e = u - a`: it is `w e ^ p` if `w e > 1` and at most `1` otherwise. For the other direction, assume that `w (g - c) < r ^ p` and that `r ≤ w (u - a)` for each `a`. For each `a` put `e = u - a` and `c' = c - ℘(a)`. Then `e ^ p - c' = (g - c) + e`, so `w (e ^ p - c') ≤ max (w (g - c)) (w e)`. The Frobenius step gives `a'` with `w (u - a') ^ p ≤ w (e ^ p - c')`, and `w (u - a') ^ p ≥ r ^ p > w (g - c)`. So `w (u - a') ^ p ≤ w (u - a)`. By induction, `r ^ (p ^ n) ≤ w u` for each `n`. This is false in an archimedean group, because `r > 1`.

## What is not proved

* The hypothesis `GradedPBasis` is not proved for the henselization of `k(x_1, ..., x_m)`. The independence half is in `Singularity/Valuation/MonomialPBasisValues.lean`. The spanning half is not proved here.
* The immediate extension is a hypothesis. The file does not construct the henselization or an immediate extension.
* The distance is not defined as an element of an ordered set. The results are stated for the cuts.
* Target T1 is not proved here. This file proves two lemmas of its proof. Local uniformization in characteristic `p` in dimension 4 or more is open, and this file does not prove it.

## References

* The handbook, Volume 9, Chapter 4, Section 4.2, Lemma 4.2.18 (the `p`-basis).
* F.-V. Kuhlmann, A classification of Artin-Schreier defect extensions and characterizations of defectless fields, Illinois J. Math. 54 (2010).
-/

open Finset

namespace Singularity

section Structures

variable {K L Γ₀ ι : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- **A graded `p`-basis.** The finite family `x : ι → K` is a graded `p`-basis of `K` for the valuation `v`. Each `x i` is not zero, some `x i` is `1`, each `c ∈ K` is a sum `∑ i, b i ^ p * x i`, and the values of the terms lie in different classes: `v (x i) * v a ^ p ≠ v (x j) * v b ^ p` for `i ≠ j` and nonzero `a, b`. In additive notation, the values `ν(x_i)` lie in different classes modulo `p Γ`. The monomials `x^a` with `a ∈ {0, ..., p - 1}^m` of Volume 9, Lemma 4.2.18 of the handbook are an example. -/
structure GradedPBasis [Fintype ι] (v : Valuation K Γ₀) (p : ℕ) (x : ι → K) : Prop where
  /-- Each element of the family is not zero. -/
  ne_zero : ∀ i, x i ≠ 0
  /-- Some element of the family is `1`. -/
  exists_eq_one : ∃ i, x i = 1
  /-- Each element of `K` is a sum `∑ i, b i ^ p * x i`. -/
  exists_sum_eq : ∀ c : K, ∃ b : ι → K, ∑ i, b i ^ p * x i = c
  /-- The values of the elements lie in different classes modulo the `p`-th powers of values. -/
  valuation_mul_pow_ne : ∀ i j, i ≠ j → ∀ a b : K, a ≠ 0 → b ≠ 0 →
    v (x i) * v a ^ p ≠ v (x j) * v b ^ p

/-- **An immediate extension.** The valuation `w` of `L` extends the valuation `v` of `K`, each nonzero `y ∈ L` has the value of an element of `K`, and each `y ∈ L` with `w y = 1` has `c ∈ K` with `w (y - c) < 1`. So `L` and `K` have the same value group and the same residue field. `Singularity.IsImmediateOver` states the same property for two intermediate fields of one field. -/
structure ImmediateOver (v : Valuation K Γ₀) (w : Valuation L Γ₀) : Prop where
  /-- The valuation `w` extends `v`. -/
  valuation_algebraMap : ∀ c : K, w (algebraMap K L c) = v c
  /-- Each nonzero element of `L` has the value of an element of `K`. -/
  exists_valuation_eq : ∀ y : L, y ≠ 0 → ∃ c : K, w y = v c
  /-- Each element of `L` of value `1` has the residue of an element of `K`. -/
  exists_valuation_sub_lt_one : ∀ y : L, w y = 1 → ∃ c : K, w (y - algebraMap K L c) < 1

/-- A field is an immediate extension of itself. -/
theorem ImmediateOver.refl (v : Valuation K Γ₀) : ImmediateOver v v where
  valuation_algebraMap _ := by rw [Algebra.algebraMap_self, RingHom.id_apply]
  exists_valuation_eq y _ := ⟨y, rfl⟩
  exists_valuation_sub_lt_one y _ := ⟨y, by
    rw [Algebra.algebraMap_self, RingHom.id_apply, sub_self, map_zero]
    exact zero_lt_one⟩

/-- In an immediate extension, each nonzero `y ∈ L` has the value of a nonzero element of `K`. -/
theorem ImmediateOver.exists_ne_zero {v : Valuation K Γ₀} {w : Valuation L Γ₀}
    (hL : ImmediateOver v w) {y : L} (hy : y ≠ 0) : ∃ c : K, c ≠ 0 ∧ w y = v c := by
  obtain ⟨c, hc⟩ := hL.exists_valuation_eq y hy
  refine ⟨c, fun h => ?_, hc⟩
  rw [h, map_zero, Valuation.zero_iff] at hc
  exact hy hc

end Structures

section Graded

variable {K L Γ₀ ι : Type*} [Field K] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ₀] [Fintype ι] {v : Valuation K Γ₀} {w : Valuation L Γ₀}
  {p : ℕ} {x : ι → K}

/-- The index set of a graded `p`-basis is not empty. -/
theorem GradedPBasis.univ_nonempty (hB : GradedPBasis v p x) : (univ : Finset ι).Nonempty :=
  let ⟨i, _⟩ := hB.exists_eq_one
  ⟨i, mem_univ i⟩

variable [Fact p.Prime]

/-- **The value of a graded sum.** Let `x` be a graded `p`-basis of `K` and let `L` be an immediate extension. For each family `d : ι → L`, the value of `∑ i, d i ^ p * x i` is the largest of the values `w (d i ^ p * x i)`. In additive notation, `ν(∑ i, d_i^p x_i) = min_i ν(d_i^p x_i)`. -/
theorem GradedPBasis.valuation_sum_eq_sup' (hB : GradedPBasis v p x) (hL : ImmediateOver v w)
    (d : ι → L) :
    w (∑ i, d i ^ p * algebraMap K L (x i)) =
      univ.sup' hB.univ_nonempty fun i => w (d i ^ p * algebraMap K L (x i)) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine _root_.Singularity.valuation_sum_eq_sup' w hB.univ_nonempty fun i _ j _ h h0 => ?_
  by_contra hij
  have hdi : d i ≠ 0 := by
    rintro hd
    simp [hd, zero_pow hp] at h0
  have hdj : d j ≠ 0 := by
    rintro hd
    rw [h] at h0
    simp [hd, zero_pow hp] at h0
  obtain ⟨a, ha0, ha⟩ := hL.exists_ne_zero hdi
  obtain ⟨b, hb0, hb⟩ := hL.exists_ne_zero hdj
  apply hB.valuation_mul_pow_ne i j hij a b ha0 hb0
  simp only [map_mul, map_pow, hL.valuation_algebraMap, ha, hb] at h
  rw [mul_comm, h, mul_comm]

/-- Each term of a graded sum has a value at most the value of the sum. -/
theorem GradedPBasis.valuation_le_valuation_sum (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) (d : ι → L) (j : ι) :
    w (d j ^ p * algebraMap K L (x j)) ≤ w (∑ i, d i ^ p * algebraMap K L (x i)) := by
  rw [hB.valuation_sum_eq_sup' hL d]
  exact le_sup' (fun i => w (d i ^ p * algebraMap K L (x i))) (mem_univ j)

/-- **The coefficients are unique.** If `∑ i, b i ^ p * x i = ∑ i, b' i ^ p * x i` for a graded `p`-basis `x`, then `b = b'`. So each `c ∈ K` is `∑ i, b i ^ p * x i` for exactly one family `b`. -/
theorem GradedPBasis.eq_of_sum_eq [CharP K p] (hB : GradedPBasis v p x) {b b' : ι → K}
    (h : ∑ i, b i ^ p * x i = ∑ i, b' i ^ p * x i) : b = b' := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h0 : ∑ i, (b i - b' i) ^ p * algebraMap K K (x i) = 0 := by
    simp only [Algebra.algebraMap_self, RingHom.id_apply, sub_pow_char, sub_mul, sum_sub_distrib,
      h, sub_self]
  funext j
  have hj := hB.valuation_le_valuation_sum (ImmediateOver.refl v) (fun i => b i - b' i) j
  rw [h0, map_zero, le_zero_iff, Valuation.zero_iff, Algebra.algebraMap_self,
    RingHom.id_apply] at hj
  exact sub_eq_zero.1 (pow_eq_zero_iff hp |>.1 ((mul_eq_zero.1 hj).resolve_right (hB.ne_zero j)))

/-- **The Frobenius step.** Let `x` be a graded `p`-basis of `K`, let `L` be an immediate extension of characteristic `p`, and let `y ∈ L` and `c ∈ K`. Then there is `a ∈ K` with `w (y - a) ^ p ≤ w (y ^ p - c)`. The element `a` is the coefficient of `1` in the expansion of `c`. -/
theorem GradedPBasis.exists_valuation_sub_pow_le [CharP L p] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) (y : L) (c : K) :
    ∃ a : K, w (y - algebraMap K L a) ^ p ≤ w (y ^ p - algebraMap K L c) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨i₀, hi₀⟩ := hB.exists_eq_one
  obtain ⟨b, hb⟩ := hB.exists_sum_eq c
  refine ⟨b i₀, ?_⟩
  let d : ι → L := fun i => (Pi.single i₀ y : ι → L) i - algebraMap K L (b i)
  have hd : ∀ i, d i ^ p * algebraMap K L (x i) =
      (Pi.single i₀ (y ^ p) : ι → L) i - algebraMap K L (b i ^ p * x i) := by
    intro i
    change ((Pi.single i₀ y : ι → L) i - algebraMap K L (b i)) ^ p * algebraMap K L (x i) = _
    rw [sub_pow_char, map_mul, map_pow, sub_mul]
    congr 1
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [Pi.single_eq_same, Pi.single_eq_same, hi₀, map_one, mul_one]
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, zero_pow hp, zero_mul]
  have hsum : ∑ i, d i ^ p * algebraMap K L (x i) = y ^ p - algebraMap K L c := by
    rw [sum_congr rfl fun i _ => hd i, sum_sub_distrib, ← map_sum, hb, sum_pi_single']
    simp only [mem_univ, ↓reduceIte]
  have hle := hB.valuation_le_valuation_sum hL d i₀
  rw [hsum] at hle
  refine le_trans (le_of_eq ?_) hle
  change w (y - algebraMap K L (b i₀)) ^ p =
    w (((Pi.single i₀ y : ι → L) i₀ - algebraMap K L (b i₀)) ^ p * algebraMap K L (x i₀))
  rw [Pi.single_eq_same, hi₀, map_one, mul_one, map_pow]

/-- **The Frobenius cut.** Let `x` be a graded `p`-basis of `K` and let `L` be an immediate extension of characteristic `p`. For `u ∈ L` and each `r`, there is `c ∈ K` with `w (u ^ p - c) < r ^ p` if and only if there is `a ∈ K` with `w (u - a) < r`. In additive notation, the distance of `u^p` from `K` is `p` times the distance of `u` from `K`. -/
theorem frobenius_cut_iff [CharP L p] (hB : GradedPBasis v p x) (hL : ImmediateOver v w) (u : L)
    (r : Γ₀) :
    (∃ c : K, w (u ^ p - algebraMap K L c) < r ^ p) ↔ ∃ a : K, w (u - algebraMap K L a) < r := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨a, ha⟩ := hB.exists_valuation_sub_pow_le hL u c
    exact ⟨a, lt_of_pow_lt_pow_left₀ p zero_le (ha.trans_lt hc)⟩
  · rintro ⟨a, ha⟩
    refine ⟨a ^ p, ?_⟩
    rw [map_pow, ← sub_pow_char, map_pow]
    exact pow_lt_pow_left₀ ha zero_le hp

/-- **The step of the Artin-Schreier endpoint.** Let `x` be a graded `p`-basis of `K`, let `L` be an immediate extension of characteristic `p`, and let `u ^ p - u = g`. For `a, c ∈ K` there is `a' ∈ K` with `w (u - a') ^ p ≤ max (w (g - c)) (w (u - a))`. -/
theorem GradedPBasis.exists_valuation_sub_pow_le_max [CharP L p] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) {u g : L} (hu : u ^ p - u = g) (a c : K) :
    ∃ a' : K, w (u - algebraMap K L a') ^ p ≤
      max (w (g - algebraMap K L c)) (w (u - algebraMap K L a)) := by
  obtain ⟨β, hβ⟩ :=
    hB.exists_valuation_sub_pow_le hL (u - algebraMap K L a) (c - (a ^ p - a))
  have h : (u - algebraMap K L a) ^ p - algebraMap K L (c - (a ^ p - a)) =
      (g - algebraMap K L c) + (u - algebraMap K L a) := by
    rw [← hu, sub_pow_char, map_sub, map_sub, map_pow]
    ring
  refine ⟨a + β, ?_⟩
  rw [map_add, ← sub_sub]
  rw [h] at hβ
  exact hβ.trans (w.map_add _ _)

/-- **The Artin-Schreier step bounds the distance.** Let `x` be a graded `p`-basis of `K`, let `L` be an immediate extension of characteristic `p`, and let `u ^ p - u = g`. If `w (g - c) < r ^ p` for some `c ∈ K` and `r ≤ w (u - a)` for each `a ∈ K`, then `r ^ (p ^ n) ≤ w (u - a)` for each `n` and each `a ∈ K`. -/
theorem GradedPBasis.pow_pow_le_valuation_sub [CharP L p] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) {u g : L} (hu : u ^ p - u = g) {r : Γ₀} {c : K}
    (hc : w (g - algebraMap K L c) < r ^ p) (hr : ∀ a : K, r ≤ w (u - algebraMap K L a))
    (n : ℕ) (a : K) : r ^ (p ^ n) ≤ w (u - algebraMap K L a) := by
  induction n generalizing a with
  | zero => rw [pow_zero, pow_one]; exact hr a
  | succ n ih =>
    obtain ⟨a', ha'⟩ := hB.exists_valuation_sub_pow_le_max hL hu a c
    have hrp : r ^ p ≤ w (u - algebraMap K L a') ^ p := pow_le_pow_left₀ zero_le (hr a') p
    have hmax : max (w (g - algebraMap K L c)) (w (u - algebraMap K L a)) =
        w (u - algebraMap K L a) := by
      refine max_eq_right (not_lt.1 fun h => ?_)
      have h1 := ha'.trans (max_eq_left h.le).le
      exact absurd (hrp.trans h1) (not_le.2 hc)
    rw [hmax] at ha'
    rw [pow_succ, pow_mul]
    exact (pow_le_pow_left₀ zero_le (ih a') p).trans ha'

/-- **The Artin-Schreier endpoint.** Let `x` be a graded `p`-basis of `K`, let `L` be an immediate extension of characteristic `p`, and let the value group be archimedean. Let `u ^ p - u = g` and `1 < r`. There is `a ∈ K` with `w (u - a) < r` if and only if there is `c ∈ K` with `w (g - c) < r ^ p`. In additive notation, if the distance `μ` of `g` from `K` is at most `0`, then the distance of `u` from `K` is `μ / p`. -/
theorem artinSchreier_cut_iff [CharP L p] [MulArchimedean Γ₀] (hB : GradedPBasis v p x)
    (hL : ImmediateOver v w) {u g : L} (hu : u ^ p - u = g) {r : Γ₀} (hr : 1 < r) :
    (∃ a : K, w (u - algebraMap K L a) < r) ↔ ∃ c : K, w (g - algebraMap K L c) < r ^ p := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a ^ p - a, ?_⟩
    have h : g - algebraMap K L (a ^ p - a) =
        (u - algebraMap K L a) ^ p - (u - algebraMap K L a) := by
      rw [sub_pow_sub_self_eq, hu, map_sub, map_pow]
    rw [h]
    rcases le_or_gt (w (u - algebraMap K L a)) 1 with h1 | h1
    · exact (valuation_pow_sub_self_le_one w h1).trans_lt
        (one_lt_pow₀ hr (Fact.out : p.Prime).ne_zero)
    · rw [valuation_pow_sub_self_of_one_lt w (Fact.out : p.Prime).two_le h1]
      exact pow_lt_pow_left₀ ha zero_le (Fact.out : p.Prime).ne_zero
  · rintro ⟨c, hc⟩
    by_contra hne
    simp only [not_exists, not_lt] at hne
    obtain ⟨n, hn⟩ := MulArchimedean.arch (w (u - algebraMap K L 0)) hr
    have h1 := hB.pow_pow_le_valuation_sub hL hu hc hne n 0
    have h2 : r ^ n < r ^ (p ^ n) :=
      pow_lt_pow_right₀ hr (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
    exact absurd (hn.trans_lt h2) (not_lt.2 h1)

end Graded

end Singularity

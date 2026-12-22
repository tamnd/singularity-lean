/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.NormalizedChartStableCentre

/-!
# The weighted chart of Lemma 11.15

This file holds the first half of Lemma 11.15 of the resolution of varieties (step c2 of the chart
lemma of item L11 of the plan for Statement P, issue #1432), with the weight `b = 2e` used in Step 3
of the proof of Lemma 11.13.

Let `O` be a subring of a field `K`, `ξ` a local subring of `K` containing `O`, and `I = O ∩ m_ξ`,
`I ≤ J` ideals of `O`. For `j ∈ J` a unit at `ξ`, the base chart is `A = O[J/j]` and the weighted
chart is `C = O[J/j, x/j^(3e), I/j^(2e)]`. Let `B` be the localization of `C` at a prime, with
`B ≤ O_ξ`, and let `I(B) = B ∩ m_ξ`.

## Main definitions

* `Singularity.weightedChart O J0 I x j e`: the chart `O[J0/j, x/j^(3e), I/j^(2e)]` inside `K`.
* `Singularity.baseChart O J0 j`: the chart `O[J0/j]` inside `K`.
* `Singularity.maxSet ξ`: the maximal ideal of `ξ`, as a subset of `K`.
* `Singularity.cutSubmodule ξ hB`: the ideal `I(B) = B ∩ m_ξ`, as a `B`-submodule of `K`.
* `Singularity.weightedSpan B I x j e`: the `B`-submodule `(x/j^(3e), I/j^(2e))` of `K`.

## Main results

* `Singularity.exists_eq_div_pow_of_mem_baseChart`: every element of `O[J/j]` is `h/j^n` with
  `h ∈ J^n`.
* `Singularity.div_pow_mem_weightedSpan`: Lemma 11.15(1). If `z ∈ O[J/j] ∩ m_ξ`, then `z/j^e`
  lies in `(x/j^(3e), I/j^(2e))`.
* `Singularity.exists_sub_mem_weightedSpan`: every element of `C` differs from an element of
  `O[J/j]` by an element of `(x/j^(3e), I/j^(2e))`.

The equality `I(B) = (x/j^(3e), I/j^(2e))B` and parts (2) and (3) of the lemma are in
`Singularity.Frames.WeightedChartCut`.

The constant of the lemma of Artin-Rees enters as the hypothesis `hs`, and `e ≥ s` as `he`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

variable {K : Type*} [Field K]

/-- The weighted chart of Lemma 11.13, Step 2, with the weights `1, 2e, 3e` (`b = 2e` in
Lemma 11.15): `C = O[J0/j, x/j^(3e), I/j^(2e)]` inside `K`. -/
def weightedChart (O : Subring K) (J0 I : Set K) {r : ℕ} (x : Fin r → K) (j : K) (e : ℕ) :
    Subring K :=
  Subring.closure ((O : Set K) ∪ (· / j) '' J0 ∪ Set.range (fun i => x i / j ^ (3 * e)) ∪
    (· / j ^ (2 * e)) '' I)

/-- The base chart `O[J0/j]` inside `K`. -/
def baseChart (O : Subring K) (J0 : Set K) (j : K) : Subring K :=
  Subring.closure ((O : Set K) ∪ (· / j) '' J0)

theorem baseChart_le_weightedChart (O : Subring K) (J0 I : Set K) {r : ℕ} (x : Fin r → K) (j : K)
    (e : ℕ) : baseChart O J0 j ≤ weightedChart O J0 I x j e :=
  Subring.closure_mono (Set.subset_union_left.trans Set.subset_union_left)

/-- The maximal ideal of a local subring `ξ` of `K`, as a subset of `K`. -/
def maxSet (ξ : LocalSubring K) : Set K :=
  Subtype.val '' (IsLocalRing.maximalIdeal ξ.toSubring : Set ξ.toSubring)

section MaxSet

variable {ξ : LocalSubring K} {z w : K}

theorem mem_maxSet_iff : z ∈ maxSet ξ ↔ z ∈ ξ.toSubring ∧ (z = 0 ∨ z⁻¹ ∉ ξ.toSubring) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, Submonoid.mem_nonunits_iff_or.1 ((IsLocalRing.mem_maximalIdeal _).1 hw)⟩
  · rintro ⟨h, hz⟩
    exact ⟨⟨z, h⟩, (IsLocalRing.mem_maximalIdeal _).2 (Submonoid.mem_nonunits_iff_or.2 hz), rfl⟩

theorem zero_mem_maxSet : (0 : K) ∈ maxSet ξ := ⟨0, zero_mem _, rfl⟩

theorem add_mem_maxSet (hz : z ∈ maxSet ξ) (hw : w ∈ maxSet ξ) : z + w ∈ maxSet ξ := by
  obtain ⟨z, hz, rfl⟩ := hz
  obtain ⟨w, hw, rfl⟩ := hw
  exact ⟨z + w, add_mem hz hw, rfl⟩

theorem mul_mem_maxSet (hw : w ∈ ξ.toSubring) (hz : z ∈ maxSet ξ) : w * z ∈ maxSet ξ := by
  obtain ⟨z, hz, rfl⟩ := hz
  exact ⟨⟨w, hw⟩ * z, Ideal.mul_mem_left _ _ hz, rfl⟩

theorem sub_mem_maxSet (hz : z ∈ maxSet ξ) (hw : w ∈ maxSet ξ) : z - w ∈ maxSet ξ := by
  rw [sub_eq_add_neg, neg_eq_neg_one_mul]
  exact add_mem_maxSet hz (mul_mem_maxSet (neg_mem (one_mem _)) hw)

theorem inv_mem_of_notMem_maxSet (hz : z ∈ ξ.toSubring) (hm : z ∉ maxSet ξ) :
    z ≠ 0 ∧ z⁻¹ ∈ ξ.toSubring := by
  simp only [mem_maxSet_iff, not_and, not_or, not_not] at hm
  exact hm hz

theorem notMem_maxSet_of_inv_mem (h0 : z ≠ 0) (hinv : z⁻¹ ∈ ξ.toSubring) : z ∉ maxSet ξ := by
  rw [mem_maxSet_iff]
  rintro ⟨-, h | h⟩
  exacts [h0 h, h hinv]

theorem div_mem_maxSet (hz : z ∈ maxSet ξ) (hw : w ∈ ξ.toSubring) (hm : w ∉ maxSet ξ) :
    z / w ∈ maxSet ξ := by
  rw [div_eq_mul_inv, mul_comm]
  exact mul_mem_maxSet (inv_mem_of_notMem_maxSet hw hm).2 hz

theorem pow_notMem_maxSet (hw : w ∈ ξ.toSubring) (hm : w ∉ maxSet ξ) (n : ℕ) :
    w ^ n ∉ maxSet ξ := by
  obtain ⟨h0, hinv⟩ := inv_mem_of_notMem_maxSet hw hm
  exact notMem_maxSet_of_inv_mem (pow_ne_zero _ h0) (by rw [← inv_pow]; exact pow_mem hinv n)

/-- An element of a local subring `B ≤ ξ` lying in `m_ξ` lies in the maximal ideal of `B`. -/
theorem mem_maximalIdeal_of_mem_maxSet {B : LocalSubring K} (hB : B.toSubring ≤ ξ.toSubring)
    (hzB : z ∈ B.toSubring) (hz : z ∈ maxSet ξ) :
    (⟨z, hzB⟩ : B.toSubring) ∈ IsLocalRing.maximalIdeal B.toSubring := by
  refine (IsLocalRing.mem_maximalIdeal _).2 (Submonoid.mem_nonunits_iff_or.2 ?_)
  rcases (mem_maxSet_iff.1 hz).2 with h | h
  exacts [Or.inl h, Or.inr fun h' => h (hB h')]

end MaxSet

/-- The ideal `I(B) = B ∩ m_ξ` of a subring `B ≤ ξ`, as a `B`-submodule of `K`. -/
def cutSubmodule (ξ : LocalSubring K) {B : Subring K} (hB : B ≤ ξ.toSubring) : Submodule B K where
  carrier := (B : Set K) ∩ maxSet ξ
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, add_mem_maxSet ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, zero_mem_maxSet⟩
  smul_mem' c _ hz := ⟨mul_mem c.2 hz.1, mul_mem_maxSet (hB c.2) hz.2⟩

/-- The `B`-submodule `(x/j^(3e), I/j^(2e))` of `K`. -/
def weightedSpan (B : Subring K) (I : Set K) {r : ℕ} (x : Fin r → K) (j : K) (e : ℕ) :
    Submodule B K :=
  Submodule.span B (Set.range (fun i => x i / j ^ (3 * e)) ∪ (· / j ^ (2 * e)) '' I)

theorem mem_cutSubmodule {ξ : LocalSubring K} {B : Subring K} {hB : B ≤ ξ.toSubring} {z : K} :
    z ∈ cutSubmodule ξ hB ↔ z ∈ B ∧ z ∈ maxSet ξ :=
  Iff.rfl

theorem smul_eq_coe_mul {B : Subring K} (b : B) (z : K) : b • z = (b : K) * z :=
  rfl

theorem mul_mem_submodule {B : Subring K} {N : Submodule B K} {b z : K} (hb : b ∈ B)
    (hz : z ∈ N) : b * z ∈ N := by
  simpa only [smul_eq_coe_mul] using N.smul_mem ⟨b, hb⟩ hz

variable {O : Subring K} {J I : Ideal O} {j : O}

/-- Every element of `O[J/j]` is `h/j^n` for some `n` and `h ∈ J^n`. -/
theorem exists_eq_div_pow_of_mem_baseChart (hjJ : j ∈ J) (hj : (j : K) ≠ 0) {z : K}
    (hz : z ∈ baseChart O ((↑) '' (J : Set O)) j) :
    ∃ n, ∃ h ∈ J ^ n, z = (h : K) / (j : K) ^ n := by
  induction hz using Subring.closure_induction with
  | mem z hz =>
    rcases hz with hz | ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    · exact ⟨0, ⟨z, hz⟩, by simp, by simp⟩
    · exact ⟨1, f, by simpa using hf, by simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | one => exact ⟨0, 1, by simp, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨n, h, hh, rfl⟩ := hz
    obtain ⟨m, g, hg, rfl⟩ := hw
    refine ⟨n + m, h * j ^ m + g * j ^ n, add_mem ?_ ?_, ?_⟩
    · rw [pow_add]
      exact Ideal.mul_mem_mul hh (Ideal.pow_mem_pow hjJ m)
    · rw [pow_add, mul_comm (J ^ n)]
      exact Ideal.mul_mem_mul hg (Ideal.pow_mem_pow hjJ n)
    · push_cast
      rw [div_add_div _ _ (pow_ne_zero _ hj) (pow_ne_zero _ hj), pow_add]
      ring
  | neg z _ hz =>
    obtain ⟨n, h, hh, rfl⟩ := hz
    exact ⟨n, -h, neg_mem hh, by push_cast; ring⟩
  | mul z w _ _ hz hw =>
    obtain ⟨n, h, hh, rfl⟩ := hz
    obtain ⟨m, g, hg, rfl⟩ := hw
    refine ⟨n + m, h * g, by rw [pow_add]; exact Ideal.mul_mem_mul hh hg, ?_⟩
    push_cast
    rw [pow_add, div_mul_div_comm]

/-- If `a ∈ J^m`, then `a/j^m` lies in `O[J/j]`. -/
theorem div_pow_mem_baseChart {m : ℕ} {a : O} (ha : a ∈ J ^ m) :
    (a : K) / (j : K) ^ m ∈ baseChart O ((↑) '' (J : Set O)) j := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero, div_one]
    exact Subring.subset_closure (Or.inl a.2)
  | succ m ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on
      (C := fun a : O => (a : K) / (j : K) ^ (m + 1) ∈ baseChart O ((↑) '' (J : Set O)) j) ha
      (fun b hb c hc => ?_) (fun u v hu hv => ?_)
    · have hc' : (c : K) / j ∈ baseChart O ((↑) '' (J : Set O)) j :=
        Subring.subset_closure (Or.inr ⟨c, ⟨c, hc, rfl⟩, rfl⟩)
      convert mul_mem (ih hb) hc' using 1
      push_cast
      rw [pow_succ, div_mul_div_comm]
    · simp only [Subring.coe_add, add_div]
      exact add_mem hu hv

variable {ξ : LocalSubring K} {r : ℕ} {x : Fin r → O} {e s : ℕ}

/-- **Lemma 11.15(1)**, with `b = 2e`. Let `I = O ∩ m_ξ`, `j ∈ J` a unit at `ξ`, and `s` a constant
of Artin-Rees for `J` and `I`, with `s ≤ e`. If `z ∈ O[J/j] ∩ m_ξ`, then `z/j^e` lies in
`(x/j^(3e), I/j^(2e))B` for every subring `B ⊇ O[J/j]`. -/
theorem div_pow_mem_weightedSpan (hOξ : O ≤ ξ.toSubring)
    (hI : ∀ f : O, f ∈ I ↔ (f : K) ∈ maxSet ξ) (hjJ : j ∈ J) (hj : (j : K) ∉ maxSet ξ)
    (hs : ∀ n ≥ s, J ^ n ⊓ I ≤ J ^ (n - s) * I) (he : s ≤ e) {B : Subring K}
    (hAB : baseChart O ((↑) '' (J : Set O)) j ≤ B) {z : K}
    (hz : z ∈ baseChart O ((↑) '' (J : Set O)) j) (hzm : z ∈ maxSet ξ) :
    z / (j : K) ^ e ∈ weightedSpan B ((↑) '' (I : Set O)) (fun i => (x i : K)) j e := by
  have hjξ : (j : K) ∈ ξ.toSubring := hOξ j.2
  have hj0 : (j : K) ≠ 0 := (inv_mem_of_notMem_maxSet hjξ hj).1
  obtain ⟨n, h, hh, rfl⟩ := exists_eq_div_pow_of_mem_baseChart hjJ hj0 hz
  -- Raise the denominator to `j^(n+s)`, so that Artin-Rees applies.
  have heq : (h : K) / (j : K) ^ n = ((h * j ^ s : O) : K) / (j : K) ^ (n + s) := by
    rw [Subring.coe_mul, Subring.coe_pow, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hj0)]
  rw [heq] at hzm ⊢
  have hhs : h * j ^ s ∈ J ^ (n + s) := by
    rw [pow_add]
    exact Ideal.mul_mem_mul hh (Ideal.pow_mem_pow hjJ s)
  have hhI : h * j ^ s ∈ I := by
    refine (hI _).2 ?_
    have hmul := mul_mem_maxSet (pow_mem hjξ (n + s)) hzm
    rwa [mul_div_cancel₀ _ (pow_ne_zero _ hj0)] at hmul
  have hmem := hs (n + s) (by omega) ⟨hhs, hhI⟩
  rw [Nat.add_sub_cancel] at hmem
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le he
  refine Submodule.mul_induction_on (C := fun a : O => (a : K) / (j : K) ^ (n + s) /
    (j : K) ^ (s + t) ∈ weightedSpan B ((↑) '' (I : Set O)) (fun i => (x i : K)) j (s + t)) hmem
    (fun a ha f hf => ?_) (fun u v hu hv => ?_)
  · have h1 : (a : K) / (j : K) ^ n * (j : K) ^ t ∈ B :=
      mul_mem (hAB (div_pow_mem_baseChart ha)) (pow_mem (hAB (Subring.subset_closure
        (Or.inl j.2))) t)
    have h2 : (f : K) / (j : K) ^ (2 * (s + t)) ∈
        weightedSpan B ((↑) '' (I : Set O)) (fun i => (x i : K)) j (s + t) :=
      Submodule.subset_span (Or.inr ⟨f, ⟨f, hf, rfl⟩, rfl⟩)
    convert mul_mem_submodule h1 h2 using 1
    push_cast
    field_simp
    ring
  · simp only [Subring.coe_add, add_div]
    exact add_mem hu hv

variable {B : LocalSubring K}

/-- Every element of the weighted chart is `n + q` with `n ∈ O[J/j]` and `q ∈ (x/j^(3e), I/j^(2e))`.
-/
theorem exists_sub_mem_weightedSpan (hCB : weightedChart O ((↑) '' (J : Set O))
    ((↑) '' (I : Set O)) (fun i => (x i : K)) j e ≤ B.toSubring) {c : K}
    (hc : c ∈ weightedChart O ((↑) '' (J : Set O)) ((↑) '' (I : Set O)) (fun i => (x i : K)) j e) :
    ∃ n ∈ baseChart O ((↑) '' (J : Set O)) j,
      c - n ∈ weightedSpan B.toSubring ((↑) '' (I : Set O)) (fun i => (x i : K)) j e := by
  have hAB := (baseChart_le_weightedChart _ _ _ _ _ _).trans hCB
  induction hc using Subring.closure_induction with
  | mem c hc =>
    rcases hc with ((hc | hc) | hc) | hc
    · exact ⟨c, Subring.subset_closure (Or.inl hc), by simp⟩
    · exact ⟨c, Subring.subset_closure (Or.inr hc), by simp⟩
    · exact ⟨0, zero_mem _, by rw [sub_zero]; exact Submodule.subset_span (Or.inl hc)⟩
    · exact ⟨0, zero_mem _, by rw [sub_zero]; exact Submodule.subset_span (Or.inr hc)⟩
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | one => exact ⟨1, one_mem _, by simp⟩
  | add c d _ _ hc hd =>
    obtain ⟨n, hn, hq⟩ := hc
    obtain ⟨m, hm, hq'⟩ := hd
    exact ⟨n + m, add_mem hn hm, by rw [add_sub_add_comm]; exact add_mem hq hq'⟩
  | neg c _ hc =>
    obtain ⟨n, hn, hq⟩ := hc
    exact ⟨-n, neg_mem hn, by rw [neg_sub_neg, ← neg_sub]; exact neg_mem hq⟩
  | mul c d hc' hd' hc hd =>
    obtain ⟨n, hn, hq⟩ := hc
    obtain ⟨m, hm, hq'⟩ := hd
    refine ⟨n * m, mul_mem hn hm, ?_⟩
    have h : c * d - n * m = c * (d - m) + m * (c - n) := by ring
    rw [h]
    exact add_mem (mul_mem_submodule (hCB hc') hq') (mul_mem_submodule (hAB hm) hq)

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TestTwoExponents
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Condition (NR) for every base with one recurring class `0`

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Part T5-R. It formalizes the divisibility argument of Section 9.37 of Volume 9 of the handbook: condition (NR) of Section 9.34 holds for every base of Hahn type whose only recurring class is `0` (Theorem 9.37.16). It also proves the part of Corollary 9.37.17 that is about exponents and supports, and Example 9.37.18 with Exercises 6 and 7 of Section 9.37.

The value group is a subgroup `Γ₀` of `ℝ`. The exponent sequence `(δₙ)` of the Setting of Section 9.33 is a map `δ : ℕ → ℝ`. The Lean index `n` is the handbook index `n + 1`. The class of `g ∈ Γ₀` modulo `pΓ₀` is `0` if and only if `g ∈ pΓ₀`. We write `p^l Γ₀` as `pPow p l Γ₀`.

## Main definitions

* `IsExponentSeq Γ₀ δ`: the Setting of Section 9.33. The sequence `(δₙ)` lies in `Γ₀` and decreases strictly to `0`.
* `IsRecurring Γ₀ p δ g`: the class of `g` modulo `pΓ₀` contains `δₙ` for infinitely many `n` (a recurring class, Section 9.33).
* `RecurringEqZero Γ₀ p δ`: the set `R` of recurring classes is `{0}`.
* `IsSumOfTerms δ x`: `x` is a sum of `j ≥ 1` terms of `(δₘ)`, with repetition allowed.
* `IsShortSum δ D x`: `x` is a sum of between `1` and `D` terms of `(δₘ)`, with repetition allowed.
* `ConditionNR p δ`: condition (NR) of Section 9.34. For every `D ≥ 1` there are infinitely many `n` such that `δₙ/p` is not a sum of between `1` and `D` terms of `(δₘ)`.

## Main results

* **The divisibility lemmas.** `eq_zero_of_forall_mem_pPow`: if `Γ₀` has a finite `ℤ`-basis, then `⋂ₗ pˡΓ₀ = 0`. `eventually_mem_pPow_one`: if `R = {0}`, then all but finitely many `δₙ` lie in `pΓ₀` (the normalization of Section 9.33).
* **Theorem 9.37.16.** `exists_not_isSumOfTerms` (the core, under the normalization), `theorem_9_37_16` (with a finite basis) and `conditionNR_of_recurringEqZero` (for `Γ₀` free of finite rank as a `ℤ`-module): for every `N₀` there is `n ≥ N₀` such that `δₙ/p` is not a finite sum of terms of the sequence. So these `n` form an infinite set, and (NR) holds.
* **Corollary 9.37.17, the exponent step.** `finite_repSet` and `finite_rep_of_locFin`: let `A ⊆ ℝ` have finitely many points below each bound, and let `d ≥ 0`. Then only finitely many `n` with `δₙ/p` not a finite sum of terms satisfy `-δₙ/p = h - (δ_{m₁} + ⋯ + δ_{mⱼ})` with `h ∈ A` and `j ≤ d`. This replaces the limit argument with the set `T` of the proof.
* **Corollary 9.37.17, the support step.** `finite_coeff_ne_zero` and `not_orderTop_sub_pos`: let `Y` be a Hahn series with support in `{-δₘ}`, and let `P = ∑_{j ≤ d} aⱼYʲ` with coefficients whose supports have finitely many points below each bound (as the elements of `K₀`, Lemma 9.21.18). If `Z` has a nonzero coefficient at `-δₙ/p` for every `n`, for instance `Z = Y^{1/p} = ∑ₙ cₙ^{1/p} u^{-δₙ/p}`, then `ν(Z - P) > 0` fails. `not_orderTop_sub_pos_of_recurringEqZero` is this statement under the hypotheses of Theorem 9.37.16.
* **Example 9.37.18.** `exSeq n = (2√2 - 2)^{n+1}` in `Γ₀ = ℤ + ℤ√2` with `p = 2`. `exSeq_isExponentSeq`, `exSeq_mem_pPow` and `exSeq_not_mem_pPow` (the depth of `δₙ` is exactly `n`), `exSeq_recurringEqZero` (`R = {0}`), `exSeq_eventually_mem_pPow` (the depth of Proposition 9.33.42 is infinite), and `exSeq_conditionNR`.
* **Exercise 6 of Section 9.37.** `exSeq_not_isSumOfTerms`: for every `n` the number `δₙ/2` is not a sum of terms `δₘ`.
* **Exercise 7 of Section 9.37.** `halfSeq n = 2^{-(n+1)}` in `dyadic = ℤ[1/2]` with `p = 2` satisfies `R = {0}` and fails (NR) (`halfSeq_recurringEqZero`, `not_halfSeq_conditionNR`). So `dyadic` has no finite `ℤ`-basis (`dyadic_no_finite_basis`), and Theorem 9.37.16 needs that `Γ₀` is free of finite rank.

## What is not proved

* Target T5 is not proved, and this file closes no field of (O2).
* Corollary 9.37.17 itself is not in this file: the statement that `Z = Y^{1/p}` is not in the completion of `L = h(K₀(Y))`, that `L(Z)/L` is immediate (Proposition 9.33.30), and that regime (A) for `B` is not empty. This file proves the step of the proof that changes Proposition 9.33.42: no polynomial `P ∈ K₀[Y]` of the support type above has `ν(Z - P) > 0`. The density of `K₀[Y]` in the completion of `L` (Lemma 3.57.1 and Lemma 9.33.6, part 3) and the members of regime (A) (Corollary 9.33.41, part 2) are not in Lean.
* In Example 9.37.18 the comparison with the criterion of Section 9.34 for geometric sequences (the conjugate `-2√2 - 2 < 0`) and the second sequence `(6 - 3√3)ⁿ` are not in this file.
* The bases with `0 ∈ R` and `|R| ≥ 2` stay open (item 6 of "What stays open" in Section 9.37).

## References

* The handbook, Volume 9, Section 9.37 (Theorem 9.37.16, Corollary 9.37.17, Example 9.37.18, Exercises 6 and 7), Section 9.34 (condition (NR)) and Section 9.33 (the Setting, the recurring classes and Proposition 9.33.42).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5ConditionNR

open Set Filter Topology Module

/-! ### The subgroups `pˡΓ₀` -/

/-- The subgroup `pˡΓ₀ = {pˡg : g ∈ Γ₀}` of `ℝ`. -/
def pPow (p l : ℕ) (Γ₀ : AddSubgroup ℝ) : AddSubgroup ℝ :=
  Γ₀.map (AddMonoidHom.mulLeft ((p : ℝ) ^ l))

theorem mem_pPow {p l : ℕ} {Γ₀ : AddSubgroup ℝ} {x : ℝ} :
    x ∈ pPow p l Γ₀ ↔ ∃ y ∈ Γ₀, (p : ℝ) ^ l * y = x := by
  simp [pPow]

theorem pPow_zero (p : ℕ) (Γ₀ : AddSubgroup ℝ) : pPow p 0 Γ₀ = Γ₀ := by
  ext x; simp [mem_pPow]

theorem mul_mem_pPow_succ {p l : ℕ} {Γ₀ : AddSubgroup ℝ} {x : ℝ} (hx : x ∈ pPow p l Γ₀) :
    (p : ℝ) * x ∈ pPow p (l + 1) Γ₀ := by
  obtain ⟨y, hy, rfl⟩ := mem_pPow.1 hx
  exact mem_pPow.2 ⟨y, hy, by ring⟩

theorem pPow_succ_le (p l : ℕ) (Γ₀ : AddSubgroup ℝ) : pPow p (l + 1) Γ₀ ≤ pPow p l Γ₀ := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_pPow.1 hx
  refine mem_pPow.2 ⟨(p : ℝ) * y, ?_, by ring⟩
  have := Γ₀.zsmul_mem hy (p : ℤ)
  simpa [zsmul_eq_mul] using this

theorem pPow_anti (p : ℕ) (Γ₀ : AddSubgroup ℝ) : Antitone fun l => pPow p l Γ₀ :=
  antitone_nat_of_succ_le fun l => pPow_succ_le p l Γ₀

theorem pPow_le (p l : ℕ) (Γ₀ : AddSubgroup ℝ) : pPow p l Γ₀ ≤ Γ₀ := by
  simpa [pPow_zero] using pPow_anti p Γ₀ (Nat.zero_le l)

/-- For `p = 2` and `l = 1` the group `pPow 2 1 Γ₀` is the group `2Γ₀` of `T5TestTwoExponents`. -/
theorem pPow_two_one (Γ₀ : AddSubgroup ℝ) : pPow 2 1 Γ₀ = T5TestTwoExponents.two Γ₀ := by
  ext x; simp [mem_pPow, T5TestTwoExponents.mem_two]

/-! ### Exponent sequences, recurring classes and (NR) -/

/-- The Setting of Section 9.33: a sequence `(δₙ)` in `Γ₀` that decreases strictly to `0`. The Lean index `n` is the handbook index `n + 1`. -/
structure IsExponentSeq (Γ₀ : AddSubgroup ℝ) (δ : ℕ → ℝ) : Prop where
  mem : ∀ n, δ n ∈ Γ₀
  strictAnti : StrictAnti δ
  tendsto : Tendsto δ atTop (𝓝 0)

/-- The Setting of Section 9.33: the class of `g ∈ Γ₀` modulo `pΓ₀` is *recurring* if it contains `δₙ` for infinitely many `n`. -/
def IsRecurring (Γ₀ : AddSubgroup ℝ) (p : ℕ) (δ : ℕ → ℝ) (g : ℝ) : Prop :=
  {n | δ n - g ∈ pPow p 1 Γ₀}.Infinite

/-- The set `R` of recurring classes is `{0}` (Section 9.33 and Theorem 9.37.16): the class of `g ∈ Γ₀` recurs if and only if it is the class `0`, that is `g ∈ pΓ₀`. -/
def RecurringEqZero (Γ₀ : AddSubgroup ℝ) (p : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ g ∈ Γ₀, IsRecurring Γ₀ p δ g ↔ g ∈ pPow p 1 Γ₀

/-- `x` is a sum of `j ≥ 1` terms of the sequence `(δₘ)`, with repetition allowed (Theorem 9.37.16). -/
def IsSumOfTerms (δ : ℕ → ℝ) (x : ℝ) : Prop :=
  ∃ s : Multiset ℕ, s ≠ 0 ∧ (s.map δ).sum = x

/-- `x` is a sum of between `1` and `D` terms of the sequence `(δₘ)`, with repetition allowed (condition (NR) of Section 9.34). -/
def IsShortSum (δ : ℕ → ℝ) (D : ℕ) (x : ℝ) : Prop :=
  ∃ s : Multiset ℕ, 1 ≤ Multiset.card s ∧ Multiset.card s ≤ D ∧ (s.map δ).sum = x

/-- Condition (NR) of Section 9.34 (quoted in Section 9.37): for every `D ≥ 1` there are infinitely many `n` such that `δₙ/p` is not a sum of between `1` and `D` terms of the sequence `(δₘ)`, with repetition allowed. -/
def ConditionNR (p : ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ D : ℕ, 1 ≤ D → {n | ¬IsShortSum δ D (δ n / p)}.Infinite

/-- The set `N'` of the proof of Corollary 9.37.17: the indices `n` such that `δₙ/p` is not a finite sum of terms of the sequence. -/
def notSumSet (p : ℕ) (δ : ℕ → ℝ) : Set ℕ := {n | ¬IsSumOfTerms δ (δ n / p)}

theorem IsShortSum.isSumOfTerms {δ : ℕ → ℝ} {D : ℕ} {x : ℝ} (h : IsShortSum δ D x) :
    IsSumOfTerms δ x := by
  obtain ⟨s, hs1, -, hs⟩ := h
  exact ⟨s, fun h0 => by simp [h0] at hs1, hs⟩

/-- If `δₙ/p` is not a finite sum of terms for infinitely many `n`, then (NR) holds. -/
theorem conditionNR_of_infinite {p : ℕ} {δ : ℕ → ℝ} (h : (notSumSet p δ).Infinite) :
    ConditionNR p δ := fun _ _ =>
  h.mono fun n hn => by
    simp only [notSumSet, mem_ofPred_eq] at hn ⊢
    exact fun h' => hn h'.isSumOfTerms

namespace IsExponentSeq

variable {Γ₀ : AddSubgroup ℝ} {δ : ℕ → ℝ}

theorem nonneg (hδ : IsExponentSeq Γ₀ δ) (n : ℕ) : 0 ≤ δ n :=
  hδ.strictAnti.antitone.le_of_tendsto hδ.tendsto n

theorem pos (hδ : IsExponentSeq Γ₀ δ) (n : ℕ) : 0 < δ n :=
  lt_of_le_of_lt (hδ.nonneg (n + 1)) (hδ.strictAnti (Nat.lt_succ_self n))

theorem le_zero (hδ : IsExponentSeq Γ₀ δ) (n : ℕ) : δ n ≤ δ 0 :=
  hδ.strictAnti.antitone (Nat.zero_le n)

/-- Only finitely many terms are at least a given positive bound. -/
theorem finite_le (hδ : IsExponentSeq Γ₀ δ) {c : ℝ} (hc : 0 < c) : {n | c ≤ δ n}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hδ.tendsto.eventually (gt_mem_nhds hc))
  refine (Set.finite_Iio N).subset fun n hn => ?_
  by_contra h
  exact absurd (hN n (not_lt.1 h)) (not_lt.2 hn)

/-- The sum of the terms with indices in `s` is at most `|s| δ₀`. -/
theorem sum_le (hδ : IsExponentSeq Γ₀ δ) (s : Multiset ℕ) :
    (s.map δ).sum ≤ Multiset.card s * δ 0 := by
  have := Multiset.sum_le_card_nsmul (s.map δ) (δ 0) (by
    intro x hx
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hx
    exact hδ.le_zero m)
  simpa [nsmul_eq_mul] using this

theorem sum_nonneg (hδ : IsExponentSeq Γ₀ δ) (s : Multiset ℕ) : 0 ≤ (s.map δ).sum :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hx
    exact hδ.nonneg m

/-- The first step of the proof of Theorem 9.37.16: if `δₙ/p = δ_{m₁} + ⋯ + δ_{mⱼ}` with `p > 1`, then every `mᵢ` is greater than `n`. -/
theorem lt_of_mem_of_sum_eq (hδ : IsExponentSeq Γ₀ δ) {p : ℝ} (hp : 1 < p) {n : ℕ}
    {s : Multiset ℕ} (hs : (s.map δ).sum = δ n / p) {m : ℕ} (hm : m ∈ s) : n < m := by
  have h1 : δ m ≤ (s.map δ).sum :=
    Multiset.single_le_sum (fun x hx => by
      obtain ⟨m', -, rfl⟩ := Multiset.mem_map.1 hx
      exact hδ.nonneg m') _ (Multiset.mem_map_of_mem δ hm)
  have h2 : δ n / p < δ n := div_lt_self (hδ.pos n) hp
  by_contra hmn
  have := hδ.strictAnti.antitone (not_lt.1 hmn)
  linarith

end IsExponentSeq

/-! ### Coordinates in a basis of `Γ₀` -/

section Basis

variable {Γ₀ : AddSubgroup ℝ} {ι : Type*}

/-- If `x ∈ pˡΓ₀`, then every coordinate of `x` in a basis of `Γ₀` is divisible by `pˡ`. -/
theorem dvd_repr_of_mem_pPow (b : Basis ι ℤ Γ₀) {p l : ℕ} {x : Γ₀} (hx : (x : ℝ) ∈ pPow p l Γ₀) (i : ι) :
    (p : ℤ) ^ l ∣ b.repr x i := by
  obtain ⟨y, hy, hxy⟩ := mem_pPow.1 hx
  have hx' : x = ((p : ℤ) ^ l) • (⟨y, hy⟩ : Γ₀) := by
    ext
    simp [zsmul_eq_mul, ← hxy]
  rw [hx', map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- If every coordinate of `x` in a finite basis of `Γ₀` is divisible by `p`, then `x ∈ pΓ₀`. -/
theorem mem_pPow_one_of_dvd [Fintype ι] (b : Basis ι ℤ Γ₀) {p : ℕ} {x : Γ₀} (hx : ∀ i, (p : ℤ) ∣ b.repr x i) :
    (x : ℝ) ∈ pPow p 1 Γ₀ := by
  choose d hd using hx
  refine mem_pPow.2 ⟨((∑ i, d i • b i : Γ₀) : ℝ), Subtype.mem _, ?_⟩
  have hx' : x = (p : ℤ) • ∑ i, d i • b i := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd i, mul_smul]
  rw [pow_one, hx']
  simp [zsmul_eq_mul]

/-- The last step of the proof of Theorem 9.37.16: if `Γ₀` has a basis, then `⋂ₗ pˡΓ₀ = 0` for `p ≥ 2`. -/
theorem eq_zero_of_forall_mem_pPow (b : Basis ι ℤ Γ₀) {p : ℕ} (hp : 2 ≤ p) {x : Γ₀}
    (hx : ∀ l, (x : ℝ) ∈ pPow p l Γ₀) : x = 0 := by
  have h : ∀ i, b.repr x i = 0 := by
    intro i
    by_contra hne
    have hd := dvd_repr_of_mem_pPow b (hx (b.repr x i).natAbs) i
    have hle := Int.natAbs_le_of_dvd_ne_zero hd hne
    rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
    exact absurd hle (not_le.2 (Nat.lt_pow_self (by omega)))
  exact (LinearEquiv.map_eq_zero_iff b.repr).1 (Finsupp.ext h)

/-- The normalization of Section 9.33 for `R = {0}`: if `Γ₀` has a finite basis and `R = {0}`, then all but finitely many `δₙ` lie in `pΓ₀`. The proof is the pigeonhole principle on the finite group `Γ₀/pΓ₀`. -/
theorem eventually_mem_pPow_one [Finite ι] (b : Basis ι ℤ Γ₀) {p : ℕ} (hp : p.Prime) {δ : ℕ → ℝ}
    (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) :
    ∀ᶠ n in atTop, δ n ∈ pPow p 1 Γ₀ := by
  have := Fintype.ofFinite ι
  have : NeZero p := ⟨hp.ne_zero⟩
  let cls : ℕ → ι → ZMod p := fun n i => (b.repr ⟨δ n, hδ.mem n⟩ i : ZMod p)
  have hfin : {n | δ n ∉ pPow p 1 Γ₀}.Finite := by
    have hsub : {n | δ n ∉ pPow p 1 Γ₀} ⊆
        ⋃ v : ι → ZMod p, {n | δ n ∉ pPow p 1 Γ₀ ∧ cls n = v} := fun n hn =>
      mem_iUnion.2 ⟨cls n, hn, rfl⟩
    refine Set.Finite.subset (Set.finite_iUnion fun v => ?_) hsub
    by_contra hinf
    obtain ⟨n₀, hn₀, hv₀⟩ := Set.Infinite.nonempty hinf
    apply hn₀
    refine (hR (δ n₀) (hδ.mem n₀)).1 ?_
    refine Set.Infinite.mono ?_ hinf
    rintro n ⟨-, hv⟩
    have hmem : ((⟨δ n, hδ.mem n⟩ - ⟨δ n₀, hδ.mem n₀⟩ : Γ₀) : ℝ) ∈ pPow p 1 Γ₀ := by
      apply mem_pPow_one_of_dvd b
      intro i
      have h1 : cls n₀ i = cls n i := by rw [hv₀, hv]
      rw [map_sub, Finsupp.sub_apply]
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 h1
    simpa using hmem
  rw [← Nat.cofinite_eq_atTop]
  exact Filter.eventually_cofinite.2 (by simpa using hfin)

end Basis

/-! ### Theorem 9.37.16 -/

section Theorem16

variable {Γ₀ : AddSubgroup ℝ} {ι : Type*}

/-- The core of Theorem 9.37.16. Let `Γ₀` have a basis, let `p ≥ 2`, and let `(δₙ)` be an exponent sequence whose terms lie in `pΓ₀` from some index on (the normalization). Then for every `N₀` there is `n ≥ N₀` such that `δₙ/p` is not a sum of finitely many terms of the sequence. -/
theorem exists_not_isSumOfTerms (b : Basis ι ℤ Γ₀) {p : ℕ} (hp : 2 ≤ p) {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ)
    (hnorm : ∀ᶠ n in atTop, δ n ∈ pPow p 1 Γ₀) (N₀ : ℕ) :
    ∃ n, N₀ ≤ n ∧ ¬IsSumOfTerms δ (δ n / p) := by
  by_contra! h
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hnorm
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have key : ∀ l n, max N₀ N₁ ≤ n → δ n ∈ pPow p (l + 1) Γ₀ := by
    intro l
    induction l with
    | zero => exact fun n hn => hN₁ n (le_trans (le_max_right _ _) hn)
    | succ l ih =>
      intro n hn
      obtain ⟨s, -, hs⟩ := h n (le_trans (le_max_left _ _) hn)
      have hsum : δ n / p ∈ pPow p (l + 1) Γ₀ := by
        rw [← hs]
        refine AddSubgroup.multiset_sum_mem _ _ fun x hx => ?_
        obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hx
        exact ih m (le_trans hn (hδ.lt_of_mem_of_sum_eq hp1 hs hm).le)
      have := mul_mem_pPow_succ hsum
      rwa [mul_div_cancel₀ _ hp0] at this
  have h0 : (⟨δ (max N₀ N₁), hδ.mem _⟩ : Γ₀) = 0 :=
    eq_zero_of_forall_mem_pPow b hp fun l =>
      pPow_succ_le p l Γ₀ (key l _ le_rfl)
  have hpos := hδ.pos (max N₀ N₁)
  have h0' : δ (max N₀ N₁) = 0 := congrArg Subtype.val h0
  linarith

/-- The set of `n` such that `δₙ/p` is not a finite sum of terms is infinite, under the hypotheses of `exists_not_isSumOfTerms`. -/
theorem notSumSet_infinite (b : Basis ι ℤ Γ₀) {p : ℕ} (hp : 2 ≤ p) {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ)
    (hnorm : ∀ᶠ n in atTop, δ n ∈ pPow p 1 Γ₀) : (notSumSet p δ).Infinite :=
  Set.infinite_of_forall_exists_gt fun a => by
    obtain ⟨n, hn, hns⟩ := exists_not_isSumOfTerms b hp hδ hnorm (a + 1)
    exact ⟨n, hns, by omega⟩

/-- **Theorem 9.37.16 ((NR) for every base with `R = {0}`).** Let `Γ₀ ⊆ ℝ` have a finite `ℤ`-basis, let `p` be a prime, and let `(δₙ)` be an exponent sequence in `Γ₀` with `R = {0}`. Then for every `N₀` there is `n ≥ N₀` such that `δₙ/p` is not a sum of finitely many terms of the sequence, with any number `j ≥ 1` of terms and repetition allowed. So there are infinitely many such `n`, and (NR) holds. -/
theorem theorem_9_37_16 [Finite ι] (b : Basis ι ℤ Γ₀) {p : ℕ} (hp : p.Prime) {δ : ℕ → ℝ}
    (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) :
    (∀ N₀, ∃ n, N₀ ≤ n ∧ ¬IsSumOfTerms δ (δ n / p)) ∧ (notSumSet p δ).Infinite ∧
      ConditionNR p δ := by
  have hnorm := eventually_mem_pPow_one b hp hδ hR
  have hinf := notSumSet_infinite b hp.two_le hδ hnorm
  exact ⟨exists_not_isSumOfTerms b hp.two_le hδ hnorm, hinf, conditionNR_of_infinite hinf⟩

/-- Theorem 9.37.16 for a value group `Γ₀` that is free of finite rank as a `ℤ`-module, as in the Setting of Section 9.33: if `R = {0}`, then (NR) holds. -/
theorem conditionNR_of_recurringEqZero [Module.Free ℤ Γ₀] [Module.Finite ℤ Γ₀] {p : ℕ}
    (hp : p.Prime) {δ : ℕ → ℝ} (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) :
    ConditionNR p δ :=
  (theorem_9_37_16 (Module.Free.chooseBasis ℤ Γ₀) hp hδ hR).2.2

end Theorem16

/-! ### Corollary 9.37.17: the exponent step -/

section Corollary17

variable {Γ₀ : AddSubgroup ℝ} {p : ℕ} {δ : ℕ → ℝ}

/-- The set of `n ∈ N'` with `h + δₙ/p = δ_{m₁} + ⋯ + δ_{mⱼ}` for some `j ≤ d`. -/
def repSet (p : ℕ) (δ : ℕ → ℝ) (d : ℕ) (h : ℝ) : Set ℕ :=
  {n | n ∈ notSumSet p δ ∧ ∃ s : Multiset ℕ, Multiset.card s ≤ d ∧ h + δ n / p = (s.map δ).sum}

/-- The exponent step of Corollary 9.37.17, for one value of `h`. For every real `h` and every `d`, only finitely many `n ∈ N'` satisfy `h + δₙ/p = δ_{m₁} + ⋯ + δ_{mⱼ}` with `j ≤ d`. The proof is an induction on `d`. For `h > 0` one term is greater than `h/(d + 1)`, so it has one of finitely many indices, and we remove it. For `h = 0` the definition of `N'` excludes all `n`. For `h < 0` we get `δₙ ≥ -ph`. -/
theorem finite_repSet (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p) (d : ℕ) (h : ℝ) :
    (repSet p δ d h).Finite := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  induction d generalizing h with
  | zero =>
    apply Set.Subsingleton.finite
    rintro n ⟨-, s, hs, hn⟩ m ⟨-, t, ht, hm⟩
    rw [Nat.le_zero, Multiset.card_eq_zero] at hs ht
    subst hs; subst ht
    simp only [Multiset.map_zero, Multiset.sum_zero] at hn hm
    have : δ n / p = δ m / p := by linarith
    exact hδ.strictAnti.injective (by rwa [div_left_inj' hp0.ne'] at this)
  | succ d ih =>
    rcases lt_trichotomy h 0 with hneg | rfl | hpos
    · refine (hδ.finite_le (c := -h * p) (by nlinarith)).subset ?_
      rintro n ⟨-, s, -, hn⟩
      have h1 := hδ.sum_nonneg s
      have h2 : -h ≤ δ n / p := by linarith
      show -h * p ≤ δ n
      rwa [le_div_iff₀ hp0] at h2
    · refine Set.finite_empty.subset ?_
      rintro n ⟨hn, s, -, hs⟩
      apply hn
      refine ⟨s, ?_, by rw [← hs]; ring⟩
      rintro rfl
      simp only [Multiset.map_zero, Multiset.sum_zero, zero_add] at hs
      have := div_pos (hδ.pos n) hp0
      linarith
    · have hd0 : (0 : ℝ) < d + 1 := by positivity
      have hF : {c | h / (d + 1) ≤ δ c}.Finite := hδ.finite_le (div_pos hpos hd0)
      refine (hF.biUnion fun c _ => ih (h - δ c)).subset ?_
      rintro n ⟨hn, s, hs, hns⟩
      have hex : ∃ c ∈ s, h / (d + 1) ≤ δ c := by
        by_contra! hall
        have hle := Multiset.sum_le_card_nsmul (s.map δ) (h / (d + 1)) (by
          intro x hx
          obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hx
          exact (hall m hm).le)
        rw [Multiset.card_map, nsmul_eq_mul] at hle
        have hcard : (Multiset.card s : ℝ) ≤ d + 1 := by exact_mod_cast hs
        have h3 : (Multiset.card s : ℝ) * (h / (d + 1)) ≤ (d + 1) * (h / (d + 1)) :=
          mul_le_mul_of_nonneg_right hcard (div_pos hpos hd0).le
        rw [mul_div_cancel₀ _ hd0.ne'] at h3
        have := div_pos (hδ.pos n) hp0
        linarith
      obtain ⟨c, hc, hcF⟩ := hex
      refine mem_iUnion₂.2 ⟨c, hcF, hn, s.erase c, ?_, ?_⟩
      · rw [Multiset.card_erase_of_mem hc, Nat.pred_eq_sub_one]
        omega
      · have := congrArg (fun t => (t.map δ).sum) (Multiset.cons_erase hc)
        simp only [Multiset.map_cons, Multiset.sum_cons] at this
        linarith

/-- **The exponent step of Corollary 9.37.17.** Let `A ⊆ ℝ` have finitely many points below each bound, and let `d ≥ 0`. Then only finitely many `n` in `N'` (the `n` such that `δₙ/p` is not a finite sum of terms) satisfy `-δₙ/p = h - (δ_{m₁} + ⋯ + δ_{mⱼ})` with `h ∈ A` and `j ≤ d`. -/
theorem finite_rep_of_locFin (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p) {A : Set ℝ}
    (hA : ∀ b : ℝ, {h | h ∈ A ∧ h < b}.Finite) (d : ℕ) :
    {n | n ∈ notSumSet p δ ∧ ∃ h ∈ A, ∃ s : Multiset ℕ, Multiset.card s ≤ d ∧
      -(δ n / p) = h - (s.map δ).sum}.Finite := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  refine ((hA (d * δ 0 + 1)).biUnion fun h _ => finite_repSet hδ hp d h).subset ?_
  rintro n ⟨hn, h, hA', s, hs, hns⟩
  have h1 := hδ.sum_le s
  have h2 : (Multiset.card s : ℝ) * δ 0 ≤ d * δ 0 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (hδ.nonneg 0)
  have h3 := div_pos (hδ.pos n) hp0
  exact mem_iUnion₂.2 ⟨h, ⟨hA', by linarith⟩, hn, s, hs, by linarith⟩

/-! ### Corollary 9.37.17: the support step -/

variable {k : Type*} [Field k]

/-- If the support of `Y` lies in `{-δₘ}`, then every support point of `Yʲ` is `-(δ_{m₁} + ⋯ + δ_{mⱼ})`. -/
theorem support_pow_subset_sums {Y : HahnSeries ℝ k} (hY : Y.support ⊆ range fun m => -δ m) :
    ∀ j : ℕ, ∀ g ∈ (Y ^ j).support, ∃ s : Multiset ℕ, Multiset.card s = j ∧ g = -(s.map δ).sum
  | 0 => by
    intro g hg
    rw [pow_zero, HahnSeries.support_one] at hg
    exact ⟨0, rfl, by simpa using hg⟩
  | j + 1 => by
    intro g hg
    rw [pow_succ] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := HahnSeries.support_mul_subset hg
    obtain ⟨s, hs, rfl⟩ := support_pow_subset_sums hY j x hx
    obtain ⟨m, rfl⟩ := hY hy
    refine ⟨m ::ₘ s, by simp [hs], ?_⟩
    simp only [Multiset.map_cons, Multiset.sum_cons]
    ring

/-- **The support step of Corollary 9.37.17.** Let `Y` be a Hahn series with support in `{-δₘ}`, and let `P = ∑_{j ≤ d} aⱼYʲ`, where every `aⱼ` has finitely many support points below each bound, as an element of `K₀` (Lemma 9.21.18). Then `P` has a nonzero coefficient at `-δₙ/p` for only finitely many `n` in `N'`. -/
theorem finite_coeff_ne_zero (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p) {Y : HahnSeries ℝ k}
    (hY : Y.support ⊆ range fun m => -δ m) {a : ℕ → HahnSeries ℝ k}
    (ha : ∀ j (b : ℝ), {g | g ∈ (a j).support ∧ g < b}.Finite) (d : ℕ) :
    {n | n ∈ notSumSet p δ ∧
      (∑ j ∈ Finset.range (d + 1), a j * Y ^ j).coeff (-(δ n / p)) ≠ 0}.Finite := by
  set A : Set ℝ := ⋃ j ∈ Finset.range (d + 1), (a j).support
  have hA : ∀ b : ℝ, {g | g ∈ A ∧ g < b}.Finite := by
    intro b
    refine ((Finset.range (d + 1)).finite_toSet.biUnion fun j _ => ha j b).subset ?_
    rintro g ⟨hg, hgb⟩
    obtain ⟨j, hj, hgj⟩ := mem_iUnion₂.1 hg
    exact mem_iUnion₂.2 ⟨j, hj, hgj, hgb⟩
  refine (finite_rep_of_locFin hδ hp hA d).subset ?_
  rintro n ⟨hn, hc⟩
  rw [HahnSeries.coeff_sum] at hc
  obtain ⟨j, hj, hjc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  obtain ⟨x, hx, y, hy, hxy⟩ := HahnSeries.support_mul_subset ((HahnSeries.mem_support _ _).2 hjc)
  obtain ⟨s, hs, rfl⟩ := support_pow_subset_sums hY j y hy
  have hj' : j ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine ⟨hn, x, mem_iUnion₂.2 ⟨j, hj, hx⟩, s, hs ▸ hj', ?_⟩
  linarith

/-- **The step of Corollary 9.37.17 that replaces finite depth.** Assume that `N'` is infinite (Theorem 9.37.16). Let `Y` have support in `{-δₘ}`, and let `Z` have a nonzero coefficient at `-δₙ/p` for every `n`, as `Z = Y^{1/p} = ∑ₙ cₙ^{1/p} u^{-δₙ/p}`. Then no `P = ∑_{j ≤ d} aⱼYʲ` with coefficients `aⱼ` as in `finite_coeff_ne_zero` has `ν(Z - P) > 0`. -/
theorem not_orderTop_sub_pos (hδ : IsExponentSeq Γ₀ δ) (hp : 0 < p)
    (hN : (notSumSet p δ).Infinite) {Y Z : HahnSeries ℝ k} (hY : Y.support ⊆ range fun m => -δ m)
    (hZ : ∀ n, Z.coeff (-(δ n / p)) ≠ 0) {a : ℕ → HahnSeries ℝ k}
    (ha : ∀ j (b : ℝ), {g | g ∈ (a j).support ∧ g < b}.Finite) (d : ℕ) :
    ¬0 < (Z - ∑ j ∈ Finset.range (d + 1), a j * Y ^ j).orderTop := by
  intro hpos
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  apply hN
  refine (finite_coeff_ne_zero hδ hp hY ha d).subset fun n hn => ⟨hn, fun hP => ?_⟩
  have hneg : (-(δ n / p) : ℝ) < 0 := by
    have := div_pos (hδ.pos n) hp0
    linarith
  have hlt : ((-(δ n / p) : ℝ) : WithTop ℝ) < (Z - ∑ j ∈ Finset.range (d + 1), a j * Y ^ j).orderTop :=
    lt_trans (WithTop.coe_lt_coe.2 hneg) hpos
  have h0 := HahnSeries.coeff_eq_zero_of_lt_orderTop hlt
  rw [HahnSeries.coeff_sub, hP, sub_zero] at h0
  exact hZ n h0

/-- The step of Corollary 9.37.17 under the hypotheses of Theorem 9.37.16: `Γ₀` has a finite basis, `p` is prime and `R = {0}`. -/
theorem not_orderTop_sub_pos_of_recurringEqZero {ι : Type*} [Finite ι] (b : Basis ι ℤ Γ₀)
    (hp : p.Prime) (hδ : IsExponentSeq Γ₀ δ) (hR : RecurringEqZero Γ₀ p δ) {Y Z : HahnSeries ℝ k}
    (hY : Y.support ⊆ range fun m => -δ m) (hZ : ∀ n, Z.coeff (-(δ n / p)) ≠ 0)
    {a : ℕ → HahnSeries ℝ k} (ha : ∀ j (b : ℝ), {g | g ∈ (a j).support ∧ g < b}.Finite) (d : ℕ) :
    ¬0 < (Z - ∑ j ∈ Finset.range (d + 1), a j * Y ^ j).orderTop :=
  not_orderTop_sub_pos hδ hp.pos (theorem_9_37_16 b hp hδ hR).2.1 hY hZ ha d

end Corollary17

/-! ### Example 9.37.18 and Exercise 6 -/

section Example18

open T5TestTwoExponents

/-- The sequence of Example 9.37.18: `δₙ = (2√2 - 2)ⁿ` for `n ≥ 1`, with the Lean index shifted by one. -/
noncomputable def exSeq (n : ℕ) : ℝ := (2 * √2 - 2) ^ (n + 1)

theorem two_sqrt_two_sub_two : 2 * √2 - 2 = 2 * lam := by
  unfold lam; ring

/-- `δₙ = 2ⁿλⁿ` with `λ = √2 - 1`. -/
theorem exSeq_eq (n : ℕ) : exSeq n = 2 ^ (n + 1) * lam ^ (n + 1) := by
  rw [exSeq, two_sqrt_two_sub_two, mul_pow]

theorem two_mul_lam_pos : 0 < 2 * lam := by
  have := lam_pos; linarith

theorem two_mul_lam_lt_one : 2 * lam < 1 := by
  have := lam_lt_half; linarith

/-- Example 9.37.18: `0 < 2λ < 1`, so `(δₙ)` is an exponent sequence in `Γ₀ = ℤ + ℤ√2`. -/
theorem exSeq_isExponentSeq : IsExponentSeq Gamma0 exSeq where
  mem n := by
    rw [exSeq_eq]
    exact gamma0_two_pow_mul_mem (lam_pow_mem_gamma0 _) _
  strictAnti m n hmn := by
    simp only [exSeq, two_sqrt_two_sub_two]
    exact pow_lt_pow_right_of_lt_one₀ two_mul_lam_pos two_mul_lam_lt_one (by omega)
  tendsto := by
    have h : exSeq = fun n => (2 * lam) ^ (n + 1) := by
      funext n; simp only [exSeq, two_sqrt_two_sub_two]
    rw [h]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one two_mul_lam_pos.le two_mul_lam_lt_one).comp
      (tendsto_add_atTop_nat 1)

/-- Example 9.37.18: `δₙ ∈ 2ⁿΓ₀` (handbook index `n`, Lean index `n - 1`). -/
theorem exSeq_mem_pPow (n : ℕ) : exSeq n ∈ pPow 2 (n + 1) Gamma0 :=
  mem_pPow.2 ⟨lam ^ (n + 1), lam_pow_mem_gamma0 _, by rw [exSeq_eq]; push_cast; ring⟩

/-- Example 9.37.18: `δₙ ∉ 2ⁿ⁺¹Γ₀`, since `λⁿ ∉ 2Γ₀`. So the `2`-depth of `δₙ` is exactly `n`. -/
theorem exSeq_not_mem_pPow (n : ℕ) : exSeq n ∉ pPow 2 (n + 2) Gamma0 := by
  intro h
  obtain ⟨y, hy, hxy⟩ := mem_pPow.1 h
  apply lam_pow_not_mem_two (n + 1)
  refine mem_two.2 ⟨y, hy, ?_⟩
  rw [exSeq_eq] at hxy
  have h2 : (2 : ℝ) ^ (n + 1) * (2 * y) = 2 ^ (n + 1) * lam ^ (n + 1) := by
    rw [← hxy]; push_cast; ring
  exact mul_left_cancel₀ (by positivity) h2

theorem exSeq_mem_pPow_of_le {a n : ℕ} (h : a ≤ n + 1) : exSeq n ∈ pPow 2 a Gamma0 :=
  pPow_anti 2 Gamma0 h (exSeq_mem_pPow n)

/-- Example 9.37.18: for every `a`, all but finitely many `δₙ` lie in `2ᵃΓ₀`. So the depth of Proposition 9.33.42 is infinite, and that proposition does not apply. -/
theorem exSeq_eventually_mem_pPow (a : ℕ) : ∀ᶠ n in atTop, exSeq n ∈ pPow 2 a Gamma0 :=
  eventually_atTop.2 ⟨a, fun _ hn => exSeq_mem_pPow_of_le (by omega)⟩

/-- Example 9.37.18: every `δₙ` lies in `2Γ₀`, and `R = {0}`. -/
theorem exSeq_recurringEqZero : RecurringEqZero Gamma0 2 exSeq := by
  intro g _
  constructor
  · intro hrec
    obtain ⟨n, hn⟩ := hrec.nonempty
    have := (pPow 2 1 Gamma0).sub_mem (exSeq_mem_pPow_of_le (a := 1) (n := n) (by omega)) hn
    simpa using this
  · intro hg2
    refine Set.infinite_univ.mono fun n _ => ?_
    exact (pPow 2 1 Gamma0).sub_mem (exSeq_mem_pPow_of_le (by omega)) hg2

/-- **Exercise 6 of Section 9.37.** For every `n` the number `δₙ/2` is not a sum of terms `δₘ`. Every term of such a sum has `m > n`, so it lies in `2ⁿ⁺¹Γ₀`, and then `δₙ ∈ 2ⁿ⁺²Γ₀`, which is false. -/
theorem exSeq_not_isSumOfTerms (n : ℕ) : ¬IsSumOfTerms exSeq (exSeq n / 2) := by
  rintro ⟨s, -, hs⟩
  have hsum : exSeq n / 2 ∈ pPow 2 (n + 2) Gamma0 := by
    rw [← hs]
    refine AddSubgroup.multiset_sum_mem _ _ fun x hx => ?_
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hx
    have := exSeq_isExponentSeq.lt_of_mem_of_sum_eq (p := 2) (by norm_num)
      hs hm
    exact exSeq_mem_pPow_of_le (by omega)
  have h3 := mul_mem_pPow_succ hsum
  rw [show ((2 : ℕ) : ℝ) * (exSeq n / 2) = exSeq n by push_cast; ring] at h3
  exact exSeq_not_mem_pPow n (pPow_succ_le 2 (n + 2) Gamma0 h3)

/-- Example 9.37.18: Theorem 9.37.16 covers this sequence. Every `n` lies in `N'`, and (NR) holds. -/
theorem exSeq_notSumSet : notSumSet 2 exSeq = univ := by
  ext n
  simp only [notSumSet, mem_ofPred_eq, mem_univ, iff_true]
  exact_mod_cast exSeq_not_isSumOfTerms n

theorem exSeq_conditionNR : ConditionNR 2 exSeq :=
  conditionNR_of_infinite (by rw [exSeq_notSumSet]; exact Set.infinite_univ)

end Example18

/-! ### Exercise 7: the hypothesis of finite rank is needed -/

section Exercise7

/-- The group `ℤ[1/2] ⊆ ℝ`, generated by the powers `2⁻ⁿ`. -/
noncomputable def dyadic : AddSubgroup ℝ := AddSubgroup.closure (range fun n : ℕ => ((1 : ℝ) / 2) ^ n)

/-- The sequence `δₙ = 2⁻ⁿ` of Exercise 7 of Section 9.37, for `n ≥ 1`, with the Lean index shifted by one. -/
noncomputable def halfSeq (n : ℕ) : ℝ := ((1 : ℝ) / 2) ^ (n + 1)

theorem halfSeq_isExponentSeq : IsExponentSeq dyadic halfSeq where
  mem n := AddSubgroup.subset_closure ⟨n + 1, rfl⟩
  strictAnti m n hmn := pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
  tendsto := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1)

/-- Every element of `ℤ[1/2]` lies in `2ℤ[1/2]`. -/
theorem dyadic_le_pPow : dyadic ≤ pPow 2 1 dyadic := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro x ⟨n, rfl⟩
  refine mem_pPow.2 ⟨((1 : ℝ) / 2) ^ (n + 1), AddSubgroup.subset_closure ⟨n + 1, rfl⟩, ?_⟩
  push_cast; ring

/-- Exercise 7 of Section 9.37: `R = {0}` for `δₙ = 2⁻ⁿ` in `ℤ[1/2]` with `p = 2`. -/
theorem halfSeq_recurringEqZero : RecurringEqZero dyadic 2 halfSeq := by
  intro g hg
  refine ⟨fun _ => dyadic_le_pPow hg, fun _ => Set.infinite_univ.mono fun n _ => ?_⟩
  exact dyadic_le_pPow (dyadic.sub_mem (halfSeq_isExponentSeq.mem n) hg)

/-- Exercise 7 of Section 9.37: `δₙ/2 = δₙ₊₁` for every `n`. -/
theorem halfSeq_div_two (n : ℕ) : halfSeq n / 2 = halfSeq (n + 1) := by
  simp only [halfSeq]; ring

/-- **Exercise 7 of Section 9.37.** For `δₙ = 2⁻ⁿ` in `ℤ[1/2]` with `p = 2`, condition (NR) fails, although `R = {0}`. -/
theorem not_halfSeq_conditionNR : ¬ConditionNR 2 halfSeq := by
  intro h
  refine h 1 le_rfl (Set.finite_empty.subset fun n hn => hn ⟨{n + 1}, by simp, by simp, ?_⟩)
  simp [halfSeq_div_two]

/-- Exercise 7 of Section 9.37: so Theorem 9.37.16 needs that `Γ₀` is free of finite rank. The group `ℤ[1/2]` has no finite `ℤ`-basis. -/
theorem dyadic_no_finite_basis {ι : Type*} [Finite ι] (b : Basis ι ℤ dyadic) : False :=
  not_halfSeq_conditionNR
    (theorem_9_37_16 b Nat.prime_two halfSeq_isExponentSeq halfSeq_recurringEqZero).2.2

end Exercise7

end Singularity.T5ConditionNR


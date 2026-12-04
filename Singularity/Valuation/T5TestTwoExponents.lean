/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Finset.MulAntidiagonal
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.LinearCombination

/-!
# The exponents of the Test 2 base: sums of powers of `λ = √2 - 1`

This file is part of the Lean work on Target T5 (milestone S13, issue #678), Part T5-R. It starts the formalization of Section 9.31 of Volume 9 of the handbook, the removal lemma in every degree and the algebraic maximality of the Test 2 base. It proves the results of Sections 9.21 to 9.23 and 9.31 that are about the exponents only. These exponents are real numbers in `Γ₀ = ℤ + ℤ√2`, built from the powers of `λ = √2 - 1`.

## Main results

* **The number `λ`.** `lam = √2 - 1`, with `0 < λ < 1/2`, `λ² = 1 - 2λ` (`lam_sq`) and `1 - λ = √2 λ` (`one_sub_lam`). The group `Γ₀` is `Gamma0`, the image of `ℤ√2` in `ℝ` (`toR`), and `two Δ = 2Δ`.
* **The classes modulo `2Γ₀`** (Exercise 5 of Section 9.23 and the setting of Section 9.21). `lam_pow_sub_mem_two`: `λⁿ ≡ 1 + n√2` modulo `2Γ₀`. `lam_zpow_not_mem_two` and `lam_pow_not_mem_two`: no power `λᵏ` with `k ∈ ℤ` lies in `2Γ₀` (Lemma 9.23.15, part 3). `lam_pow_succ_sub_not_mem_two`: `λⁿ` and `λⁿ⁺¹` lie in different classes. `one_sub_lam_pow_mem_two_iff`: `sₙ = 1 - λⁿ ∈ 2Γ₀` if and only if `n` is even. `lam_pow_ne_two_mul_lam_pow`: `λⁿ ≠ 2λᴹ` (Lemma 9.23.15, part 3).
* **The norm argument** (Exercise 6 of Section 9.23 and Remark 9.31.11). `sqrt_two_mul_lam_zpow_ne`: `√2 λᵐ ≠ 2ʲ λⁿ` for all `j ≥ 0` and `m, n ∈ ℤ`. `lam_pow_succ_sub_lam_pow`: `λᵐ⁺¹ - λᵐ = -√2 λᵐ⁺¹`.
* **The 2-adic lemma** (Lemma 9.22.11). `two_adic_lemma`.
* **Groups of odd index** (Lemma 9.21.5). `IsOddIndex Δ` says `Γ₀ ≤ Δ` with a finite odd index. Part 1: `IsOddIndex.mem_gamma0_of_two_mul_mem` and `IsOddIndex.two_inf_gamma0`. Part 2: `IsOddIndex.half_sub_half_mem_iff` (the classes of `(a + b√2)/2` modulo `Δ` are the classes of `a` and `b` modulo `2`). Part 3: `IsOddIndex.finite_two_pow_dvd`. Then `IsOddIndex.lam_pow_not_mem_two`: `λⁿ ∉ 2Δ`.
* **Sums of powers of `λ`** (Lemma 9.23.15). Part 1: `exists_max_of_subset_powSum`. Part 2: `finite_lam_pow_add_mem_powSumLE`.
* **Tuples of `Ψ_M^k`** (Lemma 9.22.13, part 1, the first claim). `exists_bound_of_lt_weightedSum` and `finite_tuples_of_lt_weightedSum`: if `h > (k - 1)λ^{M+1}`, only finitely many tuples `(m_t)` with all `m_t > M` have `∑ₜ 2^{a_t} λ^{m_t} > h`.
* **Lemma 9.31.1 (finitely many coincidences).** `finite_coincidences` in the form of the handbook, `finite_coincidences_bitIndices` with the binary digits of `l` from `Nat.bitIndices`, and the general form `finite_coincidences_of_weights`. `finite_coincidences_one` is Exercise 2 of Section 9.31 (the set `E₁` of the proof of Theorem 9.31.2), and `infinite_coincidences_one_zero` shows that Lemma 9.31.1 fails for `l = 1` and `A = {0}`.
* **The steps of the proof of Theorem 9.31.2 that are about exponents.** Step 1: `weightedSum_pos` and `weightedSum_le`. Step 2: `step_two_bound`. Step 3: `exists_target_index` (the choice of `n_*`). Step 4: `exists_deeper_level` and `step_four_bound`.
* **Exercise 1 of Section 9.31.** `lam_pow_three`, `lam_pow_four` and `lam_pow_lt_one_div_fourteen_iff`.

## What is not proved

* Target T5 is not proved, and no box of issue #678 is closed by this file. Section 9.31 settles the Test 2 family (Corollaries 9.31.7 and 9.31.8), which is a family of cell 3. It does not touch cell 4.
* The statements of Section 9.31 about Hahn series are not in this file: the expansions in `Ψ_M`, the reduction loop of Proposition 9.23.20, the generic point lemma (Lemma 9.22.14), Theorem 9.31.2 itself, Corollary 9.31.3, Lemma 9.31.5, the removal lemma (Theorem 9.31.6) and Corollaries 9.31.7 and 9.31.8. They need the fields `K_Δ ⊆ B_Δ ⊆ L_Δ ⊆ k((u^Δ))` and the Artin-Schreier criterion of Lemma 9.21.2.
* The cluster lemma (Lemma 9.22.10) and the support lemmas for elements of `K_Δ` and `B_Δ` (Lemmas 9.21.6, 9.21.18 and 9.23.16) are not in this file.

## References

* The handbook, Volume 9, Section 9.31 (Lemma 9.31.1, the proof of Theorem 9.31.2, Remark 9.31.11, Exercises 1 and 2), Section 9.23 (Lemma 9.23.15, Exercises 5 and 6), Section 9.22 (Lemmas 9.22.11 and 9.22.13) and Section 9.21 (the setting and Lemma 9.21.5).
* The plan of Target T5 (issue #678).
-/

namespace Singularity.T5TestTwoExponents

open Set

/-! ### The number `λ` -/

/-- The number `λ = √2 - 1` of the Test 2 family (handbook, setting of Sections 9.21 and 9.31). -/
noncomputable def lam : ℝ := √2 - 1

theorem sqrt_two_mul_self : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem one_lt_sqrt_two : 1 < √2 := by
  have h := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_mul_self]

theorem sqrt_two_lt : √2 < 3 / 2 := by
  have h := Real.sqrt_nonneg 2
  nlinarith [sqrt_two_mul_self]

theorem lam_pos : 0 < lam := by
  unfold lam; linarith [one_lt_sqrt_two]

theorem lam_lt_half : lam < 1 / 2 := by
  unfold lam; linarith [sqrt_two_lt]

theorem lam_lt_one : lam < 1 := by
  linarith [lam_lt_half]

theorem lam_ne_one : lam ≠ 1 := lam_lt_one.ne

/-- `λ² = 1 - 2λ` (handbook, setting of Section 9.31). -/
theorem lam_sq : lam ^ 2 = 1 - 2 * lam := by
  unfold lam; linear_combination sqrt_two_mul_self

/-- `1 - λ = √2 λ` (handbook, Remark 9.31.11). -/
theorem one_sub_lam : 1 - lam = √2 * lam := by
  unfold lam; linear_combination (-1 : ℝ) * sqrt_two_mul_self

/-- `λᵐ⁺¹ - λᵐ = -√2 λᵐ⁺¹` (handbook, Remark 9.31.11). These points accumulate at `0` from below. -/
theorem lam_pow_succ_sub_lam_pow (m : ℕ) : lam ^ (m + 1) - lam ^ m = -(√2 * lam ^ (m + 1)) := by
  have h := one_sub_lam
  rw [pow_succ]
  linear_combination (-(lam ^ m)) * h

theorem lam_pow_pos (n : ℕ) : 0 < lam ^ n := pow_pos lam_pos n

theorem lam_pow_lt_lam_pow {m n : ℕ} (h : m < n) : lam ^ n < lam ^ m :=
  pow_lt_pow_right_of_lt_one₀ lam_pos lam_lt_one h

theorem lam_pow_le_lam_pow {m n : ℕ} (h : m ≤ n) : lam ^ n ≤ lam ^ m :=
  pow_le_pow_of_le_one lam_pos.le lam_lt_one.le h

theorem lam_pow_injective : Function.Injective (fun n : ℕ => lam ^ n) :=
  pow_right_injective₀ lam_pos lam_ne_one

theorem lam_pow_lt_lam_pow_iff {m n : ℕ} : lam ^ n < lam ^ m ↔ m < n :=
  ⟨fun h => by
    by_contra h'
    exact absurd h (not_lt.2 (lam_pow_le_lam_pow (not_lt.1 h'))), lam_pow_lt_lam_pow⟩

/-- For each `ε > 0` the powers `λⁿ` are below `ε` from some `n` on. -/
theorem exists_lam_pow_lt {ε : ℝ} (hε : 0 < ε) : ∃ K : ℕ, ∀ n, K ≤ n → lam ^ n < ε := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε lam_lt_one
  exact ⟨K, fun n hn => (lam_pow_le_lam_pow hn).trans_lt hK⟩

/-! ### The group `Γ₀ = ℤ + ℤ√2` -/

/-- The embedding `ℤ√2 → ℝ`, `a + b√2 ↦ a + b√2`. -/
noncomputable def toR : ℤ√2 →+* ℝ := Zsqrtd.toReal (by norm_num)

theorem toR_apply (z : ℤ√2) : toR z = z.re + z.im * √2 := by
  simp [toR]

theorem toR_injective : Function.Injective toR := by
  refine Zsqrtd.toReal_injective _ fun n h => ?_
  have h1 : n ≤ 1 := by nlinarith
  have h2 : -1 ≤ n := by nlinarith
  interval_cases n <;> omega

theorem toR_mk (a b : ℤ) : toR ⟨a, b⟩ = a + b * √2 := toR_apply _

/-- The group `Γ₀ = ℤ + ℤ√2` inside `ℝ` (handbook, setting of Section 9.21). -/
noncomputable def Gamma0 : AddSubgroup ℝ := toR.toAddMonoidHom.range

theorem mem_gamma0 {x : ℝ} : x ∈ Gamma0 ↔ ∃ z : ℤ√2, toR z = x := Iff.rfl

theorem toR_mem_gamma0 (z : ℤ√2) : toR z ∈ Gamma0 := mem_gamma0.2 ⟨z, rfl⟩

/-- The subgroup `2Δ = {2g : g ∈ Δ}` of `ℝ`. -/
def two (Δ : AddSubgroup ℝ) : AddSubgroup ℝ := Δ.map (AddMonoidHom.mulLeft (2 : ℝ))

theorem mem_two {Δ : AddSubgroup ℝ} {x : ℝ} : x ∈ two Δ ↔ ∃ y ∈ Δ, 2 * y = x := by
  simp [two]

theorem two_mono {Δ Δ' : AddSubgroup ℝ} (h : Δ ≤ Δ') : two Δ ≤ two Δ' :=
  AddSubgroup.map_mono h

theorem two_le (Δ : AddSubgroup ℝ) : two Δ ≤ Δ := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_two.1 hx
  rw [two_mul]; exact Δ.add_mem hy hy

/-- An element `a + b√2` of `Γ₀` lies in `2Γ₀` if and only if `a` and `b` are even. -/
theorem toR_mem_two_gamma0_iff (z : ℤ√2) : toR z ∈ two Gamma0 ↔ Even z.re ∧ Even z.im := by
  constructor
  · intro hz
    obtain ⟨y, hy0, hy⟩ := mem_two.1 hz
    obtain ⟨w, rfl⟩ := mem_gamma0.1 hy0
    have : z = w + w := toR_injective (by rw [map_add]; linarith)
    subst this
    simp [Zsqrtd.re_add, Zsqrtd.im_add]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine mem_two.2 ⟨toR ⟨a, b⟩, toR_mem_gamma0 _, ?_⟩
    rw [toR_mk, toR_apply, ha, hb]
    push_cast; ring

theorem gamma0_zsmul_mem {x : ℝ} (hx : x ∈ Gamma0) (n : ℤ) : (n : ℝ) * x ∈ Gamma0 := by
  rw [← zsmul_eq_mul]; exact Gamma0.zsmul_mem hx n

theorem sqrt_two_mem_gamma0 : √2 ∈ Gamma0 := mem_gamma0.2 ⟨⟨0, 1⟩, by rw [toR_mk]; simp⟩

theorem one_mem_gamma0 : (1 : ℝ) ∈ Gamma0 := mem_gamma0.2 ⟨1, map_one toR⟩

theorem gamma0_two_pow_mul_mem {x : ℝ} (hx : x ∈ Gamma0) (k : ℕ) : (2 : ℝ) ^ k * x ∈ Gamma0 := by
  have := gamma0_zsmul_mem hx (2 ^ k)
  push_cast at this
  exact this

/-! ### The powers of `λ` in `ℤ√2` -/

/-- `λ = -1 + √2` as an element of `ℤ√2`. -/
def lamZ : ℤ√2 := ⟨-1, 1⟩

/-- `λ⁻¹ = 1 + √2` as an element of `ℤ√2`. -/
def lamInvZ : ℤ√2 := ⟨1, 1⟩

theorem toR_lamZ : toR lamZ = lam := by
  rw [lamZ, toR_mk, lam]; push_cast; ring

theorem toR_lamInvZ : toR lamInvZ = lam⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [lamInvZ, toR_mk, lam]
  push_cast
  linear_combination sqrt_two_mul_self

theorem norm_lamZ : lamZ.norm = -1 := by decide

theorem norm_lamInvZ : lamInvZ.norm = -1 := by decide

/-- Exercise 5 of Section 9.23: `λⁿ = A_n + B_n√2` with `A_n` odd and `B_n ≡ n` modulo `2`. -/
theorem lamZ_pow_parity (n : ℕ) : Odd (lamZ ^ n).re ∧ Even ((lamZ ^ n).im - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
    have hre : lamZ.re = -1 := rfl
    have him : lamZ.im = 1 := rfl
    rw [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul, hre, him]
    exact ⟨⟨(lamZ ^ n).im - a - 1, by linarith⟩, ⟨a - b - n, by push_cast; linarith⟩⟩

theorem lamInvZ_pow_odd (n : ℕ) : Odd (lamInvZ ^ n).re := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    have hre : lamInvZ.re = 1 := rfl
    have him : lamInvZ.im = 1 := rfl
    rw [pow_succ, Zsqrtd.re_mul, hre, him]
    exact ⟨a + (lamInvZ ^ n).im, by omega⟩

theorem toR_lamZ_pow (n : ℕ) : toR (lamZ ^ n) = lam ^ n := by
  rw [map_pow, toR_lamZ]

/-- Each power `λᵏ` with `k ∈ ℤ` is the image of a unit `z` of `ℤ√2` with an odd first coordinate. -/
theorem exists_toR_eq_lam_zpow (k : ℤ) :
    ∃ z : ℤ√2, toR z = lam ^ k ∧ Odd z.re ∧ z.norm.natAbs = 1 := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · refine ⟨lamZ ^ n, by rw [toR_lamZ_pow, zpow_natCast], (lamZ_pow_parity n).1, ?_⟩
    rw [show (lamZ ^ n).norm = Zsqrtd.normMonoidHom (lamZ ^ n) from rfl, map_pow]
    simp [Zsqrtd.normMonoidHom, norm_lamZ]
  · refine ⟨lamInvZ ^ n, by rw [map_pow, toR_lamInvZ, zpow_neg, zpow_natCast, inv_pow],
      lamInvZ_pow_odd n, ?_⟩
    rw [show (lamInvZ ^ n).norm = Zsqrtd.normMonoidHom (lamInvZ ^ n) from rfl, map_pow]
    simp [Zsqrtd.normMonoidHom, norm_lamInvZ]

theorem lam_zpow_mem_gamma0 (k : ℤ) : lam ^ k ∈ Gamma0 := by
  obtain ⟨z, hz, -⟩ := exists_toR_eq_lam_zpow k
  exact hz ▸ toR_mem_gamma0 z

theorem lam_pow_mem_gamma0 (n : ℕ) : lam ^ n ∈ Gamma0 := by
  simpa using lam_zpow_mem_gamma0 n

/-- Lemma 9.23.15, part 3, first claim, for all integer exponents: `λᵏ ∉ 2Γ₀`. -/
theorem lam_zpow_not_mem_two (k : ℤ) : lam ^ k ∉ two Gamma0 := by
  obtain ⟨z, hz, hodd, -⟩ := exists_toR_eq_lam_zpow k
  rw [← hz, toR_mem_two_gamma0_iff]
  exact fun h => (Int.not_even_iff_odd.2 hodd) h.1

/-- Lemma 9.23.15, part 3, first claim: `λᴹ ∉ 2Γ₀`. -/
theorem lam_pow_not_mem_two (n : ℕ) : lam ^ n ∉ two Gamma0 := by
  simpa using lam_zpow_not_mem_two n

/-- Exercise 5 of Section 9.23: `λⁿ ≡ 1 + n√2` modulo `2Γ₀`. -/
theorem lam_pow_sub_mem_two (n : ℕ) : lam ^ n - (1 + n * √2) ∈ two Gamma0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := lamZ_pow_parity n
  have : lam ^ n - (1 + n * √2) = toR (lamZ ^ n - ⟨1, n⟩) := by
    rw [map_sub, toR_lamZ_pow, toR_mk]; push_cast; ring
  have h1 : (lamZ ^ n - ⟨1, n⟩ : ℤ√2).re = (lamZ ^ n).re - 1 := Zsqrtd.re_sub _ _
  have h2 : (lamZ ^ n - ⟨1, n⟩ : ℤ√2).im = (lamZ ^ n).im - n := Zsqrtd.im_sub _ _
  rw [this, toR_mem_two_gamma0_iff, h1, h2]
  exact ⟨⟨a, by omega⟩, ⟨b, by omega⟩⟩

/-- Exercise 5 of Section 9.23: `λⁿ` and `λⁿ⁺¹` lie in different classes modulo `2Γ₀`. -/
theorem lam_pow_succ_sub_not_mem_two (n : ℕ) : lam ^ (n + 1) - lam ^ n ∉ two Gamma0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := lamZ_pow_parity n
  have hre : lamZ.re = -1 := rfl
  have him : lamZ.im = 1 := rfl
  rw [← toR_lamZ_pow, ← toR_lamZ_pow, ← map_sub, toR_mem_two_gamma0_iff, Zsqrtd.im_sub, pow_succ,
    Zsqrtd.im_mul, hre, him]
  rintro ⟨-, ⟨c, hc⟩⟩
  omega

/-- The setting of Section 9.21: `sₙ = 1 - λⁿ` lies in `2Γ₀` if and only if `n` is even. -/
theorem one_sub_lam_pow_mem_two_iff (n : ℕ) : 1 - lam ^ n ∈ two Gamma0 ↔ Even n := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := lamZ_pow_parity n
  rw [← toR_lamZ_pow, ← map_one toR, ← map_sub, toR_mem_two_gamma0_iff, Zsqrtd.re_sub,
    Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one, Nat.even_iff]
  constructor
  · rintro ⟨-, ⟨c, hc⟩⟩; omega
  · intro h; exact ⟨⟨-a, by omega⟩, ⟨(-(lamZ ^ n).im) / 2, by omega⟩⟩

/-- The setting of Section 9.21: for odd `n`, `sₙ - √2 = 1 - λⁿ - √2` lies in `2Γ₀`. -/
theorem one_sub_lam_pow_sub_sqrt_two_mem_two {n : ℕ} (hn : Odd n) :
    1 - lam ^ n - √2 ∈ two Gamma0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := lamZ_pow_parity n
  obtain ⟨c, rfl⟩ := hn
  have : 1 - lam ^ (2 * c + 1) - √2 = toR (1 - lamZ ^ (2 * c + 1) - ⟨0, 1⟩) := by
    rw [map_sub, map_sub, map_one, toR_lamZ_pow, toR_mk]; push_cast; ring
  rw [this, toR_mem_two_gamma0_iff]
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_one, Zsqrtd.im_one]
  push_cast at hb
  exact ⟨⟨-a, by omega⟩, ⟨-b - c - 1, by omega⟩⟩

/-- Lemma 9.23.15, part 3, second claim: `λⁿ = 2λᴹ` has no solution. -/
theorem lam_pow_ne_two_mul_lam_pow (n M : ℕ) : lam ^ n ≠ 2 * lam ^ M := by
  intro h
  have h' : lamZ ^ n = lamZ ^ M + lamZ ^ M :=
    toR_injective (by rw [map_add, toR_lamZ_pow, toR_lamZ_pow, h]; ring)
  have h1 := (lamZ_pow_parity n).1
  have h2 := (lamZ_pow_parity M).1
  rw [h', Zsqrtd.re_add] at h1
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  omega

/-- Exercise 6 of Section 9.23 and Remark 9.31.11: `√2 λᵐ ≠ 2ʲ λⁿ` for all `j ≥ 0` and all `m, n ∈ ℤ`. The norm of `√2 λᵐ` is `±2` and the norm of `2ʲ λⁿ` is `±4ʲ`. -/
theorem sqrt_two_mul_lam_zpow_ne (m n : ℤ) (j : ℕ) : √2 * lam ^ m ≠ 2 ^ j * lam ^ n := by
  intro h
  obtain ⟨z, hz, -, hzn⟩ := exists_toR_eq_lam_zpow m
  obtain ⟨y, hy, -, hyn⟩ := exists_toR_eq_lam_zpow n
  have hs : toR ⟨0, 1⟩ = √2 := by rw [toR_mk]; simp
  have h2 : toR (((2 : ℤ) ^ j : ℤ) : ℤ√2) = 2 ^ j := by rw [map_intCast]; norm_num
  have he : (⟨0, 1⟩ : ℤ√2) * z = ((2 : ℤ) ^ j : ℤ) * y :=
    toR_injective (by rw [map_mul, map_mul, hs, hz, h2, hy, h])
  have hn : (Zsqrtd.norm ((⟨0, 1⟩ : ℤ√2) * z)).natAbs =
      (Zsqrtd.norm ((((2 : ℤ) ^ j : ℤ) : ℤ√2) * y)).natAbs := by rw [he]
  have h0 : (Zsqrtd.norm (⟨0, 1⟩ : ℤ√2)).natAbs = 2 := by decide
  have h22 : (2 : ℤ).natAbs = 2 := rfl
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul, hzn, hyn, h0,
    Zsqrtd.norm_intCast, Int.natAbs_mul, Int.natAbs_pow, h22] at hn
  rcases j with _ | j
  · simp at hn
  · rw [pow_succ] at hn
    have := Nat.one_le_two_pow (n := j)
    nlinarith

/-! ### Groups of odd index (Lemma 9.21.5) -/

/-- A subgroup `Δ` of `ℝ` of odd index over `Γ₀`: `Γ₀ ≤ Δ` and `[Δ : Γ₀]` is finite and odd (handbook, the groups `Γ` of Sections 9.21 and 9.22 and the groups `Δ` of Section 9.31). An odd index is not `0`, so it is finite. -/
def IsOddIndex (Δ : AddSubgroup ℝ) : Prop :=
  Gamma0 ≤ Δ ∧ Odd (Gamma0.relIndex Δ)

namespace IsOddIndex

variable {Δ : AddSubgroup ℝ}

theorem natCast_mul_mem {g : ℝ} (hg : g ∈ Δ) :
    (Gamma0.relIndex Δ : ℝ) * g ∈ Gamma0 := by
  rw [← nsmul_eq_mul]
  exact Gamma0.nsmul_relIndex_mem hg

/-- Lemma 9.21.5, part 1: `Δ ∩ ½Γ₀ = Γ₀`. If `g ∈ Δ` and `2g ∈ Γ₀`, then `g ∈ Γ₀`. -/
theorem mem_gamma0_of_two_mul_mem (hΔ : IsOddIndex Δ) {g : ℝ} (hg : g ∈ Δ)
    (h2 : 2 * g ∈ Gamma0) : g ∈ Gamma0 := by
  obtain ⟨k, hk⟩ := hΔ.2
  have h1 := natCast_mul_mem hg
  rw [hk] at h1
  have : g = ((2 * k + 1 : ℕ) : ℝ) * g - ((k : ℤ) : ℝ) * (2 * g) := by push_cast; ring
  rw [this]
  exact Gamma0.sub_mem h1 (gamma0_zsmul_mem h2 k)

/-- Lemma 9.21.5, part 1: `2Δ ∩ Γ₀ = 2Γ₀`. -/
theorem two_inf_gamma0 (hΔ : IsOddIndex Δ) : two Δ ⊓ Gamma0 = two Gamma0 := by
  refine le_antisymm ?_ (le_inf (two_mono hΔ.1) (two_le _))
  rintro x ⟨hx, hx0⟩
  obtain ⟨y, hy, rfl⟩ := mem_two.1 hx
  exact mem_two.2 ⟨y, hΔ.mem_gamma0_of_two_mul_mem hy hx0, rfl⟩

theorem not_mem_two_of_not_mem_two_gamma0 (hΔ : IsOddIndex Δ) {x : ℝ} (hx : x ∈ Gamma0)
    (hx2 : x ∉ two Gamma0) : x ∉ two Δ := by
  intro h
  rw [← hΔ.two_inf_gamma0] at hx2
  exact hx2 ⟨h, hx⟩

/-- The setting of Section 9.31: `λⁿ ∉ 2Δ` for each `n`, by Lemma 9.21.5, part 1, and Lemma 9.23.15, part 3. -/
theorem lam_pow_not_mem_two (hΔ : IsOddIndex Δ) (n : ℕ) : lam ^ n ∉ two Δ :=
  hΔ.not_mem_two_of_not_mem_two_gamma0 (lam_pow_mem_gamma0 n)
    (T5TestTwoExponents.lam_pow_not_mem_two n)

/-- The same for integer exponents: `λᵏ ∉ 2Δ`. -/
theorem lam_zpow_not_mem_two (hΔ : IsOddIndex Δ) (k : ℤ) : lam ^ k ∉ two Δ :=
  hΔ.not_mem_two_of_not_mem_two_gamma0 (lam_zpow_mem_gamma0 k)
    (T5TestTwoExponents.lam_zpow_not_mem_two k)

/-- Lemma 9.21.5, part 2: the class of `(a + b√2)/2` modulo `Δ` is given by the classes of `a` and `b` modulo `2`. So `0`, `1/2`, `√2/2` and `(1 + √2)/2` lie in four different cosets of `Δ`. -/
theorem half_sub_half_mem_iff (hΔ : IsOddIndex Δ) (a b a' b' : ℤ) :
    (a + b * √2) / 2 - (a' + b' * √2) / 2 ∈ Δ ↔ Even (a - a') ∧ Even (b - b') := by
  have he : (a + b * √2) / 2 - (a' + b' * √2) / 2 = toR ⟨a - a', b - b'⟩ / 2 := by
    rw [toR_mk]; push_cast; ring
  rw [he]
  constructor
  · intro h
    have h0 : toR ⟨a - a', b - b'⟩ / 2 ∈ Gamma0 :=
      hΔ.mem_gamma0_of_two_mul_mem h (by rw [mul_div_cancel₀ _ two_ne_zero]; exact toR_mem_gamma0 _)
    have h2 : toR ⟨a - a', b - b'⟩ ∈ two Gamma0 :=
      mem_two.2 ⟨_, h0, mul_div_cancel₀ _ two_ne_zero⟩
    exact (toR_mem_two_gamma0_iff _).1 h2
  · rintro ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    apply hΔ.1
    refine mem_gamma0.2 ⟨⟨c, d⟩, ?_⟩
    rw [toR_mk, toR_mk, hc, hd]; push_cast; ring

/-- Lemma 9.21.5, part 3: a nonzero element of `Δ` lies in `2ʲΔ` for only finitely many `j`. -/
theorem finite_two_pow_dvd (hΔ : IsOddIndex Δ) {g : ℝ} (hg : g ∈ Δ) (hg0 : g ≠ 0) :
    {j : ℕ | ∃ h ∈ Δ, g = 2 ^ j * h}.Finite := by
  set n := Gamma0.relIndex Δ
  have hn : (n : ℝ) ≠ 0 := by
    have : n ≠ 0 := fun h => by simpa [n, h] using hΔ.2
    exact_mod_cast this
  obtain ⟨z, hz⟩ := mem_gamma0.1 (natCast_mul_mem hg)
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact mul_ne_zero hn hg0 hz.symm
  refine (Set.finite_Iio (z.re.natAbs + z.im.natAbs)).subset ?_
  rintro j ⟨h, hh, rfl⟩
  obtain ⟨y, hy⟩ := mem_gamma0.1 (natCast_mul_mem hh)
  have he : z = (((2 : ℤ) ^ j : ℤ) : ℤ√2) * y :=
    toR_injective (by rw [map_mul, map_intCast, hz, hy]; push_cast; ring)
  have hre : z.re = 2 ^ j * y.re := by
    rw [he, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
  have him : z.im = 2 ^ j * y.im := by
    rw [he, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
  have hj : j < 2 ^ j := Nat.lt_two_pow_self
  simp only [Set.mem_Iio]
  by_cases hr : z.re = 0
  · have hi : z.im ≠ 0 := fun hi => hz0 (Zsqrtd.ext hr hi)
    have : 2 ^ j ≤ z.im.natAbs := by
      rw [him, Int.natAbs_mul, Int.natAbs_pow]
      have : y.im.natAbs ≠ 0 := by
        intro h0; apply hi; rw [him, Int.natAbs_eq_zero.1 h0, mul_zero]
      simp only [Int.reduceAbs]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero this)
    omega
  · have : 2 ^ j ≤ z.re.natAbs := by
      rw [hre, Int.natAbs_mul, Int.natAbs_pow]
      have : y.re.natAbs ≠ 0 := by
        intro h0; apply hr; rw [hre, Int.natAbs_eq_zero.1 h0, mul_zero]
      simp only [Int.reduceAbs]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero this)
    omega

end IsOddIndex

/-! ### The 2-adic lemma (Lemma 9.22.11) -/

/-- Lemma 9.22.11 (the 2-adic lemma). Let `a ≥ 0` and `n` be integers, let `I` be a nonempty finite set of integers `b ≥ 0`, and let `m_b ∈ ℤ` with `2ᵃ λⁿ = ∑_{b ∈ I} 2ᵇ λ^{m_b}`. Then `min I ≥ a`, `∑_{b ∈ I} 2ᵇ ≥ 2ᵃ`, and equality holds if and only if `I = {a}` and `m_a = n`. -/
theorem two_adic_lemma (a : ℕ) (n : ℤ) (I : Finset ℕ) (hI : I.Nonempty) (m : ℕ → ℤ)
    (h : (2 : ℝ) ^ a * lam ^ n = ∑ b ∈ I, (2 : ℝ) ^ b * lam ^ m b) :
    (∀ b ∈ I, a ≤ b) ∧ 2 ^ a ≤ ∑ b ∈ I, 2 ^ b ∧
      (∑ b ∈ I, 2 ^ b = 2 ^ a ↔ I = {a} ∧ m a = n) := by
  have hmin : ∀ b ∈ I, a ≤ b := by
    set b₀ := I.min' hI
    have hb₀ : b₀ ∈ I := I.min'_mem hI
    suffices a ≤ b₀ from fun b hb => this.trans (I.min'_le b hb)
    by_contra hlt
    rw [not_le] at hlt
    have hpow : ∀ c, b₀ < c → (2 : ℝ) ^ c = 2 ^ b₀ * (2 * 2 ^ (c - b₀ - 1)) := by
      intro c hc
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    have hrest : ∑ b ∈ I.erase b₀, (2 : ℝ) ^ b * lam ^ m b =
        2 ^ b₀ * (2 * ∑ b ∈ I.erase b₀, (2 : ℝ) ^ (b - b₀ - 1) * lam ^ m b) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      have hlt' : b₀ < b := lt_of_le_of_ne (I.min'_le b (Finset.mem_of_mem_erase hb))
        (Finset.ne_of_mem_erase hb).symm
      rw [hpow b hlt']
      ring
    have hsplit := Finset.add_sum_erase I (fun b => (2 : ℝ) ^ b * lam ^ m b) hb₀
    rw [← hsplit, hrest, hpow a hlt] at h
    have hkey : lam ^ m b₀ = 2 * ((2 : ℝ) ^ (a - b₀ - 1) * lam ^ n -
        ∑ b ∈ I.erase b₀, (2 : ℝ) ^ (b - b₀ - 1) * lam ^ m b) := by
      have hpos : (2 : ℝ) ^ b₀ ≠ 0 := by positivity
      apply mul_left_cancel₀ hpos
      linear_combination (-1 : ℝ) * h
    apply lam_zpow_not_mem_two (m b₀)
    rw [hkey]
    exact mem_two.2 ⟨_, Gamma0.sub_mem (gamma0_two_pow_mul_mem (lam_zpow_mem_gamma0 n) _)
      (Gamma0.sum_mem fun b _ => gamma0_two_pow_mul_mem (lam_zpow_mem_gamma0 (m b)) _), rfl⟩
  obtain ⟨b₀, hb₀⟩ := hI
  have hge : 2 ^ a ≤ ∑ b ∈ I, 2 ^ b :=
    (Nat.pow_le_pow_right two_pos (hmin b₀ hb₀)).trans
      (Finset.single_le_sum (f := fun b => 2 ^ b) (fun _ _ => Nat.zero_le _) hb₀)
  refine ⟨hmin, hge, ⟨fun heq => ?_, ?_⟩⟩
  · -- equality forces `I = {a}`
    have hsub : I ⊆ {a} := by
      intro b hb
      rw [Finset.mem_singleton]
      by_contra hne
      have hba : a < b := lt_of_le_of_ne (hmin b hb) (Ne.symm hne)
      have h1 := Finset.single_le_sum (f := fun b => 2 ^ b) (fun _ _ => Nat.zero_le _) hb
      have h2 : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hba
      omega
    have hb₀a : b₀ = a := Finset.mem_singleton.1 (hsub hb₀)
    have hIa : I = {a} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.2 (hb₀a ▸ hb₀))
    refine ⟨hIa, ?_⟩
    rw [hIa, Finset.sum_singleton] at h
    have := mul_left_cancel₀ (by positivity : (2 : ℝ) ^ a ≠ 0) h
    exact (zpow_right_injective₀ lam_pos lam_ne_one this).symm
  · rintro ⟨rfl, -⟩
    simp

/-! ### Sums of powers of `λ` (Lemma 9.23.15) -/

/-- The set `Σ_{m'}` of the sums `λ^{n₁} + ⋯ + λ^{n_{m'}}` with all `nₗ ≥ 1` (handbook, Section 9.23, before Lemma 9.23.15). For `m' = 0` it is `{0}`. -/
def powSum (m' : ℕ) : Set ℝ :=
  {x | ∃ n : Fin m' → ℕ, (∀ l, 1 ≤ n l) ∧ x = ∑ l, lam ^ n l}

/-- The set `Σ_{m'}^{≤ N}` of the sums in `Σ_{m'}` with all `nₗ ≤ N` (handbook, Section 9.23). -/
def powSumLE (m' N : ℕ) : Set ℝ :=
  {x | ∃ n : Fin m' → ℕ, (∀ l, 1 ≤ n l ∧ n l ≤ N) ∧ x = ∑ l, lam ^ n l}

/-- The sums of `m'` powers `λⁿ` with all `n ≥ 0`. This set contains `Σ_{m'}`. -/
def powSumAll (m' : ℕ) : Set ℝ := Set.range fun n : Fin m' → ℕ => ∑ l, lam ^ n l

theorem powSum_subset (m' : ℕ) : powSum m' ⊆ powSumAll m' := by
  rintro x ⟨n, -, rfl⟩
  exact ⟨n, rfl⟩

theorem powSumLE_subset (m' N : ℕ) : powSumLE m' N ⊆ powSum m' := by
  rintro x ⟨n, hn, rfl⟩
  exact ⟨n, fun l => (hn l).1, rfl⟩

/-- In the order dual of `ℝ`, the set of sums of `m'` powers of `λ` is partially well ordered. So it has no strictly increasing sequence in `ℝ`. -/
theorem isPWO_powSumAll (m' : ℕ) : (OrderDual.toDual '' powSumAll m').IsPWO := by
  induction m' with
  | zero =>
    have : powSumAll 0 = {0} := by
      ext x
      simp [powSumAll]
    rw [this, Set.image_singleton]
    exact Set.isPWO_singleton _
  | succ m ih =>
    have hP : (Set.range fun k : ℕ => OrderDual.toDual (lam ^ k)).IsPWO := by
      rw [← Set.image_univ]
      exact (Set.isPWO_of_wellQuasiOrderedLE _).image_of_monotone
        fun a b hab => OrderDual.toDual_le_toDual.2 (lam_pow_le_lam_pow hab)
    refine (ih.add hP).mono ?_
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨OrderDual.toDual (∑ l, lam ^ (Fin.init n l)), ⟨_, ⟨Fin.init n, rfl⟩, rfl⟩,
      OrderDual.toDual (lam ^ n (Fin.last m)), ⟨_, rfl⟩, ?_⟩
    show (∑ l, lam ^ Fin.init n l) + lam ^ n (Fin.last m) = ∑ l, lam ^ n l
    rw [Fin.sum_univ_castSucc]
    rfl

/-- Lemma 9.23.15, part 1: each nonempty subset of `Σ_{m'}` has a largest element. -/
theorem exists_max_of_subset_powSum {m' : ℕ} {S : Set ℝ} (hS : S ⊆ powSum m')
    (hne : S.Nonempty) : ∃ s ∈ S, ∀ x ∈ S, x ≤ s := by
  have hwf : (OrderDual.toDual '' S).IsWF :=
    ((isPWO_powSumAll m').mono (Set.image_mono (hS.trans (powSum_subset m')))).isWF
  have hne' : (OrderDual.toDual '' S).Nonempty := hne.image _
  obtain ⟨y, hy, hy'⟩ := hwf.min_mem hne'
  refine ⟨y, hy, fun x hx => ?_⟩
  have := hwf.min_le hne' (Set.mem_image_of_mem OrderDual.toDual hx)
  rw [← hy'] at this
  exact OrderDual.toDual_le_toDual.1 this

/-- Lemma 9.23.15, part 1: `Σ_{m'}` contains no strictly increasing sequence. -/
theorem not_strictMono_of_mem_powSum {m' : ℕ} (f : ℕ → ℝ) (hf : ∀ j, f j ∈ powSum m') :
    ¬ StrictMono f := by
  intro hmono
  obtain ⟨i, j, hij, hle⟩ := isPWO_powSumAll m'
    (fun j => ⟨OrderDual.toDual (f j), Set.mem_image_of_mem _ (powSum_subset m' (hf j))⟩)
  exact absurd (hmono hij) (not_lt.2 (OrderDual.toDual_le_toDual.1 hle))

/-- The induction behind Lemma 9.23.15, part 2, with all exponents `nₗ ≥ 0` and `nₗ < M`. -/
theorem finite_lam_pow_add_eq_sum (m' : ℕ) : ∀ v : ℝ,
    {M : ℕ | ∃ n : Fin m' → ℕ, (∀ l, n l < M) ∧ v + lam ^ M = ∑ l, lam ^ n l}.Finite := by
  induction m' with
  | zero =>
    intro v
    refine Set.Subsingleton.finite ?_
    rintro M ⟨n, -, hM⟩ M' ⟨n', -, hM'⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hM hM'
    exact lam_pow_injective (show lam ^ M = lam ^ M' by linarith)
  | succ m ih =>
    intro v
    by_cases hv : v ≤ 0
    · refine Set.finite_empty.subset ?_
      rintro M ⟨n, hn, hM⟩
      have h1 : lam ^ M < lam ^ n 0 := lam_pow_lt_lam_pow (hn 0)
      have h2 : lam ^ n 0 ≤ ∑ l, lam ^ n l :=
        Finset.single_le_sum (f := fun l => lam ^ n l) (fun l _ => (lam_pow_pos _).le)
          (Finset.mem_univ 0)
      linarith
    · push Not at hv
      have hc : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      obtain ⟨K, hK⟩ := exists_lam_pow_lt (div_pos hv hc)
      refine (Set.finite_iUnion fun t : Fin (m + 1) =>
        (Set.finite_Iio K).biUnion fun a _ => ih (v - lam ^ a)).subset ?_
      rintro M ⟨n, hn, hM⟩
      have hex : ∃ t, n t < K := by
        by_contra hcon
        push Not at hcon
        have hlt : ∑ l, lam ^ n l < ∑ _l : Fin (m + 1), v / ((m + 1 : ℕ) : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun l _ => hK _ (hcon l)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
        have : ((m + 1 : ℕ) : ℝ) * (v / ((m + 1 : ℕ) : ℝ)) = v := by field_simp
        linarith [lam_pow_pos M]
      obtain ⟨t, ht⟩ := hex
      rw [Fin.sum_univ_succAbove _ t] at hM
      refine Set.mem_iUnion.2 ⟨t, Set.mem_biUnion (x := n t) ht ?_⟩
      exact ⟨fun i => n (t.succAbove i), fun i => hn _, by linarith⟩

/-- Lemma 9.23.15, part 2: for fixed `v` and `m'` there are only finitely many `M` with `v + λᴹ ∈ Σ_{m'}^{≤ M - 1}`. -/
theorem finite_lam_pow_add_mem_powSumLE (v : ℝ) (m' : ℕ) :
    {M : ℕ | v + lam ^ M ∈ powSumLE m' (M - 1)}.Finite := by
  refine (finite_lam_pow_add_eq_sum m' v).subset ?_
  rintro M ⟨n, hn, hM⟩
  exact ⟨n, fun l => by have := hn l; omega, hM⟩

/-! ### Weighted sums of powers of `λ` (Lemma 9.22.13 and Step 1 of Theorem 9.31.2) -/

section Weighted

variable {ι : Type*} [Fintype ι]

/-- Step 1 of the proof of Theorem 9.31.2: a sum `∑ₜ wₜ λ^{mₜ}` with all `mₜ > M` is at most `(∑ₜ wₜ) λ^{M+1}`. -/
theorem weightedSum_le (w : ι → ℕ) {M : ℕ} {m : ι → ℕ} (hm : ∀ t, M < m t) :
    ∑ t, (w t : ℝ) * lam ^ m t ≤ ((∑ t, w t : ℕ) : ℝ) * lam ^ (M + 1) := by
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (lam_pow_le_lam_pow (hm t)) (Nat.cast_nonneg _)

/-- Step 1 of the proof of Theorem 9.31.2: a nonempty sum `∑ₜ wₜ λ^{mₜ}` with all `wₜ ≥ 1` is positive. -/
theorem weightedSum_pos [Nonempty ι] (w : ι → ℕ) (hw : ∀ t, 1 ≤ w t) (m : ι → ℕ) :
    0 < ∑ t, (w t : ℝ) * lam ^ m t :=
  Finset.sum_pos (fun t _ => mul_pos (by exact_mod_cast hw t) (lam_pow_pos _))
    Finset.univ_nonempty

/-- Lemma 9.22.13, part 1, the key step, and the key step of Lemma 9.31.1. Let `wₜ ≥ 1` be weights with sum `l`, and let `h > (l - 1)λ^{M+1}`. Then there is a bound `K` such that each tuple `(mₜ)` with all `mₜ > M` and `∑ₜ wₜ λ^{mₜ} > h` has all `mₜ < K`. -/
theorem exists_bound_of_lt_weightedSum (w : ι → ℕ) (hw : ∀ t, 1 ≤ w t) (M : ℕ) {h : ℝ}
    (hh : (((∑ t, w t : ℕ) : ℝ) - 1) * lam ^ (M + 1) < h) :
    ∃ K : ℕ, ∀ m : ι → ℕ, (∀ t, M < m t) → h < ∑ t, (w t : ℝ) * lam ^ m t → ∀ t, m t < K := by
  obtain ⟨K, hK⟩ := exists_lam_pow_lt (sub_pos.2 hh)
  refine ⟨K, fun m hm hlt t₀ => ?_⟩
  by_contra hK₀
  push Not at hK₀
  have hle : ∀ s, lam ^ m s ≤ lam ^ (M + 1) := fun s => lam_pow_le_lam_pow (hm s)
  have h1 : (w t₀ : ℝ) * (lam ^ (M + 1) - lam ^ m t₀) ≤
      ∑ s, (w s : ℝ) * (lam ^ (M + 1) - lam ^ m s) :=
    Finset.single_le_sum (f := fun s => (w s : ℝ) * (lam ^ (M + 1) - lam ^ m s))
      (fun s _ => mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hle s))) (Finset.mem_univ t₀)
  have h2 : ∑ s, (w s : ℝ) * (lam ^ (M + 1) - lam ^ m s) =
      ((∑ s, w s : ℕ) : ℝ) * lam ^ (M + 1) - ∑ s, (w s : ℝ) * lam ^ m s := by
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h3 : lam ^ (M + 1) - lam ^ m t₀ ≤ (w t₀ : ℝ) * (lam ^ (M + 1) - lam ^ m t₀) := by
    have h1' : (1 : ℝ) ≤ w t₀ := by exact_mod_cast hw t₀
    nlinarith [hle t₀]
  have h4 := hK (m t₀) hK₀
  linarith

/-- Lemma 9.22.13, part 1, the first claim, for any weights: if `h > (l - 1)λ^{M+1}`, only finitely many tuples `(mₜ)` with all `mₜ > M` have `∑ₜ wₜ λ^{mₜ} > h`. -/
theorem finite_tuples_of_lt_weightedSum (w : ι → ℕ) (hw : ∀ t, 1 ≤ w t) (M : ℕ) {h : ℝ}
    (hh : (((∑ t, w t : ℕ) : ℝ) - 1) * lam ^ (M + 1) < h) :
    {m : ι → ℕ | (∀ t, M < m t) ∧ h < ∑ t, (w t : ℝ) * lam ^ m t}.Finite := by
  obtain ⟨K, hK⟩ := exists_bound_of_lt_weightedSum w hw M hh
  refine (Set.Finite.pi (t := fun _ : ι => Set.Iio K) fun _ => Set.finite_Iio K).subset ?_
  rintro m ⟨hm, hlt⟩
  exact Set.mem_univ_pi.2 fun t => hK m hm hlt t

/-- Lemma 9.22.13, part 1, the first claim, in the form of the handbook: for `k = ∑ₜ 2^{aₜ}` and `h > (k - 1)λ^{M+1}`, only finitely many tuples `(mₜ)` with all `mₜ > M` have `∑ₜ 2^{aₜ} λ^{mₜ} > h`. -/
theorem finite_tuples_of_lt_sum_two_pow {p : ℕ} (a : Fin p → ℕ) (M : ℕ) {h : ℝ}
    (hh : (((∑ t, 2 ^ a t : ℕ) : ℝ) - 1) * lam ^ (M + 1) < h) :
    {m : Fin p → ℕ | (∀ t, M < m t) ∧ h < ∑ t, (2 : ℝ) ^ a t * lam ^ m t}.Finite := by
  refine (finite_tuples_of_lt_weightedSum (fun t => 2 ^ a t) (fun _ => Nat.one_le_two_pow) M
    hh).subset ?_
  rintro m ⟨hm, hlt⟩
  exact ⟨hm, by push_cast; exact hlt⟩

/-- The pieces of the proof of Lemma 9.31.1: for a fixed `c`, at most one `n` has `λⁿ = c`. -/
theorem subsingleton_lam_pow_eq (c : ℝ) : {n : ℕ | lam ^ n = c}.Subsingleton :=
  fun a ha b hb => lam_pow_injective (show lam ^ a = lam ^ b from
    (ha : lam ^ a = c).trans (hb : lam ^ b = c).symm)

/-- Lemma 9.31.1 for any weights. Let `wₜ ≥ 1` be weights with sum `l`. Let `A` be a set of real numbers with only finitely many elements below each bound, and with `h > (l - 1)λ^{M+1}` for each `h ∈ A`. Then only finitely many `n` satisfy `h + λⁿ = ∑ₜ wₜ λ^{mₜ}` for some `h ∈ A` and some tuple `(mₜ)` with all `mₜ > M`. -/
theorem finite_coincidences_of_weights (w : ι → ℕ) (hw : ∀ t, 1 ≤ w t) (M : ℕ) {A : Set ℝ}
    (hA : ∀ b : ℝ, {h ∈ A | h < b}.Finite)
    (hAl : ∀ h ∈ A, (((∑ t, w t : ℕ) : ℝ) - 1) * lam ^ (M + 1) < h) :
    {n : ℕ | ∃ h ∈ A, ∃ m : ι → ℕ, (∀ t, M < m t) ∧
      h + lam ^ n = ∑ t, (w t : ℝ) * lam ^ m t}.Finite := by
  have hK : ∀ h ∈ A, ∃ K : ℕ, ∀ m : ι → ℕ, (∀ t, M < m t) →
      h < ∑ t, (w t : ℝ) * lam ^ m t → ∀ t, m t < K :=
    fun h hh => exists_bound_of_lt_weightedSum w hw M (hAl h hh)
  choose! K hK using hK
  refine ((hA (((∑ t, w t : ℕ) : ℝ) * lam ^ (M + 1))).biUnion fun h _ =>
    (Set.Finite.pi (t := fun _ : ι => Set.Iio (K h)) fun _ => Set.finite_Iio _).biUnion
      fun m _ => (subsingleton_lam_pow_eq (∑ t, (w t : ℝ) * lam ^ m t - h)).finite).subset ?_
  rintro n ⟨h, hA', m, hm, hn⟩
  have hlt : h < ∑ t, (w t : ℝ) * lam ^ m t := by linarith [lam_pow_pos n]
  have hhl : h < ((∑ t, w t : ℕ) : ℝ) * lam ^ (M + 1) :=
    hlt.trans_le (weightedSum_le w hm)
  refine Set.mem_biUnion (x := h) ⟨hA', hhl⟩ (Set.mem_biUnion (x := m)
    (Set.mem_univ_pi.2 fun t => hK h hA' m hm hlt t) ?_)
  show lam ^ n = ∑ t, (w t : ℝ) * lam ^ m t - h
  linarith

end Weighted

/-! ### Lemma 9.31.1 -/

/-- **Lemma 9.31.1 (finitely many coincidences).** Let `μ > λ^{M+1}` and `l ≥ 2`. Let `A` be a set of real numbers `h ≥ (l - 1)μ` with only finitely many elements below each bound. Let `l = 2^{a₁} + ⋯ + 2^{a_p}`. Then the set of integers `n > M` for which there are `h ∈ A` and integers `m₁, …, m_p > M` with `h + λⁿ = ∑ₜ 2^{aₜ} λ^{mₜ}` is finite. The handbook takes the binary digits `a₁ < ⋯ < a_p` of `l` and `M ≥ 1`. The proof needs neither, so the statement allows any `aₜ` with `l = ∑ₜ 2^{aₜ}` and any `M`. See `finite_coincidences_bitIndices` for the binary digits. -/
theorem finite_coincidences {p : ℕ} (a : Fin p → ℕ) {l : ℕ} (hl : 2 ≤ l)
    (hla : l = ∑ t, 2 ^ a t) (M : ℕ) {μ : ℝ} (hμ : lam ^ (M + 1) < μ) {A : Set ℝ}
    (hA : ∀ b : ℝ, {h ∈ A | h < b}.Finite) (hAl : ∀ h ∈ A, ((l : ℝ) - 1) * μ ≤ h) :
    {n : ℕ | M < n ∧ ∃ h ∈ A, ∃ m : Fin p → ℕ, (∀ t, M < m t) ∧
      h + lam ^ n = ∑ t, (2 : ℝ) ^ a t * lam ^ m t}.Finite := by
  refine (finite_coincidences_of_weights (fun t => 2 ^ a t) (fun _ => Nat.one_le_two_pow) M hA
    ?_).subset ?_
  · intro h hh
    show (((∑ t, 2 ^ a t : ℕ) : ℝ) - 1) * lam ^ (M + 1) < h
    rw [← hla]
    have h1 : (0 : ℝ) < (l : ℝ) - 1 := by
      have : (2 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have h2 := mul_lt_mul_of_pos_left hμ h1
    linarith [hAl h hh]
  · rintro n ⟨-, h, hh, m, hm, he⟩
    exact ⟨h, hh, m, hm, by push_cast; exact he⟩

/-- `l = ∑ₜ 2^{aₜ}` over the binary digits `aₜ` of `l`, as listed by `Nat.bitIndices`. -/
theorem eq_sum_two_pow_bitIndices (l : ℕ) :
    l = ∑ t : Fin l.bitIndices.length, 2 ^ l.bitIndices[(t : ℕ)] := by
  have h := List.ofFn_getElem_eq_map l.bitIndices (fun i => 2 ^ i)
  rw [← List.sum_ofFn, h, Nat.sum_map_two_pow_bitIndices]

/-- **Lemma 9.31.1 (finitely many coincidences)**, with the binary digits `a₁ < ⋯ < a_p` of `l` taken from `Nat.bitIndices`. -/
theorem finite_coincidences_bitIndices {l : ℕ} (hl : 2 ≤ l) (M : ℕ) {μ : ℝ}
    (hμ : lam ^ (M + 1) < μ) {A : Set ℝ} (hA : ∀ b : ℝ, {h ∈ A | h < b}.Finite)
    (hAl : ∀ h ∈ A, ((l : ℝ) - 1) * μ ≤ h) :
    {n : ℕ | M < n ∧ ∃ h ∈ A, ∃ m : Fin l.bitIndices.length → ℕ, (∀ t, M < m t) ∧
      h + lam ^ n = ∑ t : Fin l.bitIndices.length, (2 : ℝ) ^ l.bitIndices[(t : ℕ)] * lam ^ m t}.Finite :=
  finite_coincidences (fun t : Fin l.bitIndices.length => l.bitIndices[(t : ℕ)]) hl (eq_sum_two_pow_bitIndices l) M hμ hA
    hAl

/-- Exercise 2 of Section 9.31, second part (the set `E₁` in the proof of Theorem 9.31.2). Let `A` be a set of positive numbers with only finitely many elements below each bound. Then the set of `n > M` with `h + λⁿ = λᵐ` for some `h ∈ A` and `m > M` is finite. -/
theorem finite_coincidences_one (M : ℕ) {A : Set ℝ} (hA : ∀ b : ℝ, {h ∈ A | h < b}.Finite)
    (hpos : ∀ h ∈ A, 0 < h) :
    {n : ℕ | M < n ∧ ∃ h ∈ A, ∃ m : ℕ, M < m ∧ h + lam ^ n = lam ^ m}.Finite := by
  refine (finite_coincidences_of_weights (ι := Unit) (fun _ => 1) (fun _ => le_rfl) M hA
    ?_).subset ?_
  · intro h hh
    simpa using hpos h hh
  · rintro n ⟨-, h, hh, m, hm, he⟩
    exact ⟨h, hh, fun _ => m, fun _ => hm, by simpa using he⟩

/-- Exercise 2 of Section 9.31, first part: Lemma 9.31.1 fails for `l = 1` and `A = {0}`. Each `n > M` solves `0 + λⁿ = λ^{m₁}` with `m₁ = n`. -/
theorem infinite_coincidences_one_zero (M : ℕ) :
    {n : ℕ | M < n ∧ ∃ h ∈ ({0} : Set ℝ), ∃ m : Fin 1 → ℕ, (∀ t, M < m t) ∧
      h + lam ^ n = ∑ t, (2 : ℝ) ^ (0 : ℕ) * lam ^ m t}.Infinite := by
  refine (Set.Ioi_infinite M).mono ?_
  intro n hn
  exact ⟨hn, 0, rfl, fun _ => n, fun _ => hn, by simp⟩

/-! ### The steps of the proof of Theorem 9.31.2 that are about exponents -/

/-- Step 2 of the proof of Theorem 9.31.2. Let `j > i`, `μ > λ^{M+1}`, let `h ≥ (j + l - i)μ` and `s ≤ lλ^{M+1}`. Then `h - s > λ^{M+1}`. -/
theorem step_two_bound {i j l : ℕ} (hij : i < j) {M : ℕ} {μ h s : ℝ} (hμ : lam ^ (M + 1) < μ)
    (hh : ((j : ℝ) + l - i) * μ ≤ h) (hs : s ≤ l * lam ^ (M + 1)) : lam ^ (M + 1) < h - s := by
  have hji : (1 : ℝ) ≤ (j : ℝ) - i := by
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hμ0 : 0 < μ := (lam_pow_pos _).trans hμ
  have h1 : (l : ℝ) * lam ^ (M + 1) ≤ l * μ := mul_le_mul_of_nonneg_left hμ.le hl
  have h2 : μ ≤ ((j : ℝ) - i) * μ := by nlinarith
  nlinarith

/-- Step 2 of the proof of Theorem 9.31.2, second claim: if `dμ' < λ^{M+1}`, `j ≤ d` and `h' > λ^{M+1}`, then `Φ'(j, h') = h' - jμ' > 0`. -/
theorem step_two_phi_pos {d j M : ℕ} (hj : j ≤ d) {μ' h' : ℝ} (hμ' : 0 < μ')
    (hd : d * μ' < lam ^ (M + 1)) (hh' : lam ^ (M + 1) < h') : 0 < h' - j * μ' := by
  have : (j : ℝ) * μ' ≤ d * μ' := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hμ'.le
  linarith

/-- Step 3 of the proof of Theorem 9.31.2: the choice of `n_*`. For a finite set `E` of integers, the least integer `n_* > M` outside `E` exists and satisfies `n_* ≤ M + 1 + |E|`. -/
theorem exists_target_index (E : Finset ℕ) (M : ℕ) :
    ∃ n, M < n ∧ n ∉ E ∧ n ≤ M + 1 + E.card ∧ ∀ k, M < k → k < n → k ∈ E := by
  have hcard : E.card < (Finset.Ioc M (M + 1 + E.card)).card := by
    rw [Nat.card_Ioc]; omega
  obtain ⟨k₀, hk₀, hk₀E⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_Ioc] at hk₀
  have hex : ∃ k, M < k ∧ k ∉ E := ⟨k₀, hk₀.1, hk₀E⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    (Nat.find_min' hex ⟨hk₀.1, hk₀E⟩).trans hk₀.2, fun k hk hkn => ?_⟩
  have := Nat.find_min hex hkn
  by_contra hkE
  exact this ⟨hk, hkE⟩

/-- Step 4 of the proof of Theorem 9.31.2: deeper levels exist. For each `n_*` and `d`, every large `M'` has `M' ≥ n_*` and `2dλ^{M'+1} < λ^{n_*}`. -/
theorem exists_deeper_level (n d : ℕ) :
    ∃ K : ℕ, ∀ M', K ≤ M' → n ≤ M' ∧ 2 * d * lam ^ (M' + 1) < lam ^ n := by
  have h2 : (0 : ℝ) < 2 * d + 1 := by positivity
  obtain ⟨K, hK⟩ := exists_lam_pow_lt (div_pos (lam_pow_pos n) h2)
  refine ⟨max n K, fun M' hM' => ⟨le_of_max_le_left hM', ?_⟩⟩
  have h1 := hK (M' + 1) (Nat.le_succ_of_le (le_of_max_le_right hM'))
  rw [lt_div_iff₀ h2] at h1
  nlinarith [lam_pow_pos (M' + 1)]

/-- Step 4 of the proof of Theorem 9.31.2: the chain of inequalities. Let `n_* > M`, `d ≥ 1`, `i ≥ 1`, `μ' ∈ (λ^{M'+1}, 2λ^{M'+1})` and `2dλ^{M'+1} < λ^{n_*}`. Then `dμ' < λ^{M+1}`, and `Φ'(T) = -λ^{n_*} - (i - 1)μ' < -dμ' ≤ -μ'`. -/
theorem step_four_bound {M M' n d i : ℕ} (hn : M < n) (hd : 1 ≤ d) (hi : 1 ≤ i) {μ' : ℝ}
    (hμ1 : lam ^ (M' + 1) < μ') (hμ2 : μ' < 2 * lam ^ (M' + 1))
    (hM' : 2 * d * lam ^ (M' + 1) < lam ^ n) :
    d * μ' < lam ^ (M + 1) ∧ -lam ^ n - ((i : ℝ) - 1) * μ' < -(d * μ') ∧ -(d * μ') ≤ -μ' := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hμ0 : 0 < μ' := (lam_pow_pos _).trans hμ1
  have h1 : (d : ℝ) * μ' < d * (2 * lam ^ (M' + 1)) :=
    mul_lt_mul_of_pos_left hμ2 (by linarith)
  have h2 : lam ^ n ≤ lam ^ (M + 1) := lam_pow_le_lam_pow hn
  have h3 : (0 : ℝ) ≤ ((i : ℝ) - 1) * μ' := mul_nonneg (by linarith) hμ0.le
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith

/-! ### Exercise 1 of Section 9.31 -/

theorem sqrt_two_lt_ninety_nine_div_seventy : √2 < 99 / 70 := by
  nlinarith [sqrt_two_mul_self, Real.sqrt_nonneg 2]

/-- Exercise 1 of Section 9.31: `λ² = 3 - 2√2`. -/
theorem lam_pow_two : lam ^ 2 = 3 - 2 * √2 := by
  rw [lam_sq, lam]; ring

/-- Exercise 1 of Section 9.31: `λ³ = 5√2 - 7`. -/
theorem lam_pow_three : lam ^ 3 = 5 * √2 - 7 := by
  unfold lam; linear_combination (√2 - 3) * sqrt_two_mul_self

/-- Exercise 1 of Section 9.31: `λ⁴ = 17 - 12√2`. -/
theorem lam_pow_four : lam ^ 4 = 17 - 12 * √2 := by
  unfold lam; linear_combination (√2 ^ 2 - 4 * √2 + 8) * sqrt_two_mul_self

/-- Exercise 1 of Section 9.31: `λᵏ < 1/14` if and only if `k ≥ 3`. With `k = M' - 3`, this says that `λ^{M'-3} < 1/14` holds exactly for `M' ≥ 6`. -/
theorem lam_pow_lt_one_div_fourteen_iff (k : ℕ) : lam ^ k < 1 / 14 ↔ 3 ≤ k := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have h1 : lam ^ 2 ≤ lam ^ k := lam_pow_le_lam_pow (by omega)
    rw [lam_pow_two] at h1
    linarith [sqrt_two_lt_ninety_nine_div_seventy]
  · intro hk
    have h1 : lam ^ k ≤ lam ^ 3 := lam_pow_le_lam_pow hk
    rw [lam_pow_three] at h1
    linarith [sqrt_two_lt_ninety_nine_div_seventy]

end Singularity.T5TestTwoExponents

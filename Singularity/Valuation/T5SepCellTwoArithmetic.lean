/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.NumberTheory.Zsqrtd.ToReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.NumberTheory.Real.Irrational

/-!
# The arithmetic of Theorem 9.120.5 (the additive class on cell 2) for Target T5

This file is a step to Target T5 of the milestone S13 (issue #678). It formalizes the elementary part of Section 9.120 of the handbook (Volume 9): the arithmetic of the value group `Γ = ℤ + ℤ√2` of the data of Theorem 9.28.23, the split of the `t₁` side, and the counting steps of Lemmas 9.120.3 and 9.120.4 and of Theorem 9.120.5.

## The statement `SeparableCellTwo` and Theorem 9.120.5

The named statement `Singularity.T5TermSepHR.SeparableCellTwo` is (SEP) of Definition 9.24.17, part 5, of the handbook. It asks, for every prime `p`, every datum `(x, t₁, t₂)` of T5-R in cell 2 and every finite separable immediate extension `L` of `N₂ = h(F)`, for `t₁', t₂' ∈ L` with `L = h(k(x, t₁', t₂'))`.

Theorem 9.120.5 of the handbook (Theorem M of the section) is much narrower, in three ways.

1. It is stated only on the data of Theorem 9.28.23: `m = 2`, the value group `Γ = ℤ + ℤ√2`, the element `σ` with the exponents `-1 - ε^(j+1)` for the unit `ε = √2 - 1`, and the admissible `ζ_i` of the element `t₂`.
2. It treats only the Artin-Schreier defect steps `℘(θ) = g` over `N₂` whose class is that of an additive form `g = r₁t₁^p + r₂t₂^p` with `r₁, r₂ ∈ K₀`. It does not treat finite separable immediate extensions in general, and it does not treat towers of steps.
3. Its conclusion is HR in the form (b) of Theorem 9.28.27, or the stop of the peeling. It is not the conclusion of (SEP). The handbook says that Section 9.120 does not prove (SEP) on cell 2, and its open list keeps general cell 2 data and (SEP2-min) open.

So the Lean statement is strictly stronger than the paper result, and `SeparableCellTwo` stays research-open. This file proves the paper form of the elementary results of Section 9.120, which need no outside input (the status list of the section): Lemma 9.120.1, Lemma 9.120.2, part 1, the arithmetic cores of Lemma 9.120.3 (b), Lemma 9.120.4 and Step 3 of Theorem 9.120.5, Example 9.120.9, parts 1 to 3, and Remark 9.120.10. The parts of Theorem 9.120.5 that use the reduced odd part `R_H` (Definition 9.116.32) and Propositions 9.116.12 and 9.116.34 on Hahn series are not in Lean.

## Main definitions

* `toR2`: the embedding `ℤ√2 → ℝ`.
* `eps` and `epsR`: the unit `ε = √2 - 1` in `ℤ√2` and in `ℝ`.
* `expo`: the exponents `e_j = -1 - ε^(j+1)` of `σ`.
* `zeta` and `zetaG`: the numbers `ζ_{i+1} = (1 - ε^(2i))/2` of Example 9.120.9, in `ℝ` and in `ℤ√2`.

## Main results

* `natCast_pow_mul_eps_pow_eq_iff`, `pow_mul_epsR_pow_eq_iff`, `epsR_zpow_ne_pow`: Lemma 9.120.1, part 1.
* `toR2_eq_ratCast`, `toR2_ne_add_half_of_odd`: Lemma 9.120.1, part 2.
* `mem_two_mul_iff`, `two_mul_ne_intCast_of_odd`, `two_mul_ne_three`, `two_mul_ne_five`: Lemma 9.120.1, part 3.
* `eventually_const_of_tendsto_epsR_pow`: Lemma 9.120.1, part 4.
* `eps_sq`, `two_dvd_one_sub_eps_pow`: Lemma 9.120.1, part 5.
* `sub_wp_eq`: Lemma 9.120.2, part 1, in every commutative ring of characteristic `p`.
* `finite_solutions_of_ne_zero` and `finite_solutions`: the counting step of Lemma 9.120.3 (b) and Lemma 9.120.4, part 3. An equation `p^a ε^j = p^b ε^k + c` has finitely many solutions `(j, k)` if `c ≠ 0` or `a ≠ b`.
* `finite_setOf_add_expo_neg`: Step 3 of the proof of Theorem 9.120.5 in the case `v* = 0`.
* `zetaG_spec`, `strictMono_zeta`, `tendsto_zeta`, `add_expo_eq`, `two_dvd_zetaG_even`, `two_dvd_zetaG_odd_sub`: Example 9.120.9, parts 1 to 3.
* `two_mul_ne_nine`, `four_mem_two_mul`, `six_mem_two_mul`: Remark 9.120.10, parts 1 and 2.

## References

* Volume 9, Section 9.120 of the handbook (Lemma 9.120.1, Lemma 9.120.2, Lemma 9.120.3, Lemma 9.120.4, Theorem 9.120.5, Example 9.120.9, Remark 9.120.10).
* Volume 9, Definition 9.24.17 of the handbook (the statement (SEP)).
-/

open Filter Topology

namespace Singularity

namespace T5SepCellTwoArithmetic

/-! ### The ring `ℤ√2` and the unit `ε` -/

/-- The embedding `ℤ√2 → ℝ`, with `√2 ↦ √2`. -/
noncomputable def toR2 : ℤ√2 →+* ℝ :=
  Zsqrtd.toReal (by norm_num)

theorem toR2_mk (a b : ℤ) : toR2 ⟨a, b⟩ = a + b * √2 := by
  simp [toR2]

/-- The embedding `ℤ√2 → ℝ` is injective: `1` and `√2` are linearly independent over `ℚ`. -/
theorem toR2_injective : Function.Injective toR2 := by
  refine Zsqrtd.toReal_injective _ fun n h => ?_
  have h1 : n ≤ 1 := by nlinarith
  have h2 : -1 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- The norm of a power. -/
theorem norm_pow' {d : ℤ} (z : ℤ√d) : ∀ n : ℕ, (z ^ n).norm = z.norm ^ n
  | 0 => by simp [Zsqrtd.norm_one]
  | n + 1 => by rw [pow_succ, Zsqrtd.norm_mul, norm_pow' z n, pow_succ]

/-- The unit `ε = √2 - 1` of `ℤ√2`. -/
def eps : ℤ√2 :=
  ⟨-1, 1⟩

/-- The unit `ε = √2 - 1` as a real number. -/
noncomputable def epsR : ℝ :=
  √2 - 1

theorem norm_eps : eps.norm = -1 := by
  simp [Zsqrtd.norm_def, eps]

theorem toR2_eps : toR2 eps = epsR := by
  rw [eps, toR2_mk, epsR]
  push_cast
  ring

theorem sqrt_two_lt_two : √2 < 2 := by
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem epsR_pos : 0 < epsR := by
  have := Real.one_lt_sqrt_two
  rw [epsR]
  linarith

theorem epsR_lt_one : epsR < 1 := by
  have := sqrt_two_lt_two
  rw [epsR]
  linarith

theorem toR2_natCast_pow_mul_eps_pow (p a j : ℕ) :
    toR2 ((p : ℤ√2) ^ a * eps ^ j) = (p : ℝ) ^ a * epsR ^ j := by
  rw [map_mul, map_pow, map_pow, map_natCast, toR2_eps]

/-! ### Lemma 9.120.1, part 1: no power of `ε` is a power of `p` -/

/-- **Lemma 9.120.1, part 1, in `ℤ√2`.** For `p ≥ 2`, `p^a ε^j = p^b ε^k` only if `a = b` and `j = k`. The norm gives `a = b`, since `N(ε) = -1` and `N(p) = p²`. -/
theorem natCast_pow_mul_eps_pow_eq_iff {p : ℕ} (hp : 2 ≤ p) {a b j k : ℕ} :
    (p : ℤ√2) ^ a * eps ^ j = (p : ℤ√2) ^ b * eps ^ k ↔ a = b ∧ j = k := by
  constructor
  · intro h
    have hn := congrArg (fun z : ℤ√2 => |z.norm|) h
    simp only [Zsqrtd.norm_mul, norm_pow', Zsqrtd.norm_natCast, norm_eps, abs_mul, abs_pow,
      abs_neg, abs_one, one_pow, mul_one, Nat.abs_cast] at hn
    have hab : a = b := by
      have h' : (p * p) ^ a = (p * p) ^ b := by exact_mod_cast hn
      exact Nat.pow_right_injective (by nlinarith) h'
    subst hab
    have hr := congrArg toR2 h
    rw [toR2_natCast_pow_mul_eps_pow, toR2_natCast_pow_mul_eps_pow] at hr
    have hp0 : (p : ℝ) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show p ≠ 0 by omega))
    exact ⟨rfl, pow_right_injective₀ epsR_pos epsR_lt_one.ne (mul_left_cancel₀ hp0 hr)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **Lemma 9.120.1, part 1, in `ℝ`.** For `p ≥ 2`, `p^a ε^j = p^b ε^k` only if `a = b` and `j = k`. -/
theorem pow_mul_epsR_pow_eq_iff {p : ℕ} (hp : 2 ≤ p) {a b j k : ℕ} :
    (p : ℝ) ^ a * epsR ^ j = (p : ℝ) ^ b * epsR ^ k ↔ a = b ∧ j = k := by
  rw [← toR2_natCast_pow_mul_eps_pow, ← toR2_natCast_pow_mul_eps_pow, toR2_injective.eq_iff,
    natCast_pow_mul_eps_pow_eq_iff hp]

/-- **Lemma 9.120.1, part 1.** `ε^k ≠ p^n` for every `k ∈ ℤ` and every `n ≥ 1`. -/
theorem epsR_zpow_ne_pow {p : ℕ} (hp : 2 ≤ p) (k : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    epsR ^ k ≠ (p : ℝ) ^ n := by
  intro h
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast] at h
    have h2 : (p : ℝ) ^ 0 * epsR ^ j = (p : ℝ) ^ n * epsR ^ 0 := by
      rw [pow_zero, pow_zero, one_mul, mul_one, h]
    have := ((pow_mul_epsR_pow_eq_iff hp).1 h2).1
    omega
  · rw [zpow_neg, zpow_natCast] at h
    have hε : epsR ^ j ≠ 0 := pow_ne_zero _ epsR_pos.ne'
    have h2 : (p : ℝ) ^ 0 * epsR ^ 0 = (p : ℝ) ^ n * epsR ^ j := by
      rw [← h, inv_mul_cancel₀ hε, pow_zero, pow_zero, one_mul]
    have := ((pow_mul_epsR_pow_eq_iff hp).1 h2).1
    omega

/-! ### Lemma 9.120.1, parts 2 and 3: the rational points and the ideal `2Γ` -/

/-- **Lemma 9.120.1, part 2.** `Γ ∩ ℚ = ℤ`: if an element of `ℤ√2` is a rational number `q`, then its part at `√2` is `0`, and `q` is its integer part. -/
theorem toR2_eq_ratCast {z : ℤ√2} {q : ℚ} (h : toR2 z = q) : z.im = 0 ∧ (z.re : ℚ) = q := by
  obtain ⟨a, b⟩ := z
  rw [toR2_mk] at h
  have hb : b = 0 := by
    by_contra hb
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    apply irrational_sqrt_two.ne_rat ((q - a) / b)
    push_cast
    rw [eq_div_iff hb']
    linarith
  subst hb
  refine ⟨rfl, ?_⟩
  have h' : ((a : ℚ) : ℝ) = q := by push_cast at h ⊢; linarith
  show (a : ℚ) = q
  exact_mod_cast h'

/-- **Lemma 9.120.1, part 2.** For `α ∈ Γ` and an odd integer `c`, `α + c/2 ∉ Γ`. The cases `c = 1` and `c = p` with `p` odd are the two claims of the handbook. -/
theorem toR2_ne_add_half_of_odd {c : ℤ} (hc : Odd c) (z w : ℤ√2) :
    toR2 w ≠ toR2 z + c / 2 := by
  intro h
  have h2 : toR2 (2 * w) = toR2 (2 * z + c) := by
    rw [map_mul, map_add, map_mul, map_intCast, map_ofNat, h]
    ring
  have h3 := congrArg Zsqrtd.re (toR2_injective h2)
  simp only [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat, Zsqrtd.re_intCast]
    at h3
  obtain ⟨m, rfl⟩ := hc
  omega

/-- **Lemma 9.120.1, part 3, the criterion.** An element `u + v√2` lies in `2Γ` if and only if `u` and `v` are even. -/
theorem mem_two_mul_iff (w : ℤ√2) : (∃ z : ℤ√2, w = 2 * z) ↔ Even w.re ∧ Even w.im := by
  constructor
  · rintro ⟨z, rfl⟩
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
    exact ⟨⟨z.re, by ring⟩, ⟨z.im, by ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, b⟩, ?_⟩
    ext
    · simp only [Zsqrtd.re_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
      omega
    · simp only [Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat]
      omega

/-- **Lemma 9.120.1, part 3.** An odd integer does not lie in `2Γ`. -/
theorem two_mul_ne_intCast_of_odd {c : ℤ} (hc : Odd c) (z : ℤ√2) : 2 * z ≠ c := by
  intro h
  have h' := ((mem_two_mul_iff (c : ℤ√2)).1 ⟨z, h.symm⟩).1
  rw [Zsqrtd.re_intCast] at h'
  exact (Int.not_even_iff_odd.2 hc) h'

/-- **Lemma 9.120.1, part 3.** `3 ∉ 2Γ`. -/
theorem two_mul_ne_three (z : ℤ√2) : 2 * z ≠ 3 := by
  simpa using two_mul_ne_intCast_of_odd (c := 3) ⟨1, by norm_num⟩ z

/-- **Lemma 9.120.1, part 3.** `5 ∉ 2Γ`. -/
theorem two_mul_ne_five (z : ℤ√2) : 2 * z ≠ 5 := by
  simpa using two_mul_ne_intCast_of_odd (c := 5) ⟨2, by norm_num⟩ z

/-- **Remark 9.120.10, part 2.** `9 = 1 + 8 ∉ 2Γ`. -/
theorem two_mul_ne_nine (z : ℤ√2) : 2 * z ≠ 9 := by
  simpa using two_mul_ne_intCast_of_odd (c := 9) ⟨4, by norm_num⟩ z

/-- **Remark 9.120.10, part 1.** `4 = 2 + 2 ∈ 2Γ`. -/
theorem four_mem_two_mul : ∃ z : ℤ√2, (4 : ℤ√2) = 2 * z :=
  ⟨2, by norm_num⟩

/-- **Remark 9.120.10, part 1.** `6 = 2 + 4 ∈ 2Γ`. -/
theorem six_mem_two_mul : ∃ z : ℤ√2, (6 : ℤ√2) = 2 * z :=
  ⟨3, by norm_num⟩

/-! ### Lemma 9.120.1, part 4: convergent powers of `ε` -/

/-- **Lemma 9.120.1, part 4.** If `ε^(k_n)` converges to some `c > 0`, then the sequence `(k_n)` is eventually constant. -/
theorem eventually_const_of_tendsto_epsR_pow {k : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n => epsR ^ k n) atTop (𝓝 c)) : ∃ K N : ℕ, ∀ n ≥ N, k n = K := by
  have hlog : Real.log epsR ≠ 0 := (Real.log_neg epsR_pos epsR_lt_one).ne
  have h2 : Tendsto (fun n => (k n : ℝ)) atTop (𝓝 (Real.log c / Real.log epsR)) := by
    refine Tendsto.congr (fun n => ?_) ((h.log hc.ne').div_const (Real.log epsR))
    rw [Real.log_pow, mul_div_assoc, div_self hlog, mul_one]
  rw [Metric.tendsto_atTop] at h2
  obtain ⟨N, hN⟩ := h2 (1 / 2) (by norm_num)
  refine ⟨k N, N, fun n hn => ?_⟩
  have h3 := hN n hn
  have h4 := hN N le_rfl
  rw [Real.dist_eq, abs_lt] at h3 h4
  have h5 : ((k n : ℤ) : ℝ) - ((k N : ℤ) : ℝ) < 1 := by push_cast; linarith
  have h6 : -1 < ((k n : ℤ) : ℝ) - ((k N : ℤ) : ℝ) := by push_cast; linarith
  have h7 : (k n : ℤ) - k N < 1 := by exact_mod_cast h5
  have h8 : -1 < (k n : ℤ) - k N := by exact_mod_cast h6
  omega

/-! ### Lemma 9.120.1, part 5: `ε² ≡ 1` modulo `2Γ` -/

/-- `ε² = 3 - 2√2`. -/
theorem eps_sq : eps ^ 2 = (⟨3, -2⟩ : ℤ√2) := by
  ext <;> simp [eps, pow_two]

/-- `ε⁴ = 17 - 12√2`. -/
theorem eps_four : eps ^ 4 = (⟨17, -12⟩ : ℤ√2) := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, eps_sq]
  ext <;> simp [pow_two]

/-- **Lemma 9.120.1, part 5.** `1 - ε^(2k) ∈ 2Γ` for every `k ≥ 0`. -/
theorem two_dvd_one_sub_eps_pow (k : ℕ) : (2 : ℤ√2) ∣ 1 - eps ^ (2 * k) := by
  have h1 : (2 : ℤ√2) ∣ 1 - eps ^ 2 := ⟨(⟨-1, 1⟩ : ℤ√2), by rw [eps_sq]; ext <;> simp⟩
  have h2 := sub_dvd_pow_sub_pow (1 : ℤ√2) (eps ^ 2) k
  rw [one_pow, ← pow_mul] at h2
  exact h1.trans h2

/-- `1 - ε^(4k) ∈ 4Γ`, from `1 - ε⁴ = 4(-4 + 3√2)`. -/
theorem four_dvd_one_sub_eps_pow (k : ℕ) : (4 : ℤ√2) ∣ 1 - eps ^ (4 * k) := by
  have h1 : (4 : ℤ√2) ∣ 1 - eps ^ 4 := ⟨(⟨-4, 3⟩ : ℤ√2), by rw [eps_four]; ext <;> simp⟩
  have h2 := sub_dvd_pow_sub_pow (1 : ℤ√2) (eps ^ 4) k
  rw [one_pow, ← pow_mul] at h2
  exact h1.trans h2

/-- `1 - ε^(4k+2) - 2(1 + √2) ∈ 4Γ`. -/
theorem four_dvd_one_sub_eps_pow_sub (k : ℕ) :
    (4 : ℤ√2) ∣ 1 - eps ^ (4 * k + 2) - 2 * (⟨1, 1⟩ : ℤ√2) := by
  obtain ⟨w, hw⟩ := four_dvd_one_sub_eps_pow k
  have h4 : eps ^ (4 * k) = 1 - 4 * w := by linear_combination -hw
  have hnum : (1 : ℤ√2) - (⟨3, -2⟩ : ℤ√2) - 2 * (⟨1, 1⟩ : ℤ√2) = -4 := by ext <;> simp
  refine ⟨-1 + w * (⟨3, -2⟩ : ℤ√2), ?_⟩
  rw [pow_add, h4, eps_sq]
  linear_combination hnum

/-! ### Lemma 9.120.2, part 1: the split of the `t₁` side -/

/-- **Lemma 9.120.2, part 1.** Let `t₁ = σ^p - σ`, `a₁ = A^p + A'` and `D = a₁t₁ + r t₁^p`. Then `D - ℘(Aσ) = Uσ + V` with `U = A - a₁`, `Q = A' - r` and `V = Qσ^p + rσ^(p²)`. This holds in every commutative ring of characteristic `p`. -/
theorem sub_wp_eq {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (A A' r σ : R) :
    (A ^ p + A') * (σ ^ p - σ) + r * (σ ^ p - σ) ^ p - ((A * σ) ^ p - A * σ) =
      (A - (A ^ p + A')) * σ + ((A' - r) * σ ^ p + r * σ ^ (p ^ 2)) := by
  have h : (σ ^ p) ^ p = σ ^ (p ^ 2) := by rw [← pow_mul, sq]
  rw [sub_pow_char, mul_pow, h]
  ring

/-! ### The exponents `e_j` and the counting steps -/

/-- The exponents `e_j = -1 - ε^(j+1)` of the element `σ` of the data of Theorem 9.28.23. -/
noncomputable def expo (j : ℕ) : ℝ :=
  -1 - epsR ^ (j + 1)

theorem expo_zero : expo 0 = -√2 := by
  rw [expo, zero_add, pow_one, epsR]
  ring

/-- Each `e_j` lies in `Γ`. -/
theorem toR2_expo (j : ℕ) : toR2 (-1 - eps ^ (j + 1)) = expo j := by
  rw [map_sub, map_neg, map_one, map_pow, toR2_eps, expo]

/-- The exponents `e_j` increase strictly. -/
theorem strictMono_expo : StrictMono expo := fun i j hij => by
  have := pow_lt_pow_right_of_lt_one₀ epsR_pos epsR_lt_one (show i + 1 < j + 1 by omega)
  rw [expo, expo]
  linarith

/-- The exponents `e_j` tend to `-1`. -/
theorem tendsto_expo : Tendsto expo atTop (𝓝 (-1)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one epsR_pos.le epsR_lt_one).comp
    (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun j : ℕ => (-1 : ℝ) - epsR ^ (j + 1)) atTop (𝓝 (-1 - 0)) :=
    tendsto_const_nhds.sub h
  rw [sub_zero] at h2
  exact h2


/-- **The counting step of Lemma 9.120.3 (b) and Lemma 9.120.4, part 3, with `c ≠ 0`.** For `x, y > 0` and `c ≠ 0`, the equation `x ε^j = y ε^k + c` has only finitely many solutions `(j, k)`. For large `j` and `k` both sides differ by less than `|c|`, and for a fixed `j` or a fixed `k` the other index is unique. -/
theorem finite_solutions_of_ne_zero {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : c ≠ 0) :
    {jk : ℕ × ℕ | x * epsR ^ jk.1 = y * epsR ^ jk.2 + c}.Finite := by
  have hxy : 0 < x + y := by linarith
  have hδ : 0 < |c| / 2 / (x + y) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ epsR_lt_one
  have hsmall : ∀ n, N ≤ n → epsR ^ n < |c| / 2 / (x + y) := fun n hn =>
    lt_of_le_of_lt (pow_le_pow_of_le_one epsR_pos.le epsR_lt_one.le hn) hN
  have hxδ : x * (|c| / 2 / (x + y)) ≤ |c| / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hxy]
    nlinarith [mul_nonneg (abs_nonneg c) hy.le]
  have hyδ : y * (|c| / 2 / (x + y)) ≤ |c| / 2 := by
    rw [mul_div_assoc', div_le_iff₀ hxy]
    nlinarith [mul_nonneg (abs_nonneg c) hx.le]
  have hbound : ∀ jk : ℕ × ℕ, x * epsR ^ jk.1 = y * epsR ^ jk.2 + c → jk.1 < N ∨ jk.2 < N := by
    intro jk hjk
    by_contra hn
    simp only [not_or, not_lt] at hn
    have h1 : x * epsR ^ jk.1 < |c| / 2 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left (hsmall _ hn.1) hx) hxδ
    have h2 : y * epsR ^ jk.2 < |c| / 2 :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_left (hsmall _ hn.2) hy) hyδ
    have e1 : 0 < x * epsR ^ jk.1 := mul_pos hx (pow_pos epsR_pos _)
    have e2 : 0 < y * epsR ^ jk.2 := mul_pos hy (pow_pos epsR_pos _)
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [abs_of_neg hneg] at h1 h2
      linarith
    · rw [abs_of_pos hpos] at h1 h2
      linarith
  have hA : {jk : ℕ × ℕ | x * epsR ^ jk.1 = y * epsR ^ jk.2 + c ∧ jk.1 < N}.Finite := by
    apply Set.Finite.of_finite_image (f := Prod.fst)
    · exact (Set.finite_Iio N).subset (by rintro _ ⟨jk, hjk, rfl⟩; exact hjk.2)
    · rintro ⟨j, k⟩ hjk ⟨j', k'⟩ hjk' he
      simp only at he
      subst he
      have h1 : x * epsR ^ j = y * epsR ^ k + c := hjk.1
      have h2 : x * epsR ^ j = y * epsR ^ k' + c := hjk'.1
      have h3 : epsR ^ k = epsR ^ k' := mul_left_cancel₀ hy.ne' (by linarith)
      rw [pow_right_injective₀ epsR_pos epsR_lt_one.ne h3]
  have hB : {jk : ℕ × ℕ | x * epsR ^ jk.1 = y * epsR ^ jk.2 + c ∧ jk.2 < N}.Finite := by
    apply Set.Finite.of_finite_image (f := Prod.snd)
    · exact (Set.finite_Iio N).subset (by rintro _ ⟨jk, hjk, rfl⟩; exact hjk.2)
    · rintro ⟨j, k⟩ hjk ⟨j', k'⟩ hjk' he
      simp only at he
      subst he
      have h1 : x * epsR ^ j = y * epsR ^ k + c := hjk.1
      have h2 : x * epsR ^ j' = y * epsR ^ k + c := hjk'.1
      have h3 : epsR ^ j = epsR ^ j' := mul_left_cancel₀ hx.ne' (by linarith)
      rw [pow_right_injective₀ epsR_pos epsR_lt_one.ne h3]
  refine (hA.union hB).subset fun jk hjk => ?_
  rcases hbound jk hjk with h | h
  · exact Or.inl ⟨hjk, h⟩
  · exact Or.inr ⟨hjk, h⟩

/-- **The counting step of Lemma 9.120.3 (b) and Lemma 9.120.4, part 3.** For `p ≥ 2`, the equation `p^a ε^j = p^b ε^k + c` has only finitely many solutions `(j, k)` if `c ≠ 0` or `a ≠ b`. If `c = 0` and `a ≠ b` it has none, by Lemma 9.120.1, part 1. -/
theorem finite_solutions {p : ℕ} (hp : 2 ≤ p) {a b : ℕ} {c : ℝ} (h : c ≠ 0 ∨ a ≠ b) :
    {jk : ℕ × ℕ | (p : ℝ) ^ a * epsR ^ jk.1 = (p : ℝ) ^ b * epsR ^ jk.2 + c}.Finite := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  by_cases hc : c = 0
  · refine Set.finite_empty.subset fun jk hjk => ?_
    have h' : (p : ℝ) ^ a * epsR ^ jk.1 = (p : ℝ) ^ b * epsR ^ jk.2 + c := hjk
    rw [hc, add_zero] at h'
    exact (h.resolve_left (not_not.2 hc) ((pow_mul_epsR_pow_eq_iff hp).1 h').1).elim
  · exact finite_solutions_of_ne_zero (pow_pos hp0 a) (pow_pos hp0 b) hc

/-- **Step 3 of the proof of Theorem 9.120.5, the case `v* = 0`** (Exercise 8 of Section 9.120). If `b > 1`, then only finitely many `k` have `b + e_k < 0`: this means `ε^(k+1) > b - 1`. -/
theorem finite_setOf_add_expo_neg {b : ℝ} (hb : 1 < b) : {k : ℕ | b + expo k < 0}.Finite := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (sub_pos.2 hb) epsR_lt_one
  refine (Set.finite_Iio N).subset fun k hk => ?_
  have hk' : b + expo k < 0 := hk
  by_contra hkN
  have hle : N ≤ k + 1 := by
    simp only [Set.mem_Iio, not_lt] at hkN
    omega
  have := pow_le_pow_of_le_one epsR_pos.le epsR_lt_one.le hle
  rw [expo] at hk'
  linarith

/-! ### Example 9.120.9: the numbers `ζ_i` -/

/-- The number `ζ_{i+1} = (1 - ε^(2i))/2` of Example 9.120.9. The index is shifted by one: `zeta 0` is `ζ_1`. -/
noncomputable def zeta (i : ℕ) : ℝ :=
  (1 - epsR ^ (2 * i)) / 2

/-- The element `ζ_{i+1}` of `Γ`, with `2ζ_{i+1} = 1 - ε^(2i)` (Lemma 9.120.1, part 5). -/
noncomputable def zetaG (i : ℕ) : ℤ√2 :=
  Classical.choose (two_dvd_one_sub_eps_pow i)

theorem one_sub_eps_pow_eq (i : ℕ) : 1 - eps ^ (2 * i) = 2 * zetaG i :=
  Classical.choose_spec (two_dvd_one_sub_eps_pow i)

theorem two_mul_cancel {a b : ℤ√2} (h : 2 * a = 2 * b) : a = b := by
  apply toR2_injective
  have h' := congrArg toR2 h
  rw [map_mul, map_mul, map_ofNat] at h'
  linarith

/-- **Example 9.120.9, part 1.** Each `ζ_i` lies in `Γ`. -/
theorem zetaG_spec (i : ℕ) : toR2 (zetaG i) = zeta i := by
  have h := congrArg toR2 (one_sub_eps_pow_eq i)
  rw [map_sub, map_one, map_pow, toR2_eps, map_mul, map_ofNat] at h
  rw [zeta, h]
  ring

/-- **Example 9.120.9, part 1.** `ζ_1 = 0`. -/
theorem zeta_zero : zeta 0 = 0 := by
  simp [zeta]

/-- **Example 9.120.9, part 1.** The `ζ_i` increase strictly. -/
theorem strictMono_zeta : StrictMono zeta := fun i j hij => by
  have := pow_lt_pow_right_of_lt_one₀ epsR_pos epsR_lt_one (show 2 * i < 2 * j by omega)
  rw [zeta, zeta]
  linarith

/-- **Example 9.120.9, part 1.** The `ζ_i` tend to `1/2`. -/
theorem tendsto_zeta : Tendsto zeta atTop (𝓝 (1 / 2)) := by
  have h : Tendsto (fun i : ℕ => epsR ^ (2 * i)) atTop (𝓝 0) := by
    simp_rw [pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by nlinarith [epsR_pos, epsR_lt_one])
  have h2 : Tendsto (fun i : ℕ => ((1 : ℝ) - epsR ^ (2 * i)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub h).div_const 2
  rw [show ((1 : ℝ) - 0) / 2 = 1 / 2 by norm_num] at h2
  exact h2

/-- **Example 9.120.9, part 2.** With `b = 2α + 2`, `b + e_{2i-3} = 2(α + ζ_i)` for `i ≥ 2`. Here `i + 2` is the index of the handbook. -/
theorem add_expo_eq (α : ℝ) (i : ℕ) : (2 * α + 2) + expo (2 * i + 1) = 2 * (α + zeta (i + 1)) := by
  rw [expo, zeta]
  ring

/-- **Example 9.120.9, part 3.** `ζ_2 = -1 + √2`. -/
theorem zetaG_one : zetaG 1 = ⟨-1, 1⟩ := by
  apply two_mul_cancel
  rw [← one_sub_eps_pow_eq, mul_one, eps_sq]
  ext <;> simp

/-- **Example 9.120.9, part 3.** `ζ_3 = -8 + 6√2`. -/
theorem zetaG_two : zetaG 2 = ⟨-8, 6⟩ := by
  apply two_mul_cancel
  rw [← one_sub_eps_pow_eq, show 2 * 2 = 4 from rfl, eps_four]
  ext <;> simp

/-- **Example 9.120.9, part 3, odd index.** `ζ_i ∈ 2Γ` for odd `i = 2k + 1`. -/
theorem two_dvd_zetaG_even (k : ℕ) : (2 : ℤ√2) ∣ zetaG (2 * k) := by
  obtain ⟨w, hw⟩ := four_dvd_one_sub_eps_pow k
  refine ⟨w, two_mul_cancel ?_⟩
  rw [← one_sub_eps_pow_eq, show 2 * (2 * k) = 4 * k by ring, hw]
  ring

/-- **Example 9.120.9, part 3, even index.** `ζ_i ≡ 1 + √2` modulo `2Γ` for even `i = 2k + 2`. -/
theorem two_dvd_zetaG_odd_sub (k : ℕ) : (2 : ℤ√2) ∣ zetaG (2 * k + 1) - ⟨1, 1⟩ := by
  obtain ⟨w, hw⟩ := four_dvd_one_sub_eps_pow_sub k
  refine ⟨w, two_mul_cancel ?_⟩
  rw [mul_sub, ← one_sub_eps_pow_eq, show 2 * (2 * k + 1) = 4 * k + 2 by ring]
  linear_combination hw

end T5SepCellTwoArithmetic

end Singularity

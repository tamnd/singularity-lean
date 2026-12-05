/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TestTwoBlock
import Singularity.Valuation.T5TestTwoRemoval
import Mathlib.Combinatorics.Colex

/-!
# Target T5, Part T5-R: the generic point (Lemma 9.22.14 and Theorem 9.31.2)

This module is part of Target T5 (issue #678). It continues `Singularity.Valuation.T5TestTwoRemoval`
and proves the generic point lemma (Lemma 9.22.14 of the handbook) and the case `h = 0` of
Theorem 9.31.2 for finite expansions `c = ∑_{t ≤ d} E_t Ψ_M^t` in the tail `Ψ_M` of `Y`. Here each
`E_t` is a finite sum of terms of `H_Δ` with exponents at most `0`, and `k` has characteristic `2`.

## Main results

* `coeff_Psi_pow_two_pow`: `Ψ_M^{2ᵃ}` is the sum of the terms `u^{-2ᵃλᵐ}` with `m > M`.
  `Psi_pow_eq_prod`: `Ψ_M^t` is the product of the `Ψ_M^{2ᵇ}` over the binary digits `b` of `t`.
* `exists_tuple_of_coeff_ne_zero` and `coeff_prod_eq_one`: the coefficient of `Ψ_M^t` at `y` is `0`
  if no tuple `(m_b)` with `y = -∑ 2ᵇ λ^{m_b}` exists, and `1` if exactly one exists.
* `expVal k E d M` is the expansion `∑_{t ≤ d} E_t Ψ_M^t`. `coeff_expVal_eq` and
  `coeff_expVal_eq_zero` compute its coefficients from the tuples.
* **Lemma 9.22.14 (the generic point).** `not_mem_phi_of_minimizer`: let `(i, h₀)` minimize
  `h - tμ` over the terms `u^h Ψ_M^t` with `t ≥ 1`, with `μ > λ^{M+1}`. If `h₀ < 0` and `i` is odd
  or `h₀ ∉ 2Δ`, then the expansion is not in `φ(H_Δ)`.
* **Theorem 9.31.2, the case `h₀ = 0`.** `not_mem_phi_of_minimizer_zero`: the same holds if the
  minimum is at `h₀ = 0` with `i ≥ 3` odd.
* `eq_zero_of_reduced`: if all terms with `t ≥ 1` have `t` odd or `h ∉ 2Δ`, and the expansion lies
  in `φ(H_Δ)`, then `E_t = 0` for each `t ≥ 1`. The case `i = 1` is Lemma 9.22.15.
-/

namespace Singularity.T5TestTwoGeneric

open Set HahnSeries Pointwise
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn Singularity.T5TestTwoRemoval
  Singularity.T5TestTwoBlock

/-! ### Binary digits -/

/-- The binary digits of `t`: the set of `b` with `t = ∑_b 2ᵇ`. -/
def digits (t : ℕ) : Finset ℕ := t.bitIndices.toFinset

theorem sum_digits (t : ℕ) : ∑ b ∈ digits t, 2 ^ b = t := Finset.sum_toFinset_bitIndices_two_pow t

theorem digits_sum (S : Finset ℕ) : digits (∑ b ∈ S, 2 ^ b) = S :=
  Finset.toFinset_bitIndices_sum_two_pow S

theorem two_pow_le_of_mem_digits {t b : ℕ} (hb : b ∈ digits t) : 2 ^ b ≤ t := by
  conv_rhs => rw [← sum_digits t]
  exact Finset.single_le_sum (f := fun b => 2 ^ b) (fun _ _ => Nat.zero_le _) hb

theorem le_of_mem_digits {t b : ℕ} (hb : b ∈ digits t) : b ≤ t :=
  (Nat.lt_two_pow_self).le.trans (two_pow_le_of_mem_digits hb)

theorem digits_zero : digits 0 = ∅ := by
  simpa using digits_sum ∅

theorem sum_two_pow_even {S : Finset ℕ} (hS : 0 ∉ S) : Even (∑ b ∈ S, 2 ^ b) := by
  have : ∑ b ∈ S, 2 ^ b = 2 * ∑ b ∈ S, 2 ^ (b - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb0 : b ≠ 0 := fun h => hS (h ▸ hb)
    rw [← pow_succ']
    congr 1
    omega
  rw [this]
  exact even_two_mul _

theorem odd_iff_zero_mem_digits (t : ℕ) : Odd t ↔ 0 ∈ digits t := by
  by_cases h : 0 ∈ digits t
  · refine ⟨fun _ => h, fun _ => ?_⟩
    have h1 := Finset.add_sum_erase (digits t) (fun b => 2 ^ b) h
    rw [sum_digits, pow_zero] at h1
    have h2 := sum_two_pow_even (Finset.notMem_erase 0 (digits t))
    rw [← h1]
    exact h2.one_add
  · refine ⟨fun ho => absurd ?_ (Nat.not_even_iff_odd.2 ho), fun h' => absurd h' h⟩
    rw [← sum_digits t]
    exact sum_two_pow_even h

theorem sum_erase_zero_digits {i : ℕ} (hi : Odd i) : ∑ l ∈ (digits i).erase 0, 2 ^ l = i - 1 := by
  have h1 := Finset.add_sum_erase (digits i) (fun b => 2 ^ b) ((odd_iff_zero_mem_digits i).1 hi)
  rw [sum_digits, pow_zero] at h1
  omega

/-- A sum `∑_{l ∈ T} 2ˡ x_l` with `0 ∉ T` and all `x_l ∈ Γ₀` lies in `2Γ₀`. -/
theorem sum_two_pow_mem_two {T : Finset ℕ} (hT : 0 ∉ T) (x : ℕ → ℝ) (hx : ∀ l ∈ T, x l ∈ Gamma0) :
    ∑ l ∈ T, 2 ^ l * x l ∈ two Gamma0 := by
  refine mem_two.2 ⟨∑ l ∈ T, 2 ^ (l - 1) * x l,
    sum_mem fun l hl => gamma0_two_pow_mul_mem (hx l hl) _, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl0 : l ≠ 0 := fun h => hT (h ▸ hl)
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hl0)]

section Hahn

variable {k : Type*} [Field k]

/-! ### The powers of `Ψ_M` -/

open Classical in
theorem coeff_Psi_pow_two_pow [CharP k 2] (M a : ℕ) (g : ℝ) :
    (Psi k M ^ 2 ^ a).coeff g = if ∃ m, M < m ∧ g = -(2 ^ a * lam ^ m) then 1 else 0 := by
  induction a generalizing g with
  | zero =>
    simp only [pow_zero, pow_one, one_mul]
    by_cases h : g ∈ psiSupp M
    · rw [coeff_Psi_of_mem h, if_pos (mem_psiSupp.1 h)]
    · rw [coeff_Psi_of_not_mem h, if_neg (fun h' => h (mem_psiSupp.2 h'))]
  | succ a ih =>
    rw [pow_succ, pow_mul, coeff_sq, ih]
    have hiff : (∃ m, M < m ∧ g / 2 = -(2 ^ a * lam ^ m)) ↔
        ∃ m, M < m ∧ g = -(2 ^ (a + 1) * lam ^ m) := by
      constructor
      · rintro ⟨m, hm, h⟩
        exact ⟨m, hm, by rw [pow_succ]; linear_combination 2 * h⟩
      · rintro ⟨m, hm, h⟩
        exact ⟨m, hm, by rw [pow_succ] at h; linear_combination h / 2⟩
    by_cases h : ∃ m, M < m ∧ g / 2 = -(2 ^ a * lam ^ m)
    · rw [if_pos h, if_pos (hiff.1 h), one_pow]
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h')), zero_pow two_ne_zero]

theorem Psi_pow_eq_prod (M t : ℕ) : Psi k M ^ t = ∏ b ∈ digits t, Psi k M ^ 2 ^ b := by
  rw [Finset.prod_pow_eq_pow_sum, sum_digits]

/-- A tuple for the point `y` and the digits `S`: `y = -∑_{b ∈ S} 2ᵇ λ^{m_b}` with all `m_b > M`. -/
def IsTuple (M : ℕ) (S : Finset ℕ) (m : ℕ → ℕ) (y : ℝ) : Prop :=
  (∀ b ∈ S, M < m b) ∧ y = -∑ b ∈ S, 2 ^ b * lam ^ m b

theorem IsTuple.insert {M : ℕ} {S : Finset ℕ} {a : ℕ} (ha : a ∉ S) {m : ℕ → ℕ} {y : ℝ}
    (hm : IsTuple M S m y) {m1 : ℕ} (hm1 : M < m1) :
    IsTuple M (insert a S) (Function.update m a m1) (-(2 ^ a * lam ^ m1) + y) := by
  have hS : ∀ b ∈ S, Function.update m a m1 b = m b := fun b hb =>
    Function.update_of_ne (by rintro rfl; exact ha hb) _ _
  refine ⟨fun b hb => ?_, ?_⟩
  · rcases Finset.mem_insert.1 hb with rfl | hb
    · rw [Function.update_self]; exact hm1
    · rw [hS b hb]; exact hm.1 b hb
  · rw [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl fun b hb => by rw [hS b hb],
      hm.2]
    ring

theorem exists_tuple_of_coeff_ne_zero [CharP k 2] (M : ℕ) (S : Finset ℕ) (y : ℝ)
    (h : (∏ b ∈ S, Psi k M ^ 2 ^ b).coeff y ≠ 0) : ∃ m, IsTuple M S m y := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty =>
    rw [Finset.prod_empty, coeff_one] at h
    have hy : y = 0 := by
      by_contra hy
      exact h (if_neg hy)
    exact ⟨fun _ => M + 1, fun b hb => absurd hb (Finset.notMem_empty b), by simp [hy]⟩
  | insert a S ha ih =>
    rw [Finset.prod_insert ha] at h
    have hy : y ∈ (Psi k M ^ 2 ^ a * ∏ b ∈ S, Psi k M ^ 2 ^ b).support := h
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := support_mul_subset hy
    rw [mem_support, coeff_Psi_pow_two_pow] at hy1
    split_ifs at hy1 with h1
    · obtain ⟨m1, hm1, rfl⟩ := h1
      obtain ⟨m, hm⟩ := ih y2 hy2
      exact ⟨_, hm.insert ha hm1⟩
    · exact absurd rfl hy1

theorem coeff_prod_eq_zero [CharP k 2] (M : ℕ) (S : Finset ℕ) (y : ℝ)
    (h : ∀ m, ¬IsTuple M S m y) : (∏ b ∈ S, Psi k M ^ 2 ^ b).coeff y = 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_tuple_of_coeff_ne_zero M S y hne
  exact h m hm

theorem coeff_prod_eq_one [CharP k 2] (M : ℕ) (S : Finset ℕ) (y : ℝ) (m : ℕ → ℕ)
    (hm : IsTuple M S m y) (huniq : ∀ m', IsTuple M S m' y → ∀ b ∈ S, m' b = m b) :
    (∏ b ∈ S, Psi k M ^ 2 ^ b).coeff y = 1 := by
  classical
  induction S using Finset.induction_on generalizing y with
  | empty =>
    rw [Finset.prod_empty, coeff_one, if_pos]
    rw [hm.2]
    simp
  | insert a S ha ih =>
    have hS : ∀ (m' : ℕ → ℕ) (x : ℕ), ∀ b ∈ S, Function.update m' a x b = m' b := fun m' x b hb =>
      Function.update_of_ne (by rintro rfl; exact ha hb) _ _
    rw [Finset.prod_insert ha, coeff_mul]
    set y1 := -(2 ^ a * lam ^ m a) with hy1
    set y2 := -∑ b ∈ S, 2 ^ b * lam ^ m b with hy2
    have hy : y = y1 + y2 := by rw [hm.2, Finset.sum_insert ha]; ring
    have hmS : IsTuple M S m y2 := ⟨fun b hb => hm.1 b (Finset.mem_insert_of_mem hb), rfl⟩
    have hma : M < m a := hm.1 a (Finset.mem_insert_self a S)
    have huniqS : ∀ m', IsTuple M S m' y2 → ∀ b ∈ S, m' b = m b := by
      intro m' hm' b hb
      have hT := hm'.insert ha hma
      rw [← hy1, ← hy] at hT
      have := huniq _ hT b (Finset.mem_insert_of_mem hb)
      rwa [hS m' (m a) b hb] at this
    have h2 := ih y2 hmS huniqS
    have h1 : (Psi k M ^ 2 ^ a).coeff y1 = 1 := by
      rw [coeff_Psi_pow_two_pow,
        if_pos (⟨m a, hma, rfl⟩ : ∃ m', M < m' ∧ y1 = -(2 ^ a * lam ^ m'))]
    rw [Finset.sum_eq_single (y1, y2)]
    · rw [h1, h2, one_mul]
    · rintro ⟨z1, z2⟩ hz hne
      rw [Finset.mem_antidiagonal] at hz
      obtain ⟨hz1, hz2, hzs⟩ := hz
      exfalso
      apply hne
      rw [mem_support, coeff_Psi_pow_two_pow] at hz1
      split_ifs at hz1 with hh
      · obtain ⟨m1, hm1, rfl⟩ := hh
        obtain ⟨m', hm'⟩ := exists_tuple_of_coeff_ne_zero M S z2 hz2
        have hT := hm'.insert ha hm1
        rw [hzs] at hT
        have hu := huniq _ hT
        have ha1 : m1 = m a := by simpa using hu a (Finset.mem_insert_self a S)
        have hS' : ∀ b ∈ S, m' b = m b := fun b hb => by
          have := hu b (Finset.mem_insert_of_mem hb)
          rwa [hS m' m1 b hb] at this
        have hz2' : z2 = y2 := by
          rw [hm'.2, hy2, Finset.sum_congr rfl fun b hb => by rw [hS' b hb]]
        rw [ha1, hz2']
      · exact absurd rfl hz1
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_antidiagonal]
      exact ⟨by rw [mem_support, h1]; exact one_ne_zero, by rw [mem_support, h2]; exact one_ne_zero,
        hy.symm⟩

/-! ### Expansions in `Ψ_M` -/

variable (k) in
/-- The expansion `∑_{t ≤ d} E_t Ψ_M^t`. -/
noncomputable def expVal (E : ℕ → HahnSeries ℝ k) (d M : ℕ) : HahnSeries ℝ k :=
  ∑ t ∈ Finset.range (d + 1), E t * Psi k M ^ t

theorem coeff_mul_of_finite {f : HahnSeries ℝ k} (hf : f.support.Finite) (x : HahnSeries ℝ k)
    (g : ℝ) : (f * x).coeff g = ∑ h ∈ hf.toFinset, f.coeff h * x.coeff (g - h) := by
  have hfx : f = ∑ h ∈ hf.toFinset, single h (f.coeff h) := by
    ext g'
    rw [coeff_sum]
    simp only [coeff_single, Finset.sum_ite_eq, Set.Finite.mem_toFinset, mem_support]
    split_ifs with h
    · rfl
    · simpa using h
  conv_lhs => rw [hfx]
  rw [Finset.sum_mul, coeff_sum]
  exact Finset.sum_congr rfl fun h _ => coeff_single_mul

theorem coeff_expVal [CharP k 2] (E : ℕ → HahnSeries ℝ k) (hE : ∀ t, (E t).support.Finite)
    (d M : ℕ) (G : ℝ) :
    (expVal k E d M).coeff G = ∑ t ∈ Finset.range (d + 1), ∑ h ∈ (hE t).toFinset,
      (E t).coeff h * (∏ b ∈ digits t, Psi k M ^ 2 ^ b).coeff (G - h) := by
  rw [expVal, coeff_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_mul_of_finite (hE t), Psi_pow_eq_prod]

/-- If no term `u^h Ψ_M^t` of the expansion reaches the point `G`, its coefficient at `G` is `0`. -/
theorem coeff_expVal_eq_zero [CharP k 2] (E : ℕ → HahnSeries ℝ k)
    (hE : ∀ t, (E t).support.Finite) (d M : ℕ) (G : ℝ)
    (h : ∀ t ≤ d, ∀ h ∈ (E t).support, ∀ m, ¬IsTuple M (digits t) m (G - h)) :
    (expVal k E d M).coeff G = 0 := by
  rw [coeff_expVal E hE]
  refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun x hx => ?_
  rw [coeff_prod_eq_zero M (digits t) (G - x)
    (h t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)) x ((hE t).mem_toFinset.1 hx)), mul_zero]

/-- If exactly one term `u^{h₀} Ψ_M^i` of the expansion reaches the point `G`, and in only one way,
its coefficient at `G` is the coefficient of `E_i` at `h₀`. -/
theorem coeff_expVal_eq [CharP k 2] (E : ℕ → HahnSeries ℝ k) (hE : ∀ t, (E t).support.Finite)
    (d M : ℕ) (G : ℝ) {i : ℕ} {h0 : ℝ} (hi : i ≤ d) (m0 : ℕ → ℕ)
    (hm0 : IsTuple M (digits i) m0 (G - h0))
    (h : ∀ t ≤ d, ∀ h ∈ (E t).support, ∀ m, IsTuple M (digits t) m (G - h) →
      t = i ∧ h = h0 ∧ ∀ b ∈ digits t, m b = m0 b) :
    (expVal k E d M).coeff G = (E i).coeff h0 := by
  classical
  by_cases hs : h0 ∈ (E i).support
  · rw [coeff_expVal E hE, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single h0]
      · rw [coeff_prod_eq_one M (digits i) (G - h0) m0 hm0, mul_one]
        intro m' hm'
        exact (h i hi h0 hs m' hm').2.2
      · intro x hx hne
        rw [coeff_prod_eq_zero M (digits i) (G - x), mul_zero]
        intro m' hm'
        exact hne (h i hi x ((hE i).mem_toFinset.1 hx) m' hm').2.1
      · intro hnot
        exact absurd ((hE i).mem_toFinset.2 hs) hnot
    · intro t ht hne
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [coeff_prod_eq_zero M (digits t) (G - x), mul_zero]
      intro m' hm'
      exact hne (h t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)) x ((hE t).mem_toFinset.1 hx) m'
        hm').1
    · intro hnot
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hi)) hnot
  · rw [(mem_support _ _).not.1 hs |> not_not.1]
    refine coeff_expVal_eq_zero E hE d M G fun t ht x hx m hm => ?_
    obtain ⟨rfl, rfl, -⟩ := h t ht x hx m hm
    exact hs hx

/-! ### Common facts for the two regimes -/

theorem sum_tuple_le (S : Finset ℕ) (m : ℕ → ℕ) :
    ∑ b ∈ S, (2 : ℝ) ^ b * lam ^ m b ≤ ((∑ b ∈ S, 2 ^ b : ℕ) : ℝ) := by
  push_cast
  refine Finset.sum_le_sum fun b _ => ?_
  have h1 : lam ^ m b ≤ 1 := pow_le_one₀ lam_pos.le lam_lt_one.le
  have h2 : (0 : ℝ) ≤ 2 ^ b := by positivity
  nlinarith

theorem sum_tuple_le_mul (M : ℕ) (S : Finset ℕ) (m : ℕ → ℕ) (hm : ∀ b ∈ S, M < m b) :
    ∑ b ∈ S, (2 : ℝ) ^ b * lam ^ m b ≤ ((∑ b ∈ S, 2 ^ b : ℕ) : ℝ) * lam ^ (M + 1) := by
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun b hb => ?_
  exact mul_le_mul_of_nonneg_left (lam_pow_le_lam_pow (hm b hb)) (by positivity)

theorem sum_tuple_nonneg (S : Finset ℕ) (m : ℕ → ℕ) : 0 ≤ ∑ b ∈ S, (2 : ℝ) ^ b * lam ^ m b :=
  Finset.sum_nonneg fun b _ => mul_nonneg (by positivity) (lam_pow_pos _).le

theorem toR_tuple (N : ℕ) (S : Finset ℕ) (m : ℕ → ℕ) (e : ℕ → ℕ) :
    toR (∑ b ∈ S, ((N * 2 ^ e b : ℕ) : ℤ√2) * lamZ ^ m b) =
      N * ∑ b ∈ S, (2 : ℝ) ^ e b * lam ^ m b := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, map_natCast, toR_lamZ_pow]
  push_cast
  ring

theorem relIndex_pos {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) : 0 < Gamma0.relIndex Δ :=
  Nat.pos_of_ne_zero fun h => by simpa [h] using hΔ.2

theorem two_pow_mul_mem {Δ : AddSubgroup ℝ} {x : ℝ} (hx : x ∈ Δ) (j : ℕ) : (2 : ℝ) ^ j * x ∈ Δ := by
  have := Δ.nsmul_mem hx (2 ^ j)
  rwa [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this

/-- The finite set of all exponents of the `E_t` with `t ≤ d`. -/
noncomputable def allSupp (E : ℕ → HahnSeries ℝ k) (hE : ∀ t, (E t).support.Finite) (d : ℕ) :
    Finset ℝ :=
  (Finset.range (d + 1)).biUnion fun t => (hE t).toFinset

theorem mem_allSupp {E : ℕ → HahnSeries ℝ k} {hE : ∀ t, (E t).support.Finite} {d t : ℕ}
    (ht : t ≤ d) {h : ℝ} (hh : h ∈ (E t).support) : h ∈ allSupp E hE d :=
  Finset.mem_biUnion.2 ⟨t, Finset.mem_range.2 (Nat.lt_succ_of_le ht), (hE t).mem_toFinset.2 hh⟩

theorem abs_le_sum_allSupp {E : ℕ → HahnSeries ℝ k} {hE : ∀ t, (E t).support.Finite} {d t : ℕ}
    (ht : t ≤ d) {h : ℝ} (hh : h ∈ (E t).support) : |h| ≤ ∑ x ∈ allSupp E hE d, |x| :=
  Finset.single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) (mem_allSupp ht hh)

/-! ### Lemma 9.22.14: the generic point -/

/-- **Lemma 9.22.14 (the generic point).** Let `Δ` be of odd index and let `c = ∑_{t ≤ d} E_t Ψ_M^t`
with each `E_t` a finite sum of terms `u^h` with `h ∈ Δ`. Let `μ > λ^{M+1}` and let `(i, h₀)` with
`i ≥ 1` and `h₀` in the support of `E_i` minimize `h - tμ` over all such pairs with `t ≥ 1`. If
`h₀ < 0`, and `i` is odd or `h₀ ∉ 2Δ`, then `c ∉ φ(H_Δ)`. -/
theorem not_mem_phi_of_minimizer [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    (E : ℕ → HahnSeries ℝ k) (hE : ∀ t, (E t).support.Finite) (hEΔ : ∀ t, (E t).support ⊆ Δ)
    (d M : ℕ) {μ : ℝ} (hμ : lam ^ (M + 1) < μ) {i : ℕ} {h0 : ℝ} (hi1 : 1 ≤ i) (hid : i ≤ d)
    (hh0 : (E i).coeff h0 ≠ 0) (hneg : h0 < 0) (hodd : Odd i ∨ h0 ∉ two Δ)
    (hmin : ∀ t, 1 ≤ t → t ≤ d → ∀ h ∈ (E t).support, h0 - i * μ ≤ h - t * μ) :
    expVal k E d M ∉ phi '' (HD k Δ : Set (HahnSeries ℝ k)) := by
  classical
  set N := Gamma0.relIndex Δ with hNdef
  have hN : 0 < N := relIndex_pos hΔ
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hh0Δ : h0 ∈ Δ := hEΔ i hh0
  set H := allSupp E hE d with hH
  set B : ℝ := d + ∑ x ∈ H, |x| with hB
  obtain ⟨J0, hJ0⟩ := pow_unbounded_of_one_lt (B / |h0|) (by norm_num : (1 : ℝ) < 2)
  have habs0 : 0 < |h0| := abs_pos.2 hneg.ne
  rw [div_lt_iff₀ habs0] at hJ0
  have hη : ∀ (h : ℝ) (j : ℕ), ∃ z : ℤ√2, h ∈ Δ → toR z = N * (h - 2 ^ j * h0) := by
    intro h j
    by_cases hh : h ∈ Δ
    · obtain ⟨z, hz⟩ := mem_gamma0.1
        (IsOddIndex.natCast_mul_mem (Δ.sub_mem hh (two_pow_mul_mem hh0Δ j)))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose η hηE using hη
  set C : ℝ := ∑ x ∈ H, ∑ j ∈ Finset.range (J0 + 1), |conjR (η x j)| with hC
  have hCb : ∀ x ∈ H, ∀ j ≤ J0, |conjR (η x j)| ≤ C := by
    intro x hx j hj
    calc |conjR (η x j)| ≤ ∑ j ∈ Finset.range (J0 + 1), |conjR (η x j)| :=
          Finset.single_le_sum (f := fun j => |conjR (η x j)|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      _ ≤ C := Finset.single_le_sum (f := fun x => ∑ j ∈ Finset.range (J0 + 1), |conjR (η x j)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
  obtain ⟨R, hR⟩ := exists_block_bound N d J0 C
  set R1 := R + M + 1 with hR1
  set L := digits i with hL
  have hLd : ∀ l ∈ L, l ≤ d := fun l hl => (le_of_mem_digits hl).trans hid
  -- The two candidate exponent families.
  set n : ℕ → ℕ → ℕ := fun e l => 2 * (R1 * (l + 1)) + e with hn
  have hnR : ∀ e l, R ≤ n e l ∧ M < n e l := fun e l => by
    have : R1 ≤ R1 * (l + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos l)
    simp only [hn]
    omega
  have hngap : ∀ e, ∀ l ∈ L, ∀ l' ∈ L, l < l' → n e l + R ≤ n e l' := by
    intro e l _ l' _ hll
    have : R1 * (l + 1) + R1 ≤ R1 * (l' + 1) := by
      calc R1 * (l + 1) + R1 = R1 * (l + 2) := by ring
        _ ≤ R1 * (l' + 1) := Nat.mul_le_mul_left _ (by omega)
    simp only [hn]
    omega
  set T : ℕ → ℝ := fun e => ∑ l ∈ L, 2 ^ l * lam ^ n e l with hT
  -- The choice of `e`, so that `g = h₀ - T e` is not in `2Δ`.
  have hTdiff : Odd i → T 1 - T 0 ∉ two Δ := by
    intro hi
    have h0L : 0 ∈ L := (odd_iff_zero_mem_digits i).1 hi
    have hsplit : T 1 - T 0 = (lam ^ (n 0 0 + 1) - lam ^ n 0 0) +
        ∑ l ∈ L.erase 0, 2 ^ l * (lam ^ (n 1 l) - lam ^ n 0 l) := by
      simp only [hT, ← Finset.sum_sub_distrib]
      rw [← Finset.add_sum_erase L _ h0L]
      simp only [hn, pow_zero, one_mul, mul_sub]
    refine hΔ.not_mem_two_of_not_mem_two_gamma0 ?_ ?_
    · rw [hsplit]
      refine Gamma0.add_mem (Gamma0.sub_mem (lam_pow_mem_gamma0 _) (lam_pow_mem_gamma0 _))
        (sum_mem fun l _ => gamma0_two_pow_mul_mem
          (Gamma0.sub_mem (lam_pow_mem_gamma0 _) (lam_pow_mem_gamma0 _)) _)
    · intro hmem
      rw [hsplit] at hmem
      have h2 := sum_two_pow_mem_two (Finset.notMem_erase 0 L)
        (fun l => lam ^ (n 1 l) - lam ^ n 0 l)
        (fun l _ => Gamma0.sub_mem (lam_pow_mem_gamma0 _) (lam_pow_mem_gamma0 _))
      exact lam_pow_succ_sub_not_mem_two (n 0 0) (by simpa using (two Gamma0).sub_mem hmem h2)
  have hTeven : ¬Odd i → ∀ e, T e ∈ two Δ := by
    intro hi e
    have h0L : 0 ∉ L := fun h => hi ((odd_iff_zero_mem_digits i).2 h)
    exact two_mono hΔ.1 (sum_two_pow_mem_two h0L _ fun l _ => lam_pow_mem_gamma0 _)
  obtain ⟨e, he⟩ : ∃ e, h0 - T e ∉ two Δ := by
    by_cases h0e : h0 - T 0 ∈ two Δ
    · refine ⟨1, fun h1e => ?_⟩
      by_cases hi : Odd i
      · exact hTdiff hi (by simpa using (two Δ).sub_mem h0e h1e)
      · have : h0 ∈ two Δ := by simpa using (two Δ).add_mem h0e (hTeven hi 0)
        exact (hodd.resolve_left hi) this
    · exact ⟨0, h0e⟩
  set g := h0 - T e with hg
  have hTnn : 0 ≤ T e := sum_tuple_nonneg L (n e)
  have hgneg : g < 0 := by linarith
  -- The key claim: the only term reaching a point `2ʲ g` is `u^{h₀} Ψ_M^i` at `j = 0`.
  have hkey : ∀ (j : ℕ), ∀ t ≤ d, ∀ h ∈ (E t).support, ∀ m,
      IsTuple M (digits t) m (2 ^ j * g - h) →
      j = 0 ∧ t = i ∧ h = h0 ∧ ∀ b ∈ digits t, m b = n e b := by
    intro j t ht h hh m hm
    have hhΔ : h ∈ Δ := hEΔ t hh
    have hhB : |h| ≤ ∑ x ∈ H, |x| := abs_le_sum_allSupp ht hh
    have hsumS := sum_tuple_le (digits t) m
    rw [sum_digits] at hsumS
    have htd : (t : ℝ) ≤ d := by exact_mod_cast ht
    have hrelR : ∑ b ∈ digits t, (2 : ℝ) ^ b * lam ^ m b = h - 2 ^ j * g := by linarith [hm.2]
    -- A bound on `j`.
    have hjJ : j ≤ J0 := by
      by_contra hj
      push Not at hj
      have h2 : (2 : ℝ) ^ J0 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj.le
      have h3 : 2 ^ j * g ≤ 2 ^ j * h0 := by
        have : g ≤ h0 := by linarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h4 : 2 ^ j * h0 = -(2 ^ j * |h0|) := by rw [abs_of_neg hneg]; ring
      have h5 : B < 2 ^ j * |h0| := lt_of_lt_of_le hJ0 (mul_le_mul_of_nonneg_right h2 habs0.le)
      have h6 := neg_abs_le h
      linarith
    -- The relation in `ℤ√2`.
    have hrelZ : ∑ b ∈ digits t, ((N * 2 ^ b : ℕ) : ℤ√2) * lamZ ^ m b -
        ∑ l ∈ L, ((N * 2 ^ (l + j) : ℕ) : ℤ√2) * lamZ ^ n e l = η h j := by
      apply toR_injective
      rw [hηE h j hhΔ, map_sub, toR_tuple N (digits t) m (fun b => b),
        toR_tuple N L (n e) (fun l => l + j)]
      have : ∑ l ∈ L, (2 : ℝ) ^ (l + j) * lam ^ n e l = 2 ^ j * T e := by
        rw [hT, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, hrelR, hg]
      ring
    obtain ⟨J', hJ'S, hJ'sum, hJ'le, hJ'eq⟩ := hR L (n e) hLd (fun l _ => (hnR e l).1)
      (hngap e) (digits t) m j (η h j) hN (fun b hb => (le_of_mem_digits hb).trans ht) hjJ
      (hCb h (mem_allSupp ht hh) j hjJ) hrelZ
    rw [sum_digits, sum_digits] at hJ'le hJ'eq
    set σ := ∑ b ∈ J', 2 ^ b with hσ
    have hJ'R : ∑ b ∈ J', (2 : ℝ) ^ b * lam ^ m b = h - 2 ^ j * h0 := by
      have := congrArg toR hJ'sum
      rw [toR_tuple N J' m (fun b => b), hηE h j hhΔ] at this
      exact mul_left_cancel₀ hNR.ne' this
    have hJ'le' := sum_tuple_le_mul M J' m (fun b hb => hm.1 b (hJ'S hb))
    have hσt : (σ : ℝ) + 2 ^ j * i ≤ t := by exact_mod_cast hJ'le
    have hσ0 : (0 : ℝ) ≤ σ := Nat.cast_nonneg _
    have ht1 : 1 ≤ t := by
      have : 1 ≤ 2 ^ j * i := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have hmin' := hmin t ht1 ht h hh
    have hP : h0 - i * μ < 0 := by
      have : (0 : ℝ) < i * μ := mul_pos (by exact_mod_cast hi1) (lt_trans (lam_pow_pos _) hμ)
      linarith
    have hkeyineq : h0 - i * μ ≤ 2 ^ j * (h0 - i * μ) - σ * (μ - lam ^ (M + 1)) := by
      have h1 : h ≤ 2 ^ j * h0 + σ * lam ^ (M + 1) := by linarith
      have h2 : (σ + 2 ^ j * i) * μ ≤ t * μ :=
        mul_le_mul_of_nonneg_right hσt (lt_trans (lam_pow_pos _) hμ).le
      nlinarith
    have hσμ : 0 ≤ σ * (μ - lam ^ (M + 1)) := mul_nonneg hσ0 (by linarith)
    -- `j = 0`.
    have hj0 : j = 0 := by
      by_contra hj
      have h2 : (2 : ℝ) ≤ 2 ^ j := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (Nat.one_le_iff_ne_zero.2 hj)
      have : 2 ^ j * (h0 - i * μ) ≤ 2 * (h0 - i * μ) := mul_le_mul_of_nonpos_right h2 hP.le
      linarith
    subst hj0
    simp only [pow_zero, one_mul] at hkeyineq hσt hJ'R hJ'le hJ'eq
    have hσz : σ = 0 := by
      have : (σ : ℝ) * (μ - lam ^ (M + 1)) ≤ 0 := by linarith
      have hpos : 0 < μ - lam ^ (M + 1) := by linarith
      have : (σ : ℝ) ≤ 0 := by
        by_contra hc
        push Not at hc
        linarith [mul_pos hc hpos]
      exact_mod_cast le_antisymm this hσ0
    have hJ'e : J' = ∅ := by
      by_contra hne
      obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have : 2 ^ b ≤ σ := Finset.single_le_sum (f := fun b => 2 ^ b) (fun _ _ => Nat.zero_le _) hb
      have : 0 < 2 ^ b := pow_pos (by norm_num) b
      omega
    rw [hJ'e, Finset.sum_empty] at hJ'R
    have hhh : h = h0 := by linarith
    have hti : t = i := by
      have h1 : (i : ℝ) ≤ t := by rw [hσz] at hσt; simpa using hσt
      have h2 : (t : ℝ) * μ ≤ i * μ := by rw [hhh] at hmin'; linarith
      have h3 : (t : ℝ) ≤ i := le_of_mul_le_mul_right h2 (lt_trans (lam_pow_pos _) hμ)
      exact_mod_cast le_antisymm h3 h1
    refine ⟨rfl, hti, hhh, fun b hb => ?_⟩
    have heq : σ + i = t := by omega
    obtain ⟨l, hl, hbl, hml⟩ := hJ'eq heq b hb (by rw [hJ'e]; exact Finset.notMem_empty b)
    rw [hbl, add_zero] at hml ⊢
    exact hml
  -- The tuple of `u^{h₀} Ψ_M^i` at `g`.
  have htup : IsTuple M (digits i) (n e) (g - h0) := ⟨fun b _ => (hnR e b).2, by rw [hg, hT]; ring⟩
  refine not_mem_phi_HD_of_ray hgneg he ?_ fun j => ?_
  · rw [coeff_expVal_eq E hE d M g hid (n e) htup fun t ht h hh m hm => ?_]
    · exact hh0
    · have := hkey 0 t ht h hh m (by simpa using hm)
      exact this.2
  · refine coeff_expVal_eq_zero E hE d M _ fun t ht h hh m hm => ?_
    exact absurd (hkey (j + 1) t ht h hh m hm).1 (Nat.succ_ne_zero j)

/-! ### Theorem 9.31.2: the minimum at `h = 0` -/

/-- **Theorem 9.31.2, the case `h₀ = 0`.** Let `Δ` be of odd index and `c = ∑_{t ≤ d} E_t Ψ_M^t`
with each `E_t` a finite sum of terms `u^h` with `h ∈ Δ`, and `h ≤ 0` when `t ≥ 1`. Let `μ > 0` and
let `(i, 0)` minimize `h - tμ` over the pairs with `t ≥ 1`. If `i ≥ 3` is odd and `E_i` has a
nonzero coefficient at `0`, then `c ∉ φ(H_Δ)`. The point is `g = -λ^{n_*} - ∑_{l} 2ˡ λ^{n_l}`, over
the binary digits `l ≥ 1` of `i`, with `n_*` chosen once so that `-λ^{n_*}` is not an exponent of
any `E_t`. -/
theorem not_mem_phi_of_minimizer_zero [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    (E : ℕ → HahnSeries ℝ k) (hE : ∀ t, (E t).support.Finite) (hEΔ : ∀ t, (E t).support ⊆ Δ)
    (d M : ℕ) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi3 : 3 ≤ i) (hid : i ≤ d) (hodd : Odd i)
    (hh0 : (E i).coeff 0 ≠ 0) (hle : ∀ t, 1 ≤ t → t ≤ d → ∀ h ∈ (E t).support, h ≤ 0)
    (hmin : ∀ t, 1 ≤ t → t ≤ d → ∀ h ∈ (E t).support, -(i * μ) ≤ h - t * μ) :
    expVal k E d M ∉ phi '' (HD k Δ : Set (HahnSeries ℝ k)) := by
  classical
  set N := Gamma0.relIndex Δ with hNdef
  have hN : 0 < N := relIndex_pos hΔ
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  set H := allSupp E hE d with hH
  -- The choice of `n_*`.
  have hfin : {n : ℕ | -lam ^ n ∈ (H : Set ℝ)}.Finite :=
    Set.Finite.preimage (fun a _ b _ hab => lam_pow_injective (neg_inj.1 hab)) H.finite_toSet
  obtain ⟨ns, hns⟩ := (hfin.union (Set.finite_le_nat M)).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, Finset.mem_coe] at hns
  obtain ⟨hnsH, hnsM⟩ := hns
  have hlamΔ : lam ^ ns ∈ Δ := hΔ.1 (lam_pow_mem_gamma0 ns)
  set B : ℝ := d + ∑ x ∈ H, |x| with hB
  obtain ⟨J0, hJ0⟩ := pow_unbounded_of_one_lt (B / lam ^ ns) (by norm_num : (1 : ℝ) < 2)
  rw [div_lt_iff₀ (lam_pow_pos ns)] at hJ0
  have hη : ∀ (h : ℝ) (j : ℕ), ∃ z : ℤ√2, h ∈ Δ → toR z = N * (h + 2 ^ j * lam ^ ns) := by
    intro h j
    by_cases hh : h ∈ Δ
    · obtain ⟨z, hz⟩ := mem_gamma0.1
        (IsOddIndex.natCast_mul_mem (Δ.add_mem hh (two_pow_mul_mem hlamΔ j)))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h' => absurd h' hh⟩
  choose η hηE using hη
  set C : ℝ := ∑ x ∈ H, ∑ j ∈ Finset.range (J0 + 1), |conjR (η x j)| with hC
  have hCb : ∀ x ∈ H, ∀ j ≤ J0, |conjR (η x j)| ≤ C := by
    intro x hx j hj
    calc |conjR (η x j)| ≤ ∑ j ∈ Finset.range (J0 + 1), |conjR (η x j)| :=
          Finset.single_le_sum (f := fun j => |conjR (η x j)|) (fun _ _ => abs_nonneg _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
      _ ≤ C := Finset.single_le_sum (f := fun x => ∑ j ∈ Finset.range (J0 + 1), |conjR (η x j)|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx
  obtain ⟨R, hR⟩ := exists_block_bound N d J0 C
  set R1 := R + M + 1 with hR1
  have h0i : 0 ∈ digits i := (odd_iff_zero_mem_digits i).1 hodd
  set L := (digits i).erase 0 with hL
  have hLd : ∀ l ∈ L, l ≤ d := fun l hl => (le_of_mem_digits (Finset.mem_of_mem_erase hl)).trans hid
  have hLsum : ∑ l ∈ L, 2 ^ l = i - 1 := sum_erase_zero_digits hodd
  set n : ℕ → ℕ := fun l => 2 * (R1 * (l + 1)) with hn
  have hnR : ∀ l, R ≤ n l ∧ M < n l := fun l => by
    have : R1 ≤ R1 * (l + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos l)
    simp only [hn]
    omega
  have hngap : ∀ l ∈ L, ∀ l' ∈ L, l < l' → n l + R ≤ n l' := by
    intro l _ l' _ hll
    have : R1 * (l + 1) + R1 ≤ R1 * (l' + 1) := by
      calc R1 * (l + 1) + R1 = R1 * (l + 2) := by ring
        _ ≤ R1 * (l' + 1) := Nat.mul_le_mul_left _ (by omega)
    simp only [hn]
    omega
  set nt : ℕ → ℕ := fun b => if b = 0 then ns else n b with hnt
  set T : ℝ := ∑ l ∈ L, 2 ^ l * lam ^ n l with hT
  set g := -lam ^ ns - T with hg
  have hTnn : 0 ≤ T := sum_tuple_nonneg L n
  have hgneg : g < 0 := by have := lam_pow_pos ns; linarith
  have hg2 : g ∉ two Δ := by
    intro hmem
    have h2 : T ∈ two Δ := two_mono hΔ.1
      (sum_two_pow_mem_two (Finset.notMem_erase 0 _) _ fun l _ => lam_pow_mem_gamma0 _)
    exact hΔ.lam_pow_not_mem_two ns (by simpa [hg] using (two Δ).neg_mem ((two Δ).add_mem hmem h2))
  -- The key claim.
  have hkey : ∀ (j : ℕ), ∀ t ≤ d, ∀ h ∈ (E t).support, ∀ m,
      IsTuple M (digits t) m (2 ^ j * g - h) →
      j = 0 ∧ t = i ∧ h = 0 ∧ ∀ b ∈ digits t, m b = nt b := by
    intro j t ht h hh m hm
    have hhΔ : h ∈ Δ := hEΔ t hh
    have hhB : |h| ≤ ∑ x ∈ H, |x| := abs_le_sum_allSupp ht hh
    have hsumS := sum_tuple_le (digits t) m
    rw [sum_digits] at hsumS
    have htd : (t : ℝ) ≤ d := by exact_mod_cast ht
    have hrelR : ∑ b ∈ digits t, (2 : ℝ) ^ b * lam ^ m b = h - 2 ^ j * g := by linarith [hm.2]
    have hjJ : j ≤ J0 := by
      by_contra hj
      push Not at hj
      have h2 : (2 : ℝ) ^ J0 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj.le
      have h3 : 2 ^ j * g ≤ -(2 ^ j * lam ^ ns) := by
        have : g ≤ -lam ^ ns := by linarith
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) j]
      have h5 : B < 2 ^ j * lam ^ ns :=
        lt_of_lt_of_le hJ0 (mul_le_mul_of_nonneg_right h2 (lam_pow_pos ns).le)
      have h6 := neg_abs_le h
      linarith
    have hrelZ : ∑ b ∈ digits t, ((N * 2 ^ b : ℕ) : ℤ√2) * lamZ ^ m b -
        ∑ l ∈ L, ((N * 2 ^ (l + j) : ℕ) : ℤ√2) * lamZ ^ n l = η h j := by
      apply toR_injective
      rw [hηE h j hhΔ, map_sub, toR_tuple N (digits t) m (fun b => b),
        toR_tuple N L n (fun l => l + j)]
      have : ∑ l ∈ L, (2 : ℝ) ^ (l + j) * lam ^ n l = 2 ^ j * T := by
        rw [hT, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [this, hrelR, hg]
      ring
    obtain ⟨J', hJ'S, hJ'sum, hJ'le, hJ'eq⟩ := hR L n hLd (fun l _ => (hnR l).1)
      hngap (digits t) m j (η h j) hN (fun b hb => (le_of_mem_digits hb).trans ht) hjJ
      (hCb h (mem_allSupp ht hh) j hjJ) hrelZ
    rw [sum_digits, hLsum] at hJ'le hJ'eq
    set σ := ∑ b ∈ J', 2 ^ b with hσ
    have hJ'R : ∑ b ∈ J', (2 : ℝ) ^ b * lam ^ m b = h + 2 ^ j * lam ^ ns := by
      have := congrArg toR hJ'sum
      rw [toR_tuple N J' m (fun b => b), hηE h j hhΔ] at this
      exact mul_left_cancel₀ hNR.ne' this
    -- `1 ≤ t ≤ i`.
    have ht1 : 1 ≤ t := by
      have : 1 ≤ 2 ^ j * (i - 1) := Nat.one_le_iff_ne_zero.2 (by
        apply mul_ne_zero (by positivity); omega)
      omega
    have hti : t ≤ i := by
      have h1 := hmin t ht1 ht h hh
      have h2 := hle t ht1 ht h hh
      have h3 : (t : ℝ) * μ ≤ i * μ := by linarith
      exact_mod_cast le_of_mul_le_mul_right h3 hμ
    -- `j = 0`.
    have hj0 : j = 0 := by
      by_contra hj
      have : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_iff_ne_zero.2 hj)
      have : 2 * (i - 1) ≤ 2 ^ j * (i - 1) := Nat.mul_le_mul_right _ this
      omega
    subst hj0
    simp only [pow_zero, one_mul] at hJ'R hJ'le hJ'eq
    have hσ1 : σ ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hσ1 with hσz | hσo
    · -- `σ = 0` gives `h = -λ^{n_*}`, which is not an exponent.
      exfalso
      have hJ'e : J' = ∅ := by
        by_contra hne
        obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 hne
        have : 2 ^ b ≤ σ :=
          Finset.single_le_sum (f := fun b => 2 ^ b) (fun _ _ => Nat.zero_le _) hb
        have : 0 < 2 ^ b := pow_pos (by norm_num) b
        omega
      rw [hJ'e, Finset.sum_empty] at hJ'R
      exact hnsH (by rw [show -lam ^ ns = h by linarith]; exact mem_allSupp ht hh)
    · -- `σ = 1` gives `J' = {0}`, `t = i`, `h = 0` and the tuple `nt`.
      have hJ'e : J' = {0} := by
        have := digits_sum J'
        rw [← hσ, hσo] at this
        rw [← this]
        simpa using digits_sum {0}
      have htI : t = i := by omega
      have hh0' : h = 0 := by
        have h1 := hmin t ht1 ht h hh
        have h2 := hle t ht1 ht h hh
        rw [htI] at h1
        linarith
      rw [hJ'e, Finset.sum_singleton, pow_zero, one_mul, hh0', zero_add] at hJ'R
      have hm0 : m 0 = ns := lam_pow_injective hJ'R
      refine ⟨rfl, htI, hh0', fun b hb => ?_⟩
      by_cases hb0 : b = 0
      · rw [hb0, hm0]
        simp [hnt]
      · have heq : σ + (i - 1) = t := by omega
        obtain ⟨l, hl, hbl, hml⟩ := hJ'eq heq b hb (by rw [hJ'e, Finset.mem_singleton]; exact hb0)
        rw [add_zero] at hbl
        rw [hml, ← hbl]
        simp [hnt, hb0]
  have htup : IsTuple M (digits i) nt (g - 0) := by
    refine ⟨fun b _ => ?_, ?_⟩
    · by_cases hb0 : b = 0
      · simp [hnt, hb0, hnsM]
      · simp only [hnt, hb0, if_false]
        exact (hnR b).2
    · rw [sub_zero, hg, hT, ← Finset.add_sum_erase (digits i) _ h0i]
      simp only [hnt, if_true, pow_zero, one_mul]
      rw [neg_add, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [if_neg (Finset.ne_of_mem_erase hl)]
  refine not_mem_phi_HD_of_ray hgneg hg2 ?_ fun j => ?_
  · rw [coeff_expVal_eq E hE d M g hid nt htup fun t ht h hh m hm => ?_]
    · exact hh0
    · have := hkey 0 t ht h hh m (by simpa using hm)
      exact this.2
  · refine coeff_expVal_eq_zero E hE d M _ fun t ht h hh m hm => ?_
    exact absurd (hkey (j + 1) t ht h hh m hm).1 (Nat.succ_ne_zero j)

/-! ### Reduced expansions -/

/-- **Reduced expansions vanish.** Let `Δ` be of odd index and `c = ∑_{t ≤ d} E_t Ψ_M^t` with each
`E_t` a finite sum of terms `u^h` with `h ∈ Δ` and `h ≤ 0`. If each term with `t ≥ 1` has `t` odd or
`h ∉ 2Δ`, and `c ∈ φ(H_Δ)`, then `E_t = 0` for all `1 ≤ t ≤ d`. This combines Lemma 9.22.14,
Lemma 9.22.15 and Theorem 9.31.2, with `μ = 2λ^{M+1}`. -/
theorem eq_zero_of_reduced [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    (E : ℕ → HahnSeries ℝ k) (hE : ∀ t, (E t).support.Finite) (hEΔ : ∀ t, (E t).support ⊆ Δ)
    (hEle : ∀ t, ∀ h ∈ (E t).support, h ≤ 0) (d M : ℕ)
    (hred : ∀ t, 1 ≤ t → t ≤ d → ∀ h ∈ (E t).support, Odd t ∨ h ∉ two Δ)
    (hφ : expVal k E d M ∈ phi '' (HD k Δ : Set (HahnSeries ℝ k))) :
    ∀ t, 1 ≤ t → t ≤ d → E t = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨t0, ht01, ht0d, ht0⟩ := hne
  set μ : ℝ := 2 * lam ^ (M + 1) with hμdef
  have hμ : 0 < μ := by have := lam_pow_pos (M + 1); positivity
  have hμ' : lam ^ (M + 1) < μ := by have := lam_pow_pos (M + 1); linarith
  set P : Finset (ℕ × ℝ) := (Finset.Icc 1 d).biUnion fun t => (hE t).toFinset.image fun h => (t, h)
    with hP
  have hmemP : ∀ p : ℕ × ℝ, p ∈ P ↔ 1 ≤ p.1 ∧ p.1 ≤ d ∧ p.2 ∈ (E p.1).support := by
    rintro ⟨t, h⟩
    simp only [hP, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image, Set.Finite.mem_toFinset,
      Prod.mk.injEq]
    constructor
    · rintro ⟨t', ⟨h1, h2⟩, h', hh', rfl, rfl⟩
      exact ⟨h1, h2, hh'⟩
    · rintro ⟨h1, h2, hh⟩
      exact ⟨t, ⟨h1, h2⟩, h, hh, rfl, rfl⟩
  have hPne : P.Nonempty := by
    obtain ⟨h, hh⟩ : (E t0).support.Nonempty := by
      rw [Set.nonempty_iff_ne_empty, Ne, support_eq_empty_iff]
      exact ht0
    exact ⟨(t0, h), (hmemP _).2 ⟨ht01, ht0d, hh⟩⟩
  obtain ⟨⟨i, h0⟩, hp, hpmin⟩ := P.exists_min_image (fun p => p.2 - p.1 * μ) hPne
  obtain ⟨hi1, hid, hh0⟩ := (hmemP _).1 hp
  simp only at hi1 hid hh0
  have hmin : ∀ t, 1 ≤ t → t ≤ d → ∀ h ∈ (E t).support, h0 - i * μ ≤ h - t * μ :=
    fun t ht1 htd h hh => hpmin (t, h) ((hmemP _).2 ⟨ht1, htd, hh⟩)
  have hh0' : (E i).coeff h0 ≠ 0 := hh0
  rcases (hEle i h0 hh0).lt_or_eq with hneg | hzero
  · exact not_mem_phi_of_minimizer hΔ E hE hEΔ d M hμ' hi1 hid hh0' hneg (hred i hi1 hid h0 hh0)
      hmin hφ
  subst hzero
  have hodd : Odd i := (hred i hi1 hid 0 hh0).resolve_right fun h => h (two Δ).zero_mem
  rcases (show i = 1 ∨ 3 ≤ i by obtain ⟨r, hr⟩ := hodd; omega) with hi | hi3
  · -- The case `i = 1`: Lemma 9.22.15.
    subst hi
    have hEt : ∀ t, 2 ≤ t → t ≤ d → E t = 0 := by
      intro t ht2 htd
      rw [← support_eq_empty_iff, Set.eq_empty_iff_forall_notMem]
      intro h hh
      have h1 := hmin t (by omega) htd h hh
      have h2 := hEle t h hh
      have h3 : (1 : ℝ) * μ < t * μ :=
        mul_lt_mul_of_pos_right (by exact_mod_cast (show 1 < t by omega)) hμ
      push_cast at h1
      linarith
    have hE1 : E 1 = single 0 ((E 1).coeff 0) := by
      ext g
      rw [coeff_single]
      split_ifs with hg
      · rw [hg]
      · by_contra hne
        have h1 := hmin 1 le_rfl hid g hne
        have h2 := hEle 1 g hne
        push_cast at h1
        exact hg (le_antisymm h2 (by linarith))
    have hval : expVal k E d M = (E 1).coeff 0 • Psi k M + E 0 + 0 := by
      rw [expVal, Finset.sum_eq_add_of_mem 0 1 (Finset.mem_range.2 (by omega))
        (Finset.mem_range.2 (by omega)) zero_ne_one]
      · rw [pow_zero, mul_one, pow_one, hE1, single_zero_mul_eq_smul, add_zero, add_comm]
        congr 1
        rw [coeff_single_same]
      · intro t ht hne
        rw [hEt t (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)), zero_mul]
    rw [hval] at hφ
    exact not_mem_phi_HD_of_psi hΔ M hh0' (hE 0) (hEΔ 0) (by simp) hφ
  · exact not_mem_phi_of_minimizer_zero hΔ E hE hEΔ d M hμ hi3 hid hodd hh0'
      (fun t _ _ h hh => hEle t h hh) (fun t ht1 htd h hh => by simpa using hmin t ht1 htd h hh) hφ

end Hahn

end Singularity.T5TestTwoGeneric

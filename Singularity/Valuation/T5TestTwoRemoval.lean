/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T5TestTwoHahn

/-!
# Target T5, Part T5-R: toward the removal lemma for Test 2

This module is part of Target T5 (issue #678). It continues `Singularity.Valuation.T5TestTwoHahn`
and works on the open statement `RemovalLemmaPoly` (Corollary 9.31.3 of the handbook). The
Artin-Schreier map is `φ(x) = x² + x` on `H_Δ = k((u^Δ))`, with `k` of characteristic `2`.

## Main results

* **The ray criterion** (Proposition 9.22.7, part 4, the direction that the handbook uses in
  Lemma 9.22.14 and Lemma 9.22.15). `coeff_eq_zero_of_ray`: if `φ(y)` has coefficient `0` at each
  point `2ʲg` with `j ≥ 1` and `g < 0`, then `y` has coefficient `0` at `g`.
  `not_mem_phi_HD_of_ray`: if `g < 0`, `g ∉ 2Δ`, `c` has a nonzero coefficient at `g` and the
  coefficient `0` at each `2ʲg` with `j ≥ 1`, then `c ∉ φ(H_Δ)`. This is the form `S_g(c) ≠ 0` of
  the handbook with only one nonzero term.
* **Lemma 9.22.8 (finite negative parts), the consequence.** `finite_negSupport_of_phi`: for `Δ`
  of odd index, if `φ(y)` has finitely many support points below `0`, so has `y`.
  `mem_phi_BD_add_valRing_of_finite`: if `c ∈ B_Δ ∩ φ(H_Δ)` has a finite negative part, then
  `c ∈ φ(B_Δ) + O_{B_Δ}`.
* **Lemma 9.22.15 (two cases with no generic point).** `Psi k M` is the tail
  `Ψ_M = ∑_{m > M} u^{-λᵐ}` of `Y`. `not_mem_phi_HD_of_psi` (part 2): if `c = αΨ_M + f + o` with
  `α ≠ 0`, `f` a finite sum of terms of `H_Δ` and `ν(o) ≥ 0`, then `c ∉ φ(H_Δ)`.
  `mem_phi_BD_add_valRing_of_psi` (parts 1 and 2): if such a `c` lies in `B_Δ ∩ φ(H_Δ)`, then
  `α = 0` and `c ∈ φ(B_Δ) + O_{B_Δ}`. This is case (a) of the reduction loop of Section 9.23.
* **The reduction of Corollary 9.31.3 to finite negative parts.** `NegPartReduction Δ` says that
  each `c ∈ K_Δ[Y] ∩ φ(H_Δ)` becomes an element with a finite negative part after the subtraction of
  some `φ(b)` with `b ∈ B_Δ`. `removalLemmaPoly_of_negPartReduction` proves `RemovalLemmaPoly`
  from it, and `removalLemmaStatement_of_negPartReduction` proves `RemovalLemmaStatement`
  (Theorem 9.31.6 for all `Δ` of odd index).

`NegPartReduction` is what the reduction loop of Section 9.23 and Theorem 9.31.2 give in the
handbook. It is not proved here. `Singularity.Valuation.T5TestTwoReduction` proves it.
-/

namespace Singularity.T5TestTwoRemoval

open Set HahnSeries Pointwise
open Singularity.T5TestTwoExponents Singularity.T5TestTwoHahn

section Hahn

variable {k : Type*} [Field k]

/-! ### Elements with finite support and with no negative support -/

/-- An element of `H_Δ` with finite support lies in `K_Δ`. -/
theorem mem_KD_of_finite {Δ : AddSubgroup ℝ} {x : HahnSeries ℝ k} (hfin : x.support.Finite)
    (hΔ : x.support ⊆ Δ) : x ∈ KD k Δ := by
  have hx : x = ∑ g ∈ hfin.toFinset, single g (x.coeff g) := by
    ext g
    rw [coeff_sum]
    simp only [coeff_single, Finset.sum_ite_eq, Set.Finite.mem_toFinset, mem_support]
    split_ifs with h
    · rfl
    · simpa using h
  rw [hx]
  exact sum_mem fun g hg => single_mem_KD (hΔ (hfin.mem_toFinset.1 hg)) _

/-- If all coefficients below `0` vanish, then `ν(x) ≥ 0`. -/
theorem orderTop_nonneg_of_coeff {x : HahnSeries ℝ k} (h : ∀ g < 0, x.coeff g = 0) :
    0 ≤ x.orderTop := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← order_eq_orderTop_of_ne_zero hx]
  exact_mod_cast not_lt.1 fun hlt => hx (coeff_order_eq_zero.1 (h _ hlt))

/-! ### The ray criterion (Proposition 9.22.7, part 4) -/

/-- Along the ray `2ʲg`, if `φ(y)` vanishes at each `2ʲ⁺¹g`, then the coefficients of `y` are the
iterated squares `y_{2ʲg} = (y_g)^{2ʲ}`. -/
theorem coeff_two_pow_mul_of_ray [CharP k 2] (y : HahnSeries ℝ k) {g : ℝ}
    (h : ∀ j : ℕ, (phi y).coeff (2 ^ (j + 1) * g) = 0) (j : ℕ) :
    y.coeff (2 ^ j * g) = y.coeff g ^ (2 ^ j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h j
    rw [coeff_phi, show (2 : ℝ) ^ (j + 1) * g / 2 = 2 ^ j * g by ring, ih] at h1
    rw [show y.coeff g ^ 2 ^ (j + 1) = (y.coeff g ^ 2 ^ j) ^ 2 by rw [← pow_mul, ← pow_succ]]
    linear_combination h1 - (y.coeff g ^ 2 ^ j) ^ 2 * CharTwo.two_eq_zero (R := k)

/-- **The ray criterion, for `y`.** Let `g < 0`. If `φ(y)` has the coefficient `0` at each point
`2ʲg` with `j ≥ 1`, then `y` has the coefficient `0` at `g`. Otherwise `y_{2ʲg} = (y_g)^{2ʲ}` would
be nonzero for all `j`, and the support of `y` would not be bounded below. -/
theorem coeff_eq_zero_of_ray [CharP k 2] (y : HahnSeries ℝ k) {g : ℝ} (hg : g < 0)
    (h : ∀ j : ℕ, (phi y).coeff (2 ^ (j + 1) * g) = 0) : y.coeff g = 0 := by
  by_contra hne
  obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.2 hg) (-y.order)
  rw [nsmul_eq_mul] at hn
  have hle : y.order ≤ 2 ^ n * g := by
    apply order_le_of_coeff_ne_zero
    rw [coeff_two_pow_mul_of_ray y h n]
    exact pow_ne_zero _ hne
  have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast n.lt_two_pow_self.le
  nlinarith

/-- **The ray criterion, for `φ(y)`.** Let `y ∈ H_Δ`, `g < 0` and `g ∉ 2Δ`. If `φ(y)` has the
coefficient `0` at each point `2ʲg` with `j ≥ 1`, then it also has the coefficient `0` at `g`. -/
theorem coeff_phi_eq_zero_of_ray [CharP k 2] {Δ : AddSubgroup ℝ} {y : HahnSeries ℝ k}
    (hy : y ∈ HD k Δ) {g : ℝ} (hg : g < 0) (hg2 : g ∉ two Δ)
    (h : ∀ j : ℕ, (phi y).coeff (2 ^ (j + 1) * g) = 0) : (phi y).coeff g = 0 := by
  have hhalf : y.coeff (g / 2) = 0 := by
    by_contra hne
    exact hg2 (mem_two.2 ⟨g / 2, mem_HD.1 hy hne, by ring⟩)
  rw [coeff_phi, coeff_eq_zero_of_ray y hg h, hhalf]
  simp

/-- **Proposition 9.22.7, part 4, the direction used in Lemmas 9.22.14 and 9.22.15.** Let `g < 0`
with `g ∉ 2Δ`. If `c` has a nonzero coefficient at `g` and the coefficient `0` at each point `2ʲg`
with `j ≥ 1`, then `c ∉ φ(H_Δ)`. -/
theorem not_mem_phi_HD_of_ray [CharP k 2] {Δ : AddSubgroup ℝ} {c : HahnSeries ℝ k} {g : ℝ}
    (hg : g < 0) (hg2 : g ∉ two Δ) (hc : c.coeff g ≠ 0)
    (h : ∀ j : ℕ, c.coeff (2 ^ (j + 1) * g) = 0) :
    c ∉ phi '' (HD k Δ : Set (HahnSeries ℝ k)) := by
  rintro ⟨y, hy, rfl⟩
  exact hc (coeff_phi_eq_zero_of_ray hy hg hg2 h)

/-! ### Lemma 9.22.8: finite negative parts -/

/-- **Lemma 9.22.8, the key step.** For `Δ` of odd index and `y ∈ H_Δ`, if `φ(y)` has finitely many
support points below `0`, then so has `y`. Each negative support point `g` of `y` has the form
`s/2ʲ` with `s` a negative support point of `φ(y)` and `j ≥ 1`, by the ray criterion, and for each
`s` only finitely many `j` occur, by Lemma 9.21.5, part 3. -/
theorem finite_negSupport_of_phi [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    {y : HahnSeries ℝ k} (hy : y ∈ HD k Δ) (hf : ((phi y).support ∩ Iio 0).Finite) :
    (y.support ∩ Iio 0).Finite := by
  have hsub : y.support ∩ Iio 0 ⊆ ⋃ s ∈ (phi y).support ∩ Iio 0,
      (fun j : ℕ => s / 2 ^ j) '' {j : ℕ | ∃ h ∈ Δ, s = 2 ^ j * h} := by
    rintro g ⟨hgs, hg0⟩
    have hg0' : g < 0 := hg0
    obtain ⟨j, hj⟩ : ∃ j : ℕ, (phi y).coeff (2 ^ (j + 1) * g) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hgs (coeff_eq_zero_of_ray y hg0' hcon)
    refine Set.mem_iUnion₂.2 ⟨2 ^ (j + 1) * g, ⟨hj, ?_⟩, j + 1, ⟨g, mem_HD.1 hy hgs, rfl⟩, ?_⟩
    · show 2 ^ (j + 1) * g < 0
      exact mul_neg_of_pos_of_neg (by positivity) hg0'
    · exact mul_div_cancel_left₀ g (pow_ne_zero _ two_ne_zero)
  refine Set.Finite.subset (hf.biUnion fun s hs => ?_) hsub
  exact (hΔ.finite_two_pow_dvd (mem_HD.1 (phi_mem hy) hs.1) (ne_of_lt hs.2)).image _

/-- **Lemma 9.22.8, the consequence.** Let `Δ` be of odd index. If `c ∈ B_Δ` has finitely many
support points below `0` and `c ∈ φ(H_Δ)`, then `c ∈ φ(B_Δ) + O_{B_Δ}`. With `φ(y) = c`, the
negative part `yneg` of `y` is a finite sum of terms of `H_Δ`, so it lies in `K_Δ`, and
`c - φ(yneg) = φ(y - yneg)` has value at least `0`. -/
theorem mem_phi_BD_add_valRing_of_finite [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    {c : HahnSeries ℝ k} (hcB : c ∈ BD k Δ) (hc : (c.support ∩ Iio 0).Finite)
    (hcφ : c ∈ phi '' (HD k Δ : Set (HahnSeries ℝ k))) :
    c ∈ phi '' (BD k Δ : Set (HahnSeries ℝ k)) + valRing (BD k Δ) := by
  obtain ⟨y, hy, rfl⟩ := hcφ
  have hfin := finite_negSupport_of_phi hΔ hy hc
  set yneg : HahnSeries ℝ k := truncLT (0 : ℝ) y with hyneg
  have hsupp : yneg.support ⊆ y.support ∩ Iio 0 := by
    intro g hg
    rw [mem_support, hyneg, HahnSeries.coeff_truncLT] at hg
    split_ifs at hg with h0
    · exact ⟨hg, h0⟩
    · exact absurd rfl hg
  have hyK : yneg ∈ KD k Δ :=
    mem_KD_of_finite (hfin.subset hsupp) fun g hg => mem_HD.1 hy (hsupp hg).1
  have hyB : yneg ∈ BD k Δ := KD_le_BD Δ hyK
  have hz : ∀ g < 0, (y - yneg).coeff g = 0 := by
    intro g hg
    rw [coeff_sub, hyneg, coeff_truncLT_of_lt hg, sub_self]
  have hφz : ∀ g < 0, (phi (y - yneg)).coeff g = 0 := by
    intro g hg
    rw [coeff_phi, hz g hg, hz (g / 2) (by linarith)]
    simp
  refine ⟨phi yneg, ⟨yneg, hyB, rfl⟩, phi y - phi yneg, ⟨sub_mem hcB (phi_mem hyB), ?_⟩, ?_⟩
  · rw [← phi_sub]
    exact orderTop_nonneg_of_coeff hφz
  · show phi yneg + (phi y - phi yneg) = phi y
    ring

/-! ### The tails `Ψ_M` and Lemma 9.22.15 -/

/-- The support `{-λᵐ : m > M}` of the tail `Ψ_M`. -/
def psiSupp (M : ℕ) : Set ℝ := Set.range fun n : ℕ => -lam ^ (n + M + 1)

theorem psiSupp_subset_ySupp (M : ℕ) : psiSupp M ⊆ ySupp := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n + M, rfl⟩

theorem mem_psiSupp {M : ℕ} {g : ℝ} : g ∈ psiSupp M ↔ ∃ m : ℕ, M < m ∧ g = -lam ^ m := by
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n + M + 1, by omega, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m - M - 1, show -lam ^ (m - M - 1 + M + 1) = -lam ^ m by
      rw [show m - M - 1 + M + 1 = m by omega]⟩

variable (k) in
/-- The tail `Ψ_M = ∑_{m > M} u^{-λᵐ}` of `Y` (Section 9.22). -/
noncomputable def Psi (M : ℕ) : HahnSeries ℝ k where
  coeff := (psiSupp M).indicator fun _ => (1 : k)
  isPWO_support' := isPWO_ySupp.mono (Set.support_indicator_subset.trans (psiSupp_subset_ySupp M))

theorem coeff_Psi_of_mem {M : ℕ} {g : ℝ} (hg : g ∈ psiSupp M) : (Psi k M).coeff g = 1 :=
  show (psiSupp M).indicator (fun _ => (1 : k)) g = 1 from Set.indicator_of_mem hg _

theorem coeff_Psi_of_not_mem {M : ℕ} {g : ℝ} (hg : g ∉ psiSupp M) : (Psi k M).coeff g = 0 :=
  show (psiSupp M).indicator (fun _ => (1 : k)) g = 0 from Set.indicator_of_notMem hg _

/-- A point `-2ʲ⁺¹λⁿ` is not an exponent of `Ψ_M`, by the 2-adic lemma (Lemma 9.22.11). -/
theorem neg_two_pow_mul_not_mem_psiSupp (M n j : ℕ) : -(2 ^ (j + 1) * lam ^ n) ∉ psiSupp M := by
  intro h
  obtain ⟨m, -, hm⟩ := mem_psiSupp.1 h
  have h2 : (2 : ℝ) ^ (j + 1) * lam ^ (n : ℤ) =
      ∑ b ∈ ({0} : Finset ℕ), (2 : ℝ) ^ b * lam ^ ((fun _ : ℕ => (m : ℤ)) b) := by
    rw [Finset.sum_singleton, pow_zero, one_mul, zpow_natCast, zpow_natCast]
    linarith
  have := (two_adic_lemma (j + 1) n {0} (Finset.singleton_nonempty 0) (fun _ => (m : ℤ)) h2).1 0
    (Finset.mem_singleton_self 0)
  omega

/-- For a finite set `S ⊆ Δ`, only finitely many `n` have a point `-2ʲλⁿ` in `S`. This is the
bound on `j` and `n` in the proof of Lemma 9.22.15, part 2. -/
theorem finite_bad_exponents {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) {S : Set ℝ} (hS : S.Finite)
    (hSΔ : S ⊆ Δ) : {n : ℕ | ∃ j : ℕ, -(2 ^ j * lam ^ n) ∈ S}.Finite := by
  have hsub : {n : ℕ | ∃ j : ℕ, -(2 ^ j * lam ^ n) ∈ S} ⊆
      ⋃ s ∈ S, {n : ℕ | ∃ j : ℕ, s = -(2 ^ j * lam ^ n)} := by
    rintro n ⟨j, hj⟩
    exact Set.mem_iUnion₂.2 ⟨_, hj, j, rfl⟩
  refine Set.Finite.subset (hS.biUnion fun s hs => ?_) hsub
  by_cases hs0 : s = 0
  · refine Set.finite_empty.subset ?_
    rintro n ⟨j, hj⟩
    have : (0 : ℝ) < 2 ^ j * lam ^ n := mul_pos (by positivity) (lam_pow_pos n)
    linarith
  have hsub' : {n : ℕ | ∃ j : ℕ, s = -(2 ^ j * lam ^ n)} ⊆
      ⋃ j ∈ {j : ℕ | ∃ h ∈ Δ, s = 2 ^ j * h}, {n : ℕ | s = -(2 ^ j * lam ^ n)} := by
    rintro n ⟨j, hj⟩
    refine Set.mem_iUnion₂.2 ⟨j, ⟨-lam ^ n, Δ.neg_mem (hΔ.1 (lam_pow_mem_gamma0 n)), ?_⟩, hj⟩
    rw [hj]
    ring
  refine Set.Finite.subset ((hΔ.finite_two_pow_dvd (hSΔ hs) hs0).biUnion fun j _ => ?_) hsub'
  refine Set.Subsingleton.finite fun a ha b hb => lam_pow_injective ?_
  have ha' : s = -(2 ^ j * lam ^ a) := ha
  have hb' : s = -(2 ^ j * lam ^ b) := hb
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  show lam ^ a = lam ^ b
  have : (2 : ℝ) ^ j * lam ^ a = 2 ^ j * lam ^ b := by linarith
  exact mul_left_cancel₀ h2.ne' this

/-- **Lemma 9.22.15, part 2, the case `α ≠ 0`.** Let `Δ` be of odd index. If
`c = αΨ_M + f + o` with `α ≠ 0`, `f` a finite sum of terms of `H_Δ` and `ν(o) ≥ 0`, then
`c ∉ φ(H_Δ)`. For large `n` the point `g = -λⁿ` is not in `2Δ`, `c` has the coefficient `α` at `g`
and the coefficient `0` at each `2ʲg` with `j ≥ 1`. -/
theorem not_mem_phi_HD_of_psi [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ) (M : ℕ)
    {α : k} (hα : α ≠ 0) {f o : HahnSeries ℝ k} (hf : f.support.Finite) (hfΔ : f.support ⊆ Δ)
    (ho : 0 ≤ o.orderTop) :
    α • Psi k M + f + o ∉ phi '' (HD k Δ : Set (HahnSeries ℝ k)) := by
  obtain ⟨n, hn⟩ := ((finite_bad_exponents hΔ hf hfΔ).union (Set.finite_le_nat M)).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hn
  obtain ⟨hnf, hnM⟩ := hn
  have ho0 : ∀ g : ℝ, g < 0 → o.coeff g = 0 := fun g hg =>
    coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hg) ho)
  have hf0 : ∀ j : ℕ, f.coeff (-(2 ^ j * lam ^ n)) = 0 := fun j => by
    by_contra h
    exact hnf j ((mem_support _ _).2 h)
  have hg : -lam ^ n < 0 := neg_lt_zero.2 (lam_pow_pos n)
  refine not_mem_phi_HD_of_ray hg ?_ ?_ ?_
  · intro h
    exact hΔ.lam_pow_not_mem_two n (by simpa using (two Δ).neg_mem h)
  · have h0 := hf0 0
    rw [pow_zero, one_mul] at h0
    rw [coeff_add, coeff_add, coeff_smul, coeff_Psi_of_mem (mem_psiSupp.2 ⟨n, hnM, rfl⟩), ho0 _ hg,
      h0]
    simpa using hα
  · intro j
    have hneg : -(2 ^ (j + 1) * lam ^ n) < 0 :=
      neg_lt_zero.2 (mul_pos (by positivity) (lam_pow_pos n))
    rw [show (2 : ℝ) ^ (j + 1) * -lam ^ n = -(2 ^ (j + 1) * lam ^ n) by ring, coeff_add, coeff_add,
      coeff_smul, coeff_Psi_of_not_mem (neg_two_pow_mul_not_mem_psiSupp M n j), hf0, ho0 _ hneg]
    simp

/-- **Lemma 9.22.15 (two cases with no generic point), in the closed form.** Let `Δ` be of odd
index and `c ∈ B_Δ ∩ φ(H_Δ)`. If `c = αΨ_M + f + o` with `f` a finite sum of terms of `H_Δ` and
`ν(o) ≥ 0`, then `α = 0` (part 2) and `c ∈ φ(B_Δ) + O_{B_Δ}` (part 1 and Lemma 9.22.8). -/
theorem mem_phi_BD_add_valRing_of_psi [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    (M : ℕ) {α : k} {c f o : HahnSeries ℝ k} (hc : c = α • Psi k M + f + o)
    (hf : f.support.Finite) (hfΔ : f.support ⊆ Δ) (ho : 0 ≤ o.orderTop) (hcB : c ∈ BD k Δ)
    (hcφ : c ∈ phi '' (HD k Δ : Set (HahnSeries ℝ k))) :
    α = 0 ∧ c ∈ phi '' (BD k Δ : Set (HahnSeries ℝ k)) + valRing (BD k Δ) := by
  have hα : α = 0 := by
    by_contra hα
    rw [hc] at hcφ
    exact not_mem_phi_HD_of_psi hΔ M hα hf hfΔ ho hcφ
  refine ⟨hα, mem_phi_BD_add_valRing_of_finite hΔ hcB (hf.subset ?_) hcφ⟩
  rintro g ⟨hg, hg0⟩
  have hg0' : g < 0 := hg0
  rw [mem_support, hc, hα, zero_smul, zero_add, coeff_add,
    coeff_eq_zero_of_lt_orderTop (lt_of_lt_of_le (by exact_mod_cast hg0') ho), add_zero] at hg
  exact (mem_support _ _).2 hg

/-! ### The reduction of Corollary 9.31.3 to finite negative parts -/

variable (k) in
/-- **The reduction to a finite negative part.** Each `c ∈ K_Δ[Y]` with `c ∈ φ(H_Δ)` becomes an
element with finitely many support points below `0` after the subtraction of some `φ(b)` with
`b ∈ B_Δ`. In the handbook this is the output of the reduction loop of Section 9.23 (case (a) of
Proposition 9.23.25 and Lemma 9.22.15) together with Theorem 9.31.2, which excludes case (c). It is
not proved here. `Singularity.T5TestTwoReduction.negPartReduction` proves it. -/
def NegPartReduction (Δ : AddSubgroup ℝ) : Prop :=
  ∀ c ∈ polyD k Δ, c ∈ phi '' (HD k Δ : Set (HahnSeries ℝ k)) →
    ∃ b ∈ BD k Δ, ((c - phi b).support ∩ Iio 0).Finite

/-- **Corollary 9.31.3 from the reduction.** For `Δ` of odd index, `NegPartReduction` gives
`RemovalLemmaPoly`, by Lemma 9.22.8. -/
theorem removalLemmaPoly_of_negPartReduction [CharP k 2] {Δ : AddSubgroup ℝ} (hΔ : IsOddIndex Δ)
    (h : NegPartReduction k Δ) : RemovalLemmaPoly k Δ := by
  intro c hc hcφ
  obtain ⟨b, hb, hfin⟩ := h c hc hcφ
  obtain ⟨x, hx, rfl⟩ := hcφ
  have h1 : phi x - phi b ∈ phi '' (HD k Δ : Set (HahnSeries ℝ k)) :=
    ⟨x - b, sub_mem hx (BD_le_HD hΔ.1 hb), phi_sub x b⟩
  obtain ⟨_, ⟨b', hb', rfl⟩, o, ho, he⟩ := mem_phi_BD_add_valRing_of_finite hΔ
    (sub_mem (mem_BD_of_mem_polyD hc) (phi_mem hb)) hfin h1
  have he' : phi b' + o = phi x - phi b := he
  refine ⟨phi (b + b'), ⟨b + b', add_mem hb hb', rfl⟩, o, ho, ?_⟩
  show phi (b + b') + o = phi x
  rw [phi_add]
  linear_combination he'

/-- **Theorem 9.31.6 from the reduction.** For `k` algebraically closed of characteristic `2` and
`Δ` of odd index, `NegPartReduction` gives the removal lemma on `B_Δ`. -/
theorem removalLemma_of_negPartReduction [CharP k 2] [IsAlgClosed k] {Δ : AddSubgroup ℝ}
    (hΔ : IsOddIndex Δ) (h : NegPartReduction k Δ) : RemovalLemma k Δ :=
  removalLemma_of_poly hΔ.1 (removalLemmaPoly_of_negPartReduction hΔ h)

end Hahn

/-- **The open input of this module.** `NegPartReduction` for each algebraically closed field `k` of
characteristic `2` and each `Δ` of odd index. It is not proved here.
`Singularity.T5TestTwoReduction.negPartReductionStatement` proves it. -/
def NegPartReductionStatement : Prop :=
  ∀ (k : Type) [Field k] [CharP k 2] [IsAlgClosed k] (Δ : AddSubgroup ℝ), IsOddIndex Δ →
    NegPartReduction k Δ

/-- **Theorem 9.31.6 for all `Δ` of odd index, from the reduction.** -/
theorem removalLemmaStatement_of_negPartReduction (h : NegPartReductionStatement) :
    RemovalLemmaStatement := by
  intro k _ _ _ Δ hΔ
  exact removalLemma_of_negPartReduction hΔ (h k Δ hΔ)

end Singularity.T5TestTwoRemoval

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.Kaplansky.Defs

/-!
# Lemma 5 of Kaplansky: a dominant term

Let `Γ₀` be a linearly ordered commutative group with zero, let `g : ι → Γ₀` be strictly decreasing on a linearly ordered type `ι` with a successor function, no largest element and an element, and let `c_j` be nonzero constants for `j` in a finite set `S` of natural numbers. This file proves that one index `j_*` of `S` eventually gives the strictly largest term `c_j * g n ^ j`. This is Lemma 5 of [Kap42], in multiplicative notation. Kaplansky states it for the ordinals below a limit ordinal, with an additive group. The proof is the same.

## Main results

* `Singularity.Kaplansky.eventually_lt_or_eventually_gt`: two terms `c * g n ^ i` and `d * g n ^ j` with `i ≠ j` are eventually in the same strict order.
* `Singularity.Kaplansky.exists_eventually_dominant`: **Lemma 5 of [Kap42].** Some `j_* ∈ S` has `c_i * g n ^ i < c_{j_*} * g n ^ {j_*}` for each `i ∈ S` with `i ≠ j_*`, eventually.

## The proof

Let `i < j` and `j = i + k`. Then `c_i g^i < c_j g^j` if and only if `c_i < c_j g^k`, and `c_j g n ^ k` decreases strictly. If `c_j g n₀ ^ k < c_i` for some `n₀`, then this holds for each `n ≥ n₀`. Otherwise `c_i ≤ c_j g (succ n) ^ k < c_j g n ^ k` for each `n`. The lemma for `S` follows by induction on `S`: a new index is compared with the old dominant index.

## References

* I. Kaplansky, Maximal fields with valuations, Duke Math. J. 9 (1942), 303 to 321, Lemma 5.
-/

open Filter Order

namespace Singularity.Kaplansky

variable {ι Γ₀ : Type*} [LinearOrder ι] [SuccOrder ι] [NoMaxOrder ι] [Nonempty ι]
  [LinearOrderedCommGroupWithZero Γ₀]

/-- The case `i < j` of `eventually_lt_or_eventually_gt`. -/
theorem eventually_lt_or_eventually_gt_of_lt {g : ι → Γ₀} (hg : StrictAnti g) {c d : Γ₀}
    (hd : d ≠ 0) {i j : ℕ} (hij : i < j) :
    (∀ᶠ n in atTop, c * g n ^ i < d * g n ^ j) ∨ (∀ᶠ n in atTop, d * g n ^ j < c * g n ^ i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
  have hgi : ∀ n, g n ^ i ≠ 0 := fun n => pow_ne_zero _ (ne_zero_of_strictAnti hg n)
  -- `d * g n ^ (i + k + 1) = (d * g n ^ (k + 1)) * g n ^ i`.
  have hrw : ∀ n, d * g n ^ (i + k + 1) = (d * g n ^ (k + 1)) * g n ^ i := fun n => by
    rw [mul_assoc, ← pow_add, add_assoc, add_comm i]
  have hlt : ∀ (x y : Γ₀) (n : ι), x < y → x * g n ^ i < y * g n ^ i := fun x y n h => by
    rw [mul_comm x, mul_comm y]
    exact mul_lt_mul_of_ne_zero_left (hgi n) h
  have hanti := strictAnti_const_mul_pow hg hd hk
  by_cases h : ∃ n₀, d * g n₀ ^ (k + 1) < c
  · obtain ⟨n₀, hn₀⟩ := h
    right
    refine eventually_atTop.2 ⟨n₀, fun n hn => ?_⟩
    rw [hrw]
    exact hlt _ _ n (lt_of_le_of_lt (hanti.antitone hn) hn₀)
  · push Not at h
    left
    refine Eventually.of_forall fun n => ?_
    rw [hrw]
    exact hlt _ _ n (lt_of_le_of_lt (h (succ n)) (hanti (lt_succ n)))

/-- Two terms `c * g n ^ i` and `d * g n ^ j` with `i ≠ j` and nonzero constants are eventually in the same strict order. -/
theorem eventually_lt_or_eventually_gt {g : ι → Γ₀} (hg : StrictAnti g) {c d : Γ₀} (hc : c ≠ 0)
    (hd : d ≠ 0) {i j : ℕ} (hij : i ≠ j) :
    (∀ᶠ n in atTop, c * g n ^ i < d * g n ^ j) ∨ (∀ᶠ n in atTop, d * g n ^ j < c * g n ^ i) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact eventually_lt_or_eventually_gt_of_lt hg hd h
  · exact (eventually_lt_or_eventually_gt_of_lt hg hc h).symm

/-- **Lemma 5 of [Kap42].** Let `g` be strictly decreasing, let `S` be a nonempty finite set of indices, and let `c j ≠ 0` for each `j ∈ S`. Then some `j_* ∈ S` eventually gives the strictly largest term: `c i * g n ^ i < c j_* * g n ^ j_*` for each `i ∈ S` with `i ≠ j_*`. -/
theorem exists_eventually_dominant {g : ι → Γ₀} (hg : StrictAnti g) (c : ℕ → Γ₀) {S : Finset ℕ}
    (hS : S.Nonempty) (hc : ∀ j ∈ S, c j ≠ 0) :
    ∃ j ∈ S, ∀ᶠ n in atTop, ∀ i ∈ S, i ≠ j → c i * g n ^ i < c j * g n ^ j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert i s hi ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨i, Finset.mem_insert_self i ∅, Eventually.of_forall fun n i' hi' hne => ?_⟩
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hi'
      exact absurd hi' hne
    obtain ⟨j, hj, hev⟩ := ih hs fun j hj => hc j (Finset.mem_insert_of_mem hj)
    have hij : i ≠ j := fun h => hi (h ▸ hj)
    rcases eventually_lt_or_eventually_gt hg (hc i (Finset.mem_insert_self i s))
      (hc j (Finset.mem_insert_of_mem hj)) hij with h | h
    · refine ⟨j, Finset.mem_insert_of_mem hj, ?_⟩
      filter_upwards [hev, h] with n hn h' i' hi' hne
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      · exact h'
      · exact hn i' hi' hne
    · refine ⟨i, Finset.mem_insert_self i s, ?_⟩
      filter_upwards [hev, h] with n hn h' i' hi' hne
      rcases Finset.mem_insert.1 hi' with rfl | hi'
      · exact absurd rfl hne
      · by_cases hij' : i' = j
        · subst hij'
          exact h'
        · exact (hn i' hi' hij').trans h'

end Singularity.Kaplansky

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.Operations

/-!
# The Veronese identity

This file proves Step 4 of Lemma 12.2.2 of Volume 10 (normalized blowups are honest blowups) on an affine open `Spec R`. Let `J` be an ideal of `R` and `J̄ m` the integral closure of `J ^ m`. The integral closure of the Rees algebra `R[J t]` is `⨁ J̄ m tᵐ`. It is a finite module over `R[J t]`, so it is generated in degrees at most some `m₀`, and `J̄ (m + 1) = J J̄ m` for `m ≥ m₀`. Then for `d ≥ m₀` and `m ≥ 1`:

`J̄ (d (m + 1)) = J ^ d J̄ (d m) ⊆ J̄ d J̄ (d m) ⊆ J̄ (d (m + 1))`,

so `J̄ (d m) = (J̄ d) ^ m` by induction. The Rees algebra of the single ideal `J̄ d` is then the `d`-th Veronese subalgebra of `⨁ J̄ m tᵐ`, and the two have the same Proj.

The proof uses only three properties of the family `J̄`: it contains the powers of `J`, it is multiplicative, and it is stable from `m₀` on. The statements below take any such family.

## Main results

* `Singularity.OneBlowup.eq_pow_mul_of_stable`: `J̄ (m + k) = J ^ k J̄ m` for `m ≥ m₀`.
* `Singularity.OneBlowup.veronese_eq_pow`: `J̄ (d m) = (J̄ d) ^ m` for `d ≥ m₀` and `m ≥ 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.OneBlowup

variable {R : Type*} [CommRing R]

/-- A family of ideals `J̄ m` with `J̄ (m + 1) = J J̄ m` for `m ≥ m₀` satisfies `J̄ (m + k) = J ^ k J̄ m` for `m ≥ m₀`. -/
theorem eq_pow_mul_of_stable (J : Ideal R) (J' : ℕ → Ideal R) {m₀ : ℕ}
    (hst : ∀ m, m₀ ≤ m → J' (m + 1) = J * J' m) {m : ℕ} (hm : m₀ ≤ m) :
    ∀ k, J' (m + k) = J ^ k * J' m
  | 0 => by rw [add_zero, pow_zero, one_mul]
  | k + 1 => by
    rw [← add_assoc, hst _ (hm.trans (Nat.le_add_right m k)), eq_pow_mul_of_stable J J' hst hm k,
      pow_succ', mul_assoc]

/-- The Veronese identity, Step 4 of Lemma 12.2.2. Let `J̄` be a family of ideals that contains the powers of `J`, is multiplicative and satisfies `J̄ (m + 1) = J J̄ m` for `m ≥ m₀`. Then `J̄ (d m) = (J̄ d) ^ m` for every `d ≥ m₀` and `m ≥ 1`. -/
theorem veronese_eq_pow (J : Ideal R) (J' : ℕ → Ideal R) (hpow : ∀ m, J ^ m ≤ J' m)
    (hmul : ∀ m n, J' m * J' n ≤ J' (m + n)) {m₀ : ℕ}
    (hst : ∀ m, m₀ ≤ m → J' (m + 1) = J * J' m) {d : ℕ} (hd : m₀ ≤ d) :
    ∀ m, 1 ≤ m → J' (d * m) = J' d ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rw [mul_one, pow_one]
  | succ m hm ih =>
    have hdm : m₀ ≤ d * m := hd.trans (Nat.le_mul_of_pos_right d hm)
    have hidx : d * (m + 1) = d * m + d := by ring
    refine le_antisymm ?_ ?_
    · rw [hidx, eq_pow_mul_of_stable J J' hst hdm d, pow_succ', ← ih]
      exact Ideal.mul_mono_left (hpow d)
    · rw [pow_succ', ← ih, hidx, add_comm]
      exact hmul d (d * m)

end Singularity.OneBlowup

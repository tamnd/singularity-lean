/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Binomial coefficients modulo a prime and families with binomial products

For the proof of Statement F (issue #1434). Fix a prime `p`. This file collects the facts on
binomial coefficients modulo `p` used by the power series layer, and applies them to a family
`ψ 0, ψ 1, …` in a semiring whose products are `ψ i * ψ j = C(i + j, i) • ψ (i + j)`, as for the
divided powers of a nilpotent derivation.

## Main results

* `Singularity.Series.dvd_choose_mul_self`: `p` divides `C(p n, n)` for `n > 0`.
* `Singularity.Series.exists_not_dvd_choose_of_ne_pow`: if `n > 0` is not a power of `p`, then
  `p` does not divide `C(n, i)` for some `0 < i < n`.
* `Singularity.Series.commute_of_mul_eq_choose_nsmul`: the members of such a family commute.
* `Singularity.Series.pow_eq_zero_of_mul_eq_choose_nsmul`: in characteristic `p`, the `p`-th
  power of `ψ n` vanishes for `n > 0`.

## Proof

Both facts on binomial coefficients come from the theorem of Lucas in Mathlib. For `C(p n, n)`
with `n = p m`, the congruence `C(p a, p b) ≡ C(a, b)` reduces the claim to `m`; if `p ∤ n`,
then `C(p n, n) ≡ C(0, n mod p) C(n, n / p)` and the first factor is `0`. The second fact is
the contrapositive of Mathlib's `Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat`. For the
family, an induction gives `ψ n ^ (k + 1) = c • ψ ((k + 1) n)` for a natural number `c`, and one
more factor `ψ n` brings in `C(p n, n)`, which is `0` in characteristic `p`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity.Series

section Choose

variable {p : ℕ} [hp : Fact p.Prime]

/-- The prime `p` divides `C(p n, n)` when `n > 0`. -/
theorem dvd_choose_mul_self {n : ℕ} (hn : 0 < n) : p ∣ (p * n).choose n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have hlt : m < p * m := by have := hp.out.two_le; nlinarith
      have h := Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := p * m) (b := m)
      exact (Nat.ModEq.dvd_iff h dvd_rfl).2 (ih m hlt hm)
    · have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := p * n) (k := n)
      rw [Nat.mul_mod_right, Nat.choose_eq_zero_of_lt
        (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hd)), zero_mul] at h
      exact (Nat.ModEq.dvd_iff h dvd_rfl).2 (dvd_zero p)

/-- If `n > 0` is not a power of `p`, then some `C(n, i)` with `0 < i < n` is prime to `p`. -/
theorem exists_not_dvd_choose_of_ne_pow {n : ℕ} (hn : n ≠ 0) (hpow : ∀ v, n ≠ p ^ v) :
    ∃ i, 0 < i ∧ i < n ∧ ¬ p ∣ n.choose i := by
  by_contra! h
  refine hpow _ (Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := p)
    (Nat.pos_of_ne_zero hn) fun i hi => ?_)
  rw [Finset.mem_Icc] at hi
  exact Nat.modEq_zero_iff_dvd.2 (h i (by omega) (by omega))

end Choose

section Family

variable {A : Type*} [Semiring A] {ψ : ℕ → A}

/-- Two members of a family with binomial products commute. -/
theorem commute_of_mul_eq_choose_nsmul (hψ : ∀ i j, ψ i * ψ j = (i + j).choose i • ψ (i + j))
    (i j : ℕ) : Commute (ψ i) (ψ j) := by
  rw [Commute, SemiconjBy, hψ, hψ, add_comm j i, Nat.choose_symm_add]

/-- A power of a member of a family with binomial products is a multiple of a member. -/
theorem exists_pow_succ_eq_nsmul (hψ : ∀ i j, ψ i * ψ j = (i + j).choose i • ψ (i + j))
    (n k : ℕ) : ∃ c : ℕ, ψ n ^ (k + 1) = c • ψ ((k + 1) * n) := by
  induction k with
  | zero => exact ⟨1, by rw [zero_add, pow_one, one_mul, one_smul]⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * ((k + 1) * n + n).choose ((k + 1) * n), ?_⟩
    rw [pow_succ, hc, smul_mul_assoc, hψ, smul_smul, add_one_mul (k + 1) n]

/-- In characteristic `p`, a member of positive index of a family with binomial products has
vanishing `p`-th power. -/
theorem pow_eq_zero_of_mul_eq_choose_nsmul {p : ℕ} [hp : Fact p.Prime] [CharP A p]
    (hψ : ∀ i j, ψ i * ψ j = (i + j).choose i • ψ (i + j)) {n : ℕ} (hn : 0 < n) :
    ψ n ^ p = 0 := by
  obtain ⟨c, hc⟩ := exists_pow_succ_eq_nsmul hψ n (p - 2)
  have hp2 : p - 2 + 1 + 1 = p := by have := hp.out.two_le; omega
  have hdvd : p ∣ ((p - 2 + 1) * n + n).choose ((p - 2 + 1) * n) := by
    rw [Nat.choose_symm_add, ← add_one_mul, hp2]
    exact dvd_choose_mul_self hn
  have hz : ∀ x : A, ((p - 2 + 1) * n + n).choose ((p - 2 + 1) * n) • x = 0 := fun x => by
    rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff A p _).2 hdvd, zero_mul]
  conv_lhs => rw [← hp2]
  rw [pow_succ, hc, smul_mul_assoc, hψ, hz, smul_zero]

end Family

end Singularity.Series

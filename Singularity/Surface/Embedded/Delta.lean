/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.Length
import Singularity.Surface.Lipman.Cores

/-!
# The delta invariant under the blowup of a point of a curve

Handbook: Volume 4, Section 3.1 (Embedded resolution and history).

This file proves the length form of Volume 4, Lemma 3.1.7, part 5 of the handbook, and it uses it to prove the count of Theorem 3.1.8, part 1, and of Corollary 3.1.14 without Lemma 3.1.7, part 5 as a hypothesis.

Let `R` be a regular local ring of dimension `2`, let `O = R/(f)` be the local ring of the curve, let `O'` be the ring of the chart of the blowup and let `Õ` be the normalization. The handbook proves `O ⊆ O' ⊆ Õ` and `δ_P(C) = ℓ(Õ/O) = ℓ(O'/O) + ℓ(Õ/O') = m(m-1)/2 + ℓ(Õ/O')`. Here `M` is an `R`-module (in the handbook `M = Õ`), and `O`, `O'` are submodules of `M`. All lengths are over `R`. Since `R → O` is surjective, a length over `O` is the same as the length over `R`.

A chain of blowups over `P` gives a chain of submodules `N 0 ≤ N 1 ≤ ... ≤ N n` of `M`, where `N i` is the semilocal ring of the `i`-th strict transform over `P`. If each step has `ℓ(N (i+1)/N i) = m_i(m_i - 1)/2`, then the lengths `ℓ(M/N i)` satisfy the hypothesis of `Singularity.delta_eq_sum_add`.

## Main results

* `Singularity.blowupCurve_length_eq_choose_add`: Lemma 3.1.7, part 5, in a module form. Let `O ≤ O'` be submodules of `M`, and let `O'` and `O` satisfy the hypotheses of `Singularity.blowupCurve_length_quotient_eq_choose`. Then `ℓ(M/O) = m(m-1)/2 + ℓ(M/O')`.
* `Singularity.length_quotient_eq_sum_choose_add`: for a chain of submodules with `ℓ(N (i+1)/N i) = (m i).choose 2`, `ℓ(M/N 0) = ∑ (m i).choose 2 + ℓ(M/N n)`.
* `Singularity.length_quotient_eq_sum_of_blowups`: if also `ℓ(M/N n) = 0`, then `ℓ(M/N 0) = ∑ (m i).choose 2`. This is Corollary 3.1.14 for lengths.
* `Singularity.blowups_le_length`: if each `m i` is at least `2`, then `n ≤ ℓ(M/N 0)`. This is the count of Theorem 3.1.8, part 1.
* `Singularity.blowupCurve_delta_step`: if `ℓ(M/N 0)` is finite, then the natural numbers `δ i = ℓ(M/N i)` satisfy `δ i = m_i(m_i - 1)/2 + δ (i+1)`. This is the hypothesis of `Singularity.delta_eq_sum_add` and `Singularity.blowups_le_delta`, now proved from the lengths.
* `Singularity.blowups_le_length_toNat`: the bound `n ≤ δ 0` of `Singularity.blowups_le_delta` with `δ 0 = ℓ(M/N 0)`.

## What is not proved

The scheme statements are not proved. The chart facts of Lemma 3.1.7, part 3 (the identification `O'/uO' = k[T]/(f_m(1, T))`, the fact that `u` is a nonzerodivisor on `O'` and `u^(m-1) O' = 𝔪^(m-1) O`) are hypotheses, as in `Singularity/Surface/Embedded/Length.lean`; they are proved on the chart in `Singularity/Surface/Embedded/ChartLength.lean`, where `Singularity.Algebra.blowupCurve_chart_length_eq_choose_add` is part 5 in a module form with no named hypothesis. The decomposition `ℓ(Õ/O') = ∑_Q δ_Q(C')` over the points `Q` of the semilocal ring `O'` is not proved, so `ℓ(M/O')` stands for this sum. The fact that `δ = 0` exactly at the regular points, and that the length of `Õ/O` is finite, are not proved. Part 4 of Lemma 3.1.7 and part 2 of Theorem 3.1.8 are not proved.

## References

* [Har] R. Hartshorne, Algebraic Geometry, Section V.3.
-/

namespace Singularity

open IsLocalRing Finset
open scoped Pointwise

section Chain

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Let `N 0 ≤ N 1 ≤ ... ≤ N n` be submodules of `M` with `ℓ(N (i+1)/N i) = (m i).choose 2`. Then `ℓ(M/N 0) = ∑_{i < n} (m i).choose 2 + ℓ(M/N n)`. With `M = Õ` and `N i` the ring of the `i`-th strict transform, this is the count of the proof of Corollary 3.1.14 (Volume 4 of the handbook). -/
theorem length_quotient_eq_sum_choose_add (N : ℕ → Submodule R M) (m : ℕ → ℕ) {n : ℕ}
    (hle : ∀ i < n, N i ≤ N (i + 1))
    (hstep : ∀ i < n,
      Module.length R (N (i + 1) ⧸ (N i).comap (N (i + 1)).subtype) = (m i).choose 2) :
    Module.length R (M ⧸ N 0) =
      ∑ i ∈ range n, ((m i).choose 2 : ℕ∞) + Module.length R (M ⧸ N n) := by
  suffices H : ∀ j ≤ n, Module.length R (M ⧸ N 0) =
      ∑ i ∈ range j, ((m i).choose 2 : ℕ∞) + Module.length R (M ⧸ N j) from H n le_rfl
  intro j hj
  induction j with
  | zero => rw [range_zero, sum_empty, zero_add]
  | succ j ih =>
    rw [ih (by omega), length_quotient_eq_add_length_quotient_of_le (hle j (by omega)),
      hstep j (by omega), sum_range_succ]
    exact (add_assoc _ _ _).symm

/-- **Corollary 3.1.14 for lengths** (Volume 4 of the handbook). If also `ℓ(M/N n) = 0`, that is, the last ring is the normalization, then `ℓ(M/N 0) = ∑_{i < n} (m i).choose 2`. -/
theorem length_quotient_eq_sum_of_blowups (N : ℕ → Submodule R M) (m : ℕ → ℕ) {n : ℕ}
    (hle : ∀ i < n, N i ≤ N (i + 1))
    (hstep : ∀ i < n,
      Module.length R (N (i + 1) ⧸ (N i).comap (N (i + 1)).subtype) = (m i).choose 2)
    (hend : Module.length R (M ⧸ N n) = 0) :
    Module.length R (M ⧸ N 0) = ∑ i ∈ range n, ((m i).choose 2 : ℕ∞) := by
  rw [length_quotient_eq_sum_choose_add N m hle hstep, hend, add_zero]

/-- **The count of Theorem 3.1.8, part 1, for lengths** (Volume 4 of the handbook). If each step has `m i ≥ 2`, then the number `n` of steps is at most `ℓ(M/N 0)`. Each step lowers the length by `(m i).choose 2 ≥ 1`. -/
theorem blowups_le_length (N : ℕ → Submodule R M) (m : ℕ → ℕ) {n : ℕ}
    (hle : ∀ i < n, N i ≤ N (i + 1))
    (hstep : ∀ i < n,
      Module.length R (N (i + 1) ⧸ (N i).comap (N (i + 1)).subtype) = (m i).choose 2)
    (hm : ∀ i < n, 2 ≤ m i) :
    (n : ℕ∞) ≤ Module.length R (M ⧸ N 0) := by
  rw [length_quotient_eq_sum_choose_add N m hle hstep]
  have h1 : ∀ i ∈ range n, (1 : ℕ∞) ≤ ((m i).choose 2 : ℕ∞) := by
    intro i hi
    have h3 : 1 ≤ (m i).choose 2 := Nat.succ_le_of_lt (Nat.choose_pos (hm i (mem_range.mp hi)))
    exact_mod_cast h3
  have h4 := sum_le_sum h1
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h4
  exact h4.trans le_self_add

/-- Lemma 3.1.7, part 5, gives the hypothesis of `Singularity.delta_eq_sum_add` (Volume 4 of the handbook). If `ℓ(M/N 0)` is finite, then the numbers `δ i = ℓ(M/N i)` satisfy `δ i = m_i(m_i - 1)/2 + δ (i+1)` for `i < n`. -/
theorem blowupCurve_delta_step (N : ℕ → Submodule R M) (m : ℕ → ℕ) {n : ℕ}
    (hle : ∀ i < n, N i ≤ N (i + 1))
    (hstep : ∀ i < n,
      Module.length R (N (i + 1) ⧸ (N i).comap (N (i + 1)).subtype) = (m i).choose 2)
    (hfin : Module.length R (M ⧸ N 0) ≠ ⊤) :
    ∀ i < n, (Module.length R (M ⧸ N i)).toNat =
      m i * (m i - 1) / 2 + (Module.length R (M ⧸ N (i + 1))).toNat := by
  intro i hi
  have h1 := length_quotient_eq_add_length_quotient_of_le (hle i hi)
  rw [hstep i hi] at h1
  have hfi : Module.length R (M ⧸ N (i + 1)) ≠ ⊤ := by
    have h2 := length_quotient_eq_sum_choose_add N m (n := i + 1)
      (fun j hj => hle j (by omega)) (fun j hj => hstep j (by omega))
    have h3 : Module.length R (M ⧸ N (i + 1)) ≤ Module.length R (M ⧸ N 0) := by
      rw [h2]
      exact le_add_self
    exact ne_top_of_le_ne_top hfin h3
  rw [h1, ENat.toNat_add (ENat.natCast_ne_top _) hfi, ENat.toNat_natCast, Nat.choose_two_right]

/-- **Theorem 3.1.8, part 1, with Lemma 3.1.7, part 5, proved for lengths** (Volume 4 of the handbook). If `ℓ(M/N 0)` is finite and each step has `m i ≥ 2`, then `n ≤ ℓ(M/N 0)`. The proof applies `Singularity.blowups_le_delta` to `δ i = ℓ(M/N i)`, with the hypothesis from `Singularity.blowupCurve_delta_step`. -/
theorem blowups_le_length_toNat (N : ℕ → Submodule R M) (m : ℕ → ℕ) {n : ℕ}
    (hle : ∀ i < n, N i ≤ N (i + 1))
    (hstep : ∀ i < n,
      Module.length R (N (i + 1) ⧸ (N i).comap (N (i + 1)).subtype) = (m i).choose 2)
    (hfin : Module.length R (M ⧸ N 0) ≠ ⊤) (hm : ∀ i < n, 2 ≤ m i) :
    n ≤ (Module.length R (M ⧸ N 0)).toNat :=
  blowups_le_delta (δ := fun i => (Module.length R (M ⧸ N i)).toNat) (m := m)
    (blowupCurve_delta_step N m hle hstep hfin) hm

end Chain

section Regular

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- **Lemma 3.1.7, part 5, in a module form** (Volume 4 of the handbook). Let `R` be a regular local ring of dimension `2`. Let `O ≤ O'` be submodules of `M`. Let `u` be a nonzerodivisor on `O'` with `ℓ(O'/uO') = m`, let `u^(m-1) O' ⊆ O`, and let `O/u^(m-1) O' ≅ R/𝔪^(m-1)`. Then `ℓ(M/O) = m(m-1)/2 + ℓ(M/O')`. With `M = Õ`, this is `δ_P(C) = m(m-1)/2 + ℓ(Õ/O')`. -/
theorem blowupCurve_length_eq_choose_add (hR : ringKrullDim R = 2) {O O' : Submodule R M}
    (hOO' : O ≤ O') {u : R} (hu : IsSMulRegular O' u) {m : ℕ}
    (hM : Module.length R (O' ⧸ (u • (⊤ : Submodule R O'))) = m)
    (hN : u ^ (m - 1) • (⊤ : Submodule R O') ≤ O.comap O'.subtype)
    (e : (O.comap O'.subtype ⧸
      (u ^ (m - 1) • (⊤ : Submodule R O')).comap (O.comap O'.subtype).subtype) ≃ₗ[R]
      R ⧸ maximalIdeal R ^ (m - 1)) :
    Module.length R (M ⧸ O) = m.choose 2 + Module.length R (M ⧸ O') := by
  rw [length_quotient_eq_add_length_quotient_of_le hOO',
    blowupCurve_length_quotient_eq_choose hR hu hM _ hN e]

end Regular

end Singularity

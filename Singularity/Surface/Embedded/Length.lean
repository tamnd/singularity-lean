/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Algebra.MultiplicityRegular
import Singularity.Surface.Examples.CubicConeBlowup
import Singularity.Valuation.Uniformization.Cores

/-!
# The lengths in the blowup of a point of a curve

Handbook: Volume 4, Section 3.1 (Embedded resolution and history).

This file proves the length claims of Volume 4, Lemma 3.1.7, part 3 of the handbook, in a module form. Let `R` be a regular local ring of dimension `2` with maximal ideal `𝔪`, let `f ∈ 𝔪^m`, let `O = R/(f)` and let `O'` be the ring of the chart of the blowup. The handbook proves `ℓ(O'/uO') = m` and `ℓ(O'/O) = m(m-1)/2`.

The proof follows the handbook. The ring `O'/uO'` is `k[T]/(g)` with `g = f_m(1, T)` of degree `m`. It is killed by `𝔪`, so its length over `R` is its dimension over `k`. Since `u` is a nonzerodivisor on `O'`, each quotient `u^i O'/u^(i+1) O'` is isomorphic to `O'/uO'`, and `ℓ(O'/u^(m-1) O') = (m - 1) m`. The module `u^(m-1) O'` is `𝔪^(m-1) O`, and `O/𝔪^(m-1) O = R/𝔪^(m-1)` has length `1 + 2 + ... + (m - 1)`. The difference is `ℓ(O'/O) = m(m-1)/2`.

## Main results

* `Singularity.blowupCurve_length_eq_finrank`: let `k` be a quotient field of `R` and let `Q` be a finite dimensional vector space over `k`. Then the length of `Q` over `R` is its dimension over `k`.
* `Singularity.blowupCurve_length_adjoinRoot`: if `g ∈ k[T]` has degree at most `m` and a nonzero coefficient of `T^m`, then `k[T]/(g)` has length `m` over `R`. With `O'/uO' = k[T]/(g)`, this is the first claim of part 3, `ℓ(O'/uO') = m`.
* `Singularity.length_quotient_pow_smul_eq_mul`: if `u` is a nonzerodivisor on a module `M`, then `ℓ(M/u^n M) = n ℓ(M/uM)`.
* `Singularity.length_quotient_eq_add_length_quotient_of_le`: for submodules `L ⊆ N` of `M`, `ℓ(M/L) = ℓ(N/L) + ℓ(M/N)`. This is also the additivity `ℓ(Õ/O) = ℓ(O'/O) + ℓ(Õ/O')` of the proof of part 5.
* `Singularity.length_quotient_maximalIdeal_pow_of_ringKrullDim_eq_two`: for a regular local ring of dimension `2`, `ℓ(R/𝔪^n) = (n + 1).choose 2`.
* `Singularity.blowupCurve_length_quotient_sup`: if `f ∈ 𝔪^m`, then `O/𝔪^(m-1) O = R/((f) + 𝔪^(m-1))` has length `m.choose 2 = m(m-1)/2`.
* `Singularity.blowupCurve_length_quotient_eq_choose`: the second claim of part 3. Let `u` be a nonzerodivisor on `M = O'`, let `ℓ(M/uM) = m`, let `N = O` be a submodule with `u^(m-1) M ⊆ N` and `N/u^(m-1) M ≅ R/𝔪^(m-1)`. Then `ℓ(M/N) = m.choose 2 = m(m-1)/2`.

## What is not proved

The scheme statements of Lemma 3.1.7 are not proved. The identification `O'/uO' = k[T]/(g)`, the fact that `u` is a nonzerodivisor on `O'` and the equality `u^(m-1) O' = 𝔪^(m-1) O` are hypotheses of the theorems here. They are proved on the chart `R[𝔪/x]/(f')` in `Singularity/Surface/Embedded/ChartLength.lean`, which applies the theorems here with no named hypothesis. Parts 4 and 5 are not proved, except for the additivity of length that part 5 uses.

## References

* [Har] R. Hartshorne, Algebraic Geometry, Section V.3.
* [AM69] M. F. Atiyah, I. G. Macdonald, Introduction to Commutative Algebra, Theorem 11.22.
-/

namespace Singularity

open Polynomial IsLocalRing
open scoped Pointwise

section Length

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- Let `L ⊆ N` be submodules of `M`. Then `ℓ(M/L) = ℓ(N/L) + ℓ(M/N)`. The exact sequence is `0 → N/L → M/L → M/N → 0` (Volume 4, Lemma 3.1.7, parts 3 and 5 of the handbook). -/
theorem length_quotient_eq_add_length_quotient_of_le {L N : Submodule R M} (hLN : L ≤ N) :
    Module.length R (M ⧸ L) =
      Module.length R (N ⧸ L.comap N.subtype) + Module.length R (M ⧸ N) := by
  have hle' : L ≤ N.comap LinearMap.id := fun x hx => hLN hx
  refine Module.length_eq_add_of_exact (Submodule.mapQ (L.comap N.subtype) L N.subtype le_rfl)
    (Submodule.mapQ L N LinearMap.id hle') ?_ ?_ ?_
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact hq
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H m => exact ⟨Submodule.Quotient.mk m, rfl⟩
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H m =>
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hm
        exact ⟨Submodule.Quotient.mk ⟨m, hm⟩, rfl⟩
      · rintro ⟨q', hq'⟩
        induction q' using Submodule.Quotient.induction_on with
        | H b =>
          rw [Submodule.mapQ_apply] at hq'
          have := (Submodule.Quotient.eq _).1 hq'
          have h2 := Submodule.sub_mem _ b.2 (hLN this)
          simpa using h2

/-- Let `u` be a nonzerodivisor on `M`. Then `ℓ(M/u^n M) = n ℓ(M/uM)`. Each quotient `u^i M/u^(i+1) M` is isomorphic to `M/uM` (Volume 4, Lemma 3.1.7, part 3 of the handbook). -/
theorem length_quotient_pow_smul_eq_mul {u : R} (hu : IsSMulRegular M u) (n : ℕ) :
    Module.length R (M ⧸ (u ^ n • (⊤ : Submodule R M))) =
      n * Module.length R (M ⧸ (u • (⊤ : Submodule R M))) := by
  induction n with
  | zero =>
    rw [pow_zero, one_smul, Nat.cast_zero, zero_mul]
    exact Module.length_eq_zero
  | succ n ih =>
    rw [pow_succ', ← smul_smul, length_quotient_smul_eq_add_left _ u hu, ih]
    push_cast
    ring

end Length

section Field

variable {R : Type*} [CommRing R] {k : Type*} [Field k] [Algebra R k]

/-- Let `R → k` be surjective, with `k` a field, and let `Q` be a finite dimensional vector space over `k`. Then the length of `Q` over `R` is the dimension of `Q` over `k`. For `k` the residue field, this is the length of a module that is killed by `𝔪` (Volume 4, Lemma 3.1.7, part 3 of the handbook). -/
theorem blowupCurve_length_eq_finrank (hk : Function.Surjective (algebraMap R k)) {Q : Type*}
    [AddCommGroup Q] [Module k Q] [Module R Q] [IsScalarTower R k Q] [Module.Finite k Q] :
    Module.length R Q = Module.finrank k Q := by
  rw [Module.length_eq_of_surjective hk, Module.length_eq_finrank k Q]

/-- Let `R → k` be surjective, with `k` a field. Let `g ∈ k[T]` have degree at most `m`, with a nonzero coefficient of `T^m`. Then `k[T]/(g)` has length `m` over `R`. For `g = f_m(1, T)` and `O'/uO' = k[T]/(g)`, this is `ℓ(O'/uO') = m` (Volume 4, Lemma 3.1.7, part 3 of the handbook). -/
theorem blowupCurve_length_adjoinRoot (hk : Function.Surjective (algebraMap R k)) {g : k[X]}
    {m : ℕ} (hg : g.natDegree ≤ m) (hm : g.coeff m ≠ 0) :
    Module.length R (AdjoinRoot g) = m := by
  have hg0 : g ≠ 0 := fun h => hm (by simp [h])
  have : Module.Finite k (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  rw [blowupCurve_length_eq_finrank hk, blowupCurve_finrank hg hm]

end Field

section Regular

/-- The identity `C(m, 2) + C(m, 2) = (m - 1) m`, that is, `1 + 2 + ... + (m - 1) = m(m-1)/2` (Volume 4, Lemma 3.1.7, part 3 of the handbook). -/
theorem blowupCurve_choose_two_add (m : ℕ) : m.choose 2 + m.choose 2 = (m - 1) * m := by
  cases m with
  | zero => rfl
  | succ n =>
    rw [Nat.add_sub_cancel]
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2 :=
        Nat.choose_succ_succ' (n + 1) 1
      rw [Nat.choose_one_right] at h
      rw [h]
      have : (((n + 1) + (n + 1).choose 2 + ((n + 1) + (n + 1).choose 2) : ℕ) : ℚ) =
          (((n + 1) * (n + 1 + 1) : ℕ) : ℚ) := by
        have ih' : (((n + 1).choose 2 + (n + 1).choose 2 : ℕ) : ℚ) = ((n * (n + 1) : ℕ) : ℚ) := by
          rw [ih]
        push_cast at ih' ⊢
        linear_combination ih'
      exact_mod_cast this

variable {R : Type*} [CommRing R] [IsRegularLocalRing R]

/-- Let `R` be a regular local ring of dimension `2`. Then `ℓ(R/𝔪^n) = (n + 1).choose 2`, that is, `1 + 2 + ... + n` (Volume 4, Lemma 3.1.7, part 3 of the handbook, with Proposition 1.10.1 of Volume 1). -/
theorem length_quotient_maximalIdeal_pow_of_ringKrullDim_eq_two (hR : ringKrullDim R = 2)
    (n : ℕ) : Module.length R (R ⧸ maximalIdeal R ^ n) = (n + 1).choose 2 := by
  have hd : ringKrullDim R = ((1 + 1 : ℕ) : WithBot ℕ∞) := by
    rw [hR]
    first
    | rfl
    | norm_num
  rw [← Singularity.Algebra.hilbertSamuel_self_eq]
  exact Singularity.Algebra.hilbertSamuel_eq_choose hd n

/-- Let `R` be a regular local ring of dimension `2` and let `f ∈ 𝔪^m`. Then `O/𝔪^(m-1) O = R/((f) + 𝔪^(m-1))` has length `m.choose 2 = m(m-1)/2`. Since `f ∈ 𝔪^(m-1)`, this ring is `R/𝔪^(m-1)` (Volume 4, Lemma 3.1.7, part 3 of the handbook). -/
theorem blowupCurve_length_quotient_sup (hR : ringKrullDim R = 2) {f : R} {m : ℕ}
    (hf : f ∈ maximalIdeal R ^ m) :
    Module.length R (R ⧸ (Ideal.span {f} ⊔ maximalIdeal R ^ (m - 1))) = m.choose 2 := by
  have hle : Ideal.span {f} ≤ maximalIdeal R ^ (m - 1) :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_le_pow_right (Nat.sub_le m 1) hf)
  have hc : (m - 1 + 1).choose 2 = m.choose 2 := by
    cases m with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel]
  rw [sup_eq_right.mpr hle, length_quotient_maximalIdeal_pow_of_ringKrullDim_eq_two hR, hc]

/-- **The length `ℓ(O'/O)`** (Volume 4, Lemma 3.1.7, part 3 of the handbook). Let `R` be a regular local ring of dimension `2`. Let `u` be a nonzerodivisor on an `R`-module `M` with `ℓ(M/uM) = m`. Let `N` be a submodule with `u^(m-1) M ⊆ N` and `N/u^(m-1) M ≅ R/𝔪^(m-1)`. Then `ℓ(M/N) = m.choose 2 = m(m-1)/2`. In the handbook `M = O'`, `N = O`, `u^(m-1) O' = 𝔪^(m-1) O` and `O/𝔪^(m-1) O = R/𝔪^(m-1)`. -/
theorem blowupCurve_length_quotient_eq_choose (hR : ringKrullDim R = 2) {M : Type*}
    [AddCommGroup M] [Module R M] {u : R} (hu : IsSMulRegular M u) {m : ℕ}
    (hM : Module.length R (M ⧸ (u • (⊤ : Submodule R M))) = m) (N : Submodule R M)
    (hN : u ^ (m - 1) • (⊤ : Submodule R M) ≤ N)
    (e : (N ⧸ (u ^ (m - 1) • (⊤ : Submodule R M)).comap N.subtype) ≃ₗ[R]
      R ⧸ maximalIdeal R ^ (m - 1)) :
    Module.length R (M ⧸ N) = m.choose 2 := by
  have hc : (m - 1 + 1).choose 2 = m.choose 2 := by
    cases m with
    | zero => rfl
    | succ n => rw [Nat.add_sub_cancel]
  have h1 := length_quotient_eq_add_length_quotient_of_le hN
  rw [length_quotient_pow_smul_eq_mul hu, hM, e.length_eq,
    length_quotient_maximalIdeal_pow_of_ringKrullDim_eq_two hR, hc, ← Nat.cast_mul,
    ← blowupCurve_choose_two_add m, Nat.cast_add] at h1
  exact (WithTop.add_left_cancel (ENat.natCast_ne_top _) h1).symm

end Regular

end Singularity

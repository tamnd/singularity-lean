/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.OneVariable.Disc
import Singularity.Monomialization.OneVariable.Krasner
import Singularity.Monomialization.Valuation.Extension

/-!
# Open disc witnesses and level-zero dependence

Section 16.2 of Volume 10 of the handbook, for a subfield `E` of `Ω` and an element `U ∈ Ω` with `ρ = dist(U, E)`. A level `j` approximant `b` gives the open disc witness `Y^q - b`, `q = p^j`, and Theorem 15.3.5 (`exists_frobeniusBarycentre`) gives the converse when `Ω` is algebraically closed. So the levels of the power approximants are the `p`-adic valuations of the degrees of the witnesses.

## Main results

* `distance_pow_le`: Remark 16.2.2, `dist(V^q, E) ≤ dist(V, E)^q` for `q = p^j`, which is `λ_0 ≤ λ_j` for `V = U` and `λ_j ≤ λ_{j+1}` for `V = U^{p^j}`.
* `exists_isPowerApproximant_iff`: Remark 16.2.2, a level `j` approximant at radius `ρ` exists exactly when `dist(U^q, E) < ρ^q`, that is, when `λ_j > λ_0` for `ρ = dist(U, E)`.
* `IsPowerApproximant.absVal_sub_eq` and `IsPowerApproximant.isPseudoLimit`: Remark 16.2.2, for a level `j` approximant `b` at radius `dist(U, E)` and `η^{p^j} = b`, `|η - c| = |U - c|` for every `c ∈ E`, so `η` is a limit of every pseudo-Cauchy sequence in `E` that `U` is a limit of: dependence in the sense of Volume 9.
* `not_isPowerApproximant_zero`: there is no level `0` approximant at radius `dist(U, E)`, Corollary 15.3.6.
* `isOpenDiscWitness_X_pow_sub_C`: a level `j` approximant `b` gives the open disc witness `Y^q - b` of degree `q`.
* `IsPowerApproximant.pow`: a level `j` approximant `b` gives the level `j + 1` approximant `b^p`.
* `levelZeroDependence_tfae`: Theorem 16.2.1, level-zero dependence.
* `exists_isPowerApproximant_iff_isOpenDiscWitness`: Corollary 16.2.3(a).
* `exists_isOpenDiscWitness_iff` and `setOf_isPowerApproximant_eq`: Corollary 16.2.3(b).
* `not_exists_isOpenDiscWitness_iff`: Corollary 16.2.3(c).

## Choices

The book writes `λ_j = p^{-j} sup_{c ∈ E} ν(U^{p^j} - c)` with `ν = -log |·|`. Here the exponents are not named: `λ_j` is `-p^{-j} log dist(U^{p^j}, E)`, and every statement about the `λ_j` is a statement about the distances `dist(U^{p^j}, E)` and `dist(U, E)^{p^j}`. The degree `m` of a witness with `v_p(m) = j` is written `m = p^j m'` with `p ∤ m'`, as in `exists_frobeniusBarycentre`, and the statement on least levels in Corollary 16.2.3(b) is the equality of the two sets of levels, from which the equality of their least elements follows.

The worked example at the end of Section 16.2 is not formalized: its states come from Chapter 15 and Examples 16.5.5 and 16.6.5.
-/

open Polynomial
open scoped NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ] {p : ℕ}
  {E : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}

/-- Remark 16.2.2 of Volume 10: for `p` the characteristic exponent of `k` and `q = p^j`, `dist(V^q, E) ≤ dist(V, E)^q`, since `|V^q - c^q| = |V - c|^q` for `c ∈ E`. For `V = U` this is `λ_0 ≤ λ_j`, and for `V = U^{p^j}` and `j = 1` it is `λ_j ≤ λ_{j+1}`. -/
theorem distance_pow_le [ExpChar k p] (V : HahnSeries ℝ κ) (j : ℕ) :
    distance E (V ^ p ^ j) ≤ distance E V ^ p ^ j := by
  have h : distance E V ^ p ^ j = ⨅ c : E, absVal (V - (c : HahnSeries ℝ κ)) ^ p ^ j :=
    Monotone.map_ciInf_of_continuousAt (f := fun x : ℝ≥0 => x ^ p ^ j)
      (continuous_pow _).continuousAt (pow_left_mono _) (OrderBot.bddBelow _)
  rw [h]
  exact le_ciInf fun c => (distance_le (pow_mem c.2 (p ^ j))).trans_eq
    (absVal_pow_sub_pow (k := k) p V c j)

/-- Remark 16.2.2 of Volume 10: `E` has a level `j` approximant of `U` at radius `ρ` exactly when `dist(U^q, E) < ρ^q`, where `q = p^j`. For `ρ = dist(U, E)` this says `λ_j > λ_0`. -/
theorem exists_isPowerApproximant_iff {ρ : ℝ≥0} {j : ℕ} :
    (∃ b, IsPowerApproximant p E U ρ j b) ↔ distance E (U ^ p ^ j) < ρ ^ p ^ j :=
  ⟨fun ⟨_, hb, hlt⟩ => (distance_le hb).trans_lt hlt, fun h => by
    obtain ⟨b, hb, hlt⟩ := exists_lt_of_distance_lt h
    exact ⟨b, hb, hlt⟩⟩

/-- Remark 16.2.2 of Volume 10: if `b` is a level `j` approximant of `U` at radius `ρ = dist(U, E)` and `η^q = b`, `q = p^j`, then `|U - η| < ρ`, since `|U - η|^q = |U^q - b| < ρ^q`. In additive terms `ν(U - η) > λ_0`. -/
theorem IsPowerApproximant.absVal_sub_lt [ExpChar k p] {j : ℕ} {b η : HahnSeries ℝ κ}
    (hb : IsPowerApproximant p E U (distance E U) j b) (hη : η ^ p ^ j = b) :
    absVal (U - η) < distance E U := by
  have h := hb.2
  rwa [← hη, absVal_pow_sub_pow_lt_iff (k := k) p] at h

/-- Remark 16.2.2 of Volume 10: if `b` is a level `j` approximant of `U` at radius `dist(U, E)` and `η^q = b`, `q = p^j`, then `|η - c| = |U - c|` for every `c ∈ E`, since `|U - η| < dist(U, E) ≤ |U - c|`. -/
theorem IsPowerApproximant.absVal_sub_eq [ExpChar k p] {j : ℕ} {b η c : HahnSeries ℝ κ}
    (hb : IsPowerApproximant p E U (distance E U) j b) (hη : η ^ p ^ j = b) (hc : c ∈ E) :
    absVal (η - c) = absVal (U - c) := by
  rw [← sub_add_sub_cancel η U c]
  refine absVal.map_add_eq_of_lt_right ?_
  rw [Valuation.map_sub_swap]
  exact (hb.absVal_sub_lt hη).trans_le (distance_le hc)

/-- **Remark 16.2.2 of Volume 10, dependence in the sense of Volume 9.** If `U` is a limit of a pseudo-Cauchy sequence `(c_n)` in `E` (Definition 4.6.1), `b` is a level `j` approximant of `U` at radius `dist(U, E)` and `η^q = b`, `q = p^j`, then `η` is again a limit of `(c_n)`, with `η^q = b ∈ E`. For `j = 1` and condition (a) of Theorem 16.2.1 this is dependence in the sense of Volume 9, Definition 14.26.1: the sequence has a limit `η` with `η^p` in the field. -/
theorem IsPowerApproximant.isPseudoLimit [ExpChar k p] {ι : Type*} [LinearOrder ι]
    [SuccOrder ι] {a : ι → HahnSeries ℝ κ} (ha : ∀ i, a i ∈ E)
    (hU : IsPseudoLimit (absVal (κ := κ)) a U) {j : ℕ} {b η : HahnSeries ℝ κ}
    (hb : IsPowerApproximant p E U (distance E U) j b) (hη : η ^ p ^ j = b) :
    IsPseudoLimit (absVal (κ := κ)) a η ∧ η ^ p ^ j ∈ E := by
  obtain ⟨ρ₀, h⟩ := hU
  refine ⟨⟨ρ₀, fun ρ hρ => ?_⟩, hη ▸ hb.1⟩
  rw [← h ρ hρ]
  exact hb.absVal_sub_eq hη (ha ρ)

/-- Corollary 15.3.6 of Volume 10, used in Corollary 16.2.3(b): there is no level `0` approximant of `U` at radius `dist(U, E)`, since it would be an element `b ∈ E` with `|U - b| < dist(U, E)`. -/
theorem not_isPowerApproximant_zero (b : HahnSeries ℝ κ) :
    ¬ IsPowerApproximant p E U (distance E U) 0 b := fun ⟨hb, hlt⟩ => by
  rw [pow_zero, pow_one, pow_one] at hlt
  exact (distance_le hb).not_gt hlt

/-- Theorem 16.2.1 of Volume 10, (a) implies (b), for any level: for `p` the characteristic exponent of `k`, a level `j` approximant `b ∈ E` of `U` at radius `dist(U, E)` gives the open disc witness `Y^q - b` of degree `q = p^j`. Its roots `τ` have `τ^q = b`, so `|U - τ|^q = |U^q - b| < dist(U, E)^q`. -/
theorem isOpenDiscWitness_X_pow_sub_C [ExpChar k p] {j : ℕ} {b : HahnSeries ℝ κ}
    (hb : IsPowerApproximant p E U (distance E U) j b) :
    IsOpenDiscWitness E U (X ^ p ^ j - C (⟨b, hb.1⟩ : E)) := by
  have hlt := hb.2
  have hq : p ^ j ≠ 0 := pow_ne_zero j (expChar_pos k p).ne'
  refine ⟨pos_iff_ne_zero.2 fun h => ?_, monic_X_pow_sub_C _ hq, ?_, fun τ hτ => ?_⟩
  · rw [h, zero_pow hq] at hlt
    exact not_lt_zero hlt
  · rw [natDegree_X_pow_sub_C]
    exact Nat.one_le_iff_ne_zero.2 hq
  have hτb := (mem_roots'.1 hτ).2
  simp only [IsRoot.def, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, eval_sub, eval_pow,
    eval_X, eval_C, IntermediateField.algebraMap_apply, sub_eq_zero] at hτb
  rw [← absVal_pow_sub_pow_lt_iff (k := k) p U τ j, hτb]
  exact hlt

/-- Corollary 16.2.3(a) of Volume 10, the Frobenius step: for `p` the characteristic exponent of `k`, a level `j` approximant `b` of `U` at radius `ρ` gives the level `j + 1` approximant `b^p`, since `|U^{pq} - b^p| = |U^q - b|^p < ρ^{pq}`. -/
theorem IsPowerApproximant.pow [ExpChar k p] {ρ : ℝ≥0} {j : ℕ} {b : HahnSeries ℝ κ}
    (h : IsPowerApproximant p E U ρ j b) : IsPowerApproximant p E U ρ (j + 1) (b ^ p) := by
  refine ⟨pow_mem h.1 p, ?_⟩
  have h2 := absVal_pow_sub_pow (k := k) p (U ^ p ^ j) b 1
  rw [pow_one, ← pow_mul, ← pow_succ] at h2
  rw [h2, pow_succ, pow_mul]
  exact pow_lt_pow_left₀ h.2 zero_le (expChar_pos k p).ne'

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- **Theorem 16.2.1** of Volume 10 (level-zero dependence). Let `Ω` be algebraically closed and `p ≥ 2` the characteristic exponent of `k`. For a subfield `E` of `Ω` and `U ∈ Ω`, the following are equivalent:

(a) `E` has a level `1` approximant of `U` at radius `dist(U, E)`;

(b) `E` has an open disc witness for `U` of degree `p`;

(c) `E` has an open disc witness for `U` of some degree `m = p m'` with `p ∤ m'`, that is, with `v_p(m) = 1`. -/
theorem levelZeroDependence_tfae [ExpChar k p] (hp : 2 ≤ p) :
    [∃ b, IsPowerApproximant p E U (distance E U) 1 b,
      ∃ g, IsOpenDiscWitness E U g ∧ g.natDegree = p,
      ∃ g m, IsOpenDiscWitness E U g ∧ g.natDegree = p * m ∧ ¬ p ∣ m].TFAE := by
  tfae_have 1 → 2 := fun ⟨b, hb⟩ =>
    ⟨_, isOpenDiscWitness_X_pow_sub_C hb, by rw [natDegree_X_pow_sub_C, pow_one]⟩
  tfae_have 2 → 3 := fun ⟨g, hg, hdeg⟩ =>
    ⟨g, 1, hg, by rw [hdeg, mul_one], fun h => by have := Nat.dvd_one.1 h; omega⟩
  tfae_have 3 → 1 := fun ⟨g, m, hg, hdeg, hm⟩ =>
    exists_frobeniusBarycentre p hg (by rw [pow_one]; exact hdeg) hm
  tfae_finish

/-- **Corollary 16.2.3(a)** of Volume 10. Let `Ω` be algebraically closed and `p ≥ 2` the characteristic exponent of `k`. Then `E` has a level `j` approximant of `U` at radius `dist(U, E)` exactly when it has an open disc witness for `U` of degree `p^j`. The step from level `j` to level `j + 1` is `IsPowerApproximant.pow`. -/
theorem exists_isPowerApproximant_iff_isOpenDiscWitness [ExpChar k p] (hp : 2 ≤ p) {j : ℕ} :
    (∃ b, IsPowerApproximant p E U (distance E U) j b) ↔
      ∃ g, IsOpenDiscWitness E U g ∧ g.natDegree = p ^ j :=
  ⟨fun ⟨_, hb⟩ => ⟨_, isOpenDiscWitness_X_pow_sub_C hb, natDegree_X_pow_sub_C⟩,
    fun ⟨g, hg, hdeg⟩ => exists_frobeniusBarycentre p hg (by rw [hdeg, mul_one])
      fun h => by have := Nat.dvd_one.1 h; omega⟩

/-- **Corollary 16.2.3(b)** of Volume 10, the levels: let `Ω` be algebraically closed and `p ≥ 2` the characteristic exponent of `k`. The levels `j` of the approximants of `U` at radius `dist(U, E)` in `E` are exactly the `p`-adic valuations of the degrees of the open disc witnesses for `U` over `E`. So the two sets have the same least element, which is at least `1` by `not_isPowerApproximant_zero`. -/
theorem setOf_isPowerApproximant_eq [ExpChar k p] (hp : 2 ≤ p) :
    {j | ∃ b, IsPowerApproximant p E U (distance E U) j b} =
      {j | ∃ g m, IsOpenDiscWitness E U g ∧ g.natDegree = p ^ j * m ∧ ¬ p ∣ m} := by
  ext j
  refine ⟨fun ⟨_, hb⟩ => ⟨_, 1, isOpenDiscWitness_X_pow_sub_C hb, ?_, fun h => ?_⟩,
    fun ⟨g, m, hg, hdeg, hm⟩ => exists_frobeniusBarycentre p hg hdeg hm⟩
  · rw [natDegree_X_pow_sub_C, mul_one]
  · have := Nat.dvd_one.1 h
    omega

/-- **Corollary 16.2.3(b)** of Volume 10, existence: let `Ω` be algebraically closed and `p ≥ 2` the characteristic exponent of `k`. Then `E` has an open disc witness for `U` exactly when it has an approximant of `U` at radius `dist(U, E)` at some level. -/
theorem exists_isOpenDiscWitness_iff [ExpChar k p] (hp : 2 ≤ p) :
    (∃ g, IsOpenDiscWitness E U g) ↔ ∃ j b, IsPowerApproximant p E U (distance E U) j b := by
  refine ⟨fun ⟨g, hg⟩ => ?_, fun ⟨_, _, hb⟩ => ⟨_, isOpenDiscWitness_X_pow_sub_C hb⟩⟩
  obtain ⟨j, m, hm, hdeg⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.one_le_iff_ne_zero.1 hg.2.2.1) p (by omega)
  exact ⟨j, exists_frobeniusBarycentre p hg hdeg hm⟩

/-- **Corollary 16.2.3(c)** of Volume 10. Let `Ω` be algebraically closed and `p ≥ 2` the characteristic exponent of `k`. Then `E` has no open disc witness for `U` exactly when `dist(U^q, E) = dist(U, E)^q` for every `q = p^j`, that is, when `λ_j = λ_0` for every `j ≥ 0`. -/
theorem not_exists_isOpenDiscWitness_iff [ExpChar k p] (hp : 2 ≤ p) :
    (¬ ∃ g, IsOpenDiscWitness E U g) ↔ ∀ j, distance E (U ^ p ^ j) = distance E U ^ p ^ j := by
  rw [exists_isOpenDiscWitness_iff hp]
  refine ⟨fun h j => (distance_pow_le U j).antisymm (not_lt.1 fun hlt =>
    h ⟨j, exists_isPowerApproximant_iff.2 hlt⟩), fun h ⟨j, b, hb⟩ =>
    (exists_isPowerApproximant_iff.1 ⟨b, hb⟩).ne (h j)⟩

end Singularity.Monomialization

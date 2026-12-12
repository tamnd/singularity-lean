/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Singularity.Charts.HahnPerfect
import Singularity.Monomialization.Basic.Setting

/-!
# The Frobenius twist to level `0`

In the proof of Statement C (Section 21.3 of Volume 10), the boundary law of Lemma AB is proved at a bounded level: the axes `x_i` and the centres lie in `(K^h)^{1/p^m}`. With only `(1 + ε)` separation it needs `(1 + ε)^{D+1} ϑ^{1/p^m} < 1`, where `ϑ < 1` is the ratio of the group law and `D` is the degree of the letters, so the allowed `ε` shrinks with `m`. This file proves Lemma FT of the cycle exclusion (item P9 of Lemma AB): the Frobenius `y = x^{p^m}` moves the problem to level `0` with a margin that does not depend on `m`.

* `dist(U^{p^m}, L) = dist(U, L^{1/p^m})^{p^m}` over a perfect residue field, where `L^{1/p^m}` is the field of the elements whose `p^m`-th power lies in `L`. One inequality holds for every residue field.
* A letter `H(a; x)` becomes `H^{(p^m)}(a^{p^m}; x^{p^m})`, with the Frobenius applied to the coefficients, and the total degree `D` does not change.
* The level `m` condition `(1 + ε)^{D+1} ϑ^{1/p^m} < 1` is the level `0` condition `((1 + ε)^{p^m})^{D+1} ϑ < 1` for the separation ratio of `y`. So the margin needed at level `0` is `ϑ^{-1/(D+1)} - 1`.

## Main results

* `Singularity.Charts.FrobeniusTwist.rootField`: the field `L^{1/p^m}`.
* `Singularity.Charts.FrobeniusTwist.absVal_pow_sub_pow`: `|x^{p^m} - y^{p^m}| = |x - y|^{p^m}`.
* `Singularity.Charts.FrobeniusTwist.distance_pow_le` and `Singularity.Charts.FrobeniusTwist.distance_pow`: the distance part.
* `Singularity.Charts.FrobeniusTwist.aeval_pow` and `Singularity.Charts.FrobeniusTwist.totalDegree_map_iterateFrobenius`: the letter part.
* `Singularity.Charts.FrobeniusTwist.pow_mul_rpow_lt_one_iff`: the margin part.
-/

universe u

open Singularity.Monomialization NNReal

namespace Singularity.Charts.FrobeniusTwist

variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

local notation "Ω" => HahnSeries ℝ κ

omit [Algebra k κ] in
private instance expCharHahn : ExpChar Ω p := HahnField.expChar_hahnSeries p

omit [Fact p.Prime] [CharP κ p] in
private theorem pow_iInf {ι : Type*} [Nonempty ι] (f : ι → ℝ≥0) (n : ℕ) :
    (⨅ i, f i) ^ n = ⨅ i, f i ^ n :=
  Monotone.map_ciInf_of_continuousAt (continuous_pow n).continuousAt (pow_left_mono n)
    (OrderBot.bddBelow _)

/-- The field `L^{1/p^m}` of the elements of `Ω = κ((t^ℝ))` whose `p^m`-th power lies in `L`. -/
def rootField (L : IntermediateField k Ω) (m : ℕ) : IntermediateField k Ω :=
  { carrier := {x | x ^ p ^ m ∈ L}
    mul_mem' := fun {x y} hx hy => by
      rw [Set.mem_ofPred_eq, mul_pow]
      exact L.mul_mem hx hy
    one_mem' := by simp [L.one_mem]
    add_mem' := fun {x y} hx hy => by
      rw [Set.mem_ofPred_eq, add_pow_expChar_pow]
      exact L.add_mem hx hy
    zero_mem' := by
      simp [zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero), L.zero_mem]
    algebraMap_mem' := fun c => by
      rw [Set.mem_ofPred_eq, ← map_pow]
      exact L.algebraMap_mem _
    inv_mem' := fun x hx => by
      rw [Set.mem_ofPred_eq, inv_pow]
      exact L.inv_mem hx }

theorem mem_rootField {L : IntermediateField k Ω} {m : ℕ} {x : Ω} :
    x ∈ rootField p L m ↔ x ^ p ^ m ∈ L :=
  Iff.rfl

omit [Algebra k κ] in
/-- `|x^{p^m} - y^{p^m}| = |x - y|^{p^m}`. -/
theorem absVal_pow_sub_pow (m : ℕ) (x y : Ω) :
    absVal (x ^ p ^ m - y ^ p ^ m) = absVal (x - y) ^ p ^ m := by
  rw [← sub_pow_expChar_pow, map_pow]

/-- **Lemma FT, distance part, one inequality.** `dist(U^{p^m}, L) ≤ dist(U, L^{1/p^m})^{p^m}` for every residue field. -/
theorem distance_pow_le (L : IntermediateField k Ω) (m : ℕ) (U : Ω) :
    distance L (U ^ p ^ m) ≤ distance (rootField p L m) U ^ p ^ m := by
  rw [distance, distance, pow_iInf]
  refine le_ciInf fun d => ?_
  rw [← absVal_pow_sub_pow]
  exact ciInf_le (OrderBot.bddBelow _) (⟨_, d.2⟩ : L)

/-- **Lemma FT, distance part.** Over a perfect residue field, `dist(U^{p^m}, L) = dist(U, L^{1/p^m})^{p^m}`. -/
theorem distance_pow [PerfectRing κ p] (L : IntermediateField k Ω) (m : ℕ) (U : Ω) :
    distance L (U ^ p ^ m) = distance (rootField p L m) U ^ p ^ m := by
  have := HahnField.perfectRing (Γ := ℝ) (κ := κ) p fun γ =>
    ⟨γ / p, by
      have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
      rw [nsmul_eq_mul]
      field_simp⟩
  refine le_antisymm (distance_pow_le p L m U) ?_
  rw [distance, distance, pow_iInf]
  refine le_ciInf fun c => ?_
  obtain ⟨d, hd⟩ := (bijective_iterateFrobenius Ω p m).2 (c : Ω)
  rw [iterateFrobenius_def] at hd
  have hdL : d ∈ rootField p L m := by
    rw [mem_rootField, hd]
    exact c.2
  rw [← hd, absVal_pow_sub_pow]
  exact ciInf_le (OrderBot.bddBelow _) (⟨d, hdL⟩ : rootField p L m)

omit [Algebra k κ] in
/-- **Lemma FT, letter part.** The letter `H(a; x)` becomes `H^{(p^m)}(a^{p^m}; x^{p^m})`, with the Frobenius applied to the coefficients. -/
theorem aeval_pow {ι : Type*} (m : ℕ) (P : MvPolynomial ι Ω) (x : ι → Ω) :
    MvPolynomial.eval x P ^ p ^ m =
      MvPolynomial.eval (fun i => x i ^ p ^ m) (P.map (iterateFrobenius Ω p m)) := by
  have h := MvPolynomial.eval₂_comp_left (iterateFrobenius Ω p m) (RingHom.id Ω) x P
  rw [RingHom.comp_id] at h
  rw [MvPolynomial.eval_map, ← iterateFrobenius_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, h]
  rfl

omit [Algebra k κ] in
/-- **Lemma FT, letter part.** The Frobenius twist keeps the total degree `D` of a letter. -/
theorem totalDegree_map_iterateFrobenius {ι : Type*} (m : ℕ) (P : MvPolynomial ι Ω) :
    (P.map (iterateFrobenius Ω p m)).totalDegree = P.totalDegree := by
  rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective _ (iterateFrobenius_inj Ω p m)]

omit [Fact p.Prime] [CharP κ p] in
/-- **Lemma FT, margin part.** The level `m` condition `(1 + ε)^{D+1} ϑ^{1/p^m} < 1` is the level `0` condition `((1 + ε)^{p^m})^{D+1} ϑ < 1`, for `a = 1 + ε` and `q = p^m`. -/
theorem pow_mul_rpow_lt_one_iff (a ϑ : ℝ≥0) (D q : ℕ) (hq : q ≠ 0) :
    a ^ (D + 1) * ϑ ^ ((q : ℝ)⁻¹) < 1 ↔ (a ^ q) ^ (D + 1) * ϑ < 1 := by
  rw [← pow_lt_one_iff_of_nonneg (by positivity) hq, mul_pow, NNReal.rpow_inv_natCast_pow ϑ hq,
    ← pow_mul, ← pow_mul, mul_comm (D + 1) q]

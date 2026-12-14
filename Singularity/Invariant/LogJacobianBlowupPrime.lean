/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.LogJacobianBlowupPoint

/-!
# The transformation law at each point of the chart

Let `k` be a field of characteristic `p`, and let `π₀ = pointChart j 0` be the chart of `x_j` of
the blowup of the origin of `k[x]`, with no translation. The exceptional divisor of the chart is
`x_j = 0`. Its points are the prime ideals `P` of `k[x]` with `x_j ∈ P`. The closed points of the
exceptional divisor are the maximal ideals that contain `x_j`. A closed point is `k`-rational if
its residue field is `k`, and in general it is not.

Theorem 3.11 of research note 03 says that at each point `x'` of the chart over the origin,
translated or not,

  `Θ_{E'}(g') = x_j^(-p) π^*Θ_C(g) O_{x'}`,

with `π₀(g) = x_j^p g'`. The new divisor `E'` is the exceptional divisor `x_j = 0` together with
the strict transforms `x_i = 0`, `i ∈ E`, that pass through `x'`. At the point `P` the strict
transform of `x_i = 0` passes through `P` if and only if `x_i ∈ P`. So `E'` is the set
`primeDivisor Δ j P = {j} ∪ {i ∈ Δ : i ≠ j, x_i ∈ P}`.

The library has the law at the `k`-rational points `t` with `t_j = 0`
(`map_logJacobian_eq_map_pointChart_zero`). This file proves the law at each point `P` of the
exceptional divisor of the chart, in the local ring `O_P = k[x]_P`:

  `(x_j^p) Θ_{E'}(g') O_P = π₀(Θ_C(g)) O_P`.

This covers the closed points that are not `k`-rational, with no extension of `k`, and also the
points that are not closed. The file also gives the law in the form of the note, with `x_j^(-p)`:
an element `f` of `O_P` is in `Θ_{E'}(g') O_P` if and only if `x_j^p f` is in `π₀(Θ_C(g)) O_P`.

The proof. Let `t_i = 0` if `x_i ∈ P` and `t_i = 1` if not (`primePoint P`). Then `t_j = 0`, and
the new divisor `blowupDivisor Δ j t` of the rational point `t` is `primeDivisor Δ j P`. The two
inclusions of the law at `t` are equalities in `k[x]` up to the factor
`v = τ_(-t)(blowupUnit Δ j t)`. This factor is the product of the `x_i` over the `i ∈ Δ` with
`i ≠ j` and `x_i ∉ P` (`translateBy_neg_blowupUnit`). Since `P` is prime, `v ∉ P`, so `v` is a unit
in `O_P`.

## Main definitions

* `primeDivisor Δ j P`: the new divisor `E'` at the point `P`.
* `primePoint P`: the rational point `t` with `t_i = 0` if and only if `x_i ∈ P`.

## Main results

* `translateBy_neg_blowupUnit`: `τ_(-t)(blowupUnit Δ j t) = ∏ x_i`.
* `primeDivisor_chartPointIdeal`: at a `k`-rational point `t`, `E'` is `blowupDivisor Δ j t`.
* `map_logJacobian_eq_map_pointChart_prime`: Theorem 3.11 of research note 03 as an equality of
  ideals of `O_P`, for each prime `P` of `k[x]` with `x_j ∈ P`.
* `mem_map_logJacobian_prime_iff`: the same law in the form `Θ_{E'}(g') = x_j^(-p) π^*Θ_C(g)`.

## What is not proved

The law is proved for `g ∈ k[x]` and in the local rings of `k[x]`. The form of the note for a
power series `g ∈ k[[x]]` and the local rings of the blowup of `Spec k[[x]]` is not proved.

## References

* Research note 03, Section 3.5: Definition 3.10 and Theorem 3.11.
* Volume 7, Section 3.2 of the handbook: Theorem 3.2.3.
-/

open MvPolynomial

namespace Singularity

section Point

variable {σ k : Type*} [Field k]

open Classical in
/-- **The new divisor at the point `P`** of the exceptional divisor of the `x_j`-chart: the index
`j` of the exceptional divisor, and the `i ∈ Δ` with `i ≠ j` and `x_i ∈ P`. These are the
components of the transformed divisor that pass through `P`. -/
noncomputable def primeDivisor [DecidableEq σ] (Δ : Finset σ) (j : σ)
    (P : Ideal (MvPolynomial σ k)) : Finset σ :=
  insert j (Δ.filter fun i => i ≠ j ∧ X i ∈ P)

theorem mem_primeDivisor [DecidableEq σ] {Δ : Finset σ} {j : σ} {P : Ideal (MvPolynomial σ k)}
    {i : σ} : i ∈ primeDivisor Δ j P ↔ i = j ∨ (i ∈ Δ ∧ i ≠ j ∧ X i ∈ P) := by
  classical
  simp [primeDivisor, Finset.mem_insert, Finset.mem_filter]

open Classical in
/-- **The rational point of a prime**: `t_i = 0` if `x_i ∈ P`, and `t_i = 1` if not. -/
noncomputable def primePoint (P : Ideal (MvPolynomial σ k)) : σ → k :=
  fun i => if X i ∈ P then 0 else 1

theorem primePoint_eq_zero_iff {P : Ideal (MvPolynomial σ k)} {i : σ} :
    primePoint P i = 0 ↔ X i ∈ P := by
  classical
  unfold primePoint
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun h1 => absurd h1 one_ne_zero, fun h1 => absurd h1 h⟩

variable [DecidableEq σ] [DecidableEq k]

/-- The new divisor of the rational point `primePoint P` is the new divisor of `P`. -/
theorem blowupDivisor_primePoint (Δ : Finset σ) (j : σ) (P : Ideal (MvPolynomial σ k)) :
    blowupDivisor Δ j (primePoint P) = primeDivisor Δ j P := by
  ext i
  rw [mem_blowupDivisor, mem_primeDivisor, primePoint_eq_zero_iff]

/-- At a `k`-rational point `t`, the new divisor of the maximal ideal of `t` is the new divisor
`blowupDivisor Δ j t` of the library. -/
theorem primeDivisor_chartPointIdeal (Δ : Finset σ) (j : σ) (t : σ → k) :
    primeDivisor Δ j (chartPointIdeal k t) = blowupDivisor Δ j t := by
  ext i
  rw [mem_blowupDivisor, mem_primeDivisor, chartPointIdeal, RingHom.mem_ker, eval_X]

/-- The factor of the second inclusion of the law at the point `t`:
`τ_(-t)(blowupUnit Δ j t)` is the product of the `x_i` over the `i ∈ Δ` with `i ≠ j` and
`t_i ≠ 0`. -/
theorem translateBy_neg_blowupUnit (Δ : Finset σ) (j : σ) (t : σ → k) :
    translateBy (-t) (blowupUnit Δ j t) = ∏ i ∈ Δ.filter (fun i => i ≠ j ∧ t i ≠ 0), X i := by
  rw [blowupUnit, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_add, translateBy_X, algHom_C, algebraMap_eq, Pi.neg_apply, map_neg]
  ring

/-- The factor of the second inclusion of the law at `primePoint P` is not in `P`. -/
theorem translateBy_neg_blowupUnit_primePoint_notMem (Δ : Finset σ) (j : σ)
    (P : Ideal (MvPolynomial σ k)) [P.IsPrime] :
    translateBy (-primePoint P) (blowupUnit Δ j (primePoint P)) ∉ P := by
  rw [translateBy_neg_blowupUnit, Ideal.IsPrime.prod_mem_iff]
  rintro ⟨i, hi, hiP⟩
  exact (Finset.mem_filter.mp hi).2.2 (primePoint_eq_zero_iff.mpr hiP)

variable [Fintype σ] (p : ℕ) [CharP k p] {Δ : Finset σ} {j : σ} {g g' : MvPolynomial σ k}

/-- **The transformation law at each point of the chart** (research note 03, Theorem 3.11;
Volume 7, Section 3.2 of the handbook, Theorem 3.2.3). Let `π₀ = pointChart j 0`, let `P` be a
prime ideal of `k[x]` with `x_j ∈ P`, that is a point of the exceptional divisor of the chart, and
let `π₀(g) = x_j^p g'`. In the local ring `O_P` of `k[x]` at `P`,
`(x_j^p) Θ_{E'}(g') O_P = π₀(Θ_C(g)) O_P`, with `E' = primeDivisor Δ j P`. The point `P` can be
translated, can be closed and not `k`-rational, and can be not closed. -/
theorem map_logJacobian_eq_map_pointChart_prime (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hjP : X j ∈ P) (hg : pointChart j 0 g = X j ^ p * g') :
    Ideal.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime P))
        (Ideal.span {X j ^ p} * logJacobian (primeDivisor Δ j P) g') =
      Ideal.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime P))
        (Ideal.map (pointChart j 0) (logJacobianTangent Δ g)) := by
  rw [← blowupDivisor_primePoint Δ j P]
  set L := algebraMap (MvPolynomial σ k) (Localization.AtPrime P)
  set t := primePoint P
  have ht : t j = 0 := primePoint_eq_zero_iff.mpr hjP
  refine le_antisymm ?_
    (Ideal.map_mono (map_pointChart_zero_logJacobianTangent_le_span_mul p ht hg))
  have hu : Ideal.map L (Ideal.span {translateBy (-t) (blowupUnit Δ j t)}) = ⊤ := by
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top]
    exact IsLocalization.map_units (Localization.AtPrime P)
      (⟨_, translateBy_neg_blowupUnit_primePoint_notMem Δ j P⟩ : P.primeCompl)
  calc Ideal.map L (Ideal.span {X j ^ p} * logJacobian (blowupDivisor Δ j t) g')
      = Ideal.map L (Ideal.span {X j ^ p} * Ideal.span {translateBy (-t) (blowupUnit Δ j t)} *
          logJacobian (blowupDivisor Δ j t) g') := by
        rw [Ideal.map_mul, Ideal.map_mul, Ideal.map_mul, hu, Ideal.mul_top]
    _ = Ideal.map L (Ideal.span {X j ^ p * translateBy (-t) (blowupUnit Δ j t)} *
          logJacobian (blowupDivisor Δ j t) g') := by
        rw [Ideal.span_singleton_mul_span_singleton]
    _ ≤ Ideal.map L (Ideal.map (pointChart j 0) (logJacobianTangent Δ g)) :=
        Ideal.map_mono (span_mul_logJacobian_le_map_pointChart_zero p ht hg)

/-- **The transformation law in the form of the note** (research note 03, Theorem 3.11):
`Θ_{E'}(g') O_P = x_j^(-p) π₀(Θ_C(g)) O_P`. An element `f` of the local ring `O_P` is in
`Θ_{E'}(g') O_P` if and only if `x_j^p f` is in `π₀(Θ_C(g)) O_P`. -/
theorem mem_map_logJacobian_prime_iff (P : Ideal (MvPolynomial σ k)) [P.IsPrime]
    (hjP : X j ∈ P) (hg : pointChart j 0 g = X j ^ p * g') (f : Localization.AtPrime P) :
    f ∈ Ideal.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime P))
        (logJacobian (primeDivisor Δ j P) g') ↔
      algebraMap (MvPolynomial σ k) (Localization.AtPrime P) (X j ^ p) * f ∈
        Ideal.map (algebraMap (MvPolynomial σ k) (Localization.AtPrime P))
          (Ideal.map (pointChart j 0) (logJacobianTangent Δ g)) := by
  set L := algebraMap (MvPolynomial σ k) (Localization.AtPrime P)
  haveI : IsDomain (Localization.AtPrime P) := IsLocalization.isDomain_of_atPrime _ P
  have hne : L (X j ^ p) ≠ 0 :=
    (map_ne_zero_iff L (IsLocalization.injective (Localization.AtPrime P)
      P.primeCompl_le_nonZeroDivisors)).mpr (pow_ne_zero p (X_ne_zero j))
  rw [← map_logJacobian_eq_map_pointChart_prime p P hjP hg, Ideal.map_mul, Ideal.map_span,
    Set.image_singleton, Ideal.mem_span_singleton_mul]
  constructor
  · exact fun hf => ⟨f, hf, rfl⟩
  · rintro ⟨z, hz, e⟩
    rwa [← mul_left_cancel₀ hne e]

end Point

end Singularity

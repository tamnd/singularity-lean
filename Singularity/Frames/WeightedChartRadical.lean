/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The radical identity of Lemma 11.13, Step 3

This file holds a piece of local algebra used in Step 3 of Lemma 11.13 of the resolution of
varieties (step c5 of the chart lemma of item L11 of the plan for Statement P, issue #1432).

In a local ring of the weighted chart with the weights `1, 2e, 3e`, write `u = j/φ0`,
`v = φ0^n0/j` and `y i = x i / j^(3e)`. If `φ0^t2 = a + j^(2e) f'` with `f'` in the maximal ideal
and `t2 ≤ 2e`, and `a x_1 ⋯ x_r` lies in the radical of `p`, while `p` is a multiple of `φ0` and of
every `y i`, then the radicals of `p` and of `φ0 y_1 ⋯ y_r` agree. The proof is ring arithmetic:
`a` is `φ0^t2` times a unit, the powers of `j` are traded for powers of `φ0` through `u` and `v`,
and a power of `p` is a multiple of `φ0 y_1 ⋯ y_r`.

Property (E2) of the paper, used in Step 2, is `Singularity.exists_mem_span_singleton_eq`.

## Main results

* `Singularity.radical_span_singleton_eq_of_weights`: the radical identity of Step 3.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

/-- The radical identity of Lemma 11.13, Step 3, in the local ring `R` of the chart, with
`u = j/φ0`, `v = φ0^n0/j`, `y i = x i / j^(3e)` and `f = j^(2e) f'` (Step 0(c): `φ0^t2 = a + f`). -/
theorem radical_span_singleton_eq_of_weights {R : Type*} [CommRing R] [IsLocalRing R]
    {r e t2 n0 : ℕ} {p φ0 j u v a f' : R} {x y : Fin r → R} (hu : u * φ0 = j)
    (hv : v * j = φ0 ^ n0) (hy : ∀ i, x i = j ^ (3 * e) * y i)
    (hf' : f' ∈ IsLocalRing.maximalIdeal R) (ht : φ0 ^ t2 = a + j ^ (2 * e) * f')
    (hte : t2 ≤ 2 * e) (ha : a * ∏ i, x i ∈ (Ideal.span {p}).radical)
    (hpφ : p ∈ Ideal.span {φ0}) (hpy : ∀ i, p ∈ Ideal.span {y i}) :
    (Ideal.span {p}).radical = (Ideal.span {φ0 * ∏ i, y i}).radical := by
  -- `a` is `φ0^t2` times the unit `1 - u^t2 j^d f'`, where `2e = t2 + d`.
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hte
  have hj : j ^ (2 * e) = u ^ t2 * j ^ d * φ0 ^ t2 := by
    rw [hd, ← hu]
    ring
  have hW : IsUnit (1 - u ^ t2 * j ^ d * f') :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _
      ((IsLocalRing.mem_maximalIdeal _).1 (Ideal.mul_mem_left _ _ hf'))
  obtain ⟨W, hW⟩ := hW.exists_left_inv
  have haW : a = (1 - u ^ t2 * j ^ d * f') * φ0 ^ t2 := by
    linear_combination -ht - f' * hj
  have hx : ∏ i, x i = (j ^ (3 * e)) ^ r * ∏ i, y i := by
    simp only [hy, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Multiply by `W` and `v^(3er)`: a power of `φ0` times `∏ y` lies in the radical of `p`.
  have hK : φ0 ^ (n0 * (3 * e) * r + t2) * ∏ i, y i ∈ (Ideal.span {p}).radical := by
    have h := Ideal.mul_mem_left _ (W * (v ^ (3 * e)) ^ r) ha
    rw [hx, haW] at h
    have hφ : φ0 ^ (n0 * (3 * e) * r + t2) = ((v * j) ^ (3 * e)) ^ r * φ0 ^ t2 := by
      rw [hv]
      ring
    convert h using 1
    rw [hφ]
    linear_combination -(((v * j) ^ (3 * e)) ^ r * φ0 ^ t2 * ∏ i, y i) * hW
  have h1 : φ0 * ∏ i, y i ∈ (Ideal.span {p}).radical := by
    refine Ideal.mem_radical_of_pow_mem (m := n0 * (3 * e) * r + t2 + 1) ?_
    have h := Ideal.mul_mem_right (φ0 * (∏ i, y i) ^ (n0 * (3 * e) * r + t2)) _ hK
    convert h using 1
    ring
  -- Conversely `p^(r+1)` is a multiple of `φ0 ∏ y`.
  have h2 : p ∈ (Ideal.span {φ0 * ∏ i, y i}).radical := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hpφ
    choose b hb using fun i => Ideal.mem_span_singleton'.1 (hpy i)
    refine ⟨r + 1, Ideal.mem_span_singleton'.2 ⟨c * ∏ i, b i, ?_⟩⟩
    calc (c * ∏ i, b i) * (φ0 * ∏ i, y i) = c * φ0 * ∏ i, (b i * y i) := by
          rw [Finset.prod_mul_distrib]
          ring
      _ = p ^ (r + 1) := by
          simp only [hb, hc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
  exact le_antisymm (Ideal.radical_le_radical_iff.2 ((Ideal.span_singleton_le_iff_mem _).2 h2))
    (Ideal.radical_le_radical_iff.2 ((Ideal.span_singleton_le_iff_mem _).2 h1))

end Singularity

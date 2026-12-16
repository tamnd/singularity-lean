/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.PushClauses

/-!
# Rescaling a coefficient family

Let `c` be a coefficient family of twist polynomials, normalized at the top `p`-degree `D`, and
let `ν` be an element of `K(a)` with `|ν| ≤ 1`. Multiplying `c i j d` by `ν ^ (p ^ D - p ^ d)`
gives a family that is again bounded and top-normalized, with the same top block. Evaluating its
twist polynomials at `ν • z` gives `ν ^ p ^ D` times the twist polynomials of `c` at `z`. This is
how a twist system at a point `z` meets a chart parameter `ν • z`.

## Main definitions

* `Letter.rescaleCoeff p c ν`: the family `c i j d * ν ^ (p ^ D - p ^ d)`.

## Main results

* `Letter.rescaleCoeff_last`: the top block of `rescaleCoeff p c ν` is the top block of `c`.
* `Letter.eval_smul_twistPoly_rescaleCoeff`: for `0 < p`, the twist polynomials of
  `rescaleCoeff p c ν` at `ν • z` are `ν ^ p ^ D` times those of `c` at `z`.
* `Letter.IsLetterCharacterBound.rescale`: rescaling by `ν ∈ K(a)` with `|ν| ≤ 1` keeps a family
  bounded and top-normalized.

## The proof

The identity is termwise: `ν ^ (p ^ D - p ^ d) * ν ^ p ^ d = ν ^ p ^ D` since `p ^ d ≤ p ^ D`
when `0 < p`. At `d = D` the factor is `ν ^ 0 = 1`, so the top block is unchanged, and the
coefficients stay in `K(a)` with absolute value at most `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal MvPolynomial

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The coefficient family `c` rescaled by `ν`: `c i j d` is multiplied by
`ν ^ (p ^ D - p ^ d)`. -/
noncomputable def rescaleCoeff (p : ℕ) {e D : ℕ}
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ) (ν : HahnSeries ℝ κ) :
    Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ :=
  fun i j d => c i j d * ν ^ (p ^ D - p ^ (d : ℕ))

/-- The top block of a rescaled family is the top block of the family. -/
@[simp]
theorem rescaleCoeff_last (p : ℕ) {e D : ℕ}
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ) (ν : HahnSeries ℝ κ) (i : Fin e)
    (j : Fin e ⊕ Fin e) : rescaleCoeff p c ν i j (Fin.last D) = c i j (Fin.last D) := by
  simp only [rescaleCoeff, Fin.val_last, Nat.sub_self, pow_zero, mul_one]

/-- **Evaluation of a rescaled twist system.** For `0 < p`, the `i`-th twist polynomial of
`rescaleCoeff p c ν` at `ν • z` is `ν ^ p ^ D` times the `i`-th twist polynomial of `c` at `z`. -/
theorem eval_smul_twistPoly_rescaleCoeff {p : ℕ} (hp : 0 < p) {e D : ℕ}
    (c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ) (ν : HahnSeries ℝ κ)
    (z : Fin e ⊕ Fin e → HahnSeries ℝ κ) (i : Fin e) :
    eval (ν • z) (twistPoly p (rescaleCoeff p c ν) i) = ν ^ p ^ D * eval z (twistPoly p c i) := by
  simp only [twistPoly, map_sum, map_mul, map_pow, eval_C, eval_X, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, rescaleCoeff]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
  have h : ν ^ p ^ D = ν ^ (p ^ D - p ^ (d : ℕ)) * ν ^ p ^ (d : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.pow_le_pow_right hp (Fin.is_le d))]
  rw [h, mul_pow]
  ring

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {e : ℕ}

/-- **Rescaling keeps the bound.** If `c` is bounded and top-normalized and `ν ∈ K(a)` has
`|ν| ≤ 1`, then `rescaleCoeff p c ν` is bounded and top-normalized. -/
theorem IsLetterCharacterBound.rescale (p : ℕ) {D : ℕ}
    {c : Fin e → Fin e ⊕ Fin e → Fin (D + 1) → HahnSeries ℝ κ}
    (hc : IsLetterCharacterBound K a D c) {ν : HahnSeries ℝ κ} (hν : ν ∈ adjoinTuple K a)
    (hν1 : absVal ν ≤ 1) : IsLetterCharacterBound K a D (rescaleCoeff p c ν) := by
  refine ⟨fun i j d => ⟨mul_mem (hc.1 i j d).1 (pow_mem hν _), ?_⟩, fun i j => ?_, ?_⟩
  · rw [show rescaleCoeff p c ν i j d = c i j d * ν ^ (p ^ D - p ^ (d : ℕ)) from rfl, map_mul,
      map_pow]
    exact mul_le_one' (hc.1 i j d).2 (pow_le_one' hν1 _)
  · rw [rescaleCoeff_last]
    exact hc.2.1 i j
  · simp_rw [rescaleCoeff_last]
    exact hc.2.2

end Singularity.Charts.Letter

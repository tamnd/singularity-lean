/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.Polynomial.Tower
import Singularity.Valuation.TaylorDominantIndex

/-!
# The linear swap of a generator

Let `v` be a valuation on a field `L`, let `f ∈ L[X]` and let `a, t ∈ L`. Write `f_j` for the `j`-th Hasse derivative `Polynomial.hasseDeriv j f`, and put `B = f_1(a)`, the derivative of `f` at `a`. If `B ≠ 0`, the linear swap of `t` is the element `t' = a + (f(t) - f(a)) / B`. This file is the algebra step of the swap criterion. When the linear term of `f` at `a` dominates the higher terms of the Taylor expansion on the disc around `a` through `t`, the element `t'` is near `t`. The element `t'` is a function of `f(t)` and of elements of the base field. So `f(t)` is as good a generator as `t`, and a root `θ` of `P(θ) = f(t)` can replace `t`.

The valuations are multiplicative, as in the other files of the repository: `v : Valuation L Γ₀` with `Γ₀` a `LinearOrderedCommGroupWithZero`. A small multiplicative value is a large additive value. So "`t'` is near `t`" is the inequality `v(t' - t) < ρ`.

## Main results

* `Singularity.eval_sub_eval_sub_mul_eq_sum_Ico`: the Taylor identity `f(t) - f(a) - f_1(a) (t - a) = ∑_{2 ≤ j ≤ deg f} f_j(a) (t - a)^j`.
* `Singularity.linearSwap_sub_eq_sum_div`: if `B ≠ 0`, then `t' - t = (∑_{2 ≤ j ≤ deg f} f_j(a) (t - a)^j) / B`.
* `Singularity.valuation_linearSwap_sub_lt`: the bound. Let `0 < ρ`. If `v(f_j(a)) * v(t - a)^j < v(B) * ρ` for each `2 ≤ j ≤ deg f`, then `v(t' - t) < ρ`.
* `Singularity.valuation_linearSwap_sub_eq`: if `t ≠ a` and the bound holds with `ρ = v(t - a)`, then `v(t' - a) = v(t - a)`.
* `Singularity.linearSwap_mem_adjoin`: let `L / K` be an extension of fields, `f, P ∈ K[X]`, `a ∈ K` and `t, θ ∈ L` with `P(θ) = f(t)`. Then the linear swap `a + (f(t) - f(a)) / B` of `t` lies in `K⟮θ⟯`.
* `Singularity.linearSwap_mem_adjoin_of_artinSchreier`: the Artin-Schreier case `P = X^p - X`, that is `θ^p - θ = f(t)`.
* `Singularity.exists_mem_adjoin_valuation_sub_lt`: the combination. Let `v` be a valuation on `L`. Under the bound, there is `t' ∈ K⟮θ⟯` with `v(t' - t) < ρ`.

## The proof

The Taylor identity is the Taylor formula `eval_sub_eval_eq_sum_hasseDeriv` of `Singularity/Valuation/TaylorDominantIndex.lean`, with the term of index `1` taken out of the sum. If `deg f = 0`, both sides are `0`. The formula for `t' - t` is the Taylor identity divided by `B`. The bound is the ultrametric inequality `Valuation.map_sum_lt` for the sum, divided by `v(B)`. The equality `v(t' - a) = v(t - a)` is `t' - a = (t - a) + (t' - t)` with a strictly smaller second term. The element `f(t) = P(θ)` is in `K⟮θ⟯`, and `a`, `f(a)` and `B` are in `K`, so the linear swap is in `K⟮θ⟯`. For the combination, the bound is applied to the image of `f` in `L[X]`. Its Hasse derivatives are the images of the Hasse derivatives of `f` (`Polynomial.hasseDeriv_map`), and its degree is the degree of `f`.

## What is not proved

* The module has no statement on henselizations. It does not prove that `K(t')` and `K(t)` have the same henselization.
* The module does not prove that the bound holds for a given generator. The bound is a hypothesis.
* Local uniformization in positive characteristic and dimension 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 5, Chapter 4, Section 4.5 (the Taylor expansion and the dominant index).
-/

open Finset Polynomial IntermediateField

namespace Singularity

section Valuation

variable {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation L Γ₀)

/-- **The Taylor identity.** For `f ∈ L[X]` and `a, t ∈ L`, `f(t) - f(a) - f_1(a) (t - a) = ∑_{2 ≤ j ≤ deg f} f_j(a) (t - a)^j`, with `f_j` the `j`-th Hasse derivative of `f`. -/
theorem eval_sub_eval_sub_mul_eq_sum_Ico (f : L[X]) (a t : L) :
    f.eval t - f.eval a - (hasseDeriv 1 f).eval a * (t - a) =
      ∑ j ∈ Ico 2 (f.natDegree + 1), (hasseDeriv j f).eval a * (t - a) ^ j := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · have hf := eq_C_of_natDegree_eq_zero h0
    rw [h0, hf]
    simp
  · rw [eval_sub_eval_eq_sum_hasseDeriv f le_rfl a t, ← insert_Icc_add_one_left_eq_Icc hpos,
      sum_insert (by simp), Ico_add_one_right_eq_Icc, one_add_one_eq_two, pow_one,
      add_sub_cancel_left]

/-- **The linear swap is near `t`: the formula.** Let `B = f_1(a) ≠ 0` and `t' = a + (f(t) - f(a)) / B`. Then `t' - t = (∑_{2 ≤ j ≤ deg f} f_j(a) (t - a)^j) / B`. -/
theorem linearSwap_sub_eq_sum_div (f : L[X]) (a t : L) (hB : (hasseDeriv 1 f).eval a ≠ 0) :
    a + (f.eval t - f.eval a) / (hasseDeriv 1 f).eval a - t =
      (∑ j ∈ Ico 2 (f.natDegree + 1), (hasseDeriv j f).eval a * (t - a) ^ j) /
        (hasseDeriv 1 f).eval a := by
  rw [← eval_sub_eval_sub_mul_eq_sum_Ico, eq_div_iff hB]
  have h : (f.eval t - f.eval a) / (hasseDeriv 1 f).eval a * (hasseDeriv 1 f).eval a =
      f.eval t - f.eval a := div_mul_cancel₀ _ hB
  rw [sub_mul, add_mul, h]
  ring

/-- **The bound for the linear swap.** Let `B = f_1(a) ≠ 0`, `t' = a + (f(t) - f(a)) / B` and `0 < ρ`. If `v(f_j(a)) * v(t - a)^j < v(B) * ρ` for each `2 ≤ j ≤ deg f`, then `v(t' - t) < ρ`. The hypothesis `0 < ρ` is used only if `deg f < 2`: then the hypothesis on the terms is empty and `t' = t`. -/
theorem valuation_linearSwap_sub_lt (f : L[X]) (a t : L) (hB : (hasseDeriv 1 f).eval a ≠ 0)
    {ρ : Γ₀} (hρ : 0 < ρ)
    (h : ∀ j ∈ Icc 2 f.natDegree,
      v ((hasseDeriv j f).eval a) * v (t - a) ^ j < v ((hasseDeriv 1 f).eval a) * ρ) :
    v (a + (f.eval t - f.eval a) / (hasseDeriv 1 f).eval a - t) < ρ := by
  have hvB : v ((hasseDeriv 1 f).eval a) ≠ 0 := (Valuation.ne_zero_iff v).mpr hB
  have hS : v (∑ j ∈ Ico 2 (f.natDegree + 1), (hasseDeriv j f).eval a * (t - a) ^ j) <
      v ((hasseDeriv 1 f).eval a) * ρ := by
    refine v.map_sum_lt (mul_ne_zero hvB hρ.ne') fun j hj => ?_
    rw [map_mul, map_pow]
    exact h j (by rwa [Ico_add_one_right_eq_Icc] at hj)
  rw [linearSwap_sub_eq_sum_div f a t hB, map_div₀, div_lt_iff₀ (zero_lt_iff.mpr hvB), mul_comm]
  exact hS

/-- **The linear swap keeps the distance to `a`.** Let `B = f_1(a) ≠ 0`, `t' = a + (f(t) - f(a)) / B` and `t ≠ a`. If `v(f_j(a)) * v(t - a)^j < v(B) * v(t - a)` for each `2 ≤ j ≤ deg f`, then `v(t' - a) = v(t - a)`. -/
theorem valuation_linearSwap_sub_eq (f : L[X]) (a t : L) (hB : (hasseDeriv 1 f).eval a ≠ 0)
    (hta : t ≠ a)
    (h : ∀ j ∈ Icc 2 f.natDegree,
      v ((hasseDeriv j f).eval a) * v (t - a) ^ j <
        v ((hasseDeriv 1 f).eval a) * v (t - a)) :
    v (a + (f.eval t - f.eval a) / (hasseDeriv 1 f).eval a - a) = v (t - a) := by
  have hlt := valuation_linearSwap_sub_lt v f a t hB
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff v).mpr (sub_ne_zero.mpr hta))) h
  have e : a + (f.eval t - f.eval a) / (hasseDeriv 1 f).eval a - a =
      (t - a) + (a + (f.eval t - f.eval a) / (hasseDeriv 1 f).eval a - t) := by ring
  rw [e, v.map_add_eq_of_lt_left hlt]

end Valuation

section Extension

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- **The linear swap lies in `K⟮θ⟯`.** Let `f, P ∈ K[X]`, `a ∈ K` and `t, θ ∈ L` with `P(θ) = f(t)`. Then `a + (f(t) - f(a)) / f_1(a)` lies in `K⟮θ⟯`. The statement does not need `f_1(a) ≠ 0`. -/
theorem linearSwap_mem_adjoin (f P : K[X]) (a : K) (t θ : L) (h : aeval θ P = aeval t f) :
    algebraMap K L a + (aeval t f - algebraMap K L (f.eval a)) /
      algebraMap K L ((hasseDeriv 1 f).eval a) ∈ K⟮θ⟯ := by
  have hf : aeval t f ∈ K⟮θ⟯ := by
    have e : aeval θ P = algebraMap K⟮θ⟯ L (aeval (AdjoinSimple.gen K θ) P) := by
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
    rw [← h, e]
    exact SetLike.coe_mem _
  exact add_mem (IntermediateField.algebraMap_mem _ a)
    (div_mem (sub_mem hf (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.algebraMap_mem _ _))

/-- **The Artin-Schreier form of the linear swap.** Let `f ∈ K[X]`, `a ∈ K`, `t, θ ∈ L` and `p ∈ ℕ` with `θ^p - θ = f(t)`. Then `a + (f(t) - f(a)) / f_1(a)` lies in `K⟮θ⟯`. -/
theorem linearSwap_mem_adjoin_of_artinSchreier (f : K[X]) (a : K) (t θ : L) (p : ℕ)
    (h : θ ^ p - θ = aeval t f) :
    algebraMap K L a + (aeval t f - algebraMap K L (f.eval a)) /
      algebraMap K L ((hasseDeriv 1 f).eval a) ∈ K⟮θ⟯ :=
  linearSwap_mem_adjoin f (X ^ p - X) a t θ (by simpa using h)

/-- **The linear swap in an extension.** Let `v` be a valuation on `L`, `f, P ∈ K[X]`, `a ∈ K` and `t, θ ∈ L` with `P(θ) = f(t)`. Let `B = f_1(a) ≠ 0` and `0 < ρ`. If `v(f_j(a)) * v(t - a)^j < v(B) * ρ` for each `2 ≤ j ≤ deg f`, then there is `t' ∈ K⟮θ⟯` with `v(t' - t) < ρ`. The element `t'` is the linear swap `a + (f(t) - f(a)) / B`. -/
theorem exists_mem_adjoin_valuation_sub_lt {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation L Γ₀) (f P : K[X]) (a : K) (t θ : L) (hP : aeval θ P = aeval t f)
    (hB : (hasseDeriv 1 f).eval a ≠ 0) {ρ : Γ₀} (hρ : 0 < ρ)
    (h : ∀ j ∈ Icc 2 f.natDegree,
      v (algebraMap K L ((hasseDeriv j f).eval a)) * v (t - algebraMap K L a) ^ j <
        v (algebraMap K L ((hasseDeriv 1 f).eval a)) * ρ) :
    ∃ t' ∈ K⟮θ⟯, v (t' - t) < ρ := by
  refine ⟨_, linearSwap_mem_adjoin f P a t θ hP, ?_⟩
  have hmap : ∀ j, (hasseDeriv j (f.map (algebraMap K L))).eval (algebraMap K L a) =
      algebraMap K L ((hasseDeriv j f).eval a) := fun j => by
    rw [hasseDeriv_map, eval_map, eval₂_at_apply]
  have hB' : (hasseDeriv 1 (f.map (algebraMap K L))).eval (algebraMap K L a) ≠ 0 := by
    rw [hmap]; exact (_root_.map_ne_zero _).mpr hB
  have key := valuation_linearSwap_sub_lt v (f.map (algebraMap K L)) (algebraMap K L a) t hB' hρ
    (by rw [natDegree_map]; intro j hj; rw [hmap, hmap]; exact h j hj)
  rwa [hmap, eval_map_algebraMap, eval_map, eval₂_at_apply] at key

end Extension

end Singularity

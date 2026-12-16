/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Data.Finset.Max
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Normal.Defs
import Mathlib.FieldTheory.SeparableDegree
import Mathlib.RingTheory.Adjoin.Field
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic.Ring

/-!
# Krasner's lemma for a valuation that the automorphisms keep

Let `L/K` be a normal extension of fields and let `v` be a valuation on `L` such that `v (σ z) = v z` for each `K`-automorphism `σ` of `L` and each `z ∈ L`. This file proves Krasner's lemma for `v`: if `x ∈ L` is separable over `K` and `y ∈ L` is nearer to `x` than each other conjugate of `x`, then `x ∈ K(y)`. It also proves the dense form: if `x` is separable over `K` and `x` has elements of `K` at each distance, then `x ∈ K`. The dense form is the algebraic core of the Krasner step of Volume 9, Lemma 3.45.11 of the handbook, which Step 3 of the proof of Theorem 3.57.5 uses. Theorem 3.57.5 is Target T4 of the milestone HR3.

Mathlib has Krasner's lemma only for a complete normed field (`IsKrasner.of_completeSpace_of_normal` in `Mathlib.Analysis.Normed.Field.Krasner`). There the completeness gives the invariance of the norm under the automorphisms. Here the invariance is a hypothesis. For a henselian valued field `K` the valuation has a unique extension to each algebraic extension, and then the hypothesis holds. The library does not have this fact.

## Main definitions

None.

## Main results

* `Singularity.krasner_of_valuation_invariant`: Krasner's lemma for a valuation that the `K`-automorphisms of `L` keep.
* `Singularity.mem_range_of_valuation_invariant`: the dense form. If `x` is separable over `K` and for each `y ≠ 0` there is `c ∈ K` with `v (x - c) < v y`, then `x ∈ K`.
* `Singularity.exists_ne_zero_valuation_le`: for a finite set `s` with `x ∉ s` there is `y ≠ 0` with `v y ≤ v (x - x')` for each `x' ∈ s`.

## The proof

The proof of `Singularity.krasner_of_valuation_invariant` follows the proof of `IsKrasner.of_completeSpace_of_normal` line by line. Let `z = x - y`. It is enough to show `z ∈ K(y)`. Suppose not. Then `z` has a conjugate `z' ≠ z` over `K(y)` in `L`, and there is an automorphism `σ` of `L` over `K(y)` with `σ z' = z`. The hypothesis on `v` gives `v z' = v z`. The element `z' + y` is a conjugate of `x` over `K` and it is not `x`. So `v (z - z') ≤ max (v z) (v z') = v z = v (x - y) < v (x - (z' + y)) = v (z - z')`. This is a contradiction.

For the dense form, the conjugates `x' ≠ x` of `x` are roots of the minimal polynomial of `x`, so they are finitely many. Take the conjugate `x'` with the smallest value `v (x - x')` and let `y = x - x'` (or `y = 1` if there is no other conjugate). Then `y ≠ 0`. Take `c ∈ K` with `v (x - c) < v y`. Krasner's lemma for the element `c` of `K` gives `x ∈ K(c) = K`.

## The choices

The valuation is multiplicative, with values in a linearly ordered commutative group with zero. A larger additive value is a smaller multiplicative value, so "nearer" is a smaller value `v (x - y)`.

The extension `L/K` is normal. The proof needs an automorphism of `L` over `K(y)` that maps `z'` to `z`, and such an automorphism exists when `L/K` is normal. Without normality the hypothesis on `v` is weaker and the result can fail. An example is `K = ℚ`, `L = ℚ(2^(1/4))`, `x = √2` and `y = 3`. The field `L` has exactly one valuation `v` above the prime `7` for which `√2` is near `3`, because `3` is not a square modulo `7`. Each automorphism of `L` fixes `√2`, so it keeps `v`. Then `v (√2 - 3) < v (√2 - (-√2)) = 1`, but `√2 ∉ ℚ`.

Mathlib's `IsKrasner` also asks that `y` is integral over `K` and that the minimal polynomial of `x` splits in `L`. For a normal extension these two facts are automatic, so the statements here do not ask them.

The dense form uses the condition `v (x - c) < v y` for each `y ≠ 0` in `L`, as in `Singularity.DenseSubfield` of `Singularity/Valuation/DenseSubfield.lean`. This condition is weaker than a condition for each nonzero element of `Γ₀`, so the theorem is stronger.

## What is not proved

* The unique extension of the valuation of a henselian field to an algebraic extension is not proved. So the invariance of `v` under the automorphisms is a hypothesis here.
* The henselization of a valued field is not in the library.
* Volume 9, Lemma 3.45.11 of the handbook (a finite separable extension of a valued field of rank one in which the base is dense embeds in the henselization) is not proved. This file proves only its algebraic core.
* Target T4 of the milestone HR3 (Volume 9, Theorem 3.57.5 of the handbook) is not proved.
* Local uniformization in characteristic `p` in dimension 4 or more is open. This file does not prove it.

## References

* Volume 9, Lemma 3.45.11 of the handbook (the Krasner step).
* Volume 9, Theorem 3.57.5 of the handbook (Target T4 of the milestone HR3).
* Mathlib, `Mathlib.Analysis.Normed.Field.Krasner` (Krasner's lemma for a complete normed field).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

open IntermediateField

variable {K L Γ₀ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ₀]

/-- **Krasner's lemma for a valuation that the automorphisms keep.** Let `L/K` be a normal extension and let `v` be a valuation on `L` with `v (σ z) = v z` for each `K`-automorphism `σ` of `L`. If `x` is separable over `K` and `v (x - y) < v (x - x')` for each conjugate `x' ≠ x` of `x` over `K`, then `x ∈ K(y)`. The proof is the proof of `IsKrasner.of_completeSpace_of_normal`, with the hypothesis on `v` in place of the invariance of the spectral norm. -/
theorem krasner_of_valuation_invariant [hN : Normal K L] (v : Valuation L Γ₀)
    (hinv : ∀ (σ : L ≃ₐ[K] L) (z : L), v (σ z) = v z) {x y : L} (hx : IsSeparable K x)
    (h : ∀ x' : L, IsConjRoot K x x' → x ≠ x' → v (x - y) < v (x - x')) : x ∈ K⟮y⟯ := by
  let y' : K⟮y⟯ := IntermediateField.AdjoinSimple.gen K y
  have zsep : IsSeparable K⟮y⟯ (x - y) :=
    Field.isSeparable_sub (IsSeparable.tower_top K⟮y⟯ hx) (isSeparable_algebraMap y')
  -- It is enough to show that `x - y ∈ K⟮y⟯`.
  suffices hz : x - y ∈ (⊥ : Subalgebra K⟮y⟯ L) by
    obtain ⟨a, ha⟩ := Algebra.mem_bot.mp hz
    have hmem : x - y ∈ K⟮y⟯ := by
      rw [← ha]
      exact a.2
    have hsum := add_mem hmem (IntermediateField.mem_adjoin_simple_self K y)
    rwa [sub_add_cancel] at hsum
  -- If not, then `x - y` has a conjugate `z' ≠ x - y` over `K⟮y⟯` in `L`.
  by_contra hz
  obtain ⟨z', hne, h1⟩ := (notMem_iff_exists_ne_and_isConjRoot zsep
      (minpoly_sub_algebraMap_splits y'
        (IsIntegral.minpoly_splits_tower_top hx.isIntegral (hN.splits x)))).mp hz
  obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp h1
  -- The automorphism `σ` keeps `v`, so `v z' = v (x - y)`.
  have hval : v z' = v (x - y) := by
    have hσv := hinv (σ.restrictScalars K) z'
    rw [AlgEquiv.restrictScalars_apply, hσ] at hσv
    exact hσv.symm
  -- The element `z' + y` is a conjugate of `x` over `K` and it is not `x`.
  have hconj : IsConjRoot K x (z' + y) := by
    apply IsConjRoot.of_isScalarTower (L := K⟮y⟯) hx.isIntegral
    simpa [y'] using IsConjRoot.add_algebraMap y' h1
  have hne' : x ≠ z' + y := by
    intro heq
    apply hne
    rw [heq, add_sub_cancel_right]
  have hlt : v (x - y) < v (x - (z' + y)) := h (z' + y) hconj hne'
  -- But `v (x - (z' + y)) = v ((x - y) - z') ≤ max (v (x - y)) (v z') = v (x - y)`.
  have hle : v (x - (z' + y)) ≤ v (x - y) := by
    have e : x - (z' + y) = x - y - z' := by ring
    rw [e]
    calc v (x - y - z') ≤ max (v (x - y)) (v z') := v.map_sub _ _
      _ = v (x - y) := by rw [hval, max_self]
  exact lt_irrefl _ (lt_of_lt_of_le hlt hle)

/-- **A nonzero element below a finite set of distances.** For a finite set `s` of elements of `L` with `x ∉ s` there is `y ≠ 0` with `v y ≤ v (x - x')` for each `x' ∈ s`. If `s` is empty, take `y = 1`. If not, take `y = x - x'` for an element `x'` of `s` with the smallest value `v (x - x')`. -/
theorem exists_ne_zero_valuation_le (v : Valuation L Γ₀) (x : L) (s : Finset L) (hs : x ∉ s) :
    ∃ y : L, y ≠ 0 ∧ ∀ x' ∈ s, v y ≤ v (x - x') := by
  rcases s.eq_empty_or_nonempty with hempty | hne
  · refine ⟨1, one_ne_zero, ?_⟩
    intro x' hx'
    rw [hempty] at hx'
    exact absurd hx' (Finset.notMem_empty x')
  · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image s (fun x' => v (x - x')) hne
    refine ⟨x - a, ?_, hmin⟩
    intro hxa
    apply hs
    rw [sub_eq_zero] at hxa
    rw [hxa]
    exact ha

/-- **The dense form of Krasner's lemma.** Let `L/K` be a normal extension and let `v` be a valuation on `L` with `v (σ z) = v z` for each `K`-automorphism `σ` of `L`. If `x` is separable over `K` and for each `y ≠ 0` in `L` there is `c ∈ K` with `v (x - c) < v y`, then `x ∈ K`. This is the algebraic core of the Krasner step of Volume 9, Lemma 3.45.11 of the handbook. -/
theorem mem_range_of_valuation_invariant [Normal K L] (v : Valuation L Γ₀)
    (hinv : ∀ (σ : L ≃ₐ[K] L) (z : L), v (σ z) = v z) {x : L} (hx : IsSeparable K x)
    (hdense : ∀ y : L, y ≠ 0 → ∃ c : K, v (x - algebraMap K L c) < v y) :
    x ∈ Set.range (algebraMap K L) := by
  classical
  obtain ⟨y, hy, hle⟩ := exists_ne_zero_valuation_le v x
    (((minpoly K x).aroots L).toFinset.erase x) (Finset.notMem_erase x _)
  obtain ⟨c, hc⟩ := hdense y hy
  have hmem : x ∈ K⟮algebraMap K L c⟯ := by
    refine krasner_of_valuation_invariant (y := algebraMap K L c) v hinv hx ?_
    intro x' hconj hne
    have hx' : x' ∈ ((minpoly K x).aroots L).toFinset.erase x :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, Multiset.mem_toFinset.mpr
        ((isConjRoot_iff_mem_minpoly_aroots hx.isIntegral).mp hconj)⟩
    exact lt_of_lt_of_le hc (hle x' hx')
  have hbot : K⟮algebraMap K L c⟯ = ⊥ := IntermediateField.adjoin_simple_eq_bot_iff.mpr
    (IntermediateField.algebraMap_mem (⊥ : IntermediateField K L) c)
  rw [hbot] at hmem
  exact IntermediateField.mem_bot.mp hmem

end Singularity

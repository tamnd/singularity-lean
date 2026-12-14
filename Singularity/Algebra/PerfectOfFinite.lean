/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# A field of finite index in a perfect field is perfect

Let `L/K` be a finite extension of fields. This file proves that `K` is perfect when `L` is perfect. The converse is in Mathlib: an algebraic extension of a perfect field is perfect (`Algebra.IsAlgebraic.perfectField`). This file also proves that an element `b ∈ L` with `b ^ p ∈ K` (or `b ^ p ^ n ∈ K`) is in `K`, where `p` is the exponential characteristic. The statement is a step for Target T3 of the milestone HR2 (the wild part of the transcendence defect 1). The closure of a subfield of finite index in a perfect complete field is perfect, so it contains each `p`-power root that the large field contains.

## Main definitions

None.

## Main results

* `Singularity.perfectRing_of_finiteDimensional`: if `L/K` is finite and `L` is a perfect ring of exponential characteristic `p`, then `K` is a perfect ring of exponential characteristic `p`.
* `Singularity.perfectField_of_finiteDimensional`: if `L/K` is finite and `L` is a perfect field, then `K` is a perfect field.
* `Singularity.mem_range_algebraMap_of_pow_expChar_eq`: in the situation of the first result, if `b ∈ L` and `b ^ p ∈ K`, then `b ∈ K`.
* `Singularity.mem_range_algebraMap_of_pow_pow_expChar_eq`: the same for `b ^ p ^ n ∈ K`.

## The proof

Let `e_1, ..., e_n` be a `K`-basis of `L`. For `y = Σ k_i e_i` in `L` the Frobenius map gives `y ^ p = Σ k_i ^ p e_i ^ p`. The Frobenius map of `L` is surjective, so the family `(e_i ^ p)` spans `L` over `K`. A spanning family of `n` elements in a space of dimension `n` is linearly independent. Let `a ∈ K` and take `y ∈ L` with `y ^ p = a`. Write `y = Σ k_i e_i` and `1 = Σ l_i e_i`. Then `Σ k_i ^ p e_i ^ p = y ^ p = a = a · 1 ^ p = Σ (a l_i ^ p) e_i ^ p`. The linear independence gives `k_i ^ p = a l_i ^ p` for each `i`. Some `l_j` is not zero, because `1 ≠ 0`. So `a = (k_j / l_j) ^ p` with `k_j / l_j ∈ K`, and the Frobenius map of `K` is surjective. A field is reduced, so this is enough.

For a perfect field `L`, take the exponential characteristic `p` of `K`. It is also the exponential characteristic of `L`, and a perfect field is a perfect ring. For the `p`-power roots, take `c ∈ K` with `c ^ p = a`. Then `(algebraMap c) ^ p = b ^ p`, and the Frobenius map of `L` is injective, so `b = algebraMap c`.

## The choices

The first result asks only `ExpChar K p` and `PerfectRing L p`. The class `PerfectRing L p` does not need `ExpChar L p`, and the proof gets `ExpChar L p` from `ExpChar K p` with `expChar_of_injective_algebraMap`. The exponential characteristic is used and not the characteristic, so the results also hold in characteristic zero, where `p = 1`.

## What is not proved

* This file does not prove Target T3 of the milestone HR2. It is proved in Lean in `Singularity/Valuation/T3Main.lean`.
* The equality of the `p`-degrees of `K` and `L` for a finite extension `L/K` is not proved here. This file proves only the case where `L` is perfect.
* The handbook has no section on this use yet.

## References

* Mathlib, `Mathlib.FieldTheory.Perfect` (perfect rings and perfect fields, and `Algebra.IsAlgebraic.perfectField` for the converse).
-/

namespace Singularity

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- **A field of finite index in a perfect ring is perfect.** Let `L/K` be a finite extension of fields and let `p` be the exponential characteristic of `K`. If `L` is a perfect ring of exponential characteristic `p`, then `K` is a perfect ring of exponential characteristic `p`. The proof shows that the `p`-th powers of a `K`-basis of `L` are a `K`-basis of `L`, and compares the coordinates of `y ^ p = a` and of `a · 1 ^ p`. -/
theorem perfectRing_of_finiteDimensional (p : ℕ) [ExpChar K p] [FiniteDimensional K L]
    [PerfectRing L p] : PerfectRing K p := by
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap K L).injective p
  have b : Module.Basis (Fin (Module.finrank K L)) K L := Module.finBasis K L
  -- The `p`-th power of an element in the coordinates of the basis.
  have key : ∀ y : L, y ^ p = ∑ i, b.repr y i ^ p • b i ^ p := by
    intro y
    calc y ^ p = frobenius L p (∑ i, b.repr y i • b i) :=
          (congrArg (⇑(frobenius L p)) (b.sum_repr y)).symm
      _ = ∑ i, b.repr y i ^ p • b i ^ p := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [frobenius_def, Algebra.smul_def, Algebra.smul_def, mul_pow, map_pow]
  -- The `p`-th powers of the basis span `L`.
  have hspan : ⊤ ≤ Submodule.span K (Set.range fun i => b i ^ p) := by
    intro x _
    obtain ⟨y, rfl⟩ := surjective_frobenius L p x
    rw [frobenius_def, key y]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  -- So they are linearly independent.
  have hli : LinearIndependent K fun i => b i ^ p :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (Fintype.card_fin _)
  have h1 : (1 : L) = ∑ i, b.repr 1 i ^ p • b i ^ p := by
    rw [← key 1, one_pow]
  obtain ⟨j, hj⟩ : ∃ j, b.repr 1 j ≠ 0 := by
    by_contra! hcon
    have h0 : (1 : L) = 0 := by
      rw [← b.sum_repr 1]
      exact Finset.sum_eq_zero fun i _ => by rw [hcon i, zero_smul]
    exact one_ne_zero h0
  refine PerfectRing.ofSurjective K p fun a => ?_
  obtain ⟨y, hy⟩ := surjective_frobenius L p (algebraMap K L a)
  rw [frobenius_def] at hy
  have h2 : algebraMap K L a = ∑ i, (a * b.repr 1 i ^ p) • b i ^ p := by
    calc algebraMap K L a = a • ∑ i, b.repr 1 i ^ p • b i ^ p := by
          rw [← h1]
          exact Algebra.algebraMap_eq_smul_one a
      _ = ∑ i, (a * b.repr 1 i ^ p) • b i ^ p := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _
  have hsum : ∑ i, b.repr y i ^ p • b i ^ p = ∑ i, (a * b.repr 1 i ^ p) • b i ^ p :=
    (key y).symm.trans (hy.trans h2)
  have hj' : b.repr y j ^ p = a * b.repr 1 j ^ p :=
    Fintype.linearIndependent_iffₛ.mp hli (fun i => b.repr y i ^ p)
      (fun i => a * b.repr 1 i ^ p) hsum j
  refine ⟨b.repr y j / b.repr 1 j, ?_⟩
  rw [frobenius_def, div_pow, hj', mul_div_assoc, div_self (pow_ne_zero p hj), mul_one]

/-- **A field of finite index in a perfect field is perfect.** If `L/K` is a finite extension of fields and `L` is a perfect field, then `K` is a perfect field. -/
theorem perfectField_of_finiteDimensional [FiniteDimensional K L] [PerfectField L] :
    PerfectField K := by
  obtain ⟨p, _⟩ := ExpChar.exists K
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap K L).injective p
  have : PerfectRing K p := perfectRing_of_finiteDimensional K L p
  exact PerfectRing.toPerfectField K p

variable {K L}

/-- **A `p`-th root in a finite extension.** Let `L/K` be a finite extension of fields, let `p` be the exponential characteristic of `K` and let `L` be a perfect ring of exponential characteristic `p`. If `b ∈ L` and `b ^ p` is in `K`, then `b` is in `K`. -/
theorem mem_range_algebraMap_of_pow_expChar_eq (p : ℕ) [ExpChar K p] [FiniteDimensional K L]
    [PerfectRing L p] {b : L} {a : K} (h : b ^ p = algebraMap K L a) :
    b ∈ Set.range (algebraMap K L) := by
  have : ExpChar L p := expChar_of_injective_algebraMap (algebraMap K L).injective p
  have : PerfectRing K p := perfectRing_of_finiteDimensional K L p
  obtain ⟨c, hc⟩ := surjective_frobenius K p a
  refine Set.mem_range.mpr ⟨c, injective_frobenius L p ?_⟩
  rw [frobenius_def, frobenius_def, h, ← hc, frobenius_def, map_pow]

/-- **A `p ^ n`-th root in a finite extension.** In the situation of `mem_range_algebraMap_of_pow_expChar_eq`, if `b ∈ L` and `b ^ p ^ n` is in `K`, then `b` is in `K`. -/
theorem mem_range_algebraMap_of_pow_pow_expChar_eq (p : ℕ) [ExpChar K p]
    [FiniteDimensional K L] [PerfectRing L p] (n : ℕ) {b : L} {a : K}
    (h : b ^ p ^ n = algebraMap K L a) : b ∈ Set.range (algebraMap K L) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, pow_one] at h
    exact Set.mem_range.mpr ⟨a, h.symm⟩
  | succ n ih =>
    rw [pow_succ, pow_mul] at h
    obtain ⟨c, hc⟩ := mem_range_algebraMap_of_pow_expChar_eq p h
    exact ih hc.symm

end Singularity

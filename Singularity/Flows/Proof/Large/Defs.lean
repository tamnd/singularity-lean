/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Basic.NNReal.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Valuation.Basic

/-!
# Large valued fields

The proof of Statement F (`Singularity.ApproximateAdditiveFlowOver`) takes place inside one big valued field `P`, into which the function field `K` embeds isometrically. This file defines the fields used there and proves their basic properties.

A rank one valuation `v : P → ℝ≥0` is written multiplicatively, as in `Singularity/Statements/Flow.lean`, so `v x` is the absolute value `|x|`. The closed ball of centre `c` and radius `r` is the set of `x` with `v (x - c) ≤ r`.

## Main definitions

* `Singularity.IsSphericallyComplete v`: every family of closed balls that meet pairwise has a common point.
* `Singularity.IsLargeValuedField k v`: `P` is algebraically closed and spherically complete, `v` takes every value in `ℝ≥0`, `v` is trivial on `k`, and the residue field of `v` has uncountable transcendence degree over `k`.

## Main results

* `Singularity.IsSphericallyComplete.exists_forall`, `exists_forall_of_pairwise`, `exists_forall_of_nested` and `exists_forall_of_seq`: the common point of an indexed family of balls that meet pairwise, of a nested family, and of a decreasing sequence.
* `Singularity.IsLargeValuedField.isNontrivial`: a large valued field is nontrivially valued.
* `Singularity.IsLargeValuedField.exists_algebraicIndependent` and `aleph0_lt_trdeg`: `P` has uncountable transcendence degree over `k`.

## The choices

Two closed balls of an ultrametric field meet if and only if the distance of their centres is at most the larger radius (`Singularity.IsSphericallyComplete.le_max_of_mem` and `exists_mem_of_le_max`), and then the smaller ball lies in the larger one. So a family of balls that meet pairwise is a chain, and spherical completeness is stated for a set of centres and radii with this distance condition. A set of pairs, not an indexed family, keeps the definition free of a universe for the index; the indexed forms are theorems.

The residue field of `v` is not named. Its transcendence degree over `k` is uncountable when there is an uncountable set `S` of elements of `P` such that every nonzero polynomial over `k` in the elements of `S` has absolute value `1`. Since `v` is trivial on `k`, this says that the elements of `S` have absolute value `1` and that their residues are algebraically independent over the image of `k` in the residue field: a polynomial `G` over `k` has `|G(s)| ≤ 1`, with equality if and only if the residue of `G(s)`, the reduction of `G` evaluated at the residues, is not zero.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Cardinal

namespace Singularity

section Spherical

variable {P : Type*} [Field P] (v : Valuation P ℝ≥0)

/-- The valued field `(P, v)` is spherically complete: every family of closed balls `{x | v (x - c) ≤ r}` that meet pairwise has a common point. The family is a set `B` of pairs `(c, r)` of a centre and a radius. Two balls `(c, r)` and `(c', r')` meet if and only if `v (c - c') ≤ max r r'` (`Singularity.IsSphericallyComplete.le_max_of_mem` and `exists_mem_of_le_max`). -/
def IsSphericallyComplete : Prop :=
  ∀ B : Set (P × ℝ≥0), (∀ b ∈ B, ∀ b' ∈ B, v (b.1 - b'.1) ≤ max b.2 b'.2) →
    ∃ x, ∀ b ∈ B, v (x - b.1) ≤ b.2

variable {v}

namespace IsSphericallyComplete

/-- Two closed balls whose centres are at distance at most the larger radius meet: the centre of the larger ball lies in both. -/
theorem exists_mem_of_le_max {c c' : P} {r r' : ℝ≥0} (h : v (c - c') ≤ max r r') :
    ∃ y, v (y - c) ≤ r ∧ v (y - c') ≤ r' := by
  rcases le_total r r' with hr | hr
  · refine ⟨c, by simp, ?_⟩
    rwa [max_eq_right hr] at h
  · refine ⟨c', ?_, by simp⟩
    rwa [max_eq_left hr, Valuation.map_sub_swap] at h

/-- Two closed balls with a common point have centres at distance at most the larger radius. -/
theorem le_max_of_mem {c c' y : P} {r r' : ℝ≥0} (hy : v (y - c) ≤ r) (hy' : v (y - c') ≤ r') :
    v (c - c') ≤ max r r' := by
  rw [show c - c' = (y - c') - (y - c) by ring, max_comm]
  exact (v.map_sub _ _).trans (max_le_max hy' hy)

/-- An indexed family of closed balls whose centres satisfy `v (c i - c j) ≤ max (r i) (r j)` has a common point. -/
theorem exists_forall {ι : Type*} (hv : IsSphericallyComplete v) (c : ι → P) (r : ι → ℝ≥0)
    (h : ∀ i j, v (c i - c j) ≤ max (r i) (r j)) : ∃ x, ∀ i, v (x - c i) ≤ r i := by
  obtain ⟨x, hx⟩ := hv (Set.range fun i => (c i, r i)) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact h i j)
  exact ⟨x, fun i => hx _ ⟨i, rfl⟩⟩

/-- An indexed family of closed balls that meet pairwise has a common point. -/
theorem exists_forall_of_pairwise {ι : Type*} (hv : IsSphericallyComplete v) (c : ι → P)
    (r : ι → ℝ≥0) (h : ∀ i j, ∃ y, v (y - c i) ≤ r i ∧ v (y - c j) ≤ r j) :
    ∃ x, ∀ i, v (x - c i) ≤ r i :=
  hv.exists_forall c r fun i j => by
    obtain ⟨y, hi, hj⟩ := h i j
    exact le_max_of_mem hi hj

/-- A nested family of closed balls has a common point: it is enough that the centre of a ball lies in each ball of larger or equal radius. -/
theorem exists_forall_of_nested {ι : Type*} (hv : IsSphericallyComplete v) (c : ι → P)
    (r : ι → ℝ≥0) (h : ∀ i j, r j ≤ r i → v (c j - c i) ≤ r i) :
    ∃ x, ∀ i, v (x - c i) ≤ r i :=
  hv.exists_forall c r fun i j => by
    rcases le_total (r j) (r i) with hji | hij
    · rw [Valuation.map_sub_swap]
      exact (h i j hji).trans (le_max_left _ _)
    · exact (h j i hij).trans (le_max_right _ _)

/-- A decreasing sequence of closed balls has a common point: the radii decrease and each centre `c (n + 1)` lies in the ball of index `n`. -/
theorem exists_forall_of_seq (hv : IsSphericallyComplete v) (c : ℕ → P) (r : ℕ → ℝ≥0)
    (hr : Antitone r) (h : ∀ n, v (c (n + 1) - c n) ≤ r n) :
    ∃ x, ∀ n, v (x - c n) ≤ r n := by
  have key : ∀ n m, n ≤ m → v (c m - c n) ≤ r n := by
    intro n m hnm
    induction hnm with
    | refl => simp
    | @step m hle ih =>
      rw [show c (m + 1) - c n = (c (m + 1) - c m) + (c m - c n) by ring]
      exact (v.map_add _ _).trans (max_le ((h m).trans (hr hle)) ih)
  refine hv.exists_forall c r fun i j => ?_
  rcases le_total i j with hij | hji
  · rw [Valuation.map_sub_swap]
    exact (key i j hij).trans (le_max_left _ _)
  · exact (key j i hji).trans (le_max_right _ _)

end IsSphericallyComplete

end Spherical

/-- The valued field `(P, v)` is large over the subfield `k`, the field in which the proof of Statement F takes place.

* `P` is algebraically closed.
* `(P, v)` is spherically complete.
* `v` takes every value in `ℝ≥0`.
* `v` is trivial on `k`: `v c = 1` for `c ≠ 0` in `k`.
* The residue field of `v` has uncountable transcendence degree over `k`: there is an uncountable set `S ⊆ P` such that every nonzero polynomial over `k` in the elements of `S` has absolute value `1`. -/
structure IsLargeValuedField (k : Type*) {P : Type*} [Field k] [Field P] [Algebra k P]
    (v : Valuation P ℝ≥0) : Prop where
  isAlgClosed : IsAlgClosed P
  isSphericallyComplete : IsSphericallyComplete v
  surjective : Function.Surjective v
  valuation_algebraMap : ∀ c : k, c ≠ 0 → v (algebraMap k P c) = 1
  exists_uncountable : ∃ S : Set P, ¬ S.Countable ∧
    ∀ G : MvPolynomial S k, G ≠ 0 → v (MvPolynomial.aeval (Subtype.val : S → P) G) = 1

namespace IsLargeValuedField

variable {k P : Type*} [Field k] [Field P] [Algebra k P] {v : Valuation P ℝ≥0}

/-- A large valued field is nontrivially valued. -/
theorem isNontrivial (h : IsLargeValuedField k v) : v.IsNontrivial := by
  obtain ⟨x, hx⟩ := h.surjective 2
  exact ⟨x, by rw [hx]; norm_num, by rw [hx]; norm_num⟩

/-- Every radius `r > 0` is the absolute value of a nonzero element. -/
theorem exists_ne_zero_valuation_eq (h : IsLargeValuedField k v) {r : ℝ≥0} (hr : r ≠ 0) :
    ∃ a : P, a ≠ 0 ∧ v a = r := by
  obtain ⟨a, ha⟩ := h.surjective r
  exact ⟨a, fun h0 => hr (by rw [← ha, h0, map_zero]), ha⟩

/-- The elements of `k` have absolute value at most `1`. -/
theorem valuation_algebraMap_le_one (h : IsLargeValuedField k v) (c : k) :
    v (algebraMap k P c) ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact (h.valuation_algebraMap c hc).le

/-- An element of `k` has absolute value less than `1` only if it is `0`. -/
theorem valuation_algebraMap_lt_one_iff (h : IsLargeValuedField k v) (c : k) :
    v (algebraMap k P c) < 1 ↔ c = 0 := by
  refine ⟨fun hc => by_contra fun h0 => ?_, ?_⟩
  · rw [h.valuation_algebraMap c h0] at hc
    exact lt_irrefl _ hc
  · rintro rfl
    simp

/-- There is an uncountable family of elements of absolute value `1` of `P` that is algebraically independent over `k`. -/
theorem exists_algebraicIndependent (h : IsLargeValuedField k v) :
    ∃ S : Set P, ¬ S.Countable ∧ AlgebraicIndependent k (Subtype.val : S → P) ∧
      ∀ s ∈ S, v s = 1 := by
  obtain ⟨S, hS, hG⟩ := h.exists_uncountable
  refine ⟨S, hS, algebraicIndependent_iff.2 fun G hG0 => by_contra fun hne => ?_,
    fun s hs => ?_⟩
  · have h1 := hG G hne
    rw [hG0, map_zero] at h1
    exact zero_ne_one h1
  · have h1 := hG (MvPolynomial.X ⟨s, hs⟩) (MvPolynomial.X_ne_zero _)
    rwa [MvPolynomial.aeval_X] at h1

/-- A large valued field has uncountable transcendence degree over `k`. -/
theorem aleph0_lt_trdeg (h : IsLargeValuedField k v) : ℵ₀ < Algebra.trdeg k P := by
  obtain ⟨S, hS, hind, -⟩ := h.exists_algebraicIndependent
  refine lt_of_lt_of_le ?_ hind.cardinalMk_le_trdeg
  rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]

end IsLargeValuedField

end Singularity

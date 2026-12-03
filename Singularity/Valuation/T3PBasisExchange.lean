/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3PrimitiveElement

/-!
# A `p`-independent family with given values

This file is part of the Lean work on Target T3 (milestone S11, issue #673), box B4 of the proof tree. It proves Steps 3 to 5 of the proof of part 1 of Lemma 7.3.10 of Volume 9 of the handbook (Lemma 6.8.2), in a form without differentials.

## Main results

* `Singularity.T3PBasisExchange.exists_isPBasis_add_mul`: one exchange. Let `insert t B` be a `p`-basis of `F` over `k` with `t ∉ B`, and let `ν(t) > ν(a)`. Then there is `λ ∈ k` such that `insert (a + λ t) B` is a `p`-basis, `ν(a + λ t) = ν(a)`, and `a + λ t ∉ B`.
* `Singularity.T3PBasisExchange.exists_isPBasis_add_mul_family`: Steps 3 to 5 of the proof of part 1 of Lemma 7.3.10. Let `B ∪ {z_0, ..., z_{n-1}}` be a `p`-basis of `F` over `k`, with distinct `z_i ∉ B`, and let `ν(z_i) > ν(y_i)`. Then there are `λ_i ∈ k` such that `B ∪ {y_0 + λ_0 z_0, ..., y_{n-1} + λ_{n-1} z_{n-1}}` is a `p`-basis of `F` and `ν(y_i + λ_i z_i) = ν(y_i)`.

## The proof

The handbook chooses all the `λ_i` at once: the family `x(λ)` is `p`-independent when a wedge product of differentials is not `0`, and this wedge product is a nonzero polynomial in `λ`. Here the `λ_i` are chosen one at a time. Let `insert t B` be a `p`-basis with `t ∉ B`, and put `L = k F^p`. At most one `λ ∈ k` has `a + λ t ∈ L(B)` (`Singularity.T3PrimitiveElement.subsingleton_mem_adjoin`). So `λ = 0` or `λ = 1` has `a + λ t ∉ L(B)`, and then `insert (a + λ t) B` is a `p`-basis (`Singularity.T3PrimitiveElement.isPBasis_insert`). The valuation is trivial on `k`, so `ν(λ t) ≥ ν(t) > ν(a)`, and `ν(a + λ t) = ν(a)`. Repeat this for `z_{n-1}, ..., z_0`. This argument does not need that `k` is infinite.

## The scope

* In the handbook, `B = {y_1, ..., y_d, z_{m+1}}`, and the values `ν(y_i)` are linearly independent over `ℚ`. Steps 1 and 2 of the proof (the choice of the values, the extension to a `p`-basis of `F` by (F3), part 3, and the rescaling of the `z_i`) are not proved here. The rescaling is `Singularity.T3PBasisValues.isPBasis_image_mul_pow`. Part 2 of Lemma 7.3.10 is not proved here.
* The valuation is a valuation `v` on `F` with values in `ℝ≥0`, in the multiplicative notation, with `v(λ) ≤ 1` for `λ ∈ k`.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it, and it does not prove a part of a proof of it.

## References

* The handbook, Volume 9, Section 7.3, Lemma 7.3.10 (Lemmas 6.8.2 and 6.6.6), proof of part 1, Steps 3 to 5.
-/

open scoped NNReal

namespace Singularity

namespace T3PBasisExchange

open Singularity.Algebra T3PrimitiveElement

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {p : ℕ} [Fact p.Prime] [CharP F p]
  [DecidableEq F] (v : Valuation F ℝ≥0)

/-- **One exchange** (Volume 9, Lemma 7.3.10, Steps 3 to 5 of the proof of part 1, which is Lemma 6.8.2, of the handbook). Let `insert t B` be a `p`-basis of `F` over `k` with `t ∉ B`, let `v(λ) ≤ 1` for `λ ∈ k`, and let `v(t) < v(a)`. Then there is `λ ∈ k` such that `insert (a + λ t) B` is a `p`-basis of `F`, `v(a + λ t) = v(a)`, and `a + λ t ∉ B`. One of `λ = 0` and `λ = 1` works. -/
theorem exists_isPBasis_add_mul (hk : ∀ c : k, v (algebraMap k F c) ≤ 1) {B : Finset F} {t : F}
    (htB : t ∉ B) (hB : IsPBasis k p (insert t B)) {a : F} (hta : v t < v a) :
    ∃ l : k, IsPBasis k p (insert (a + algebraMap k F l * t) B) ∧
      v (a + algebraMap k F l * t) = v a ∧ a + algebraMap k F l * t ∉ B := by
  have hS := subsingleton_mem_adjoin htB hB a
  have hl : ∃ l : k, a + algebraMap k F l * t ∉
      IntermediateField.adjoin (pSubring (K := F) k p) (B : Set F) := by
    by_contra h
    push_neg at h
    exact zero_ne_one (hS (h 0) (h 1))
  obtain ⟨l, hl⟩ := hl
  refine ⟨l, isPBasis_insert htB hB hl, ?_, fun h => hl (IntermediateField.subset_adjoin _ _ h)⟩
  refine Valuation.map_add_eq_of_lt_left v ?_
  rw [Valuation.map_mul]
  calc v (algebraMap k F l) * v t ≤ 1 * v t := mul_le_mul_of_nonneg_right (hk l) zero_le'
    _ = v t := one_mul _
    _ < v a := hta

/-- **Steps 3 to 5 of the proof of part 1 of Lemma 7.3.10** (Volume 9 of the handbook, which is Lemma 6.8.2), without differentials. Let `v(λ) ≤ 1` for `λ ∈ k`. Let `z_0, ..., z_{n-1}` be distinct elements of `F` outside the finite set `B`, such that `B ∪ {z_0, ..., z_{n-1}}` is a `p`-basis of `F` over `k`, and let `v(z_i) < v(y_i)`. Then there are `λ_i ∈ k` such that `B ∪ {y_0 + λ_0 z_0, ..., y_{n-1} + λ_{n-1} z_{n-1}}` is a `p`-basis of `F` and `v(y_i + λ_i z_i) = v(y_i)` for each `i < n`. -/
theorem exists_isPBasis_add_mul_family (hk : ∀ c : k, v (algebraMap k F c) ≤ 1) (y z : ℕ → F) :
    ∀ (n : ℕ) (B : Finset F), (∀ i < n, v (z i) < v (y i)) →
      (∀ i < n, ∀ j < n, z i = z j → i = j) → (∀ i < n, z i ∉ B) →
      IsPBasis k p (B ∪ (Finset.range n).image z) →
      ∃ l : ℕ → k, IsPBasis k p
          (B ∪ (Finset.range n).image fun i => y i + algebraMap k F (l i) * z i) ∧
        ∀ i < n, v (y i + algebraMap k F (l i) * z i) = v (y i) := by
  intro n
  induction n with
  | zero =>
    intro B _ _ _ hB
    exact ⟨0, by simpa using hB, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    intro B hv hinj hzB hB
    set B' := B ∪ (Finset.range n).image z
    have hznB' : z n ∉ B' := by
      rw [Finset.mem_union, not_or, Finset.mem_image]
      refine ⟨hzB n (Nat.lt_succ_self n), ?_⟩
      rintro ⟨i, hi, hzi⟩
      have := hinj i (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)) n (Nat.lt_succ_self n) hzi
      exact (Finset.mem_range.1 hi).ne this
    have hB1 : IsPBasis k p (insert (z n) B') := by
      have e : insert (z n) B' = B ∪ (Finset.range (n + 1)).image z := by
        rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert]
      rw [e]
      exact hB
    obtain ⟨ln, hpb, hval, hxB'⟩ := exists_isPBasis_add_mul v hk hznB' hB1 (hv n (Nat.lt_succ_self n))
    set xn := y n + algebraMap k F ln * z n
    have hzx : ∀ i < n, z i ∉ insert xn B := by
      intro i hi
      rw [Finset.mem_insert, not_or]
      refine ⟨fun h => hxB' ?_, hzB i (Nat.lt_succ_of_lt hi)⟩
      rw [← h]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem z (Finset.mem_range.2 hi))
    have hB2 : IsPBasis k p (insert xn B ∪ (Finset.range n).image z) := by
      rw [Finset.insert_union]
      exact hpb
    obtain ⟨l, hl, hlv⟩ := ih (insert xn B) (fun i hi => hv i (Nat.lt_succ_of_lt hi))
      (fun i hi j hj => hinj i (Nat.lt_succ_of_lt hi) j (Nat.lt_succ_of_lt hj)) hzx hB2
    refine ⟨fun i => if i = n then ln else l i, ?_, fun i hi => ?_⟩
    · have e : B ∪ (Finset.range (n + 1)).image
          (fun i => y i + algebraMap k F (if i = n then ln else l i) * z i) =
          insert xn B ∪ (Finset.range n).image fun i => y i + algebraMap k F (l i) * z i := by
        rw [Finset.range_add_one, Finset.image_insert, Finset.union_insert, if_pos rfl,
          Finset.insert_union]
        congr 2
        refine Finset.image_congr fun i hi => ?_
        simp only [if_neg (Finset.mem_range.1 hi).ne]
      rw [e]
      exact hl
    · by_cases hin : i = n
      · subst hin
        simpa using hval
      · simp only [if_neg hin]
        exact hlv i (lt_of_le_of_ne (Nat.lt_succ_iff.1 hi) hin)

end T3PBasisExchange

end Singularity

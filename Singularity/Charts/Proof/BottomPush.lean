/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# A small shift keeps the size of a polynomial away from its roots

The bottom push of the proof of Statement C (Volume 10, Chapter 21, Section 21.3, item B3 of the plan of #1435) moves one coordinate `y` of a monomial chart to `y + u` with `|u| ≤ c`. It must keep the size of finitely many given elements of the field. Each of them is a quotient `p(y) / q(y)` of polynomials over the field `M` of the other coordinates, and this file shows that the shift does not change its size when every root of `p q` is farther than `c` from `y` (Lemma FIL).

**The proof.** Over the algebraically closed field `Ω`, the polynomial `p` is `a ∏ (X - β_i)`, so `|p(y + u)| = |a| ∏ |y + u - β_i|`. Each factor has `|y - β_i| > c ≥ |u|`, so `|y + u - β_i| = |y - β_i|` by the ultrametric inequality. A quotient is handled one polynomial at a time, since the roots of `p` and of `q` are roots of `p q`.

## Main results

* `Charts.absVal_aeval_add_eq_of_lt`: `|p(y + u)| = |p(y)|` when `|u| ≤ c` and every root of `p` is farther than `c` from `y`.
* `Charts.absVal_aeval_div_add_eq_of_lt`: the same for a quotient `p(y) / q(y)`, with the condition on the roots of `p q`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

noncomputable section

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Lemma FIL: a shift `y ↦ y + u` with `|u| ≤ c` keeps `|p(y)|` when every root of `p` is farther than `c` from `y`. The polynomial `p` has coefficients in an intermediate field `M` of `Ω / k`, and its roots are taken in `Ω`. -/
theorem absVal_aeval_add_eq_of_lt [IsAlgClosed (HahnSeries ℝ κ)]
    {M : IntermediateField k (HahnSeries ℝ κ)} {y u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : absVal u ≤ c) (p : Polynomial M)
    (hp : ∀ β ∈ p.rootSet (HahnSeries ℝ κ), c < absVal (y - β)) :
    absVal (Polynomial.aeval (y + u) p) = absVal (Polynomial.aeval y p) := by
  have hs : (p.map (algebraMap M (HahnSeries ℝ κ))).Splits := IsAlgClosed.splits _
  rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, hs.eval_eq_prod_roots,
    hs.eval_eq_prod_roots, map_mul, map_mul, map_multiset_prod, map_multiset_prod,
    Multiset.map_map, Multiset.map_map]
  congr 1
  refine congrArg _ (Multiset.map_congr rfl fun β hβ => ?_)
  have hβ' : β ∈ p.rootSet (HahnSeries ℝ κ) := by
    have h0 := ne_zero_of_mem_roots hβ
    rw [mem_rootSet]
    refine ⟨fun h => h0 (by simp [h]), ?_⟩
    rw [aeval_def, eval₂_eq_eval_map]
    exact ((mem_roots h0).mp hβ).eq_zero
  change absVal (y + u - β) = absVal (y - β)
  rw [show y + u - β = (y - β) + u by ring]
  exact Valuation.map_add_eq_of_lt_left _ (hu.trans_lt (hp β hβ'))

/-- Lemma FIL for a quotient: a shift `y ↦ y + u` with `|u| ≤ c` keeps `|p(y) / q(y)|` when every root of `p q` is farther than `c` from `y`. -/
theorem absVal_aeval_div_add_eq_of_lt [IsAlgClosed (HahnSeries ℝ κ)]
    {M : IntermediateField k (HahnSeries ℝ κ)} {y u : HahnSeries ℝ κ} {c : ℝ≥0}
    (hu : absVal u ≤ c) (p q : Polynomial M)
    (hpq : ∀ β ∈ (p * q).rootSet (HahnSeries ℝ κ), c < absVal (y - β)) :
    absVal (Polynomial.aeval (y + u) p / Polynomial.aeval (y + u) q) =
      absVal (Polynomial.aeval y p / Polynomial.aeval y q) := by
  by_cases h0 : p * q = 0
  · rcases mul_eq_zero.mp h0 with h | h <;> simp [h]
  have hroot : ∀ r : Polynomial M, r ∣ p * q →
      ∀ β ∈ r.rootSet (HahnSeries ℝ κ), c < absVal (y - β) := by
    rintro r ⟨s, hs⟩ β hβ
    refine hpq β ?_
    rw [mem_rootSet] at hβ ⊢
    exact ⟨h0, by rw [hs, map_mul, hβ.2, zero_mul]⟩
  rw [map_div₀, map_div₀, absVal_aeval_add_eq_of_lt hu p (hroot p (dvd_mul_right p q)),
    absVal_aeval_add_eq_of_lt hu q (hroot q (dvd_mul_left q p))]

end

end Singularity.Charts

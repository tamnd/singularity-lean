/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Valuation.T3HRSmall
import Singularity.Valuation.T3RationalHenselian

/-!
# Target T3: dense rational subfields for each value of `d`

This file is a part of the proof of Target T3 (issue #673, box B6). It proves Theorem 7.4.2, part 3, of Volume 9 of the handbook (Theorem 6.11.2, part 3) and Corollary 7.2.16, part 2 (Corollary 6.8.13, part 2, with Exercise 6 of Section 7.2) for each field of the Setting, also in the case `d ≤ r`. The files `Singularity/Valuation/T3RationalDense.lean` and `Singularity/Valuation/T3RationalHenselian.lean` prove these results in the case `d = r + 1`. Here `r` is the rational rank, which the handbook calls `m`.

## Main results

* `Singularity.T3DenseRationalAll.hasRationalHenselianSubfield_iff_exists_dense`: Theorem 7.4.2, part 3. HR(`K`) holds if and only if there are nonzero `x_1, ..., x_r ∈ K` with free values and `t ∈ K` such that `k(x, t)` is dense in `K`.
* `Singularity.T3DenseRationalAll.hasRationalHenselianSubfield_of_le_henselization`: Corollary 7.2.16, part 2, for each `d`. If `K ⊆ F' ⊆ K^h` and HR(`F'`) holds, then HR(`K`) holds.

## The proof

The proof splits on `IsAnalyticCompletion p r V`, that is, on `d = r + 1` or `d ≤ r`.

1. If `d = r + 1`, then the results of `T3RationalDense` and `T3RationalHenselian` apply.
2. If `d ≤ r`, then HR(`K`) holds by Theorem 7.3.12, without any use of `x` and `t` or of `F'` (`Singularity.T3HRSmall.hasRationalHenselianSubfield_of_not_isAnalyticCompletion`). This is the proof of part 3 in the handbook, and it is the hint of Exercise 6 of Section 7.2.
3. The other direction of part 3 is part 1 (`Singularity.T3RationalDense.denseSubfield_of_le_henselization`). It holds for each `d`.

## The scope

* The case `d ≤ r` uses fact (F6) of Section 7.2, a quoted result [Kuh-book], through the named hypothesis `Singularity.T3HRSmall.CompletionIsAlgClosed`. No other named hypothesis enters.
* Corollary 7.2.16, part 2, asks that `F'` is finite over `K`. The proof here does not use this condition.
* Local uniformization in characteristic `p` in transcendence degree 4 or more is open. This file does not prove it.

## References

* The handbook, Volume 9, Section 7.2: Corollary 7.2.16 (Corollary 6.8.13) and Exercise 6.
* The handbook, Volume 9, Section 7.3: Theorem 7.3.12 (Theorem 6.8.3).
* The handbook, Volume 9, Section 7.4: Theorem 7.4.2 (Theorem 6.11.2).
-/

open IntermediateField

namespace Singularity

namespace T3DenseRationalAll

open T1DescentAssembly T2Assembly T3Assembly T3HRSmall

universe u

variable {r : ℕ} {k K Ω : Type u} [Field k] [IsAlgClosed k]
  [Field K] [Algebra k K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
  [Algebra k Ω] [IsScalarTower k K Ω] {V : ValuationSubring K} [Algebra k V]
  [IsScalarTower k V K] {W : ValuationSubring Ω}

/-- **HR and dense rational subfields** (Volume 9, Theorem 7.4.2, part 3, of the handbook, which is Theorem 6.11.2, part 3). Let `(K, V)` be in the setting of Target T3. Then HR(`K`) holds if and only if there are nonzero `x_1, ..., x_r ∈ K` with free values and `t ∈ K` such that `k(x, t)` is dense in `K`. If `d = r + 1`, this is `Singularity.T3RationalDense.hasRationalHenselianSubfield_iff_exists_dense`. If `d ≤ r`, then HR(`K`) holds by Theorem 7.3.12. This case uses fact (F6) in the form `CompletionIsAlgClosed`. -/
theorem hasRationalHenselianSubfield_iff_exists_dense {p : ℕ} [Fact p.Prime] [CharP k p]
    (hF6 : CompletionIsAlgClosed.{u})
    (hS : IsT2Setting r k K Ω V W) :
    HasRationalHenselianSubfield r k K V W ↔
      ∃ (x : Fin r → K) (t : K), (∀ i, x i ≠ 0) ∧ HasFreeValues V x ∧
        DenseSubfield V.valuation (adjoin k (insert t (Set.range x))).toSubfield := by
  by_cases hL : IsAnalyticCompletion p r V
  · exact T3RationalDense.hasRationalHenselianSubfield_iff_exists_dense hS hL
  · constructor
    · rintro ⟨x, t, hx, hfree, h⟩
      exact ⟨x, t, hx, hfree, T3RationalDense.denseSubfield_of_le_henselization hS h⟩
    · intro _
      exact hasRationalHenselianSubfield_of_not_isAnalyticCompletion hF6 hS hL

/-- **HR goes down from a field between `K` and `K^h`** (Volume 9, Corollary 7.2.16, part 2, of the handbook, which is Corollary 6.8.13, part 2, with Exercise 6 of Section 7.2). Let `(K, V)` be in the setting of Target T3. Let `F'` be a field with `K ⊆ F' ⊆ K^h` inside `Ω`, with the restriction of `W`. If HR(`F'`) holds, then HR(`K`) holds. If `d = r + 1`, this is `Singularity.T3RationalHenselian.hasRationalHenselianSubfield_of_le_henselization`. If `d ≤ r`, then HR(`K`) holds by Theorem 7.3.12. This case uses fact (F6) in the form `CompletionIsAlgClosed`. -/
theorem hasRationalHenselianSubfield_of_le_henselization {p : ℕ} [Fact p.Prime] [CharP k p]
    (hF6 : CompletionIsAlgClosed.{u})
    (hS : IsT2Setting r k K Ω V W) (F' : IntermediateField k Ω)
    (hKF : (IsScalarTower.toAlgHom k K Ω).fieldRange ≤ F')
    (hFh : F' ≤ henselization W.valuation (IsScalarTower.toAlgHom k K Ω).fieldRange)
    (hR : HasRationalHenselianSubfield r k F' (W.comap (algebraMap F' Ω)) W) :
    HasRationalHenselianSubfield r k K V W := by
  by_cases hL : IsAnalyticCompletion p r V
  · exact T3RationalHenselian.hasRationalHenselianSubfield_of_le_henselization hS hL F' hKF hFh hR
  · exact hasRationalHenselianSubfield_of_not_isAnalyticCompletion hF6 hS hL

end T3DenseRationalAll

end Singularity

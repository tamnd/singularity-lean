/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Known.FrobeniusDefect
import Singularity.MainTheorem.SmallDim

/-!
# The shape of the hypotheses of Statement F in small dimension

This file proves Proposition 19.2.9 of Volume 10. Let `k` be perfect of characteristic `p`, `K / k` a function field with `n = trdeg_k K ≤ 4`, and `v` a nontrivial valuation `K → ℝ≥0` trivial on `k` with `rr(v) + s(v) < n`. Then `(n, rr(v), s(v))` is one of the ten triples of Table 19.2.1, and `cork(v) ≤ δ(v) ≤ n`.

The proof is the book's. A nontrivial valuation has `rr(v) ≥ 1` (`rank_valueGroup_ne_zero`), so `1 ≤ rr(v)` and `rr(v) + s(v) ≤ n - 1 ≤ 3` leave the ten triples. Since `pdeg k = 0`, `δ(v) = n - e'(v) - s'(v) ≤ n`, and `cork(v) ≤ δ(v)` is Proposition 19.2.4(c) (`sub_le_frobeniusDefect`).

The book states the proposition for the valuations to which Statement F applies, which are also thick; the proof does not use thickness. The last sentence of the proposition, that `Γ_v` is not cyclic when `rr(v) = 1`, is Proposition 19.2.2 and is not proved here.

## Main results

* `Singularity.shape_of_rank_add_trdeg_lt`: Proposition 19.2.9, the triple `(n, rr(v), s(v))` is in Table 19.2.1 and `cork(v) ≤ δ(v) ≤ n`.
-/

open IsLocalRing TensorProduct
open scoped NNReal

universe u

namespace Singularity

/-- **Proposition 19.2.9 (the shape of the hypotheses in small dimension).** Let `k` be perfect, `K / k` a function field with `n = trdeg_k K ≤ 4`, and `v` a nontrivial valuation of `K` trivial on `k` with `rr(v) + s(v) < n`. Then `(n, rr(v), s(v))` is one of the ten triples of Table 19.2.1, and `cork(v) ≤ δ(v) ≤ n`. The book also assumes that `v` is thick; the proof does not use it. -/
theorem shape_of_rank_add_trdeg_lt {p : ℕ} [Fact p.Prime] {k K : Type u} [Field k] [Field K]
    [Algebra k K] [CharP k p] [PerfectRing k p] (hK : IsFunctionField k K)
    (hn : Algebra.trdeg k K ≤ 4) (v : Valuation K ℝ≥0) (hv : v.IsNontrivial)
    [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]
    (hcork : Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
      Algebra.trdeg k (ResidueField v.valuationSubring) < Algebra.trdeg k K) :
    ((Algebra.trdeg k K).toNat,
        (Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ)).toNat,
        (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat) ∈
      ({(2, 1, 0), (3, 1, 0), (3, 1, 1), (3, 2, 0), (4, 1, 0), (4, 1, 1), (4, 1, 2), (4, 2, 0),
        (4, 2, 1), (4, 3, 0)} : Finset (ℕ × ℕ × ℕ)) ∧
      ((Algebra.trdeg k K).toNat : ℤ) -
          (Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ)).toNat -
          (Algebra.trdeg k (ResidueField v.valuationSubring)).toNat ≤
        frobeniusDefect p k v.valuationSubring ∧
      frobeniusDefect p k v.valuationSubring ≤ (Algebra.trdeg k K).toNat := by
  have : CharP (ResidueField v.valuationSubring) p := (Algebra.charP_iff k _ p).mp inferInstance
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  have hδ := sub_le_frobeniusDefect v.valuationSubring (isFFiniteField_of_perfectRing k p) hK
  obtain ⟨n, hn'⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k K)
  obtain ⟨hr, hs⟩ := Cardinal.add_lt_aleph0_iff.mp (hcork.trans (trdeg_lt_aleph0 k K))
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.mp hr
  obtain ⟨s, hs⟩ := Cardinal.lt_aleph0.mp hs
  have hr1 : r ≠ 0 := by
    rintro rfl
    exact rank_valueGroup_ne_zero hv (hr.trans Nat.cast_zero)
  rw [hr, hs, hn'] at hcork
  rw [hn'] at hn
  have hrs : r + s < n := by exact_mod_cast hcork
  have hn4 : n ≤ 4 := by exact_mod_cast hn
  simp only [hr, hs, hn', Cardinal.toNat_natCast] at hδ ⊢
  refine ⟨?_, hδ, ?_⟩
  · have hr4 : r ≤ 3 := by omega
    have hs4 : s ≤ 2 := by omega
    interval_cases n <;> interval_cases r <;> interval_cases s <;> first | omega | simp
  · have he := Int.natCast_nonneg (frobeniusValueNumber p v.valuationSubring)
    have hs' := Int.natCast_nonneg (pDegree (ResidueField v.valuationSubring) p).toNat
    rw [frobeniusDefect, hn', (pDegree_eq_zero_iff (K := k)).2 inferInstance]
    simp only [Cardinal.toNat_natCast, ENat.toNat_zero, Nat.cast_zero, add_zero]
    omega

end Singularity

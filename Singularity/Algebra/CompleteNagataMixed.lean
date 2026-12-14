/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Singularity.Algebra.CompleteNoetherCohen
import Singularity.Algebra.JapaneseComplete

/-!
# Complete local domains of characteristic zero are Japanese

This file proves that a complete Noetherian local domain `A` of characteristic `0` is Japanese ([Mat89, Corollary 2 of Theorem 32.3], [Stacks, Tag 032W]). It is a step of the proof that a quasi-excellent ring is a Nagata ring (Appendix A.1.19 of the handbook), used for Volume 10, Theorem 6.2.4.

If the residue field has characteristic `0`, this is `Singularity.Algebra.isJapanese_of_isAdicComplete_of_charZero`. Otherwise the residue field has characteristic `p > 0`, and `A` has mixed characteristic. Then `p` is a nonzero element of the maximal ideal, so `dim A = e + 1` for some `e`. By the Noether normalization over a Cohen ring (`Singularity.Algebra.exists_injective_finite_mvPowerSeries_cohen`), `A` is a finite extension domain of `S = C[[X_1, ..., X_e]]`, where `C` is a complete discrete valuation ring of characteristic `0` with maximal ideal `(p)`. The ring `S` is a regular local ring (`Singularity.Algebra.isRegularLocalRing_mvPowerSeries_of_maximalIdeal_eq_span`), hence an integrally closed Noetherian domain, and it has characteristic `0`. So `S` is Japanese (`Singularity.Algebra.isJapanese_of_charZero`), and so is `A` (`Singularity.Algebra.IsJapanese.of_injective_of_finite`).

## Main results

* `Singularity.Algebra.isJapanese_of_isAdicComplete_of_charP_residueField`: the mixed characteristic case.
* `Singularity.Algebra.isJapanese_of_isAdicComplete_of_charZero_ring`: a complete Noetherian local domain of characteristic `0` is Japanese.

## References

* [Mat89] H. Matsumura, Commutative Ring Theory, Theorem 29.4 and Section 32.
* [Stacks] The Stacks project, Section 10.162.
-/

open IsLocalRing
open scoped nonZeroDivisors

universe u

namespace Singularity.Algebra

/-- **A complete local domain of mixed characteristic is Japanese.** Let `A` be a complete Noetherian local domain of characteristic `0` whose residue field has characteristic `p`. Then `A` is a finite extension domain of `C[[X_1, ..., X_e]]` for a Cohen ring `C`, and this ring is an integrally closed Noetherian domain of characteristic `0`. So `A` is Japanese. -/
theorem isJapanese_of_isAdicComplete_of_charP_residueField (p : ℕ) [Fact p.Prime]
    (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (maximalIdeal A) A] [CharZero A] [CharP (ResidueField A) p] :
    IsJapanese A := by
  -- The element `p` is a nonzero element of the maximal ideal, so `dim A ≥ 1`.
  have hp0 : (p : A) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpm : (p : A) ∈ maximalIdeal A := by
    rw [← residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]
  have : Nontrivial (A ⧸ Ideal.span {(p : A)}) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal A).ne_top
      ((Ideal.span_singleton_le_iff_mem _).mpr hpm))
  have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hp0)
  have h0 := ringKrullDim_nonneg_of_nontrivial (R := A ⧸ Ideal.span {(p : A)})
  have h2 : (1 : WithBot ℕ∞) ≤ ringKrullDim A := by
    simpa using (add_le_add h0 (le_refl (1 : WithBot ℕ∞))).trans h1
  obtain ⟨s, -, hcard⟩ := exists_card_eq_ringKrullDim (R := A)
  rw [← hcard] at h2
  have hs : 1 ≤ s.card := by exact_mod_cast h2
  obtain ⟨e, he⟩ : ∃ e : ℕ, s.card = e + 1 := ⟨s.card - 1, by omega⟩
  have hdim : ringKrullDim A = e + 1 := by
    rw [← hcard, he]
    push_cast
    rfl
  -- The finite injective map from `C[[X_1, ..., X_e]]`.
  obtain ⟨C, _, _, _, _, hπ, -, φ, hinj, hfin⟩ :=
    exists_injective_finite_mvPowerSeries_cohen p A hdim
  -- `C[[X_1, ..., X_e]]` is Japanese.
  have := isRegularLocalRing_mvPowerSeries_of_maximalIdeal_eq_span hπ e
  have := isDomain_of_isRegularLocalRing (MvPowerSeries (Fin e) C)
  have := isIntegrallyClosed_of_isRegularLocalRing (MvPowerSeries (Fin e) C)
  have : CharZero (MvPowerSeries (Fin e) C) :=
    (MvPowerSeries.constantCoeff : MvPowerSeries (Fin e) C →+* C).charZero
  have hS := isJapanese_of_charZero (MvPowerSeries (Fin e) C)
  let : Algebra (MvPowerSeries (Fin e) C) A := φ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin e) C) A := hfin
  exact hS.of_injective_of_finite hinj

/-- **A complete local domain of characteristic `0` is Japanese** ([Mat89, Corollary 2 of Theorem 32.3]). Let `A` be a complete Noetherian local domain of characteristic `0`. If the residue field has characteristic `0`, this is `Singularity.Algebra.isJapanese_of_isAdicComplete_of_charZero`. Otherwise it is the mixed characteristic case `Singularity.Algebra.isJapanese_of_isAdicComplete_of_charP_residueField`. -/
theorem isJapanese_of_isAdicComplete_of_charZero_ring (A : Type u) [CommRing A] [IsDomain A]
    [IsLocalRing A] [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] [CharZero A] :
    IsJapanese A := by
  rcases CharP.char_is_prime_or_zero (ResidueField A) (ringChar (ResidueField A)) with hq | hq
  · have : Fact (ringChar (ResidueField A)).Prime := ⟨hq⟩
    exact isJapanese_of_isAdicComplete_of_charP_residueField (ringChar (ResidueField A)) A
  · have : CharP (ResidueField A) 0 := ringChar.of_eq hq
    have : CharZero (ResidueField A) := CharP.charP_to_charZero (ResidueField A)
    exact isJapanese_of_isAdicComplete_of_charZero A

end Singularity.Algebra

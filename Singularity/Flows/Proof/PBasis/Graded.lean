/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.PBasis
import Singularity.Flows.Proof.RankBounds

/-!
# Counting a graded `p`-basis

Let `v` be a rank one valuation of a field `K` of characteristic `p` containing a field `k`. An initial-form `p`-basis (`Singularity.IsInitialFormPBasis`) is graded by the value group and the residue field: it consists of elements `τ_1, ..., τ_e` whose values form a basis of `Γ_v / pΓ_v`, together with a `p`-basis `T` of the residue field `κ_v`. This file counts its `g = e + |T|` elements. Under the hypothesis `rr(v) + s(v) < trdeg_k K` of Statement F over a perfect field, `g < trdeg_k K`.

## Main results

* `Singularity.IsInitialFormPBasis.card_eq`: `e = e'(v)`, the dimension of `Γ_v / pΓ_v`.
* `Singularity.IsInitialFormPBasis.card_le`: over a perfect field `k`, `g ≤ rr(v) + s(v)`, the rational rank plus the residue transcendence degree.
* `Singularity.exists_isInitialFormPBasis_card_lt`: for a function field `K` over an F-finite field `k` with `rr(v) + s(v) < trdeg_k K`, there is an initial-form `p`-basis with `g < trdeg_k K + pdeg k`.
* `Singularity.exists_isInitialFormPBasis_card_lt_of_perfectRing`: the same over a perfect field `k`, with `g < trdeg_k K`.

## Proof

The values of the `τ_i` form a basis of `Γ_v / pΓ_v`, so `e = e'(v) ≤ rr(v)` (`Singularity.frobeniusValueNumber_le`). Over a perfect field a finite `p`-independent subset of `κ_v` has at most `s(v)` elements (`Singularity.card_le_trdeg_of_isPIndependent`). For the strict bound, `|T| = pdeg κ_v`, so `trdeg_k K + pdeg k - g` is the Frobenius defect `δ(v)`, which is positive exactly when `rr(v) + s(v) < trdeg_k K` (`Singularity.frobeniusDefect_pos_iff`). Over a perfect field `pdeg k = 0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal IsLocalRing Module Singularity.Algebra TensorProduct

universe u

namespace Singularity

section Card

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [Field K] {v : Valuation K ℝ≥0} {ι : Type*}
  [Fintype ι] {τ : ι → K} {T : Finset (ResidueField v.valuationSubring)}

/-- An initial-form `p`-basis has `e'(v) = dim Γ_v / pΓ_v` elements `τ_i`, since their values form a basis of `Γ_v / pΓ_v`. -/
theorem IsInitialFormPBasis.card_eq (h : IsInitialFormPBasis v p τ T) :
    Fintype.card ι = frobeniusValueNumber p v.valuationSubring := by
  rw [frobeniusValueNumber, Module.finrank_eq_card_basis (Basis.mk h.2.1 h.2.2.1.ge)]

/-- Over a perfect field `k`, an initial-form `p`-basis `τ, T` has at most `rr(v) + s(v)` elements: `e'(v) ≤ rr(v)` and the residue `p`-basis `T` is algebraically independent over `k`. -/
theorem IsInitialFormPBasis.card_le {k : Type*} [Field k] [PerfectField k] [CharP k p]
    [Algebra k v.valuationSubring] (h : IsInitialFormPBasis v p τ T) :
    ((Fintype.card ι + T.card : ℕ) : Cardinal) ≤
      Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
        Algebra.trdeg k (ResidueField v.valuationSubring) := by
  have : CharP (ResidueField v.valuationSubring) p := (Algebra.charP_iff k _ p).mp inferInstance
  rw [Nat.cast_add, h.card_eq]
  exact add_le_add (frobeniusValueNumber_le _) (card_le_trdeg_of_isPIndependent (k := k) h.2.2.2.1)

end Card

section Exists

variable {p : ℕ} [hp : Fact p.Prime] {k K : Type u} [Field k] [Field K] [Algebra k K] [CharP k p]

/-- **The count of a graded `p`-basis.** Let `k` be F-finite, `K / k` a function field and `v` a valuation of `K` trivial on `k` with `rr(v) + s(v) < trdeg_k K`. Then there is an initial-form `p`-basis `τ, T` with `e'(v) + |T| < trdeg_k K + pdeg k` elements. -/
theorem exists_isInitialFormPBasis_card_lt (hk : IsFFiniteField k p) (hK : IsFunctionField k K)
    (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring] [IsScalarTower k v.valuationSubring K]
    (hv : Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
      Algebra.trdeg k (ResidueField v.valuationSubring) < Algebra.trdeg k K) :
    ∃ (τ : Fin (frobeniusValueNumber p v.valuationSubring) → K)
      (T : Finset (ResidueField v.valuationSubring)), IsInitialFormPBasis v p τ T ∧
        frobeniusValueNumber p v.valuationSubring + T.card <
          (Algebra.trdeg k K).toNat + (pDegree k p).toNat := by
  have : CharP (ResidueField v.valuationSubring) p := (Algebra.charP_iff k _ p).mp inferInstance
  obtain ⟨τ, T, h⟩ := exists_isInitialFormPBasis hk hK v
  have hδ := (frobeniusDefect_pos_iff v.valuationSubring hk hK).2 hv
  rw [frobeniusDefect, IsPBasis.pDegree_eq (p := p) h.2.2.2, ENat.toNat_natCast] at hδ
  exact ⟨τ, T, h, by omega⟩

/-- **The count of a graded `p`-basis over a perfect field.** Let `k` be perfect, `K / k` a function field and `v` a valuation of `K` trivial on `k` with `rr(v) + s(v) < trdeg_k K`. Then there is an initial-form `p`-basis `τ, T` with fewer than `trdeg_k K` elements. -/
theorem exists_isInitialFormPBasis_card_lt_of_perfectRing [PerfectRing k p]
    (hK : IsFunctionField k K) (v : Valuation K ℝ≥0) [Algebra k v.valuationSubring]
    [IsScalarTower k v.valuationSubring K]
    (hv : Module.rank ℚ (ℚ ⊗[ℤ] Additive v.valuationSubring.ValueGroupˣ) +
      Algebra.trdeg k (ResidueField v.valuationSubring) < Algebra.trdeg k K) :
    ∃ (τ : Fin (frobeniusValueNumber p v.valuationSubring) → K)
      (T : Finset (ResidueField v.valuationSubring)), IsInitialFormPBasis v p τ T ∧
        frobeniusValueNumber p v.valuationSubring + T.card < (Algebra.trdeg k K).toNat := by
  obtain ⟨τ, T, h, hlt⟩ :=
    exists_isInitialFormPBasis_card_lt (isFFiniteField_of_perfectRing k p) hK v hv
  rw [pDegree_eq_zero_iff.2 inferInstance, ENat.toNat_zero, add_zero] at hlt
  exact ⟨τ, T, h, hlt⟩

end Exists

end Singularity

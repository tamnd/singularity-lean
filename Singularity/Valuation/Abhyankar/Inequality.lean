/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Valuation.AbhyankarLocal
import Singularity.Valuation.Abhyankar.Corank
import Singularity.Valuation.Abhyankar.LocalEquality

/-!
# Abhyankar's inequality, the form of the book

This file states Theorem 4.3.2 of Volume 10 of the handbook in the form of the book, with both of its parts, the local form and the form for function fields, each with its case of equality.

The inequality of the local form is `Singularity.Monomialization.exists_valuationRationalRank_add_trdeg_le_ringKrullDim`. Its case of equality is the cited result A.4.3 of Appendix A [Abh56, Theorem 1], which the book uses without proof. It is proved here as `Singularity.Monomialization.abhyankarLocalEquality`, the proof of the named input `Singularity.Monomialization.AbhyankarLocalEquality`. The form for function fields is proved in full: the inequality is `Singularity.Monomialization.valuationRationalRank_add_valuationResidueTrdeg_le`, and the case of equality is `Singularity.Monomialization.IsAbhyankarValuation.exists_basis_valueGroup` and `Singularity.Monomialization.IsAbhyankarValuation.fg_residueField`. This file is outside the main line, because the second of these and the case of equality of the local form are.

## Main results

* `Singularity.Monomialization.abhyankarInequality_local`: Theorem 4.3.2, the local form with its case of equality.
* `Singularity.Monomialization.abhyankarInequality_functionField`: Theorem 4.3.2, the form for function fields with its case of equality.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open IsLocalRing

universe u

namespace Singularity.Monomialization

/-- **Theorem 4.3.2, the local form** [Abh56, Theorem 1]. Let `(R, 𝔪)` be a Noetherian local domain with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`. Then `rr(v) = r` and `trdeg_{R/𝔪} κ_v = s` are finite, and `r + s ≤ dim R`. If equality holds, then `Γ_v` is free with a basis of `r` elements, `Γ_v ≅ ℤ^r`, and `κ_v` is finitely generated over `R/𝔪`. The case of equality is the cited result A.4.3 of Appendix A, which the book uses without proof. Here it is `Singularity.Monomialization.abhyankarLocalEquality`. -/
theorem abhyankarInequality_local (R : Type u) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] (V : ValuationSubring K) [Algebra R V] [IsScalarTower R V K]
    [IsLocalHom (algebraMap R V)] :
    ∃ r s : ℕ, valuationRationalRank V = r ∧
      Algebra.trdeg (ResidueField R) (ResidueField V) = s ∧
        ((r + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R ∧
          (((r + s : ℕ) : WithBot ℕ∞) = ringKrullDim R →
            Nonempty (Module.Basis (Fin r) ℤ (Additive V.ValueGroupˣ)) ∧
              (⊤ : IntermediateField (ResidueField R) (ResidueField V)).FG) := by
  obtain ⟨r, s, hr, hs, hle⟩ := exists_valuationRationalRank_add_trdeg_le_ringKrullDim R K V
  exact ⟨r, s, hr, hs, hle, abhyankarLocalEquality R K V r s hr hs⟩

/-- **Theorem 4.3.2, the form for function fields.** Let `K / k` be finitely generated and `v` a valuation of `K` trivial on `k`, with valuation ring `O_v` a `k`-algebra compatible with `K`. Then `rr(v) + s(v) ≤ trdeg_k K`. If equality holds, then `Γ_v` is free with a basis of `rr(v)` elements, `Γ_v ≅ ℤ^{rr(v)}`, and `κ_v` is finitely generated over `k`. -/
theorem abhyankarInequality_functionField {k K : Type*} [Field k] [Field K] [Algebra k K]
    (hK : IsFunctionField k K) (V : ZariskiRiemann k K) [Algebra k V.toValuationSubring]
    [IsScalarTower k V.toValuationSubring K] :
    valuationRationalRank V.toValuationSubring + valuationResidueTrdeg V ≤ Algebra.trdeg k K ∧
      (valuationRationalRank V.toValuationSubring + valuationResidueTrdeg V = Algebra.trdeg k K →
        Nonempty (Module.Basis (Fin (valuationRationalRank V.toValuationSubring).toNat) ℤ
            (Additive V.toValuationSubring.ValueGroupˣ)) ∧
          (⊤ : IntermediateField k (ResidueField V.toValuationSubring)).FG) := by
  refine ⟨valuationRationalRank_add_valuationResidueTrdeg_le V, fun h => ?_⟩
  have hV : IsAbhyankarValuation V := (isAbhyankarValuation_iff hK V).2 h
  exact ⟨hV.exists_basis_valueGroup hK, hV.fg_residueField hK⟩

end Singularity.Monomialization

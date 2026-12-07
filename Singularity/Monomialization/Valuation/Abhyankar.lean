/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.FinTrdeg
import Singularity.Monomialization.Valuation.Basic
import Singularity.Statements.LocalUniformization
import Singularity.Valuation.Abhyankar.Basic

/-!
# Abhyankar's inequality

Theorem 4.3.2 of Volume 10 of the handbook, for the valuations of `K` trivial on `k`, with the invariants `rr(v)`, `s(v)` and `cork(v)` of `Singularity/Monomialization/Valuation/Basic.lean`.

## Main results

* `Singularity.Monomialization.valuationRationalRank_add_valuationResidueTrdeg_le`: Theorem 4.3.2 for function fields, `rr(v) + s(v) ≤ trdeg_k K`. It holds for every extension `K / k`, and it is `Singularity.abhyankar_inequality` of Volume 3, Step 1 of the proof in the book.
* `Singularity.Monomialization.valuationRationalRank_add_valuationResidueTrdeg_add_valuationCorank`: for `K / k` finitely generated, `rr(v) + s(v) + cork(v) = trdeg_k K`. So the corank of Definition 4.3.1, a difference of natural numbers with truncation, is the difference of the book.
* `Singularity.Monomialization.isAbhyankarValuation_iff`: for `K / k` finitely generated, `v` is an Abhyankar valuation if and only if `rr(v) + s(v) = trdeg_k K`.
* `Singularity.Monomialization.isAbhyankarValuation_iff_toValuationSubring`: the same notion as `Singularity.IsAbhyankarValuation` of `Singularity/Statements/LocalUniformization.lean`.

## Named inputs

* `Singularity.Monomialization.AbhyankarLocalInequality`: Theorem 4.3.2 for a Noetherian local domain `R` dominated by `v`, `rr(v) + trdeg_{R/𝔪} κ_v ≤ dim R` [Abh56, Theorem 1]. The book proves it with the Hilbert-Samuel polynomial [AM69, Theorem 11.14], which Mathlib does not have.
* `Singularity.Monomialization.AbhyankarLocalEquality`: the case of equality of the local form, Appendix A.4.3: the value group is free of rank `rr(v)` and `κ_v` is finitely generated over `R/𝔪`.

## What is not here

The case of equality for function fields, Step 4 of the proof, is in `Singularity/Valuation/Abhyankar/Corank.lean`, outside the main line, because it uses the files of Volume 3 on Abhyankar valuations.
-/

open IsLocalRing Cardinal

universe u v

namespace Singularity.Monomialization

section FunctionField

variable {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]

/-- The residue transcendence degree `s(v)` is `trdeg_k κ_v` for every structure of `k`-algebra on `O_v` compatible with `K`. -/
theorem valuationResidueTrdeg_eq (V : ZariskiRiemann k K) [Algebra k V.toValuationSubring]
    [IsScalarTower k V.toValuationSubring K] :
    valuationResidueTrdeg V = Algebra.trdeg k (ResidueField V.toValuationSubring) := by
  unfold valuationResidueTrdeg
  congr 1
  exact Algebra.algebra_ext _ _ fun r => congrArg (residue _)
    (Subtype.ext (IsScalarTower.algebraMap_apply k V.toValuationSubring K r))

/-- **Theorem 4.3.2, Abhyankar's inequality for function fields.** Let `v` be a valuation of `K` trivial on `k`. Then `rr(v) + s(v) ≤ trdeg_k K`. This holds for every field extension `K / k`. -/
theorem valuationRationalRank_add_valuationResidueTrdeg_le (V : ZariskiRiemann k K) :
    valuationRationalRank V.toValuationSubring + valuationResidueTrdeg V ≤ Algebra.trdeg k K := by
  let _ : Algebra k V.toValuationSubring :=
    ((algebraMap k K).codRestrict V.toValuationSubring V.algebraMap_mem).toAlgebra
  have : IsScalarTower k V.toValuationSubring K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  rw [valuationResidueTrdeg_eq]
  exact abhyankar_inequality V.toValuationSubring

/-- A finitely generated field extension `K / k` has finite transcendence degree. -/
theorem trdeg_lt_aleph0_of_isFunctionField (hK : IsFunctionField k K) :
    Algebra.trdeg k K < ℵ₀ := by
  have : Algebra.EssFiniteType k K := IntermediateField.fg_top_iff.mp hK
  exact trdeg_lt_aleph0 k K

/-- **Definition 4.3.1 and Theorem 4.3.2.** Let `K / k` be finitely generated and `v` a valuation of `K` trivial on `k`. Then `rr(v)` and `s(v)` are finite and `rr(v) + s(v) + cork(v) = trdeg_k K`. So the corank, defined with the truncated subtraction of natural numbers, is the difference `trdeg_k K - rr(v) - s(v)` of the book. -/
theorem valuationRationalRank_add_valuationResidueTrdeg_add_valuationCorank
    (hK : IsFunctionField k K) (V : ZariskiRiemann k K) :
    valuationRationalRank V.toValuationSubring + valuationResidueTrdeg V + valuationCorank V =
      Algebra.trdeg k K := by
  have hle := valuationRationalRank_add_valuationResidueTrdeg_le V
  have ht := trdeg_lt_aleph0_of_isFunctionField hK
  obtain ⟨hr, hs⟩ := add_lt_aleph0_iff.mp (hle.trans_lt ht)
  obtain ⟨r, hr⟩ := lt_aleph0.mp hr
  obtain ⟨s, hs⟩ := lt_aleph0.mp hs
  obtain ⟨t, ht⟩ := lt_aleph0.mp ht
  rw [hr, hs, ht] at hle
  have hle : r + s ≤ t := by exact_mod_cast hle
  simp only [valuationCorank, hr, hs, ht, toNat_natCast]
  norm_cast
  omega

/-- **Definition 4.3.1.** Let `K / k` be finitely generated. A valuation `v` of `K` trivial on `k` is an Abhyankar valuation if and only if `rr(v) + s(v) = trdeg_k K`. -/
theorem isAbhyankarValuation_iff (hK : IsFunctionField k K) (V : ZariskiRiemann k K) :
    IsAbhyankarValuation V ↔
      valuationRationalRank V.toValuationSubring + valuationResidueTrdeg V = Algebra.trdeg k K := by
  obtain ⟨n, hn⟩ := lt_aleph0.mp
    ((valuationRationalRank_add_valuationResidueTrdeg_le V).trans_lt
      (trdeg_lt_aleph0_of_isFunctionField hK))
  rw [IsAbhyankarValuation, ← valuationRationalRank_add_valuationResidueTrdeg_add_valuationCorank hK V,
    hn]
  norm_cast
  omega

/-- Let `K / k` be finitely generated. A valuation `v` of `K` trivial on `k` is an Abhyankar valuation in the sense of Definition 4.3.1 if and only if its valuation ring is one in the sense of `Singularity.IsAbhyankarValuation` of Volume 3. -/
theorem isAbhyankarValuation_iff_toValuationSubring (hK : IsFunctionField k K)
    (V : ZariskiRiemann k K) [Algebra k V.toValuationSubring]
    [IsScalarTower k V.toValuationSubring K] :
    IsAbhyankarValuation V ↔ Singularity.IsAbhyankarValuation k V.toValuationSubring := by
  rw [isAbhyankarValuation_iff hK, valuationResidueTrdeg_eq, Singularity.IsAbhyankarValuation,
    valuationRationalRank]

end FunctionField

section Local

/-- **Theorem 4.3.2, the local form** [Abh56, Theorem 1]. Let `(R, 𝔪)` be a Noetherian local domain with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`: the valuation ring `O_v` is an `R`-algebra, and `R → O_v` is a local map. Then `rr(v)` and `trdeg_{R/𝔪} κ_v` are finite and `rr(v) + trdeg_{R/𝔪} κ_v ≤ dim R`.

The book proves this by induction on `dim R`, and compares the lengths of the quotients `R / 𝔪^N` with the Hilbert-Samuel polynomial, of degree `dim R` [AM69, Theorem 11.14]. Mathlib does not have the Hilbert-Samuel polynomial, so the statement is a named input here. This is a definition of a proposition. -/
def AbhyankarLocalInequality : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] (K : Type u)
    [Field K] [Algebra R K] [IsFractionRing R K] (V : ValuationSubring K) [Algebra R V]
    [IsScalarTower R V K] [IsLocalHom (algebraMap R V)],
    ∃ r s : ℕ, valuationRationalRank V = r ∧
      Algebra.trdeg (ResidueField R) (ResidueField V) = s ∧ ((r + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim R

/-- **Theorem 4.3.2, the case of equality of the local form**, Appendix A.4.3 [Abh56, Theorem 1]. Let `(R, 𝔪)` be a Noetherian local domain with fraction field `K`, and let `v` be a valuation of `K` that dominates `R`. If `rr(v) = r`, `trdeg_{R/𝔪} κ_v = s` and `r + s = dim R`, then the value group `Γ_v` is free with a basis of `r` elements, and `κ_v` is finitely generated over `R/𝔪`. This is a definition of a proposition. -/
def AbhyankarLocalEquality : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] (K : Type u)
    [Field K] [Algebra R K] [IsFractionRing R K] (V : ValuationSubring K) [Algebra R V]
    [IsScalarTower R V K] [IsLocalHom (algebraMap R V)] (r s : ℕ),
    valuationRationalRank V = r → Algebra.trdeg (ResidueField R) (ResidueField V) = s →
      ((r + s : ℕ) : WithBot ℕ∞) = ringKrullDim R →
      Nonempty (Module.Basis (Fin r) ℤ (Additive V.ValueGroupˣ)) ∧
        (⊤ : IntermediateField (ResidueField R) (ResidueField V)).FG

end Local

end Singularity.Monomialization

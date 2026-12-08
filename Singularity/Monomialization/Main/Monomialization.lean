/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Valuation.LocalSubring
import Singularity.Monomialization.Chart.StatementM
import Singularity.Monomialization.Induction.Main
import Singularity.Statements.Monomialization

/-!
# Statement M over perfect fields

Theorem 17.5.1 of Volume 10 of the handbook, for one `n`: over a perfect field `k` of characteristic `p`, Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` give `M_n(k)`.

The proof follows the book. A valuation ring `V` of rank one of a function field `K/k` gives a real absolute value `|·|` on `K` with valuation ring `V`, trivial on `k` and nontrivial, so `K` is not algebraic over `k`. Proposition 14.1.1(b) embeds `(K, |·|)` isometrically into the big field `Ω = κ((t^ℝ))` as a function field `σ(K)` of the same transcendence degree `m`, with `1 ≤ m ≤ n`. Corollary 17.4.2 (`lm_of_statements`) gives `LM_m(Ω)`, so `σ(K)` has LM, and Theorem 13.1.11 gives the conclusion of Statement M for `(K, V)`.

## Main definitions

* `MonomializationInputs p n k`: the results of Chapters 13, 14 and 17 that the proof of Theorem 17.5.1 uses and the main line does not prove yet.

## Main results

* `exists_isBigFieldConstants`: a field `κ` as in Proposition 14.1.1 exists, the algebraic closure of `k(x_1, x_2, ...)`.
* `monomialization_of_perfect`: Theorem 17.5.1 for one `n`.

## Choices

The book states Theorem 17.5.1 for all `n` at once, under Statements O and X in every transcendence degree and Statement T. For one `n` the proof uses Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and `T_n` only (Exercise 17.8.13), and this is the form proved here, the form Theorem 22.1.3 uses. Statements O, X and T over `k` ask for every big field; the proof uses them in one big field, the one of `exists_isBigFieldConstants`.

The book reads Theorem 13.1.11 for the abstract valued field `(K, |·|)`. Local monomialization in Lean is defined for subfields of `Ω` (`Singularity.Charts.HasLM`), so Theorem 13.1.11 (`statementM_of_hasLM` of `Chart/StatementM.lean`) asks that the image of an isometric `k`-embedding of `(K, |·|)` into `Ω` has LM, which is LM of `(K, |·|)` by Proposition 13.1.10(b).

## What is not proved

The results that the book proves and the main line does not prove yet are named inputs, collected in `MonomializationInputs`: the inputs of Corollary 17.4.2 (`lm_of_statements`), which are Theorem 13.3.7 (`HenselizationInvariance`), which gives Proposition 14.3.5(b) (`oneVariableProperty_of_states`), Theorem 13.4.5 (`LMOfCorankZero`), which gives Corollary 14.4.2 (`lm_of_oneVariable_terminal`), the inputs of Theorem 17.2.3 (`exists_isTerminalPair_of_not_hasBoundedDerivations`), which are Theorem 17.1.6 (`BoundedOfPositiveDistances`) and Proposition 17.2.2 (`TerminalPairOfZeroDistance`), and the inputs of Theorem 17.3.2 (`resolvingChartsExist_of_statements`) from Chapter 15 (`MeasureInductionInputs`: Theorem 15.2.3, Lemma 15.4.4(a), Theorem 15.4.5 and Lemmas 15.5.1(b) and 15.5.2) with the inclusion (H1) of Proposition 13.3.2 (`HenselizationInClosure`), then Proposition 14.1.1(b) (`HasIsometricEmbeddings`).
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

/-- The results that the proof of Theorem 17.5.1 for one `n` uses and the main line does not prove yet, over a perfect field `k` of characteristic `p`: the inclusion (H1) of Proposition 13.3.2, Theorems 13.3.7 and 13.4.5, Theorem 17.1.6, Proposition 17.2.2 and the inputs of Theorem 17.3.2 from Chapter 15, which give Corollary 17.4.2, then Proposition 14.1.1(b). -/
structure MonomializationInputs (p n : ℕ) (k : Type u) [Field k] [PerfectField k] [CharP k p] :
    Prop where
  /-- Theorem 13.4.5 in every big field, which gives Corollary 14.4.2 (`lm_of_oneVariable_terminal`). -/
  lmOfCorankZero :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → LMOfCorankZero k κ
  /-- Theorem 13.3.7 in every big field, which gives Proposition 14.3.5(b) (`oneVariableProperty_of_states`). -/
  henselizationInvariance :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → HenselizationInvariance k κ
  /-- The inclusion (H1) of Proposition 13.3.2 in every big field, which the tame step of Theorem 17.3.2 uses. -/
  henselizationInClosure :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → HenselizationInClosure k κ
  /-- The inputs of Theorem 17.3.2 from Chapter 15 in every big field. -/
  measureInductionInputs :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → MeasureInductionInputs k κ p
  /-- Theorem 17.1.6 with Lemma 17.1.2 in every big field. -/
  boundedOfPositiveDistances :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ →
      BoundedOfPositiveDistances k κ
  /-- Proposition 17.2.2 in every big field. -/
  terminalPairOfZeroDistance :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ →
      TerminalPairOfZeroDistance k κ
  /-- Proposition 14.1.1(b), isometric embeddings into every big field. -/
  hasIsometricEmbeddings :
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsBigFieldConstants k κ → HasIsometricEmbeddings k κ

/-- A field `κ` as in Proposition 14.1.1 exists: the algebraic closure of the field of rational functions `k(x_1, x_2, ...)` in countably many variables is algebraically closed and of infinite transcendence degree over `k`. -/
theorem exists_isBigFieldConstants (k : Type u) [Field k] :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ), IsBigFieldConstants k κ := by
  let F := FractionRing (MvPolynomial ℕ k)
  refine ⟨AlgebraicClosure F, inferInstance, inferInstance, AlgebraicClosure.isAlgClosed F, ?_⟩
  let f : MvPolynomial ℕ k →ₐ[k] AlgebraicClosure F :=
    (IsScalarTower.toAlgHom k F (AlgebraicClosure F)).comp
      (IsScalarTower.toAlgHom k (MvPolynomial ℕ k) F)
  have hf : Function.Injective f :=
    (algebraMap F (AlgebraicClosure F)).injective.comp
      (IsFractionRing.injective (MvPolynomial ℕ k) F)
  have h := ((MvPolynomial.algebraicIndependent_X ℕ k).map' hf).lift_cardinalMk_le_trdeg
  simpa using h

/-- Theorem 17.5.1, Statement M over perfect fields, for one `n`. Let `k` be a perfect field of characteristic `p` and `n ≥ 0`. If Statements O and X hold in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` holds, then `M_n(k)` holds.

The proof is the book's. A valuation ring `V` of rank one gives a real absolute value `v` with valuation ring `V`, trivial on `k` and nontrivial, so `K` is not algebraic over `k` and `1 ≤ trdeg_k K ≤ n`. An isometric embedding into the big field (Proposition 14.1.1(b)) has an image of the same transcendence degree, which has LM by Corollary 17.4.2 (`lm_of_statements`), and Theorem 13.1.11 (`statementM_of_hasLM`) gives the conclusion. The results that the book proves and the main line does not prove yet are the hypothesis `h`. -/
theorem monomialization_of_perfect {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k] [PerfectField k]
    [CharP k p]
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementO k p d ∧ StatementX k p d)
    (hT : StatementT k n) (h : MonomializationInputs p n k) : RankOneMonomializationOver k n := by
  obtain ⟨κ, _, _, hκ⟩ := exists_isBigFieldConstants k
  have := hκ.1
  intro K _ _ hK hn V hV hkV A hA hAV Ψ hΨ
  obtain ⟨hR⟩ := hV
  -- The absolute value: the rank one valuation of `V` read in `ℝ≥0`.
  let v : Valuation K ℝ≥0 :=
    V.valuation.restrict.map
      { Valuation.RankOne.hom V.valuation with
        monotone' := (Valuation.RankOne.strictMono V.valuation).monotone }
  have hle : ∀ a b, v a ≤ v b ↔ V.valuation a ≤ V.valuation b := fun a b =>
    (Valuation.RankOne.strictMono V.valuation).le_iff_le.trans (Valuation.restrict_le_iff _)
  have hvV : ∀ a, v a ≤ 1 ↔ a ∈ V := fun a => by
    have h1 := hle a 1
    rwa [map_one, map_one, V.valuation_le_one_iff] at h1
  have hv1 : ∀ x : K, x ≠ 0 → x ∈ V → x⁻¹ ∈ V → v x = 1 := fun x hx h h' => by
    have h'' := (hvV _).2 h'
    rw [map_inv₀] at h''
    exact le_antisymm ((hvV x).2 h) ((inv_le_one₀ (pos_iff_ne_zero.2 ((map_ne_zero v).2 hx))).1 h'')
  have hvk : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1 := fun c hc =>
    hv1 _ ((map_ne_zero _).2 hc) (hkV c) (by rw [← map_inv₀]; exact hkV _)
  -- The absolute value is nontrivial.
  obtain ⟨r, hr0, hr1⟩ := Valuation.RankOne.nontrivial V.valuation
  have hr : r ≠ 0 := by simpa using hr0
  have hvr : v r ≠ 1 := fun hvr => hr1 <| le_antisymm
    (by simpa using (hle r 1).1 (by rw [hvr, map_one]))
    (by simpa using (hle 1 r).1 (by rw [hvr, map_one]))
  -- `K` is not algebraic over `k`.
  have hpos : Algebra.trdeg k K ≠ 0 := fun h0 => by
    have : Algebra.IsAlgebraic k K := trdeg_eq_zero_iff.1 h0
    have hmem : ∀ x : K, x ∈ V := fun x => by
      obtain ⟨P, hP, hPx⟩ := Algebra.IsIntegral.isIntegral (R := k) x
      let φ : k →+* V := (algebraMap k K).codRestrict V.toSubring hkV
      have hxV : IsIntegral V x :=
        ⟨P.map φ, hP.map φ, by rw [Polynomial.eval₂_map]; exact hPx⟩
      obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hxV
      exact y.2
    exact hvr (hv1 r hr (hmem r) (hmem _))
  -- The isometric embedding and its image.
  obtain ⟨σ, hσ⟩ := h.hasIsometricEmbeddings κ hκ K hK v hvk
  have htr : Algebra.trdeg k σ.fieldRange = Algebra.trdeg k K :=
    (AlgEquiv.ofInjectiveField σ).trdeg_eq.symm
  have hfin : Algebra.trdeg k K < Cardinal.aleph0 := hn.trans_lt Cardinal.natCast_lt_aleph0
  have hm : Algebra.trdeg k K = ((Algebra.trdeg k K).toNat : Cardinal) :=
    (Cardinal.cast_toNat_of_lt_aleph0 hfin).symm
  have hfun : IsFunctionFieldIn σ.fieldRange := by
    refine ⟨?_, σ r, ⟨r, rfl⟩, by rw [hσ]; simpa using hr, by rw [hσ]; exact hvr⟩
    obtain ⟨t, ht⟩ := hK
    rw [AlgHom.fieldRange_eq_map, ← ht, IntermediateField.adjoin_map]
    exact IntermediateField.fg_adjoin_of_finite (t.finite_toSet.image σ)
  have hLM : HasLM σ.fieldRange :=
    lm_of_statements (Fact.out : p.Prime).two_le
      (lm_of_oneVariable_terminal (h.lmOfCorankZero κ hκ) n)
      (h.henselizationInvariance κ hκ) (h.henselizationInClosure κ hκ)
      (h.measureInductionInputs κ hκ) (h.boundedOfPositiveDistances κ hκ)
      (h.terminalPairOfZeroDistance κ hκ)
      (fun d hd hd' => ⟨(hOX d hd hd').1 κ hκ, (hOX d hd hd').2 κ hκ⟩) (hT κ hκ)
      (Algebra.trdeg k K).toNat
      (Nat.one_le_iff_ne_zero.2 fun h0 => hpos (by rw [hm, h0, Nat.cast_zero]))
      (by exact_mod_cast hm ▸ hn) _ hfun (htr.trans hm)
  exact statementM_of_hasLM V v hvV σ hσ hLM A hA hAV Ψ hΨ

end Singularity.Monomialization

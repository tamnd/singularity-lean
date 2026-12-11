/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.Valuation.LocalSubring
import Singularity.Charts.IsometricEmbedding
import Singularity.Monomialization.Chart.StatementM
import Singularity.Monomialization.Main.OneVariableStep
import Singularity.Statements.Monomialization

/-!
# Statement M over perfect fields

Theorem 17.5.1 of Volume 10 of the handbook, for one `n`: over a perfect field `k` of characteristic `p`, Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` give `M_n(k)`.

The proof follows the book. A valuation ring `V` of rank one of a function field `K/k` gives a real absolute value `|·|` on `K` with valuation ring `V`, trivial on `k` and nontrivial, so `K` is not algebraic over `k`. Proposition 14.1.1(b) embeds `(K, |·|)` isometrically into the big field `Ω = κ((t^ℝ))` as a function field `σ(K)` of the same transcendence degree `m`, with `1 ≤ m ≤ n`. Corollary 17.4.2 (`lm_of_statements`) gives `LM_m(Ω)`, so `σ(K)` has LM, and Theorem 13.1.11 gives the conclusion of Statement M for `(K, V)`.

## Main results

* `exists_isBigFieldConstants`: a field `κ` as in Proposition 14.1.1 exists, the algebraic closure of `k(x_1, x_2, ...)`.
* `rankOneMonomializationRatRankOver_of_lmInDim`: Theorem 13.1.11 for all function fields of transcendence degree at most `n`: isometric embeddings into `Ω` and LM in `Ω` give Statement `M_n(k)` in the form of the book, with a monomial in `rr(V)` parameters.
* `rankOneMonomializationOver_of_lmInDim`: the same, in the weaker form `RankOneMonomializationOver`.
* `exists_lmInDim_of_perfect`: the big field of the proof of Theorem 17.5.1, with isometric embeddings and `LM_m(Ω)` for `1 ≤ m ≤ n`.
* `monomializationRatRank_of_perfect`: Theorem 17.5.1 for one `n`, with Statement `M_n(k)` in the form of the book.
* `monomialization_of_perfect`: the same, in the weaker form `RankOneMonomializationOver`.
* `monomializationRatRank_of_perfect_of_statementT`, `monomialization_of_perfect_of_statementT`: item M1, the same from `T_n` alone, with Statements O and X over perfect fields as hypotheses of the form of `statementO_of_perfect` and `statementX_of_perfect`.

## Choices

The book states Theorem 17.5.1 for all `n` at once, under Statements O and X in every transcendence degree and Statement T. For one `n` the proof uses Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and `T_n` only (Exercise 17.8.13), and this is the form proved here, the form Theorem 22.1.3 uses. Statements O, X and T over `k` ask for every big field; the proof uses them in one big field, the one of `exists_isBigFieldConstants`.

The book reads Theorem 13.1.11 for the abstract valued field `(K, |·|)`. Local monomialization in Lean is defined for subfields of `Ω` (`Singularity.Charts.HasLM`), so Theorem 13.1.11 (`statementM_of_hasLM` of `Chart/StatementM.lean`) asks that the image of an isometric `k`-embedding of `(K, |·|)` into `Ω` has LM, which is LM of `(K, |·|)` by Proposition 13.1.10(b).

## Inputs

The proof has no named input. Corollary 17.4.2 (`lm_of_statements`) uses Theorem 13.4.5 (`lm_of_corank_eq_zero`) through Corollary 14.4.2 (`lm_of_oneVariable_terminal`), and Theorem 13.4.5 uses Theorem 13.4.3, which the book cites from [Kuh10, Theorem 1.1], only in the case that is proved (`mem_henselizationIn_gaussTower` of `Abhyankar/Defectless.lean`). Proposition 14.1.1(b) (`IsBigFieldConstants.hasIsometricEmbeddings` of `Charts/IsometricEmbedding.lean`) is proved: it uses Kaplansky's uniqueness theorem [Kap42, Theorem 5], Appendix A.4.15, which is proved (`kaplanskyUniqueness` of `Valuation/KaplanskyUnique.lean`), and Krull's bound on immediate extensions [Kru32], Appendix A.4.14, which is proved (`exists_forall_isImmediate_mk_le`). Theorem 17.3.2 (`resolvingChartsExist_of_statements`), which Corollary 17.4.2 also uses, has no named input, and Theorem 13.3.7 (`henselizationInvariance`), which gives Proposition 14.3.5(b) (`oneVariableProperty_of_states`), is proved.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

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

/-- **Theorem 13.1.11 for all function fields, from LM in `Ω`.** Assume that every function field over `k` with a real absolute value trivial on `k` embeds isometrically into `Ω = κ((t^ℝ))` (Proposition 13.1.10(a), the named input `hE`), and that every function field in `Ω` of transcendence degree at most `n` has LM (`LM_m(Ω)` for `1 ≤ m ≤ n`; a function field in `Ω` has transcendence degree at least `1`). Then Statement `M_n(k)` holds in the form of the book: every `ψ ∈ Ψ` is a unit times a Laurent monomial in `rr(V)` members of a regular system of parameters.

The proof is the book's, in Step 1 of the proof of Theorem 13.1.11 and the proof of Corollary 13.1.12. A valuation ring `V` of rank one gives a real absolute value `v` with valuation ring `V`, trivial on `k` and nontrivial. An isometric embedding `σ` into `Ω` has as image a function field in `Ω` of the transcendence degree `m` of `K`, with `1 ≤ m ≤ n`, which has LM by hypothesis, and Theorem 13.1.11 (`statementM_of_hasLM`) gives the conclusion. -/
theorem rankOneMonomializationRatRankOver_of_lmInDim {k : Type u} [Field k] {κ : Type u}
    [Field κ] [Algebra k κ] {n : ℕ} (hE : HasIsometricEmbeddings k κ)
    (hLM : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m) : RankOneMonomializationRatRankOver k n := by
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
  -- The isometric embedding and its image, a function field in `Ω`.
  obtain ⟨σ, hσ⟩ := hE K hK v hvk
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
  -- Its transcendence degree is at least `1` (Lemma 14.1.2(b)).
  have hpos : (Algebra.trdeg k K).toNat ≠ 0 := fun h0 =>
    hfun.trdeg_ne_zero (by rw [htr, hm, h0, Nat.cast_zero])
  exact statementM_of_hasLM V v hvV σ hσ
    (hLM _ (Nat.one_le_iff_ne_zero.2 hpos) (by exact_mod_cast hm ▸ hn) _ hfun (htr.trans hm))
    A hA hAV Ψ hΨ

/-- Theorem 13.1.11 for all function fields, from LM in `Ω`, in the weaker form `RankOneMonomializationOver`, with a monomial in all members of the regular system of parameters. -/
theorem rankOneMonomializationOver_of_lmInDim {k : Type u} [Field k] {κ : Type u} [Field κ]
    [Algebra k κ] {n : ℕ} (hE : HasIsometricEmbeddings k κ)
    (hLM : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m) : RankOneMonomializationOver k n :=
  (rankOneMonomializationRatRankOver_of_lmInDim hE hLM).rankOneMonomializationOver

/-- The big field of the proof of Theorem 17.5.1, for one `n`. Let `k` be a perfect field of characteristic `p`, and assume Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n`. Then there is a field `κ ⊇ k` such that every function field over `k` with a real absolute value trivial on `k` embeds isometrically into `Ω = κ((t^ℝ))` (Proposition 14.1.1(b), `IsBigFieldConstants.hasIsometricEmbeddings`) and `LM_m(Ω)` holds for `1 ≤ m ≤ n` (Corollary 17.4.2, `lm_of_statements`). -/
theorem exists_lmInDim_of_perfect {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p]
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementO k p d ∧ StatementX k p d)
    (hT : StatementT k n) :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra k κ),
      HasIsometricEmbeddings k κ ∧ ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m := by
  obtain ⟨κ, _, _, hκ⟩ := exists_isBigFieldConstants k
  have := hκ.1
  have : ExpChar k p := ExpChar.prime Fact.out
  exact ⟨κ, inferInstance, inferInstance,
    hκ.hasIsometricEmbeddings p,
    lm_of_statements (Fact.out : p.Prime).two_le
      (fun d hd hd' => ⟨(hOX d hd hd').1 κ hκ, (hOX d hd hd').2 κ hκ⟩) (hT κ hκ)⟩

/-- **Theorem 17.5.1**, Statement M over perfect fields, for one `n`. Let `k` be a perfect field of characteristic `p` and `n ≥ 0`. If Statements O and X hold in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` holds, then `M_n(k)` holds in the form of the book: every `ψ ∈ Ψ` is a unit times a Laurent monomial in `rr(V)` members of a regular system of parameters.

The proof is the book's. In the big field `Ω` of Proposition 14.1.1, Corollary 17.4.2 (`lm_of_statements`) gives `LM_m(Ω)` for `1 ≤ m ≤ n` (`exists_lmInDim_of_perfect`), and Proposition 14.1.1(b) with Theorem 13.1.11 (`rankOneMonomializationRatRankOver_of_lmInDim`) gives `M_n(k)`. -/
theorem monomializationRatRank_of_perfect {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k]
    [PerfectField k] [CharP k p]
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementO k p d ∧ StatementX k p d)
    (hT : StatementT k n) : RankOneMonomializationRatRankOver k n := by
  obtain ⟨κ, _, _, hE, hLM⟩ := exists_lmInDim_of_perfect k hOX hT
  exact rankOneMonomializationRatRankOver_of_lmInDim hE hLM

/-- Theorem 17.5.1 for one `n`, in the weaker form `RankOneMonomializationOver`, with a monomial in all members of the regular system of parameters, which is the form that Chapters 8 to 12 use. -/
theorem monomialization_of_perfect {p n : ℕ} [Fact p.Prime] (k : Type u) [Field k] [PerfectField k]
    [CharP k p]
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementO k p d ∧ StatementX k p d)
    (hT : StatementT k n) : RankOneMonomializationOver k n :=
  (monomializationRatRank_of_perfect k hOX hT).rankOneMonomializationOver

/-- **Item M1**, Theorem 17.5.1 for one `n` from Statement `T_n` alone. Let `k` be a perfect field of characteristic `p`. Statements O and X over perfect fields of characteristic `p`, in every transcendence degree, are the explicit hypotheses `hO` and `hX`. Their types are those of `statementO_of_perfect` (item O7) and `statementX_of_perfect` (item W12) of issue #1433, so the two hypotheses go once those are proved. Then Statement `T_n` gives `M_n(k)` in the form of the book. -/
theorem monomializationRatRank_of_perfect_of_statementT {p n : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (k : Type u) [Field k] [PerfectField k] [CharP k p] (hT : StatementT k n) :
    RankOneMonomializationRatRankOver k n :=
  monomializationRatRank_of_perfect k (fun d _ _ => ⟨hO k d, hX k d⟩) hT

/-- Item M1 in the weaker form `RankOneMonomializationOver`: Statement `T_n` gives `M_n(k)` over a perfect field `k`, with Statements O and X over perfect fields as the hypotheses `hO` and `hX` of `monomializationRatRank_of_perfect_of_statementT`. -/
theorem monomialization_of_perfect_of_statementT {p n : ℕ} [Fact p.Prime]
    (hO : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementO k p d)
    (hX : ∀ (k : Type u) [Field k] [PerfectField k] [CharP k p] (d : ℕ), StatementX k p d)
    (k : Type u) [Field k] [PerfectField k] [CharP k p] (hT : StatementT k n) :
    RankOneMonomializationOver k n :=
  (monomializationRatRank_of_perfect_of_statementT hO hX k hT).rankOneMonomializationOver

end Singularity.Monomialization

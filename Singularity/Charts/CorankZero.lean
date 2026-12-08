/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Ascent
import Singularity.Monomialization.Main.OneVariableStep

/-!
# Local monomialization at all embeddings

Section 20.4 of Volume 10 of the handbook. For now this file has Proposition 20.4.5.

Proposition 20.4.5: let `k` be perfect and `n ≥ 1`. Under the hypotheses of Corollary 17.4.2 (`Monomialization.lm_of_statements`), Statements O and X in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement T in transcendence degree `n`, every subfield `K₀` finitely generated over `k` with `trdeg_k K₀ ≤ n` has LM at all embeddings (`Charts.hasLMAtAllEmbeddings_of_statements`). Let `Q` be a `k`-embedding of `K₀` and `L = Q(K₀)`; it is finitely generated over `k` with the same transcendence degree (Proposition 20.4.3). If the absolute value of `L` is trivial, `L` has LM by Proposition 20.4.2 (`Charts.hasLM_of_trivial`). Otherwise `L` is a function field in `Ω`, of transcendence degree at least `1` by Lemma 14.1.2(b), and Corollary 17.4.2 gives LM for `L`.

The hypotheses are those of `Monomialization.lm_of_statements`, including the results of the book that the main line takes as named inputs there. Proposition 20.4.4, the model step at corank `0`, is not formalized here.
-/

universe u

namespace Singularity

namespace Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

open Monomialization in
/-- Proposition 20.4.5 of Volume 10, LM at all embeddings from the hypotheses of Corollary 17.4.2: let `k` be perfect and `n ≥ 1`. If Statements O and X hold in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement T in transcendence degree `n`, then every subfield `K₀` finitely generated over `k` with `trdeg_k K₀ ≤ n` has LM at all embeddings. The other hypotheses are the named inputs of `Monomialization.lm_of_statements`. For a `k`-embedding `Q`, the image `Q(K₀)` has LM by Proposition 20.4.2 if its absolute value is trivial, and by Corollary 17.4.2 otherwise. -/
theorem hasLMAtAllEmbeddings_of_statements [PerfectField k] [IsAlgClosed κ] {p n : ℕ}
    [ExpChar k p] (hp : 2 ≤ p) (h1345 : LMOfCorankZero k κ)
    (h1337 : HenselizationInvariance k κ) (h1732 : MeasureInductionInputs k κ p)
    (h1722 : TerminalPairOfZeroDistance k κ)
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementOIn k κ p d ∧ StatementXIn k κ p d)
    (hT : StatementTIn k κ n) {K₀ : IntermediateField k (HahnSeries ℝ κ)} (hK : K₀.FG)
    (hn : Algebra.trdeg k K₀ ≤ n) : HasLMAtAllEmbeddings K₀ := by
  intro Q
  by_cases htriv : ∀ f ∈ Q.fieldRange, f ≠ 0 → absVal f = 1
  · exact hasLM_of_trivial (fg_fieldRange hK Q) htriv
  push_neg at htriv
  obtain ⟨f, hf, hf0, hf1⟩ := htriv
  have hL : IsFunctionFieldIn Q.fieldRange :=
    ⟨fg_fieldRange hK Q, f, hf, (Valuation.ne_zero_iff _).2 hf0, hf1⟩
  have hd : Algebra.trdeg k Q.fieldRange ≤ n := by rwa [trdeg_fieldRange]
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (hd.trans_lt Cardinal.natCast_lt_aleph0)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hL.trdeg_ne_zero (by rw [hm, Nat.cast_zero])
  have hmn : m ≤ n := by
    rw [hm] at hd
    exact_mod_cast hd
  exact lm_of_statements hp h1345 h1337 h1732 h1722 hOX hT m (Nat.one_le_iff_ne_zero.2 hm0) hmn
    _ hL hm

end Charts

end Singularity

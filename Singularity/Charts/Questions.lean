/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChart

/-!
# The open questions on stable charts

This file states the questions of Section 21.3 of Volume 10, which list what a proof of Statement C still needs. All of them are open in the book, so they are definitions of propositions and not theorems.

## Main definitions

* `QuestionRadiusPos p`: Question 21.3.1, positive radii of coordinate translations.
* `QuestionShift p n r`: the first part of Question 21.3.2, whether `C^perf_{n + r}` gives `C_n(k)` for a field `k` finitely generated of transcendence degree `r` over a perfect field.
* `QuestionPerfectToFFinite p n`: the second part of Question 21.3.2, whether `C^perf_n` gives `C_n`.
* `QuestionStableRefinement p`: Question 21.3.3, a stable refinement of a monomial chart at a point of corank `0`.

## The choices

The questions use the vocabulary of `Singularity.Statements.StableChart`, and the model `HahnSeries ℝ κ` is quantified as in `Charts.StableChartWith`: every algebraically closed `κ ⊇ k` of transcendence degree over `k` larger than `ℵ₀` and than the cardinality of `k`. Statement `C_n(k)` is `StableChartOver k n`, `C_n` is `StableChartFFiniteInDim p n` and `C^perf_n` is `StableChartPerfectInDim p n`, the statements that the main theorem uses.

The radius `r(α)` of a coordinate translation is the supremum of the `s > 0` at which `α` is norm-nonincreasing, with `sup ∅ = 0` (Definition 20.1.7). So `r(α) > 0` says that `α` is norm-nonincreasing at some `s > 0`, and Question 21.3.1 is stated in this form, the same as the conclusion of Corollary 21.1.5.

The ground field of Questions 21.3.1 and 21.3.3 is an F-finite field of characteristic `p`, as in Chapter 21. Question 21.3.3 takes the generic flows of the F-finite form, isometric automorphisms near the identity on `k` (`Charts.nearIdentityFlows`), as Statement `C_n(k)` does. A subfield of corank `0` is one with `trdeg_k K = rr(K) + s(K)`, stated with cardinals; the rational rank `Charts.ratRank` lives in the universe of `ℝ` and is lifted.
-/

open NNReal

universe u

namespace Singularity

open Charts

/-- Question 21.3.1 (positive radii), open in the book and proved here by `questionRadiusPos` (Section 21.3, Steps 3 to 5). Let `k` be F-finite and `K ⊆ Ω` a subfield finitely generated over `k`, full, with local monomialization at all embeddings. Is every coordinate translation `α` of a regular local chart of `K` norm-nonincreasing at some `s > 0`, that is, does it have positive radius? -/
def QuestionRadiusPos (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
      Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
        ∀ K : IntermediateField k (HahnSeries ℝ κ), K.FG → IsFull K → HasLMAtAllEmbeddings K →
          ∀ C : Chart k κ, IsRegularLocalChart K C →
            ∀ (l : C.Idx) (α : K →ₐ[k] PowerSeries K), IsCoordinateTranslation K C l α →
              ∃ s : ℝ≥0, 0 < s ∧ IsNormNonincreasingAt K α s

/-- The first part of Question 21.3.2 (from perfect to F-finite), open in the book. Let `k` be finitely generated of transcendence degree `r` over a perfect field `F` of characteristic `p`. Does `C^perf_{n + r}` imply `C_n(k)`? -/
def QuestionShift (p n r : ℕ) [Fact p.Prime] : Prop :=
  ∀ (F k : Type u) [Field F] [Field k] [CharP F p] [PerfectRing F p] [Algebra F k],
    (⊤ : IntermediateField F k).FG → Algebra.trdeg F k = r →
      StableChartPerfectInDim.{u} p (n + r) → StableChartOver k n

/-- The second part of Question 21.3.2, open in the book: does `C^perf_n` imply `C_n`? The converse is Proposition 21.1.3, `StableChartFFiniteInDim.perfect`. -/
def QuestionPerfectToFFinite (p n : ℕ) [Fact p.Prime] : Prop :=
  StableChartPerfectInDim.{u} p n → StableChartFFiniteInDim.{u} p n

/-- Question 21.3.3 (stable refinement at an Abhyankar point), open in the book. Let `k` be F-finite, `K ⊆ Ω` a subfield finitely generated over `k` of corank `0`, `a` a Gauss tuple of radius `1` over `K`, `C` a monomial chart of `K`, and `g_1, …, g_q` generic flows over `(K, a)`, each with a group law. Is there a monomial chart `C'` of `K` that dominates `C` and at which every `g_t` is stable? -/
def QuestionStableRefinement (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (k : Type u) [Field k] [CharP k p], IsFFiniteField k p →
    ∀ (κ : Type u) [Field κ] [IsAlgClosed κ] [Algebra k κ],
      Cardinal.aleph0 < Algebra.trdeg k κ → Cardinal.mk k < Algebra.trdeg k κ →
        ∀ K : IntermediateField k (HahnSeries ℝ κ), K.FG →
          Algebra.trdeg k K = Cardinal.lift.{u} (ratRank K) + residueTrdeg K →
            ∀ (N : ℕ) (a : Fin N → HahnSeries ℝ κ), 0 < N → IsGaussTuple K a (fun _ => 1) →
              ∀ C : Chart k κ, IsMonomialChart K C →
                ∀ (q : ℕ) (g : Fin q → HahnSeries ℝ κ ≃+* HahnSeries ℝ κ),
                  (∀ t, IsGenericFlow (nearIdentityFlows k κ) K a (g t)) →
                  (∀ t, HasGroupLaw K a (g t)) →
                    ∃ C' : Chart k κ, IsMonomialChart K C' ∧ C'.Dominates C ∧
                      ∀ t, IsStableAt C' a (g t)

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Divisors
import Singularity.Monomialization.Chart.Monomial
import Singularity.Monomialization.Chart.OneModel
import Singularity.Monomialization.Induction.Relative
import Singularity.Monomialization.Main.MeasureInduction
import Singularity.Monomialization.Main.PositiveDistance

/-!
# The one variable step

Section 17.4 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))`: Theorem 17.4.1, the one variable property `OV_d` under Statements O and X, and Corollary 17.4.2, local monomialization in transcendence degree `n` under Statements O, X and `T_n`.

The proof of Theorem 17.4.1 is the book's. By Proposition 14.3.5(b) (`oneVariableProperty_of_states` of `Induction/Relative.lean`, given Theorem 13.3.7) it is enough that `l(U)` has LM for every state `(l, U)` with `trdeg_k l = d` and `|U| < 1`. An affine model `A` of `l` gives the affine model `A_0 = A[U]` of `l(U)`, and by Lemma 13.2.5 (`hasLM_of_oneModel`) it is enough to make every finite `Ψ ⊆ l(U)^×` into monomials of one chart with monomial denominators over `A_0`. Each `g ∈ Ψ` is a quotient `G_g / H_g` of elements of `A_0`, and the product `P` of all of them is `ψ(U)` for a non-zero `ψ ∈ l[Y]`. Theorem 17.3.2 gives a resolving chart in which `P` is a monomial, and by Lemma 13.1.8(d) (`isMonomial_of_mul_isMonomial` of `Chart/Divisors.lean`) each factor `G_g`, `H_g` of `P` in `R_C` is a monomial, hence so is `g`.

The proof of Corollary 17.4.2 checks the hypotheses of Corollary 14.4.2. The one variable property `OV_d` for `1 ≤ d ≤ n - 1` is Theorem 17.4.1. A function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair: by Theorem 17.2.3 if it does not have bounded derivations, and by Statement `T_n` if it does.

## Main definitions

* `LMOfOneVariableTerminal k κ n`: Corollary 14.4.2.

## Main results

* `oneVariableProperty_of_statementO_X`: Theorem 17.4.1.
* `lm_of_statements`: Corollary 17.4.2.

## What is not proved

The result above that is a definition is a named input, and the book proves it. Theorem 17.2.3 is `exists_isTerminalPair_of_not_hasBoundedDerivations` of `Main/PositiveDistance.lean`, from Theorem 17.1.6 (`hasBoundedDerivations_of_coordinateDistance_pos`) and Proposition 17.2.2 (`TerminalPairOfZeroDistance`). Theorem 17.3.2 is `resolvingChartsExist_of_statements` of `Main/MeasureInduction.lean`, from the results of Chapter 15 in `MeasureInductionInputs` and the inclusion (H1) of Proposition 13.3.2 (`exists_absVal_sub_lt_of_mem_henselizationIn`). Corollary 14.4.2 is proved from Theorem 13.4.5 in `Induction/Main.lean` (`lm_of_oneVariable_terminal`). Proposition 14.3.5(b) is proved from Theorem 13.3.7 (`HenselizationInvariance`) in `Induction/Relative.lean` (`oneVariableProperty_of_states`), and Theorem 13.3.7 is the hypothesis `h1337` here. Theorem 13.3.7 belongs to Chapter 13, Corollary 14.4.2 to Chapter 14.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]


/-- Corollary 14.4.2, the induction with Chapter 13, in the big field `Ω = κ((t^ℝ))`: fix `n ≥ 1`. If `OV_d` holds for `1 ≤ d ≤ n - 1` and every function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`. The book proves this from Theorem 14.4.1 and Theorem 13.4.5, and so does `lm_of_oneVariable_terminal` of `Induction/Main.lean`, with Theorem 13.4.5 as a named input. -/
def LMOfOneVariableTerminal (n : ℕ) : Prop :=
  (∀ d, 1 ≤ d → d ≤ n - 1 → OneVariableProperty k κ d) →
    (∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L →
      Algebra.trdeg k L ≤ n → 0 < corank L →
        ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T) →
      ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m

variable {k κ}

/-- Step 2 of the proof of Theorem 17.4.1: every element of `A[U]`, for `A ⊆ l`, is `ψ(U)` for some `ψ ∈ l[Y]`. -/
theorem exists_aeval_eq_of_mem_adjoin {l : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hAl : (A : Set (HahnSeries ℝ κ)) ⊆ l)
    {U x : HahnSeries ℝ κ} (hx : x ∈ Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))) :
    ∃ ψ : Polynomial l, Polynomial.aeval U ψ = x := by
  have hle : Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ))) ≤
      (Polynomial.aeval (R := l) U).range.restrictScalars k := by
    refine Algebra.adjoin_le ?_
    rintro y (rfl | hy)
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
    · exact ⟨Polynomial.C ⟨y, hAl hy⟩, by simp⟩
  exact hle hx

/-- Theorem 17.4.1, the one variable property, for `κ` algebraically closed: fix `d ≥ 1`. If Statements O and X hold in `Ω = κ((t^ℝ))` in transcendence degree `d`, then `OV_d` holds.

The proof is the book's. Theorem 13.3.7 (`HenselizationInvariance`), which gives Proposition 14.3.5(b) (`oneVariableProperty_of_states`), and the inputs of Theorem 17.3.2 from Chapter 15 (`MeasureInductionInputs`) are the hypotheses `h1337` and `h1732`, Lemma 13.1.8(d) is `isMonomial_of_mul_isMonomial`, Lemma 13.2.5 is `hasLM_of_oneModel` and Theorem 17.3.2 is `resolvingChartsExist_of_statements`. The characteristic exponent `p ≥ 2` of `k` enters through Lemma 15.5.1(b) and the measure. -/
theorem oneVariableProperty_of_statementO_X [IsAlgClosed κ] {p d : ℕ} [ExpChar k p] (hp : 2 ≤ p)
    (h1337 : HenselizationInvariance k κ)
    (h1732 : MeasureInductionInputs k κ p)
    (hO : StatementOIn k κ p d)
    (hX : StatementXIn k κ p d) : OneVariableProperty k κ d := by
  classical
  intro hLM
  refine oneVariableProperty_of_states h1337 (fun _ l U hU hd hU1 => ?_) hLM
  obtain ⟨A, hA⟩ := exists_isAffineModelIn hU.isFunctionFieldIn.1
  have hA₀ := isAffineModelIn_adjoin_insert hA hU1.le
  set A₀ := Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))
  refine hasLM_of_oneModel hA₀ fun Ψ hΨ => ?_
  -- Step 2: each `g ∈ Ψ` is a quotient of elements of `A_0`, and `P` is their product.
  have hfrac : ∀ g ∈ Ψ, ∃ q : HahnSeries ℝ κ × HahnSeries ℝ κ,
      q.1 ∈ A₀ ∧ q.2 ∈ A₀ ∧ q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ g = q.1 / q.2 := by
    intro g hg
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA₀.2.2.1 g (hΨ g hg).1
    exact ⟨(a, b), ha, hb, fun ha0 => (hΨ _ hg).2 (by rw [show a = 0 from ha0, zero_div]), hb0, rfl⟩
  choose! q hq1 hq2 hq10 hq20 hgq using hfrac
  have hPA : ∀ s : Finset (HahnSeries ℝ κ), s ⊆ Ψ → ∏ g ∈ s, (q g).1 * (q g).2 ∈ A₀ :=
    fun s hs => Subalgebra.prod_mem _ fun g hg => mul_mem (hq1 g (hs hg)) (hq2 g (hs hg))
  have hP0 : ∏ g ∈ Ψ, (q g).1 * (q g).2 ≠ 0 := Finset.prod_ne_zero_iff.2 fun g hg => mul_ne_zero (hq10 g hg) (hq20 g hg)
  obtain ⟨ψ, hψ⟩ := exists_aeval_eq_of_mem_adjoin hA.2.1 (hPA Ψ subset_rfl)
  have hψ0 : ψ ≠ 0 := by rintro rfl; rw [← hψ, map_zero] at hP0; exact hP0 rfl
  -- Step 3: a resolving chart for `(l, U, ψ; A, ∅)`, small for `h = 0`.
  obtain ⟨C, hC, -⟩ := resolvingChartsExist_of_statements hp h1732 hLM hO hX l U hU hd ψ hψ0 0 ⟨fun i => by simp, by simp⟩ A hA ∅
    (by simp)
  refine ⟨C, hC.isMonomialChart, hC.hasMonomialDenominators, fun g hg => ?_⟩
  -- Step 4: the factors of `P` in `R_C` are monomials.
  have hPmono : IsMonomial C (∏ g ∈ Ψ, (q g).1 * (q g).2) := by
    rw [← hψ]; exact hC.isMonomial_aeval
  have hR : ∀ x ∈ A₀, x ∈ C.ring := fun x hx => hC.hasMonomialDenominators.1 hx
  have hrest := hPA (Ψ.erase g) (Finset.erase_subset g Ψ)
  have hPeq : ∏ g ∈ Ψ, (q g).1 * (q g).2 = (q g).1 * (q g).2 * ∏ g' ∈ Ψ.erase g, (q g').1 * (q g').2 :=
    (Finset.mul_prod_erase Ψ _ hg).symm
  have ha : IsMonomial C (q g).1 :=
    isMonomial_of_mul_isMonomial hC.isMonomialChart (hR _ (hq1 g hg))
      (hR _ (mul_mem (hq2 g hg) hrest))
      (by rw [← mul_assoc, ← hPeq]; exact hPmono)
  have hb : IsMonomial C (q g).2 :=
    isMonomial_of_mul_isMonomial hC.isMonomialChart (hR _ (hq2 g hg))
      (hR _ (mul_mem (hq1 g hg) hrest))
      (by rw [← mul_assoc, mul_comm (q g).2, ← hPeq]; exact hPmono)
  rw [hgq g hg, div_eq_mul_inv]
  exact isMonomial_mul hC.isMonomialChart.z_ne_zero ha (isMonomial_inv hb)

/-- Corollary 17.4.2, local monomialization in transcendence degree `n`, in the big field `Ω = κ((t^ℝ))` with `κ` algebraically closed: fix `n ≥ 1`. If Statements O and X hold in `Ω` in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` holds in `Ω`, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`. Corollary 14.4.2 is the hypothesis `h1442`, the input Proposition 17.2.2 of Theorem 17.2.3 is `h1722`, and the inputs of Theorem 17.4.1 are `h1337` and `h1732`. -/
theorem lm_of_statements [PerfectField k] [IsAlgClosed κ] {p n : ℕ} [ExpChar k p] (hp : 2 ≤ p)
    (h1442 : LMOfOneVariableTerminal k κ n) (h1337 : HenselizationInvariance k κ)
    (h1732 : MeasureInductionInputs k κ p)
    (h1722 : TerminalPairOfZeroDistance k κ)
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementOIn k κ p d ∧ StatementXIn k κ p d)
    (hT : StatementTIn k κ n) : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m :=
  h1442 (fun d hd hd' => oneVariableProperty_of_statementO_X hp h1337
      h1732 (hOX d hd hd').1 (hOX d hd hd').2) fun L hL hn hc => by
    by_cases hb : HasBoundedDerivations L
    · exact hT L hL hn hc hb
    · exact exists_isTerminalPair_of_not_hasBoundedDerivations h1722 hL hb

end Singularity.Monomialization

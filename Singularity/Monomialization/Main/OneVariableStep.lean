/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.Monomial
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.Statements

/-!
# The one variable step

Section 17.4 of Volume 10 of the handbook, in one big field `Ω = κ((t^ℝ))`: Theorem 17.4.1, the one variable property `OV_d` under Statements O and X, and Corollary 17.4.2, local monomialization in transcendence degree `n` under Statements O, X and `T_n`.

The proof of Theorem 17.4.1 is the book's. By Proposition 14.3.5(b) it is enough that `l(U)` has LM for every state `(l, U)` with `trdeg_k l = d` and `|U| < 1`. An affine model `A` of `l` gives the affine model `A_0 = A[U]` of `l(U)`, and by Lemma 13.2.5 it is enough to make every finite `Ψ ⊆ l(U)^×` into monomials of one chart with monomial denominators over `A_0`. Each `g ∈ Ψ` is a quotient `G_g / H_g` of elements of `A_0`, and the product `P` of all of them is `ψ(U)` for a non-zero `ψ ∈ l[Y]`. Theorem 17.3.2 gives a resolving chart in which `P` is a monomial, and by Lemma 13.1.8 each factor `G_g`, `H_g` of `P` in `R_C` is a monomial, hence so is `g`.

The proof of Corollary 17.4.2 checks the hypotheses of Corollary 14.4.2. The one variable property `OV_d` for `1 ≤ d ≤ n - 1` is Theorem 17.4.1. A function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair: by Theorem 17.2.3 if it does not have bounded derivations, and by Statement `T_n` if it does.

## Main definitions

* `MonomialDivisors k κ`: Lemma 13.1.8(d), a factor in `R_C` of a monomial lying in `R_C` is a monomial.
* `OneModelSuffices k κ`: Lemma 13.2.5, one affine model suffices for LM.
* `OneVariablePropertyOfStates k κ d`: Proposition 14.3.5(b), `OV_d` from LM of the fields `l(U)` of states.
* `LMOfOneVariableTerminal k κ n`: Corollary 14.4.2.
* `TerminalPairOfUnbounded k κ`: Theorem 17.2.3.
* `ResolvingChartsOfStatements k κ p d`: Theorem 17.3.2.

## Main results

* `exists_isAffineModelIn`: every function field in `Ω` has an affine model (Step 1 of the proof of Theorem 17.4.1).
* `isAffineModelIn_adjoin_insert`: `A[U]` is an affine model of `l(U)` when `A` is one of `l` and `|U| ≤ 1`.
* `oneVariableProperty_of_statementO_X`: Theorem 17.4.1.
* `lm_of_statements`: Corollary 17.4.2.

## What is not proved

The six results above that are definitions are named inputs, and the book proves each of them. Corollary 14.4.2 is proved from Theorem 13.4.5 in `Induction/Main.lean` (`lm_of_oneVariable_terminal`). Lemmas 13.1.8 and 13.2.5 belong to Chapter 13, Proposition 14.3.5 and Corollary 14.4.2 to Chapter 14, and Theorems 17.2.3 and 17.3.2 to Sections 17.1 to 17.3.
-/

open NNReal

universe u

namespace Singularity.Monomialization

open Charts

variable (k : Type u) [Field k] (κ : Type u) [Field κ] [Algebra k κ]

/-- Lemma 13.1.8(d), with parts (a) and (c), in the big field `Ω = κ((t^ℝ))`: let `C` be a monomial chart of a subfield of `Ω`. If `f` and `g` lie in `R_C` and `f g` is a monomial of `C`, then `f` is a monomial of `C`. The book proves this from the regularity of `R_C`, and the main line does not prove it yet. -/
def MonomialDivisors : Prop :=
  ∀ (L : IntermediateField k (HahnSeries ℝ κ)) (C : Chart k κ), IsMonomialChart L C →
    ∀ f g : HahnSeries ℝ κ, f ∈ C.ring → g ∈ C.ring → IsMonomial C (f * g) → IsMonomial C f

/-- Lemma 13.2.5, one model suffices, in the big field `Ω = κ((t^ℝ))`: let `K` be a function field in `Ω` and `A_0` an affine model of `K`. If for every finite `Ψ ⊆ K^×` there is a monomial chart of `K` with monomial denominators over `A_0` in which every element of `Ψ` is a monomial, not necessarily adapted, then `K` has LM. The book proves this, and the main line does not prove it yet. -/
def OneModelSuffices : Prop :=
  ∀ K : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn K →
    ∀ A₀ : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn K A₀ →
      (∀ Ψ : Finset (HahnSeries ℝ κ), (∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0) →
        ∃ C : Chart k κ, IsMonomialChart K C ∧ HasMonomialDenominators C A₀ ∧
          ∀ ψ ∈ Ψ, IsMonomial C ψ) →
        HasLM K

/-- Proposition 14.3.5(b), the relative statement, the direction that is used, in the big field `Ω = κ((t^ℝ))`: fix `d ≥ 1` and assume `LM_d(Ω)`. If `l(U)` has LM for every state `(l, U)` with `trdeg_k l = d` and `|U| < 1`, then `OV_d` holds. The book proves this from Lemma 14.3.4 and Theorem 13.3.7, and the main line does not prove it yet. -/
def OneVariablePropertyOfStates (d : ℕ) : Prop :=
  LMInDim k κ d →
    (∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U →
      Algebra.trdeg k l = d → absVal U < 1 → HasLM (adjoinOne l U)) →
    OneVariableProperty k κ d

/-- Corollary 14.4.2, the induction with Chapter 13, in the big field `Ω = κ((t^ℝ))`: fix `n ≥ 1`. If `OV_d` holds for `1 ≤ d ≤ n - 1` and every function field in `Ω` of positive corank and transcendence degree at most `n` has a terminal pair, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`. The book proves this from Theorem 14.4.1 and Theorem 13.4.5, and so does `lm_of_oneVariable_terminal` of `Induction/Main.lean`, with Theorem 13.4.5 as a named input. -/
def LMOfOneVariableTerminal (n : ℕ) : Prop :=
  (∀ d, 1 ≤ d → d ≤ n - 1 → OneVariableProperty k κ d) →
    (∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L →
      Algebra.trdeg k L ≤ n → 0 < corank L →
        ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T) →
      ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m

/-- Theorem 17.2.3, unbounded derivations give a terminal pair, in the big field `Ω = κ((t^ℝ))`: a function field in `Ω` that does not have bounded derivations has a terminal pair. The book proves this from Theorem 17.1.6 and Proposition 17.2.2, and the main line does not prove it yet. -/
def TerminalPairOfUnbounded : Prop :=
  ∀ L : IntermediateField k (HahnSeries ℝ κ), IsFunctionFieldIn L → ¬ HasBoundedDerivations L →
    ∃ (l : IntermediateField k (HahnSeries ℝ κ)) (T : HahnSeries ℝ κ), IsTerminalPair L l T

/-- Theorem 17.3.2, the measure induction, in the big field `Ω = κ((t^ℝ))`: fix `d ≥ 1`. If `LM_d(Ω)` holds and Statements O and X hold in `Ω` in transcendence degree `d`, then `RC(l, U, ψ)` holds for every state `(l, U)` with `trdeg_k l = d` and every non-zero `ψ ∈ l[Y]`. The book proves this from Chapters 15 and 16, and the main line does not prove it yet. -/
def ResolvingChartsOfStatements (p d : ℕ) : Prop :=
  LMInDim k κ d → StatementOIn k κ p d → StatementXIn k κ p d →
    ∀ (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ), IsState l U →
      Algebra.trdeg k l = d → ∀ ψ : Polynomial l, ψ ≠ 0 → ResolvingChartsExist l U ψ

variable {k κ}

/-- The elements of the `k`-algebra generated by a set of elements of absolute value at most `1` have absolute value at most `1`. -/
theorem absVal_le_one_of_mem_adjoin {S : Set (HahnSeries ℝ κ)} (hS : ∀ x ∈ S, absVal x ≤ 1)
    {a : HahnSeries ℝ κ} (ha : a ∈ Algebra.adjoin k S) : absVal a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap c =>
    rw [HahnSeries.algebraMap_apply]
    exact absVal_C_le_one _
  | add x y _ _ hx hy => exact (Valuation.map_add _ x y).trans (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

/-- An element of the subfield generated by `S` is a quotient `a / b` of elements of the algebra generated by `S`, with `b ≠ 0`. -/
theorem exists_div_of_mem_adjoin {S : Set (HahnSeries ℝ κ)} {f : HahnSeries ℝ κ}
    (hf : f ∈ IntermediateField.adjoin k S) :
    ∃ a ∈ Algebra.adjoin k S, ∃ b ∈ Algebra.adjoin k S, b ≠ 0 ∧ f = a / b := by
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hf
  by_cases hb0 : b = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hb0]⟩
  · exact ⟨a, ha, b, hb, hb0, rfl⟩

/-- Step 1 of the proof of Theorem 17.4.1, every function field `l` in `Ω` has an affine model: write `l = k(b_1, ..., b_s)` with `b_i ≠ 0` and replace `b_i` by `b_i⁻¹` when `|b_i| > 1`; then `k[b_1, ..., b_s]` is an affine model of `l`. -/
theorem exists_isAffineModelIn {l : IntermediateField k (HahnSeries ℝ κ)} (hl : l.FG) :
    ∃ A : Subalgebra k (HahnSeries ℝ κ), IsAffineModelIn l A := by
  classical
  obtain ⟨s, hs⟩ := hl
  let t : Finset (HahnSeries ℝ κ) :=
    (s.filter (· ≠ 0)).image fun b => if absVal b ≤ 1 then b else b⁻¹
  have hsl : ∀ b ∈ s, b ∈ l := fun b hb => hs ▸ IntermediateField.subset_adjoin k _ hb
  have htl : ∀ x ∈ (t : Set (HahnSeries ℝ κ)), x ∈ l := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
    have hb' := hsl b (Finset.mem_filter.1 hb).1
    split_ifs
    · exact hb'
    · exact inv_mem hb'
  have hle : l ≤ IntermediateField.adjoin k (t : Set (HahnSeries ℝ κ)) := by
    rw [← hs, IntermediateField.adjoin_le_iff]
    intro b hb
    by_cases hb0 : b = 0
    · rw [hb0]; exact zero_mem _
    have hbt : (if absVal b ≤ 1 then b else b⁻¹) ∈ t :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hb, hb0⟩)
    have hmem := IntermediateField.subset_adjoin k (t : Set (HahnSeries ℝ κ)) hbt
    split_ifs at hmem
    · exact hmem
    · simpa using inv_mem hmem
  refine ⟨Algebra.adjoin k (t : Set (HahnSeries ℝ κ)), Subalgebra.fg_adjoin_finset t,
    fun x hx => (Algebra.adjoin_le (S := l.toSubalgebra) htl) hx,
    fun f hf => exists_div_of_mem_adjoin (hle hf), fun a ha => absVal_le_one_of_mem_adjoin ?_ ha⟩
  intro x hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
  split_ifs with h
  · exact h
  · rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (not_le.1 h).le

/-- Step 1 of the proof of Theorem 17.4.1: if `A` is an affine model of `l` and `|U| ≤ 1`, then `A_0 = A[U]` is an affine model of `l(U)`. -/
theorem isAffineModelIn_adjoin_insert {l : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn l A) {U : HahnSeries ℝ κ}
    (hU : absVal U ≤ 1) :
    IsAffineModelIn (adjoinOne l U) (Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))) := by
  classical
  obtain ⟨⟨t, ht⟩, hAl, hdiv, habs⟩ := hA
  refine ⟨⟨insert U t, ?_⟩, ?_, fun f hf => exists_div_of_mem_adjoin ?_,
    fun a ha => absVal_le_one_of_mem_adjoin ?_ ha⟩
  · rw [Finset.coe_insert, ← ht, Algebra.adjoin_insert_adjoin]
  · refine Algebra.adjoin_le (S := (adjoinOne l U).toSubalgebra) ?_
    rintro x (rfl | hx)
    · exact mem_adjoinOne_self
    · exact le_adjoinOne l U (hAl hx)
  · refine (IntermediateField.adjoin_le_iff.2 ?_) hf
    rintro x (hx | ⟨_, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hdiv x hx
      exact div_mem (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ ha))
        (IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ hb))
    · exact IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  · rintro x (rfl | hx)
    · exact hU
    · exact habs x hx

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

/-- Theorem 17.4.1, the one variable property: fix `d ≥ 1`. If Statements O and X hold in `Ω = κ((t^ℝ))` in transcendence degree `d`, then `OV_d` holds.

The proof is the book's. Lemma 13.1.8 (`MonomialDivisors`), Lemma 13.2.5 (`OneModelSuffices`), Proposition 14.3.5(b) (`OneVariablePropertyOfStates`) and Theorem 17.3.2 (`ResolvingChartsOfStatements`) are the hypotheses `h1318`, `h1325`, `h1435` and `h1732`. -/
theorem oneVariableProperty_of_statementO_X {p d : ℕ} (h1318 : MonomialDivisors k κ)
    (h1325 : OneModelSuffices k κ) (h1435 : OneVariablePropertyOfStates k κ d)
    (h1732 : ResolvingChartsOfStatements k κ p d) (hO : StatementOIn k κ p d)
    (hX : StatementXIn k κ p d) : OneVariableProperty k κ d := by
  classical
  intro hLM
  refine h1435 hLM (fun l U hU hd hU1 => ?_) hLM
  obtain ⟨A, hA⟩ := exists_isAffineModelIn hU.isFunctionFieldIn.1
  have hA₀ := isAffineModelIn_adjoin_insert hA hU1.le
  set A₀ := Algebra.adjoin k (insert U (A : Set (HahnSeries ℝ κ)))
  refine h1325 _ (isFunctionFieldIn_adjoinOne hU.isFunctionFieldIn U) A₀ hA₀ fun Ψ hΨ => ?_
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
  obtain ⟨C, hC, -⟩ := h1732 hLM hO hX l U hU hd ψ hψ0 0 ⟨fun i => by simp, by simp⟩ A hA ∅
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
    h1318 _ C hC.isMonomialChart _ _ (hR _ (hq1 g hg)) (hR _ (mul_mem (hq2 g hg) hrest))
      (by rw [← mul_assoc, ← hPeq]; exact hPmono)
  have hb : IsMonomial C (q g).2 :=
    h1318 _ C hC.isMonomialChart _ _ (hR _ (hq2 g hg)) (hR _ (mul_mem (hq1 g hg) hrest))
      (by rw [← mul_assoc, mul_comm (q g).2, ← hPeq]; exact hPmono)
  rw [hgq g hg, div_eq_mul_inv]
  exact isMonomial_mul hC.isMonomialChart.z_ne_zero ha (isMonomial_inv hb)

/-- Corollary 17.4.2, local monomialization in transcendence degree `n`, in the big field `Ω = κ((t^ℝ))`: fix `n ≥ 1`. If Statements O and X hold in `Ω` in transcendence degree `d` for `1 ≤ d ≤ n - 1` and Statement `T_n` holds in `Ω`, then `LM_m(Ω)` holds for `1 ≤ m ≤ n`. Corollary 14.4.2 and Theorem 17.2.3 are the hypotheses `h1442` and `hTP`, and the inputs of Theorem 17.4.1 are `h1318`, `h1325`, `h1435` and `h1732`. -/
theorem lm_of_statements {p n : ℕ} (h1442 : LMOfOneVariableTerminal k κ n)
    (h1318 : MonomialDivisors k κ) (h1325 : OneModelSuffices k κ)
    (h1435 : ∀ d, 1 ≤ d → d ≤ n - 1 → OneVariablePropertyOfStates k κ d)
    (h1732 : ∀ d, 1 ≤ d → d ≤ n - 1 → ResolvingChartsOfStatements k κ p d)
    (hTP : TerminalPairOfUnbounded k κ)
    (hOX : ∀ d, 1 ≤ d → d ≤ n - 1 → StatementOIn k κ p d ∧ StatementXIn k κ p d)
    (hT : StatementTIn k κ n) : ∀ m, 1 ≤ m → m ≤ n → LMInDim k κ m :=
  h1442 (fun d hd hd' => oneVariableProperty_of_statementO_X h1318 h1325 (h1435 d hd hd')
      (h1732 d hd hd') (hOX d hd hd').1 (hOX d hd hd').2) fun L hL hn hc => by
    by_cases hb : HasBoundedDerivations L
    · exact hT L hL hn hc hb
    · exact hTP L hL hb

end Singularity.Monomialization

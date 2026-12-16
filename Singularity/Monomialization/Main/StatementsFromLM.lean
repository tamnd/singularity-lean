/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Chart.GaussInvariants
import Singularity.Monomialization.Chart.LocalMonomialization
import Singularity.Monomialization.Induction.Relative
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.Disc
import Singularity.Monomialization.Statements.StatementO
import Singularity.Monomialization.Statements.StatementX

/-!
# Statements O and X from local monomialization one dimension up

Proposition 17.3.4 and Corollary 17.3.5 of Volume 10 of the handbook. If `l(U)` has LM, then a chart of `l(U)` given by LM is a resolving chart for `(l, U, ψ; A, Ψ)`, and the chart can also make `U^q - a` an adapted monomial. So `LM_{d+1}(Ω)` gives Statements O and X in transcendence degree `d`.

## Main results

* `exists_isResolvingChart_of_hasLM`: Proposition 17.3.4, in its stronger form.
* `resolvingChartsExist_of_hasLM`: Proposition 17.3.4, `RC(l, U, ψ)` for every non-zero `ψ`.
* `statementOIn_of_lmInDim_succ`: Corollary 17.3.5(a), `LM_{d+1}(Ω)` gives Statement O in transcendence degree `d`.
* `statementXIn_of_lmInDim_succ`: Corollary 17.3.5(b), `LM_{d+1}(Ω)` gives Statement X in transcendence degree `d`.

## Choices

The exponent `q = p^j` of Proposition 17.3.4 is any `q ≥ 1`. In Corollary 17.3.5(a) the characteristic exponent is a parameter `p > 0`, so that `q = p^j ≥ 1`. The book fixes `d ≥ 1`; the proofs here do not need it. In Corollary 17.3.5(b), as in the book, a function field in `Ω` has an element `f` with `|f| ≠ 0, 1` by Definition 13.1.1 (`IsFunctionFieldIn`), so `c` is `f` or `1/f`.

## Proof

The proof is the book's. The ring `A[U]` is an affine model of `l(U)` (`isAffineModelIn_adjoin_insert`). LM of `l(U)` applied to `A[U]` and to `Ψ` with `ψ(U)`, `U`, `U^q - a` and `h(U)`, the non-zero ones, gives a monomial chart `C` of `l(U)` with monomial denominators over `A[U]`. The element `β = U` serves in condition (iv) of Definition 15.2.1, and `h(U)` is a multiple of the full monomial because it is an adapted monomial with `|h(U)| < 1`. For Statement O, `β = U^q - a`. For Statement X, `l' = l`, `U' = cU` with `0 < |c| < 1`, `ψ' = 1`, `h' = 0`, `A' = A` and `Ψ' = Ψ`, and the conclusion of (ii) holds by Proposition 17.3.4.

## What is not proved

Everything stated is proved. Remark 17.3.6 explains that inside the induction on transcendence degree the reduction is circular, so these theorems do not prove Statements O and X.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Polynomial

universe u

namespace Singularity.Monomialization

open Charts

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The polynomial `0` is small integral at every `U`. -/
theorem isSmallIntegral_zero (l : IntermediateField k (HahnSeries ℝ κ)) (U : HahnSeries ℝ κ) :
    IsSmallIntegral l U 0 :=
  ⟨fun i => by simp, by simp⟩

/-- For `U` transcendental over `l`, `a ∈ l` and `q ≥ 1`, `U^q - a ≠ 0`. -/
theorem pow_sub_ne_zero_of_transcendental {l : IntermediateField k (HahnSeries ℝ κ)}
    {U a : HahnSeries ℝ κ} (hU : Transcendental l U) (ha : a ∈ l) {q : ℕ} (hq : 0 < q) :
    U ^ q - a ≠ 0 := fun h0 =>
  hU ⟨X ^ q - C (⟨a, ha⟩ : l), X_pow_sub_C_ne_zero hq _, by
    simpa [IntermediateField.algebraMap_apply] using h0⟩

/-- **Proposition 17.3.4**, the stronger form: let `l` be a subfield of `Ω`, `U` transcendental over `l` with `|U| ≤ 1`, and assume that `l(U)` has LM. Let `ψ ∈ l[Y]` be non-zero, `h ∈ l[Y]` small integral at `U`, `A` an affine model of `l`, `Ψ ⊆ l^×` finite, `a ∈ l` and `q ≥ 1`. Then there is a resolving chart for `(l, U, ψ; A, Ψ)` that is small for `h` and in which `U^q - a` is an adapted monomial. -/
theorem exists_isResolvingChart_of_hasLM {l : IntermediateField k (HahnSeries ℝ κ)}
    {U : HahnSeries ℝ κ} (hU : Transcendental l U) (hU1 : absVal U ≤ 1)
    (hLM : HasLM (adjoinOne l U)) {ψ : l[X]} (hψ : ψ ≠ 0) {h : l[X]}
    (hh : IsSmallIntegral l U h) {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn l A)
    {Ψ : Finset (HahnSeries ℝ κ)} (hΨ : ∀ f ∈ Ψ, f ∈ l ∧ f ≠ 0) {a : HahnSeries ℝ κ} (ha : a ∈ l)
    {q : ℕ} (hq : 0 < q) :
    ∃ C : Chart k κ, IsResolvingChart l U ψ A Ψ C ∧ IsSmallFor C (aeval U h) ∧
      IsAdapted C (U ^ q - a) := by
  classical
  have hmem : ∀ g : l[X], aeval U g ∈ adjoinOne l U := fun g => by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
    exact mul_mem (le_adjoinOne l U (g.coeff i).2) (pow_mem mem_adjoinOne_self i)
  have hU0 : U ≠ 0 := fun h0 => hU (h0 ▸ isAlgebraic_zero)
  have hψU : aeval U ψ ≠ 0 := fun h0 => hU ⟨ψ, hψ, h0⟩
  have hqa0 := pow_sub_ne_zero_of_transcendental hU ha hq
  set Ψ₁ := ({aeval U ψ, U, U ^ q - a, aeval U h} ∪ Ψ).filter (· ≠ 0)
  have hΨ₁ : ∀ f ∈ Ψ₁, f ∈ adjoinOne l U ∧ f ≠ 0 := by
    intro f hf
    obtain ⟨hf, hf0⟩ := Finset.mem_filter.1 hf
    refine ⟨?_, hf0⟩
    rcases Finset.mem_union.1 hf with hf | hf
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with hf | hf | hf | hf <;> rw [hf]
      · exact hmem ψ
      · exact mem_adjoinOne_self
      · exact sub_mem (pow_mem mem_adjoinOne_self q) (le_adjoinOne l U ha)
      · exact hmem h
    · exact le_adjoinOne l U (hΨ f hf).1
  have hin : ∀ f, f ∈ ({aeval U ψ, U, U ^ q - a, aeval U h} : Finset _) → f ≠ 0 → f ∈ Ψ₁ :=
    fun f hf hf0 => Finset.mem_filter.2 ⟨Finset.mem_union_left _ hf, hf0⟩
  obtain ⟨C, hCm, hCd, hCa⟩ := hLM _ (isAffineModelIn_adjoin_insert hA hU1) Ψ₁ hΨ₁
  refine ⟨C, ⟨hCm, hCd, fun f hf => hCa f (Finset.mem_filter.2
    ⟨Finset.mem_union_right _ hf, (hΨ f hf).2⟩), (hCa _ (hin _ (by simp) hψU)).1,
    fun _ => ⟨U, (hCa U (hin U (by simp) hU0)).1, rfl, ?_⟩⟩, ?_,
    hCa _ (hin _ (by simp) hqa0)⟩
  · rw [div_self hU0]
    exact one_mem _
  · by_cases hh0 : aeval U h = 0
    · rw [IsSmallFor, hh0, zero_div]
      exact zero_mem _
    · exact (hCa _ (hin _ (by simp) hh0)).2.2 hh.2

/-- **Proposition 17.3.4**: let `l` be a subfield of `Ω` and `U` transcendental over `l` with `|U| ≤ 1`. If `l(U)` has LM, then `RC(l, U, ψ)` holds for every non-zero `ψ ∈ l[Y]`. -/
theorem resolvingChartsExist_of_hasLM {l : IntermediateField k (HahnSeries ℝ κ)}
    {U : HahnSeries ℝ κ} (hU : Transcendental l U) (hU1 : absVal U ≤ 1)
    (hLM : HasLM (adjoinOne l U)) {ψ : l[X]} (hψ : ψ ≠ 0) : ResolvingChartsExist l U ψ :=
  fun _ hh _ hA _ hΨ =>
    let ⟨C, hC, hs, _⟩ := exists_isResolvingChart_of_hasLM hU hU1 hLM hψ hh hA hΨ
      (zero_mem l) one_pos
    ⟨C, hC, hs⟩

/-- `LM_{d+1}(Ω)` gives LM of `l(U)` for a state `(l, U)` with `trdeg_k l = d`. -/
theorem IsState.hasLM_adjoinOne {l : IntermediateField k (HahnSeries ℝ κ)} {U : HahnSeries ℝ κ}
    (hs : IsState l U) {d : ℕ} (hd : Algebra.trdeg k l = d) (hLM : LMInDim k κ (d + 1)) :
    HasLM (adjoinOne l U) :=
  hLM _ (isFunctionFieldIn_adjoinOne hs.isFunctionFieldIn U) (by
    rw [trdeg_adjoinOne_of_transcendental hs.transcendental, hd, Nat.cast_succ])

/-- **Corollary 17.3.5(a)**: for `p > 0`, `LM_{d+1}(Ω)` gives Statement O in transcendence degree `d`. For a state `(l, U)` with `trdeg_k l = d` and a minimal power approximation `(a, j)` of `U` over `l` at radius `δ`, Proposition 17.3.4 gives a resolving chart in which `β = U^q - a` is a monomial; then `|β| < δ^q` and `(U^q - a)/β = 1`. The other hypotheses of Statement O are not used. -/
theorem statementOIn_of_lmInDim_succ {p d : ℕ} (hp : 0 < p) (hLM : LMInDim k κ (d + 1)) :
    StatementOIn k κ p d := by
  intro l U hs hd ψ hψ a j _ ha _ _ _ A hA Ψ hΨ
  obtain ⟨C, hC, -, hβ⟩ := exists_isResolvingChart_of_hasLM hs.transcendental hs.absVal_le_one
    (hs.hasLM_adjoinOne hd hLM) hψ (isSmallIntegral_zero l U) hA hΨ ha.2.1.1 (pow_pos hp j)
  refine ⟨C, U ^ p ^ j - a, hC, hβ.1, ha.2.1.2, ?_⟩
  rw [div_self (pow_sub_ne_zero_of_transcendental hs.transcendental ha.2.1.1 (pow_pos hp j))]
  exact one_mem _

/-- **Corollary 17.3.5(b)**: `LM_{d+1}(Ω)` gives Statement X in transcendence degree `d`. For a state `(l, U)` with `trdeg_k l = d`, take `l' = l`, `U' = cU` with `c ∈ l`, `0 < |c| < 1`, and `ψ' = 1`, so `pot(l, cU, 1) = 0`; for (ii) take `h' = 0`, `A' = A` and `Ψ' = Ψ`, since Proposition 17.3.4 gives the conclusion of the implication. The hypothesis `LM_d(Ω)` and the case condition W-in are not used. -/
theorem statementXIn_of_lmInDim_succ {p d : ℕ} (hLM : LMInDim k κ (d + 1)) :
    StatementXIn k κ p d := by
  intro l U hs hd ψ hψ a j _ _ _ h hh A hA Ψ hΨ
  obtain ⟨c, hc, hc0, hc1⟩ : ∃ c ∈ l, c ≠ 0 ∧ absVal c < 1 := by
    obtain ⟨f, hf, h0, h1⟩ := hs.isFunctionFieldIn.2
    have hf0 : f ≠ 0 := fun h => h0 (by rw [h, map_zero])
    rcases h1.lt_or_gt with h1 | h1
    · exact ⟨f, hf, hf0, h1⟩
    · exact ⟨f⁻¹, inv_mem hf, inv_ne_zero hf0, by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1⟩
  have heq := adjoinOne_mul_eq (U := U) hc hc0
  have hcU : absVal (c * U) < 1 := by
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hc1 hs.absVal_le_one
  refine ⟨l, c * U, 1, ⟨hs.isFunctionFieldIn, fun ha => hs.transcendental ?_, ?_, ?_, Or.inl hcU⟩,
    hd, hcU, one_ne_zero, by simp [pot], 0, A, Ψ, isSmallIntegral_zero l _, hA, hΨ, fun _ => ?_⟩
  · exact isAlgebraic_of_mem_adjoinOne ha (by rw [heq]; exact mem_adjoinOne_self)
  · rw [heq, hs.ratRank_eq]
  · rw [heq, hs.residueTrdeg_eq]
  · obtain ⟨C, hC, hsm, -⟩ := exists_isResolvingChart_of_hasLM hs.transcendental
      hs.absVal_le_one (hs.hasLM_adjoinOne hd hLM) hψ hh hA hΨ (zero_mem l) one_pos
    exact ⟨C, hC, hsm⟩

end Singularity.Monomialization

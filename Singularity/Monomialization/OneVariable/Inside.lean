/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Monomialization.Main.Bookkeeping
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic
import Singularity.Monomialization.OneVariable.BaseChange
import Singularity.Monomialization.OneVariable.QAdicCount
import Singularity.Monomialization.PBasis.Infinite
import Singularity.Monomialization.Thick.PPowerCriterion

/-!
# The inside case

Definitions 16.6.1 and 16.6.2(a) and Proposition 16.6.3 of Volume 10 of the handbook, with Proposition 15.3.7(2). Let `F` be a subfield of `Ω` over a field `k` of characteristic `p`, `U ∈ Ω`, and let `(a, j)` be a minimal power approximation of `U` over `F` at radius `ρ`, with `q = p^j`. For `c ∈ F` and `b ∈ F^×` with `|b| = |U - c|` the normalized inside state at `(c, b)` is `T = (U - c) / b`, `ã = (a - c^q) / b^q` and `σ = |T^q - ã|`. In case W-in such a `b` exists for every `c ∈ l(a)`, and this is the only place where case W-in enters.

The properties after Definition 16.6.1 are proved: (1) `|T| = 1` and `F(T) = F(U)`; (2) `U^q - a = b^q (T^q - ã)`, so `σ = |U^q - a| / |U - c|^q`, and `σ < 1` when `ρ = dist(U, F)`; (3) `dist(T, F) = dist(U, F) / |b|`, and `(ã, j)` is a minimal power approximation of `T` over `F` at radius `ρ / |b|`; (4) `|ã - e^p| ≥ (ρ / |b|)^q` for every `e ∈ F` if `j ≥ 1`, so `ã` is not a `p`-th power in `F`; (5) if `|U - c| = dist(U, F)` and `(F, U)` is a state, then `(F, T)` is a state with `|T| = 1`, and if `|U - c| > dist(U, F)`, then `(F, T)` is not a state. Property (4) rests on Proposition 15.3.7(2), `|a - e^p| ≥ ρ^q` for a minimal power approximation with `j ≥ 1`, which is proved here from `U^q - e^p = (U^{q/p} - e)^p`.

For Definition 16.6.2 the chart `S` of `F` is a regular local chart, and `d_i` is the log-dual derivation `logDual` of Lemma 13.3.6 (`Chart/LogDual.lean`). Over a perfect field `k`, an element of `F` that every `d_i` kills is a `p`-th power, since the coordinates form a `p`-basis (Theorem 16.4.6, last sentence) and `dg = ∑_i ν_i⁻¹ d_i(g) dz_i` in `Ω_{F/k}`. So an exchange direction, an index `i` with `|d_i(ã)| = max_j |d_j(ã)| > 0`, exists.

Proposition 16.6.3 is proved from the count `pot(F, U, ψ) = q m`, which is Corollary 16.3.3(b) when the distance is attained, `IsMinimalPowerApproximation.exists_pot_eq` of `OneVariable/QAdicCount.lean`. Given the count, `p pot(l', U', ψ') ≤ q pot(l', U', ψ') ≤ q m = pot(F, U, ψ) ≤ pot(l, U, ψ)` for `pot(l', U', ψ') ≤ m`, and the first measure entry drops, by Lemma 17.3.1(b), `fst_measure_lt_of_absVal_lt'`.

## Main definitions

* `normalizedVar U c b`, `normalizedApprox p j a c b` and `normalizedGap p j U a c b`: Definition 16.6.1, `T`, `ã` and `σ`.
* `IsExchangeDirection hC f i`: Definition 16.6.2(a), `i` is an exchange direction of `f` in the chart.

## Main results

* `IsCaseWIn.exists_absVal_eq`: Definition 16.6.1, `b` exists in case W-in.
* `absVal_normalizedVar` and `adjoinOne_normalizedVar`: property (1).
* `pow_sub_eq_mul_normalizedGap`, `normalizedGap_eq` and `normalizedGap_lt_one`: property (2).
* `distance_normalizedVar` and `IsMinimalPowerApproximation.normalized`: property (3).
* `IsMinimalPowerApproximation.le_absVal_sub_pow`: Proposition 15.3.7(2), and with property (3) it gives property (4), `IsMinimalPowerApproximation.le_absVal_normalizedApprox_sub_pow`.
* `isState_normalizedVar` and `not_isState_normalizedVar`: property (5).
* `IsRegularLocalChart.exists_pow_eq_of_logDual_eq_zero`: an element of `F` killed by every `d_i` is a `p`-th power.
* `exists_isExchangeDirection_normalizedApprox`: an exchange direction exists.
* `pot_chain_of_pot_eq_mul` and `fst_measure_lt_of_pot_eq_mul`: Proposition 16.6.3 from the count.
* `IsMinimalPowerApproximation.exists_pot_chain` and
  `IsMinimalPowerApproximation.exists_fst_measure_lt`: Proposition 16.6.3.

## What is not proved

Definition 16.6.2(b) to (d), the exchanged field, the exchange polynomial and the exchange point for `F = k(z)`, are in `OneVariable/Exchange.lean`, with the check that `l'_i` has transcendence degree `d` (`trdeg_insideExchangedField`). The identities of Example 16.6.5 are in `OneVariable/InsideDefect.lean`; its values, the state and the counts are not formalized, nor is Remark 16.6.6. Statement X (Statement 16.6.4) is `StatementX` of `Statements/StatementX.lean`, an open statement that stays a hypothesis, and the seven claims after it are open or only outlined in the book.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Monomialization

open Charts Singularity.Algebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]
  {F : IntermediateField k (HahnSeries ℝ κ)} {U a c b : HahnSeries ℝ κ} {p j : ℕ} {ρ : ℝ≥0}

/-- Definition 16.6.1, the normalized variable `T = (U - c) / b` of the normalized inside state at `(c, b)`. -/
noncomputable def normalizedVar (U c b : HahnSeries ℝ κ) : HahnSeries ℝ κ :=
  (U - c) / b

/-- Definition 16.6.1, the normalized approximant `ã = (a - c^q) / b^q`, `q = p^j`, of the normalized inside state at `(c, b)`. -/
noncomputable def normalizedApprox (p j : ℕ) (a c b : HahnSeries ℝ κ) : HahnSeries ℝ κ :=
  (a - c ^ p ^ j) / b ^ p ^ j

/-- Definition 16.6.1, the number `σ = |T^q - ã|` of the normalized inside state at `(c, b)`. -/
noncomputable def normalizedGap (p j : ℕ) (U a c b : HahnSeries ℝ κ) : ℝ≥0 :=
  absVal (normalizedVar U c b ^ p ^ j - normalizedApprox p j a c b)

/-- Definition 16.6.1: in case W-in, for every `c ∈ l(a)` there is `b ∈ l(a)^×` with `|b| = |U - c|`. -/
theorem IsCaseWIn.exists_absVal_eq {l : IntermediateField k (HahnSeries ℝ κ)}
    (h : IsCaseWIn l U a j) (hc : c ∈ adjoinOne l a) :
    ∃ b ∈ adjoinOne l a, b ≠ 0 ∧ absVal b = absVal (U - c) :=
  h.2 c hc

/-- A non-zero element of `Ω` has positive absolute value. -/
theorem absVal_pos_of_ne_zero (hb0 : b ≠ 0) : 0 < absVal b :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff absVal).2 hb0)

/-- Property (1) after Definition 16.6.1: `|T| = 1`. -/
theorem absVal_normalizedVar (hb0 : b ≠ 0) (hb : absVal b = absVal (U - c)) :
    absVal (normalizedVar U c b) = 1 := by
  rw [normalizedVar, map_div₀, ← hb, div_self (absVal_pos_of_ne_zero hb0).ne']

/-- Property (1) after Definition 16.6.1: `F(T) = F(U)`. -/
theorem adjoinOne_normalizedVar (hc : c ∈ F) (hb : b ∈ F) (hb0 : b ≠ 0) :
    adjoinOne F (normalizedVar U c b) = adjoinOne F U := by
  rw [← adjoinOne_sub_eq (U := U) hc]
  refine le_antisymm (adjoinOne_le (le_adjoinOne F _)
    (div_mem mem_adjoinOne_self (le_adjoinOne F _ hb))) (adjoinOne_le (le_adjoinOne F _) ?_)
  have := mul_mem (mem_adjoinOne_self (L := F) (U := normalizedVar U c b)) (le_adjoinOne F _ hb)
  rwa [normalizedVar, div_mul_cancel₀ _ hb0] at this

/-- The identity behind properties (2) and (3) after Definition 16.6.1: in characteristic `p`, `U^{p^i} - (c^{p^i} + b^{p^i} e) = b^{p^i} (T^{p^i} - e)`. -/
theorem pow_sub_eq_mul_normalizedVar [Fact p.Prime] [CharP k p] (hb0 : b ≠ 0) (i : ℕ)
    (e : HahnSeries ℝ κ) :
    U ^ p ^ i - (c ^ p ^ i + b ^ p ^ i * e) = b ^ p ^ i * (normalizedVar U c b ^ p ^ i - e) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  rw [normalizedVar, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ hb0), sub_pow_char_pow]
  ring

/-- The normalized approximant `ã` lies in `F`. -/
theorem normalizedApprox_mem (ha : a ∈ F) (hc : c ∈ F) (hb : b ∈ F) :
    normalizedApprox p j a c b ∈ F :=
  div_mem (sub_mem ha (pow_mem hc _)) (pow_mem hb _)

/-- Property (2) after Definition 16.6.1: `U^q - a = b^q (T^q - ã)`. -/
theorem pow_sub_eq_mul_normalizedGap [Fact p.Prime] [CharP k p] (hb0 : b ≠ 0) :
    U ^ p ^ j - a = b ^ p ^ j * (normalizedVar U c b ^ p ^ j - normalizedApprox p j a c b) := by
  rw [← pow_sub_eq_mul_normalizedVar (k := k) hb0, normalizedApprox,
    mul_div_cancel₀ _ (pow_ne_zero _ hb0), add_sub_cancel]

/-- Property (2) after Definition 16.6.1: `σ = |U^q - a| / |U - c|^q`. -/
theorem normalizedGap_eq [Fact p.Prime] [CharP k p] (hb0 : b ≠ 0)
    (hb : absVal b = absVal (U - c)) :
    normalizedGap p j U a c b = absVal (U ^ p ^ j - a) / absVal (U - c) ^ p ^ j := by
  rw [pow_sub_eq_mul_normalizedGap (k := k) (c := c) hb0, map_mul, map_pow, hb,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (hb ▸ (absVal_pos_of_ne_zero hb0).ne')), normalizedGap]

/-- Property (2) after Definition 16.6.1: `σ < 1` if `a` is a level `j` approximant of `U` over `F` at radius `dist(U, F)` and `c ∈ F`. -/
theorem normalizedGap_lt_one [Fact p.Prime] [CharP k p]
    (ha : IsPowerApproximant p F U (distance F U) j a) (hc : c ∈ F) (hb0 : b ≠ 0)
    (hb : absVal b = absVal (U - c)) :
    normalizedGap p j U a c b < 1 := by
  have hpos : 0 < absVal (U - c) ^ p ^ j := pow_pos (hb ▸ absVal_pos_of_ne_zero hb0) _
  rw [normalizedGap_eq (k := k) hb0 hb, div_lt_one hpos]
  exact ha.2.trans_le (pow_le_pow_left₀ zero_le (distance_le hc) _)

/-- Property (3) after Definition 16.6.1: `dist(T, F) = dist(U, F) / |b|`, since `c + bF = F`. -/
theorem distance_normalizedVar (hc : c ∈ F) (hb : b ∈ F) (hb0 : b ≠ 0) :
    distance F (normalizedVar U c b) = distance F U / absVal b := by
  have hpos := absVal_pos_of_ne_zero hb0
  have key : ∀ e, normalizedVar U c b - e = (U - (c + b * e)) / b := fun e => by
    rw [eq_div_iff hb0, sub_mul, normalizedVar, div_mul_cancel₀ _ hb0]
    ring
  refine le_antisymm ?_ (le_distance_iff.2 fun e he => ?_)
  · rw [le_div_iff₀ hpos]
    refine le_distance_iff.2 fun c' hc' => ?_
    have h := distance_le (U := normalizedVar U c b)
      (div_mem (sub_mem hc' hc) hb : (c' - c) / b ∈ F)
    rwa [key, mul_div_cancel₀ _ hb0, add_sub_cancel, map_div₀, le_div_iff₀ hpos] at h
  · rw [key, map_div₀]
    exact div_le_div_of_nonneg_right (distance_le (add_mem hc (mul_mem hb he))) zero_le

/-- Properties (2) and (3) after Definition 16.6.1: `|T^{p^i} - e| < (ρ / |b|)^{p^i}` exactly when `|U^{p^i} - (c^{p^i} + b^{p^i} e)| < ρ^{p^i}`. -/
theorem absVal_pow_normalizedVar_sub_lt_iff [Fact p.Prime] [CharP k p] (hb0 : b ≠ 0) (i : ℕ)
    (e : HahnSeries ℝ κ) :
    absVal (normalizedVar U c b ^ p ^ i - e) < (ρ / absVal b) ^ p ^ i ↔
      absVal (U ^ p ^ i - (c ^ p ^ i + b ^ p ^ i * e)) < ρ ^ p ^ i := by
  rw [pow_sub_eq_mul_normalizedVar (k := k) hb0, map_mul, map_pow, div_pow,
    lt_div_iff₀ (pow_pos (absVal_pos_of_ne_zero hb0) _), mul_comm]

/-- Property (3) after Definition 16.6.1: if `(a, j)` is a minimal power approximation of `U` over `F` at radius `ρ`, then `(ã, j)` is a minimal power approximation of `T` over `F` at radius `ρ / |b|`. -/
theorem IsMinimalPowerApproximation.normalized [Fact p.Prime] [CharP k p]
    (ha : IsMinimalPowerApproximation p F U ρ a j) (hc : c ∈ F) (hb : b ∈ F) (hb0 : b ≠ 0) :
    IsMinimalPowerApproximation p F (normalizedVar U c b) (ρ / absVal b)
      (normalizedApprox p j a c b) j := by
  refine ⟨div_pos ha.1 (absVal_pos_of_ne_zero hb0),
    ⟨normalizedApprox_mem ha.2.1.1 hc hb, ?_⟩, fun i hi e he => ?_⟩
  · rw [absVal_pow_normalizedVar_sub_lt_iff (k := k) hb0, normalizedApprox,
      mul_div_cancel₀ _ (pow_ne_zero _ hb0), add_sub_cancel]
    exact ha.2.1.2
  · exact ha.2.2 i hi _ ⟨add_mem (pow_mem hc _) (mul_mem (pow_mem hb _) he.1),
      (absVal_pow_normalizedVar_sub_lt_iff (k := k) hb0 i e).1 he.2⟩

/-- Proposition 15.3.7(2) of Volume 10: if `(a, j)` is a minimal power approximation of `U` over `F` at radius `ρ` with `j ≥ 1`, then `|a - e^p| ≥ ρ^q` for every `e ∈ F`. Otherwise `|U^q - e^p| < ρ^q`, and since `U^q - e^p = (U^{q/p} - e)^p`, the element `e` would be a level `j - 1` approximant. -/
theorem IsMinimalPowerApproximation.le_absVal_sub_pow [Fact p.Prime] [CharP k p]
    (ha : IsMinimalPowerApproximation p F U ρ a j) (hj : 1 ≤ j) {e : HahnSeries ℝ κ}
    (he : e ∈ F) : ρ ^ p ^ j ≤ absVal (a - e ^ p) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap k (HahnSeries ℝ κ)).injective p
  by_contra hlt
  push Not at hlt
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
  refine ha.2.2 i (Nat.lt_succ_self i) e ⟨he, ?_⟩
  have h := Valuation.map_add_lt absVal ha.2.1.2 hlt
  rw [sub_add_sub_cancel, pow_succ, pow_mul, pow_mul ρ, ← sub_pow_char, map_pow] at h
  exact lt_of_pow_lt_pow_left₀ p zero_le h

/-- Proposition 15.3.7(2): with `j ≥ 1`, the approximant `a` of a minimal power approximation is not a `p`-th power in `F`. -/
theorem IsMinimalPowerApproximation.ne_pow [Fact p.Prime] [CharP k p]
    (ha : IsMinimalPowerApproximation p F U ρ a j) (hj : 1 ≤ j) {e : HahnSeries ℝ κ}
    (he : e ∈ F) : e ^ p ≠ a := fun h => by
  have := ha.le_absVal_sub_pow hj he
  rw [h, sub_self, map_zero, nonpos_iff_eq_zero] at this
  exact (pow_pos ha.1 _).ne' this

/-- Property (4) after Definition 16.6.1: with `j ≥ 1`, `|ã - e^p| ≥ (ρ / |b|)^q` for every `e ∈ F`, by property (3) and Proposition 15.3.7(2). -/
theorem IsMinimalPowerApproximation.le_absVal_normalizedApprox_sub_pow [Fact p.Prime] [CharP k p]
    (ha : IsMinimalPowerApproximation p F U ρ a j) (hj : 1 ≤ j) (hc : c ∈ F) (hb : b ∈ F)
    (hb0 : b ≠ 0) {e : HahnSeries ℝ κ} (he : e ∈ F) :
    (ρ / absVal b) ^ p ^ j ≤ absVal (normalizedApprox p j a c b - e ^ p) :=
  (ha.normalized hc hb hb0).le_absVal_sub_pow hj he

/-- Property (5) after Definition 16.6.1: if `(F, U)` is a state and `|U - c| = dist(U, F)`, then `(F, T)` is a state with `|T| = 1`. -/
theorem isState_normalizedVar (hs : IsState F U) (hc : c ∈ F) (hb : b ∈ F) (hb0 : b ≠ 0)
    (hbU : absVal b = absVal (U - c)) (hδ : absVal (U - c) = distance F U) :
    IsState F (normalizedVar U c b) ∧ absVal (normalizedVar U c b) = 1 := by
  have hT := absVal_normalizedVar hb0 hbU
  have hF := adjoinOne_normalizedVar (U := U) hc hb hb0
  refine ⟨⟨hs.isFunctionFieldIn, fun h => hs.transcendental (isAlgebraic_of_mem_adjoinOne h
    (hF ▸ mem_adjoinOne_self)), hF ▸ hs.ratRank_eq, hF ▸ hs.residueTrdeg_eq,
    Or.inr ⟨hT, fun e he => ?_⟩⟩, hT⟩
  have h := distance_le (U := normalizedVar U c b) he
  rwa [distance_normalizedVar hc hb hb0, hbU, hδ,
    div_self (hδ ▸ hbU ▸ (absVal_pos_of_ne_zero hb0).ne')] at h

/-- Property (5) after Definition 16.6.1: if `|U - c| > dist(U, F)`, then `dist(T, F) < 1 = |T|`, and `(F, T)` is not a state. -/
theorem not_isState_normalizedVar (hc : c ∈ F) (hb : b ∈ F) (hb0 : b ≠ 0)
    (hbU : absVal b = absVal (U - c)) (hδ : distance F U < absVal (U - c)) :
    ¬ IsState F (normalizedVar U c b) := fun h => by
  have := h.distance_eq_one (absVal_normalizedVar hb0 hbU)
  rw [distance_normalizedVar hc hb hb0, hbU,
    div_eq_one_iff_eq (hbU ▸ (absVal_pos_of_ne_zero hb0).ne')] at this
  exact hδ.ne this

/-- Over a perfect field `k`, an element of `L` that every log-dual derivation `d_i` of a regular local chart of `L` kills is a `p`-th power in `L`. The coordinates form a `p`-basis (Theorem 16.4.6, last sentence), so `g ∉ k L^p` extends to a `p`-basis and has `dg ≠ 0` in `Ω_{L/k}`; but `dg = ∑_i ν_i⁻¹ d_i(g) dz_i` (Lemma 13.3.6). -/
theorem IsRegularLocalChart.exists_pow_eq_of_logDual_eq_zero
    [Fact p.Prime] [CharP k p] [PerfectField k] {L : IntermediateField k (HahnSeries ℝ κ)}
    {C : Chart k κ} [DecidableEq C.Idx] (hC : IsRegularLocalChart L C) {g : L}
    (hg : ∀ i, IsRegularLocalChart.logDual hC i g = 0) : ∃ e : L, e ^ p = g := by
  classical
  have : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine exists_pow_eq_of_mem_pSubring (k := k) (not_not.1 fun hg' => ?_)
  have hB := IsRegularLocalChart.isPBasis_coordIn (p := p) hC
  have : FiniteDimensional (pSubring (K := L) k p) L :=
    Module.Basis.finiteDimensional_of_finite (Module.Basis.mk hB.1 hB.2)
  have h1 : IsPIndependent k p ({g} : Finset L) := by
    have := isPIndependent_insert (isPIndependent_empty (k := k) (p := p)) (e := g) (by
      rw [Finset.coe_empty, IntermediateField.adjoin_empty, IntermediateField.mem_bot]
      rintro ⟨y, rfl⟩
      exact hg' y.2)
    rwa [insert_empty_eq] at this
  obtain ⟨B', hsub, hB'⟩ := h1.exists_isPBasis_superset
  refine (linearIndependent_D_pBasis hB').ne_zero
    (⟨g, hsub (Finset.mem_singleton_self g)⟩ : B') ?_
  change KaehlerDifferential.D k L g = 0
  rw [IsRegularLocalChart.derivation_eq_sum_logDual hC (KaehlerDifferential.D k L) g]
  simp [hg]

/-- Definition 16.6.2(a), an exchange direction of `f ∈ F` in a regular local chart `S` of `F`: an index `i` with `|d_i(f)| = max_j |d_j(f)| > 0`, for the log-dual derivations `d_j` of Lemma 13.3.6. The book takes `f = ã`. -/
def IsExchangeDirection {C : Chart k κ} [DecidableEq C.Idx] (hC : IsRegularLocalChart F C)
    (f : F) (i : C.Idx) : Prop :=
  0 < absVal (IsRegularLocalChart.logDual hC i f : HahnSeries ℝ κ) ∧
    ∀ i', absVal (IsRegularLocalChart.logDual hC i' f : HahnSeries ℝ κ) ≤
      absVal (IsRegularLocalChart.logDual hC i f : HahnSeries ℝ κ)

/-- Definition 16.6.2(a): over a perfect field, an element `f ∈ F` that is not a `p`-th power in `F` has an exchange direction in every regular local chart of `F`. -/
theorem exists_isExchangeDirection [Fact p.Prime] [CharP k p] [PerfectField k]
    {C : Chart k κ} [DecidableEq C.Idx] (hC : IsRegularLocalChart F C) {f : F}
    (hf : ∀ e : F, e ^ p ≠ f) : ∃ i, IsExchangeDirection hC f i := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, IsRegularLocalChart.logDual hC i₀ f ≠ 0 := by
    by_contra h
    push Not at h
    obtain ⟨e, he⟩ := IsRegularLocalChart.exists_pow_eq_of_logDual_eq_zero hC h
    exact hf e he
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ
    (fun i' => absVal (IsRegularLocalChart.logDual hC i' f : HahnSeries ℝ κ))
    ⟨i₀, Finset.mem_univ _⟩
  refine ⟨i, lt_of_lt_of_le (absVal_pos_of_ne_zero ?_) (hi i₀ (Finset.mem_univ _)),
    fun i' => hi i' (Finset.mem_univ _)⟩
  exact_mod_cast hi₀

/-- Definition 16.6.2(a): the normalized approximant `ã` of a minimal power approximation with `j ≥ 1` has an exchange direction in every regular local chart of `F`, since `ã` is not a `p`-th power in `F` by property (4). -/
theorem exists_isExchangeDirection_normalizedApprox [Fact p.Prime] [CharP k p] [PerfectField k]
    {C : Chart k κ} [DecidableEq C.Idx] (hC : IsRegularLocalChart F C)
    (ha : IsMinimalPowerApproximation p F U ρ a j) (hj : 1 ≤ j) (hc : c ∈ F) (hb : b ∈ F)
    (hb0 : b ≠ 0) :
    ∃ i, IsExchangeDirection hC ⟨normalizedApprox p j a c b, normalizedApprox_mem ha.2.1.1 hc hb⟩
      i :=
  exists_isExchangeDirection hC fun e he =>
    (ha.normalized hc hb hb0).ne_pow hj e.2 (congrArg Subtype.val he)

variable {l l' : IntermediateField k (HahnSeries ℝ κ)} {U' : HahnSeries ℝ κ}

/-- Proposition 16.6.3 of Volume 10, the chain of inequalities: if `l ⊆ F`, `pot(F, U, ψ) = q m` with `q = p^j`, and `pot(l', U', ψ') ≤ m`, then `p pot(l', U', ψ') ≤ q pot(l', U', ψ') ≤ q m = pot(F, U, ψ) ≤ pot(l, U, ψ)`. The count `pot(F, U, ψ) = q m` is a hypothesis here; `IsMinimalPowerApproximation.exists_pot_chain` proves it. -/
theorem pot_chain_of_pot_eq_mul (hlF : l ≤ F) {ψ : Polynomial l} {m : ℕ}
    (hcount : pot F U (ψ.map (IntermediateField.inclusion hlF)) = p ^ j * m) (hj : 1 ≤ j)
    {ψ' : Polynomial l'} (hm : pot l' U' ψ' ≤ m) :
    p * pot l' U' ψ' ≤ p ^ j * pot l' U' ψ' ∧ p ^ j * pot l' U' ψ' ≤ p ^ j * m ∧
      p ^ j * m ≤ pot l U ψ := by
  refine ⟨Nat.mul_le_mul_right _ ?_, Nat.mul_le_mul_left _ hm,
    hcount ▸ pot_map_inclusion_le hlF ψ⟩
  rcases p.eq_zero_or_pos with rfl | hp
  · exact Nat.zero_le _
  · exact (pow_one p).symm.le.trans (Nat.pow_le_pow_right hp hj)

/-- Proposition 16.6.3 of Volume 10, the last statement: under the hypotheses of `pot_chain_of_pot_eq_mul`, with `p ≥ 2`, `|U'| < 1` and a positive first measure entry `n` of `(l, U, ψ)`, the first measure entry of `(l', U', ψ')` is less than `n`. This is Lemma 17.3.1(b). -/
theorem fst_measure_lt_of_pot_eq_mul (hp : 2 ≤ p) (hlF : l ≤ F) {ψ : Polynomial l} {m : ℕ}
    (hcount : pot F U (ψ.map (IntermediateField.inclusion hlF)) = p ^ j * m) (hj : 1 ≤ j)
    {ψ' : Polynomial l'} (hm : pot l' U' ψ' ≤ m) (hn : 0 < (ofLex (measure l U ψ)).1)
    (hU' : absVal U' < 1) :
    (ofLex (measure l' U' ψ')).1 < (ofLex (measure l U ψ)).1 :=
  have h := pot_chain_of_pot_eq_mul hlF hcount hj hm
  fst_measure_lt_of_absVal_lt' hp hn hU' (h.1.trans (h.2.1.trans h.2.2))

variable {a₀ : F} {b₀ : HahnSeries ℝ κ}

/-- **Proposition 16.6.3** of Volume 10: let `Ω` be algebraically closed and `k` of characteristic `p`. Let `(a, j)` be a minimal power approximation of `U` over `F` at radius `δ = dist(U, F)` with `j ≥ 1`, `q = p^j`, `b_0^q = a`, `l ⊆ F`, `ψ ∈ l[Y]` non-zero, and assume that `δ` is attained in `F`. Then there is `r_0 < δ` such that for every `r` in the range `r_0 ≤ r`, `|U^q - a| ≤ r^q`, `r < δ` of Corollary 16.3.3(b), with `m = m(ψ, a, r)`, `pot(F, U, ψ) = q m`, and `p pot(l', U', ψ') ≤ q pot(l', U', ψ') ≤ q m ≤ pot(l, U, ψ)` for every `(l', U', ψ')` with `pot(l', U', ψ') ≤ m`. -/
theorem IsMinimalPowerApproximation.exists_pot_chain [IsAlgClosed (HahnSeries ℝ κ)]
    [Fact p.Prime] [CharP k p]
    (ha : IsMinimalPowerApproximation p F U (distance F U) (a₀ : HahnSeries ℝ κ) j)
    (hb : b₀ ^ p ^ j = a₀) (hj : 1 ≤ j) (hlF : l ≤ F) {ψ : Polynomial l} (hψ : ψ ≠ 0)
    (hatt : ∃ c ∈ F, absVal (U - c) = distance F U) :
    ∃ r₀ < distance F U, ∀ r, r₀ ≤ r →
      absVal (U ^ p ^ j - (a₀ : HahnSeries ℝ κ)) ≤ r ^ p ^ j → r < distance F U →
      pot F U (ψ.map (IntermediateField.inclusion hlF)) =
          p ^ j * macLaneDegree a₀ (p ^ j) b₀ r (ψ.map (IntermediateField.inclusion hlF)) ∧
        ∀ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ) (ψ' : Polynomial l'),
          pot l' U' ψ' ≤ macLaneDegree a₀ (p ^ j) b₀ r (ψ.map (IntermediateField.inclusion hlF)) →
          p * pot l' U' ψ' ≤ p ^ j * pot l' U' ψ' ∧
            p ^ j * pot l' U' ψ' ≤
              p ^ j * macLaneDegree a₀ (p ^ j) b₀ r (ψ.map (IntermediateField.inclusion hlF)) ∧
            p ^ j * macLaneDegree a₀ (p ^ j) b₀ r (ψ.map (IntermediateField.inclusion hlF)) ≤
              pot l U ψ := by
  obtain ⟨r₀, hr₀, h⟩ := ha.exists_pot_eq hb (Polynomial.map_ne_zero hψ) hatt
  exact ⟨r₀, hr₀, fun r h1 h2 h3 => ⟨h r h1 h2 h3, fun _ _ _ hm =>
    pot_chain_of_pot_eq_mul hlF (h r h1 h2 h3) hj hm⟩⟩

/-- **Proposition 16.6.3** of Volume 10, the last statement: under the hypotheses of `IsMinimalPowerApproximation.exists_pot_chain`, for `r` in the range there, `m = m(ψ, a, r)`, every `(l', U', ψ')` with `pot(l', U', ψ') ≤ m` and `|U'| < 1`, and a positive first measure entry `n` of `(l, U, ψ)`, the first measure entry of `(l', U', ψ')` is less than `n`. -/
theorem IsMinimalPowerApproximation.exists_fst_measure_lt [IsAlgClosed (HahnSeries ℝ κ)]
    [hp : Fact p.Prime] [CharP k p]
    (ha : IsMinimalPowerApproximation p F U (distance F U) (a₀ : HahnSeries ℝ κ) j)
    (hb : b₀ ^ p ^ j = a₀) (hj : 1 ≤ j) (hlF : l ≤ F) {ψ : Polynomial l} (hψ : ψ ≠ 0)
    (hatt : ∃ c ∈ F, absVal (U - c) = distance F U) (hn : 0 < (ofLex (measure l U ψ)).1) :
    ∃ r₀ < distance F U, ∀ r, r₀ ≤ r →
      absVal (U ^ p ^ j - (a₀ : HahnSeries ℝ κ)) ≤ r ^ p ^ j → r < distance F U →
        ∀ (l' : IntermediateField k (HahnSeries ℝ κ)) (U' : HahnSeries ℝ κ) (ψ' : Polynomial l'),
          pot l' U' ψ' ≤ macLaneDegree a₀ (p ^ j) b₀ r (ψ.map (IntermediateField.inclusion hlF)) →
          absVal U' < 1 → (ofLex (measure l' U' ψ')).1 < (ofLex (measure l U ψ)).1 := by
  obtain ⟨r₀, hr₀, h⟩ := ha.exists_pot_eq hb (Polynomial.map_ne_zero hψ) hatt
  exact ⟨r₀, hr₀, fun r h1 h2 h3 _ _ _ hm hU' =>
    fst_measure_lt_of_pot_eq_mul hp.out.two_le hlF (h r h1 h2 h3) hj hm hn hU'⟩

end Singularity.Monomialization

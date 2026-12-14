/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.CorankOne
import Singularity.Monomialization.OneVariable.Cases
import Singularity.Monomialization.OneVariable.OutsideArtinSchreier
import Singularity.Monomialization.OneVariable.RootExampleState
import Singularity.Valuation.ArtinSchreier

/-!
# The state, the potential and the Krasner pair of the ramified Artin-Schreier example

Example 16.5.5 of Volume 10 of the handbook, steps 1 to 3. Let `κ` have characteristic `p`, `x = t` in `Ω = κ((t^ℝ))`, `l = k(x)` for a subfield `k` of `κ`, `τ = ∑_{n ≥ 1} x^{-1/p^n}`, `f ∈ Ω` of positive order with rational exponents and coefficients in `k`, transcendental over `l`, `U = xτ + xf` and `ψ = Y^p - x^{p-1} Y - x^{p-1}`.

* `τ^p = x^{-1} + τ`: the partial sums `c_N = ∑_{n < N} x^{-1/p^{n+1}}` have `c_{N+1}^p = x^{-1} + c_N`, and the tails have order tending to `0`, while all exponents of `τ^p - τ - x^{-1}` are negative.
* Step 1. `τ` has order `-1/p`, so `|U| = |xτ| = |x|^{1 - 1/p} < 1`. `U` is transcendental over `l`, since `τ` is algebraic over `l` and `f = U/x - τ`. `l(U)` lies in `k(x, U)`, whose elements are quotients of series with rational exponents and coefficients in `k`, so `rr(l(U)) = 1 = rr(l)` and `s(l(U)) = 0 = s(l)`, and `(l, U)` is a state. The elements of `l` have integer order, while `U` has order `1 - 1/p`; so `|U| ∉ |l^×|`, and by Lemma 16.5.1 at `c_0 = 0` the distance is `δ = |U| = |x|^{1 - 1/p}`, not in `|l^×|`.
* Step 2. The zeros of `ψ` are the `p` distinct elements `x(τ + n)`, `0 ≤ n < p`, and `|U - x(τ + n)| = |x(f - n)| ≤ |x| < δ`; so all lie in the disc and `pot(l, U, ψ) = p`.
* Step 3. `U^p - x^{p-1} = x^p(τ + f^p)` has absolute value `|x|^p |τ| < |x|^p |τ|^p = δ^p`, and there is no level `0` approximant since `δ` is the distance; so `(x^{p-1}, 1)` is a minimal power approximation. As `x^{p-1} ∈ l`, its minimal polynomial is `Y - x^{p-1}`, and `(x^{p-1}, 1)` is a Krasner pair in case W-out, with `c_0 = 0`.

## Main results

* `artinSchreierRoot`: the series `τ = ∑_{n ≥ 1} x^{-1/p^n}`.
* `pow_sub_artinSchreierRoot`: `τ^p - τ = x^{-1}`.
* `order_artinSchreierRoot` and `mem_ratSeries_artinSchreierRoot`: `τ` has order `-1/p`, rational exponents and coefficients in `k`.
* `absVal_eq_mul_artinSchreierExample`, `absVal_artinSchreierExample` and `absVal_lt_one_artinSchreierExample`: `|U| = |x| |τ| = |x^{1 - 1/p}| < 1`.
* `transcendental_artinSchreierExample`: `U` is transcendental over `l`.
* `isState_artinSchreierExample`: `(l, U)` is a state.
* `distance_artinSchreierExample` and `distance_not_mem_valueSet_artinSchreierExample`: `δ = |U|` and `δ ∉ |l^×|`.
* `roots_artinSchreierExample` and `pot_artinSchreierExample`: the zeros of `ψ` and `pot(l, U, ψ) = p`.
* `isMinimalPowerApproximation_artinSchreierExample`, `isKrasnerPair_artinSchreierExample` and `isCaseWOut_artinSchreierExample`: `(x^{p-1}, 1)` is a minimal power approximation and a Krasner pair in case W-out.

## Choices

The book takes `k` algebraically closed and `f ∈ x k[[x]]` transcendental over `k(x)`. Here `k` is any subfield of `κ` and `f` is any series of positive order in `ratSeries k κ`, transcendental over `l`, as in `OneVariable/RootExampleState.lean`. The series `τ` is `CorankOne.tail` for the exponents `q_n = -1/p^{n+1}`. The polynomial `ψ` is written `Y^p - (x^{p-1} Y + x^{p-1})`, and its zeros `x(τ + i)`, `i ∈ 𝔽_p`, are indexed by `0 ≤ n < p`.

## What is not proved

The rest of step 2, that each zero has degree `p` over `l^h`, `rds = p^2` and `μ = (2p, p^2)`, is in `OneVariable/OutsideArtinSchreierDegree.lean`. The Frobenius barycentre of step 3 and the count of step 4 are in `OneVariable/OutsideArtinSchreierMacLane.lean`, the residual polynomial and the residual count of step 7 are in `OneVariable/OutsideArtinSchreierCount.lean`, the reduced polynomial of step 7 and the new state of step 10 in `OneVariable/OutsideArtinSchreierReduced.lean`, the monomial chart of step 9 in `OneVariable/OutsideArtinSchreierChart.lean`, and the resolving chart of step 9 in `OneVariable/OutsideArtinSchreierResolving.lean`.
-/

open NNReal HahnSeries Polynomial

universe u

namespace Singularity.Monomialization

open Charts Charts.CorankOnePoint

section Root

variable (p : ℕ)

/-- The exponents `q_n = -1/p^{n+1}` of the series `τ` of Example 16.5.5. -/
noncomputable def artinSchreierExpo (n : ℕ) : ℝ :=
  -((p : ℝ) ^ (n + 1))⁻¹

variable {p}

/-- The exponents `q_n = -1/p^{n+1}` increase strictly. -/
theorem artinSchreierExpo_strictMono [hp : Fact p.Prime] : StrictMono (artinSchreierExpo p) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [artinSchreierExpo, artinSchreierExpo, neg_lt_neg_iff,
    inv_lt_inv₀ (pow_pos (zero_lt_one.trans hp1) _) (pow_pos (zero_lt_one.trans hp1) _)]
  exact pow_lt_pow_right₀ hp1 (Nat.lt_succ_self _)

/-- `p q_0 = -1`. -/
theorem mul_artinSchreierExpo_zero [hp : Fact p.Prime] :
    (p : ℝ) * artinSchreierExpo p 0 = -1 := by
  rw [artinSchreierExpo, zero_add, pow_one, mul_neg,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.out.ne_zero)]

/-- `p q_{n+1} = q_n`. -/
theorem mul_artinSchreierExpo_succ [hp : Fact p.Prime] (n : ℕ) :
    (p : ℝ) * artinSchreierExpo p (n + 1) = artinSchreierExpo p n := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  simp only [artinSchreierExpo]
  field_simp
  ring

/-- Example 16.5.5 of Volume 10: the series `τ = ∑_{n ≥ 1} x^{-1/p^n}` of `Ω`, for `x = t`. -/
noncomputable def artinSchreierRoot (κ : Type u) [Field κ] (q : ℕ) [Fact q.Prime] :
    HahnSeries ℝ κ :=
  CorankOne.tail κ (artinSchreierExpo_strictMono (p := q)) 0

variable {κ : Type u} [Field κ]

/-- The partial sums `c_N = ∑_{n < N} x^{q_n}` have `c_{N+1}^p = x^{-1} + c_N`. -/
theorem partialSum_pow_artinSchreierExpo [hp : Fact p.Prime] [CharP κ p] (N : ℕ) :
    CorankOne.partialSum κ (artinSchreierExpo p) (N + 1) ^ p =
      single (-1 : ℝ) 1 + CorankOne.partialSum κ (artinSchreierExpo p) N := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  rw [CorankOne.partialSum, CorankOne.partialSum, sum_pow_char, Finset.sum_range_succ', add_comm]
  congr 1
  · rw [single_pow, one_pow, nsmul_eq_mul, mul_artinSchreierExpo_zero]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [single_pow, one_pow, nsmul_eq_mul, mul_artinSchreierExpo_succ]

/-- The exponents of `τ` are negative. -/
theorem neg_of_mem_support_artinSchreierRoot [hp : Fact p.Prime] {r : ℝ}
    (hr : r ∈ (artinSchreierRoot κ p).support) : r < 0 := by
  rw [mem_support, artinSchreierRoot, CorankOne.coeff_tail] at hr
  obtain ⟨n, -, rfl⟩ := Set.mem_of_indicator_ne_zero hr
  rw [artinSchreierExpo, neg_lt_zero, inv_pos]
  exact pow_pos (Nat.cast_pos.2 hp.out.pos) _

/-- The exponents of the powers `τ^n`, `n ≥ 1`, are negative. -/
theorem neg_of_mem_support_pow_artinSchreierRoot [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : r ∈ (artinSchreierRoot κ p ^ n).support) : r < 0 := by
  induction n, hn using Nat.le_induction generalizing r with
  | base => exact neg_of_mem_support_artinSchreierRoot (by rwa [pow_one] at hr)
  | succ n hn ih =>
    rw [pow_succ] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_add.1 (support_mul_subset hr)
    exact add_neg (ih ha) (neg_of_mem_support_artinSchreierRoot hb)

/-- **Example 16.5.5 of Volume 10, the series `τ`.** `τ^p - τ = x^{-1}`, with `x^{-1} = t^{-1}`. -/
theorem pow_sub_artinSchreierRoot [hp : Fact p.Prime] [CharP κ p] :
    artinSchreierRoot κ p ^ p - artinSchreierRoot κ p = single (-1 : ℝ) 1 := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hq := artinSchreierExpo_strictMono (p := p)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hdec : ∀ N, artinSchreierRoot κ p ^ p - artinSchreierRoot κ p - single (-1 : ℝ) 1 =
      CorankOne.tail κ hq (N + 1) ^ p - single (artinSchreierExpo p N) 1 -
        CorankOne.tail κ hq (N + 1) := by
    intro N
    have h1 : artinSchreierRoot κ p = CorankOne.partialSum κ (artinSchreierExpo p) (N + 1) +
        CorankOne.tail κ hq (N + 1) :=
      sub_eq_iff_eq_add'.1 (CorankOne.tail_zero_sub_partialSum hq (N + 1))
    have hc : CorankOne.partialSum κ (artinSchreierExpo p) (N + 1) =
        CorankOne.partialSum κ (artinSchreierExpo p) N + single (artinSchreierExpo p N) 1 :=
      Finset.sum_range_succ _ _
    rw [h1, add_pow_char, partialSum_pow_artinSchreierExpo, hc]
    ring
  rw [← sub_eq_zero]
  ext r
  rw [HahnSeries.coeff_zero]
  rcases lt_or_ge r 0 with hr | hr
  · obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (-r)⁻¹ hp1
    have hrN : r < artinSchreierExpo p N := by
      have h : ((p : ℝ) ^ (N + 1))⁻¹ < -r := by
        rw [inv_lt_comm₀ (pow_pos (zero_lt_one.trans hp1) _) (neg_pos.2 hr)]
        exact hN.trans_le (pow_le_pow_right₀ hp1.le (Nat.le_succ N))
      rw [artinSchreierExpo]
      linarith
    rw [hdec N, HahnSeries.coeff_sub, HahnSeries.coeff_sub,
      coeff_eq_zero_of_lt_order (x := CorankOne.tail κ hq (N + 1) ^ p) (by
        rw [order_pow, CorankOne.order_tail, nsmul_eq_mul, mul_artinSchreierExpo_succ]
        exact hrN),
      coeff_single_of_ne hrN.ne,
      coeff_eq_zero_of_lt_order (x := CorankOne.tail κ hq (N + 1)) (by
        rw [CorankOne.order_tail]
        exact hrN.trans (hq (Nat.lt_succ_self N)))]
    simp
  · have h1 : (artinSchreierRoot κ p ^ p).coeff r = 0 := by
      by_contra h
      exact hr.not_gt (neg_of_mem_support_pow_artinSchreierRoot hp.out.one_lt.le h)
    have h2 : (artinSchreierRoot κ p).coeff r = 0 := by
      by_contra h
      exact hr.not_gt (neg_of_mem_support_artinSchreierRoot h)
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, h1, h2,
      coeff_single_of_ne (by linarith : (-1 : ℝ) < r).ne']
    simp

/-- `τ` has order `-1/p`. -/
theorem order_artinSchreierRoot [Fact p.Prime] :
    (artinSchreierRoot κ p).order = -(p : ℝ)⁻¹ := by
  rw [artinSchreierRoot, CorankOne.order_tail, artinSchreierExpo, zero_add, pow_one]

/-- `τ ≠ 0`. -/
theorem artinSchreierRoot_ne_zero [Fact p.Prime] : artinSchreierRoot κ p ≠ 0 :=
  CorankOne.tail_ne_zero _ 0

end Root

/- The `k`-algebra structure on `Ω` coming from `k → κ`, as in `Charts/Examples/CorankOne.lean`. -/
attribute [local instance 2000] HahnSeries.instAlgebra

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

variable {p : ℕ} {x U f : HahnSeries ℝ κ}

/-- `τ` has rational exponents and coefficients in `k`. -/
theorem mem_ratSeries_artinSchreierRoot [Fact p.Prime] :
    artinSchreierRoot κ p ∈ ratSeries k κ := fun r => by
  rw [artinSchreierRoot, CorankOne.coeff_tail]
  refine ⟨?_, fun h => ?_⟩
  · by_cases hr : r ∈ artinSchreierExpo p '' Set.Ici 0
    · rw [Set.indicator_of_mem hr, Pi.one_apply]
      exact one_mem _
    · rw [Set.indicator_of_notMem hr]
      exact zero_mem _
  · obtain ⟨n, -, rfl⟩ := Set.mem_of_indicator_ne_zero h
    exact ⟨-((p : ℚ) ^ (n + 1))⁻¹, by simp [artinSchreierExpo]⟩

/-- `|τ| > 1`, as `τ` has order `-1/p`. -/
theorem one_lt_absVal_artinSchreierRoot [hp : Fact p.Prime] :
    1 < absVal (artinSchreierRoot κ p) := by
  rw [absVal_of_ne_zero artinSchreierRoot_ne_zero, order_artinSchreierRoot, neg_neg,
    Real.one_lt_toNNReal, Real.one_lt_exp_iff]
  exact inv_pos.2 (Nat.cast_pos.2 hp.out.pos)

/-- Example 16.5.5 of Volume 10, step 1: `|U| = |x| |τ|` for `U = xτ + xf` with `|f| < 1`. -/
theorem absVal_eq_mul_artinSchreierExample [Fact p.Prime]
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal U = absVal x * absVal (artinSchreierRoot κ p) := by
  rw [hU, ← mul_add, map_mul, absVal.map_add_eq_of_lt_left
    ((absVal_lt_one_of_order_pos hf).trans one_lt_absVal_artinSchreierRoot)]

/-- Example 16.5.5 of Volume 10, step 1: `|U| = |x^{1 - 1/p}|` for `U = xτ + xf` with `|f| < 1`. -/
theorem absVal_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal U = absVal (single (1 - (p : ℝ)⁻¹) (1 : κ)) := by
  have hs0 : single (-(p : ℝ)⁻¹) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  have hτ : absVal (artinSchreierRoot κ p) = absVal (single (-(p : ℝ)⁻¹) (1 : κ)) := by
    rw [absVal_of_ne_zero artinSchreierRoot_ne_zero, absVal_of_ne_zero hs0,
      order_artinSchreierRoot, order_single one_ne_zero]
  rw [absVal_eq_mul_artinSchreierExample hU hf, hτ, ← map_mul, hx, single_mul_single, mul_one,
    sub_eq_add_neg]

/-- Example 16.5.5 of Volume 10, step 1: `|U| < 1`. -/
theorem absVal_lt_one_artinSchreierExample [hp : Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) : absVal U < 1 := by
  rw [absVal_artinSchreierExample hx hU hf]
  refine absVal_lt_one_of_order_pos ?_
  rw [order_single one_ne_zero, sub_pos]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

/-- Example 16.5.5 of Volume 10, step 1: `U` has rational exponents and coefficients in `k`. -/
theorem mem_ratSeries_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hfk : f ∈ ratSeries k κ) :
    U ∈ ratSeries k κ := by
  rw [hU]
  have hxk : x ∈ ratSeries k κ := hx ▸ x_mem_ratSeries
  exact add_mem (mul_mem hxk mem_ratSeries_artinSchreierRoot) (mul_mem hxk hfk)

/-- Example 16.5.5 of Volume 10, step 1: `τ` is algebraic over `l = k(x)`, a zero of `Y^p - Y - x^{-1}`. -/
theorem isAlgebraic_artinSchreierRoot [hp : Fact p.Prime] [CharP κ p] (hx : x = single 1 1) :
    IsAlgebraic (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x)
      (artinSchreierRoot κ p) := by
  set l := adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x
  have hxi : x⁻¹ ∈ l := inv_mem mem_adjoinOne_self
  refine ⟨X ^ p - (X + Polynomial.C (⟨x⁻¹, hxi⟩ : l)), (monic_X_pow_sub ?_).ne_zero, ?_⟩
  · rw [degree_X_add_C]
    exact_mod_cast hp.out.one_lt
  · rw [map_sub, map_add, aeval_X_pow, aeval_X, aeval_C, IntermediateField.algebraMap_apply,
      ← sub_sub, pow_sub_artinSchreierRoot, sub_eq_zero]
    show single (-1 : ℝ) (1 : κ) = x⁻¹
    rw [hx, HahnSeries.inv_single, inv_one]

/-- Example 16.5.5 of Volume 10, step 1: `U = xτ + xf` is transcendental over `l = k(x)` when `f` is, since `τ` is algebraic over `l` and `f = U/x - τ`. -/
theorem transcendental_artinSchreierExample [Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U := by
  intro hUa
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hxa : IsAlgebraic (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) x :=
    isAlgebraic_algebraMap (⟨x, mem_adjoinOne_self⟩ :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x)
  have hf : f = U * x⁻¹ - artinSchreierRoot κ p := by
    rw [hU, ← mul_add, mul_comm, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul,
      add_sub_cancel_left]
  refine hft ?_
  rw [hf]
  exact (hUa.mul (IsAlgebraic.inv_iff.2 hxa)).sub (isAlgebraic_artinSchreierRoot hx)

/-- Example 16.5.5 of Volume 10, step 1: `rr(l(U)) = rr(l)`, both `1`. -/
theorem ratRank_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hfk : f ∈ ratSeries k κ) :
    ratRank (adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U) =
      ratRank (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) := by
  have hS : ({x, U} : Set (HahnSeries ℝ κ)) ⊆ ratSeries k κ := Set.insert_subset_iff.2
    ⟨hx ▸ x_mem_ratSeries,
      Set.singleton_subset_iff.2 (mem_ratSeries_artinSchreierExample hx hU hfk)⟩
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hxo : x.order ≠ 0 := by
    rw [hx, order_single one_ne_zero]
    exact one_ne_zero
  refine le_antisymm ?_ (ratRank_mono (le_adjoinOne _ U))
  exact (ratRank_le_one_of_le_adjoin hS (adjoinOne_le_adjoin_rootExample x U)).trans
    (one_le_ratRank mem_adjoinOne_self hx0 hxo)

/-- Example 16.5.5 of Volume 10, step 1: `s(l(U)) = s(l)`, both `0`, as the residue field of `l(U)` is `k`. -/
theorem residueTrdeg_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hfk : f ∈ ratSeries k κ) :
    residueTrdeg (adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U) =
      residueTrdeg (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) := by
  have hS : ({x, U} : Set (HahnSeries ℝ κ)) ⊆ ratSeries k κ := Set.insert_subset_iff.2
    ⟨hx ▸ x_mem_ratSeries,
      Set.singleton_subset_iff.2 (mem_ratSeries_artinSchreierExample hx hU hfk)⟩
  rw [residueTrdeg_eq_zero_of_le_adjoin hS (adjoinOne_le_adjoin_rootExample x U),
    residueTrdeg_eq_zero_of_le_adjoin hS
      ((le_adjoinOne _ U).trans (adjoinOne_le_adjoin_rootExample x U))]

/-- **Example 16.5.5 of Volume 10, step 1, the state.** For `x = t`, `l = k(x)` and `U = xτ + xf` with `f` of positive order, rational exponents and coefficients in `k`, and transcendental over `l`, `(l, U)` is a state. -/
theorem isState_artinSchreierExample [Fact p.Prime] [CharP κ p] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) (hfk : f ∈ ratSeries k κ)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    IsState (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U where
  isFunctionFieldIn := by
    refine ⟨fg_adjoinOne IntermediateField.fg_bot x, x, mem_adjoinOne_self, ?_, ?_⟩
    · rw [hx]
      exact (Valuation.ne_zero_iff _).2 (single_ne_zero one_ne_zero)
    · rw [hx]
      exact absVal_x_lt_one.ne
  transcendental := transcendental_artinSchreierExample hx hU hft
  ratRank_eq := ratRank_artinSchreierExample hx hU hfk
  residueTrdeg_eq := residueTrdeg_artinSchreierExample hx hU hfk
  absVal_lt_or := Or.inl (absVal_lt_one_artinSchreierExample hx hU hf)

/-- Example 16.5.5 of Volume 10, step 1: `|U| ∉ |l^×|`, since `U` has order `1 - 1/p` and the elements of `l` have integer order. -/
theorem absVal_not_mem_valueSet_artinSchreierExample [hp : Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal U ∉ valueSet (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) := by
  rintro ⟨c, hc, hc0, hcU⟩
  have hs0 : single (1 - (p : ℝ)⁻¹) (1 : κ) ≠ 0 := single_ne_zero one_ne_zero
  rw [hx] at hc
  obtain ⟨n, hn⟩ := exists_order_eq_intCast_of_mem_adjoinOne hc hc0
  have h := order_eq_of_absVal_eq hc0 hs0 (hcU.trans (absVal_artinSchreierExample hx hU hf))
  rw [hn, order_single one_ne_zero] at h
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hi0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have h0 : (0 : ℝ) < n := by
    rw [h]
    linarith
  have h1 : (n : ℝ) < 1 := by
    rw [h]
    linarith
  have h0' : (0 : ℤ) < n := Int.cast_pos.1 h0
  have h1' : n < 1 := by exact_mod_cast h1
  omega

/-- **Example 16.5.5 of Volume 10, step 1, the distance.** `δ = dist(U, l)` is `|U| = |x|^{1 - 1/p}`, attained at `c_0 = 0`. -/
theorem distance_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U = absVal U := by
  have h := absVal_sub_eq_distance_of_not_mem_valueSet (c₀ := 0)
    (F := adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (U := U) (zero_mem _)
    (by rw [sub_zero]; exact absVal_not_mem_valueSet_artinSchreierExample hx hU hf)
  rw [sub_zero] at h
  exact h.symm

/-- Example 16.5.5 of Volume 10, step 1: `δ ∉ |l^×|`. -/
theorem distance_not_mem_valueSet_artinSchreierExample [Fact p.Prime] (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U ∉
      valueSet (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) := by
  rw [distance_artinSchreierExample hx hU hf]
  exact absVal_not_mem_valueSet_artinSchreierExample hx hU hf

section Krasner

variable [hp : Fact p.Prime] [CharP κ p]

/-- `τ^p - τ = x^{-1}` for `x = t`. -/
theorem pow_sub_artinSchreierRoot_eq_inv (hx : x = single 1 1) :
    artinSchreierRoot κ p ^ p - artinSchreierRoot κ p = x⁻¹ := by
  rw [pow_sub_artinSchreierRoot, hx, HahnSeries.inv_single, inv_one]

/-- Example 16.5.5 of Volume 10, step 2: the zeros of `ψ = Y^p - (x^{p-1} Y + x^{p-1})` in `Ω` are the `p` distinct elements `x(τ + n)` with `0 ≤ n < p`. -/
theorem roots_artinSchreierExample (hx : x = single 1 1) :
    (X ^ p - (Polynomial.C (x ^ (p - 1)) * X + Polynomial.C (x ^ (p - 1)))).roots =
      (Multiset.range p).map fun n : ℕ => x * (artinSchreierRoot κ p + n) := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hm : (X ^ p - (Polynomial.C (x ^ (p - 1)) * X + Polynomial.C (x ^ (p - 1)))).Monic :=
    monic_X_pow_sub (degree_linear_le.trans_lt (by exact_mod_cast hp.out.one_lt))
  have hnd : ((Multiset.range p).map fun n : ℕ => x * (artinSchreierRoot κ p + n)).Nodup := by
    refine Multiset.Nodup.map_on (fun m hm' n hn' h => ?_) (Multiset.nodup_range p)
    have h' : ((m : ℕ) : HahnSeries ℝ κ) = n := add_left_cancel (mul_left_cancel₀ hx0 h)
    exact ((CharP.natCast_eq_natCast (R := HahnSeries ℝ κ) (p := p)).1 h').eq_of_lt_of_lt
      (Multiset.mem_range.1 hm') (Multiset.mem_range.1 hn')
  symm
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset hnd).2 fun z hz => ?_) ?_
  · obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hz
    rw [mem_roots hm.ne_zero, IsRoot.def, eval_sub, eval_pow, eval_X, eval_add, eval_mul, eval_C,
      eval_X, ← sub_sub]
    exact eval_root_artinSchreierExample hx0 (pow_sub_artinSchreierRoot_eq_inv hx)
      (natCast_pow_char p n)
  · rw [Multiset.card_map, Multiset.card_range]
    exact (card_roots' _).trans ((natDegree_sub_le _ _).trans
      (max_le (natDegree_X_pow_le p) (natDegree_linear_le.trans hp.out.one_lt.le)))

omit [CharP κ p] in
/-- Example 16.5.5 of Volume 10, step 2: `|x| < |U| = δ`, as `|τ| > 1`. -/
theorem absVal_x_lt_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) : absVal x < absVal U := by
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  rw [absVal_eq_mul_artinSchreierExample hU hf]
  exact lt_mul_of_one_lt_right ((Valuation.pos_iff _).2 hx0) one_lt_absVal_artinSchreierRoot

open scoped Classical in
/-- **Example 16.5.5 of Volume 10, step 2, the potential.** All `p` zeros `x(τ + n)` of `ψ = Y^p - x^{p-1} Y - x^{p-1}` lie in the disc `B_l(U)`, since `|U - x(τ + n)| = |x(f - n)| ≤ |x| < δ`; so `pot(l, U, ψ) = p`. -/
theorem pot_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    pot (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
      (X ^ p - (Polynomial.C ⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩ * X +
        Polynomial.C ⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩)) = p := by
  have hδ := distance_artinSchreierExample (k := k) hx hU hf
  have hxU := absVal_x_lt_artinSchreierExample hx hU hf
  have hmap : (X ^ p - (Polynomial.C (⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩ :
      adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) * X +
        Polynomial.C (⟨x ^ (p - 1), pow_mem mem_adjoinOne_self _⟩ :
          adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x))).map
      (algebraMap (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x)
        (HahnSeries ℝ κ)) =
      X ^ p - (Polynomial.C (x ^ (p - 1)) * X + Polynomial.C (x ^ (p - 1))) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hall : ∀ z ∈ (Multiset.range p).map fun n : ℕ => x * (artinSchreierRoot κ p + n),
      z ∈ disc (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U := by
    intro z hz c hc
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.1 hz
    refine lt_of_le_of_lt ?_ (hxU.trans_le (by rw [← hδ]; exact distance_le hc))
    rw [sub_mul_add_eq_mul_sub hU, map_mul]
    refine mul_le_of_le_one_right zero_le ((absVal.map_sub _ _).trans
      (max_le (absVal_lt_one_of_order_pos hf).le ?_))
    rw [← map_natCast HahnSeries.C n]
    exact absVal_C_le_one _
  rw [pot, hmap, roots_artinSchreierExample hx, Multiset.filter_eq_self.2 hall, Multiset.card_map,
    Multiset.card_range]

/-- Example 16.5.5 of Volume 10, step 3: `U^p - x^{p-1} = x^p (τ + f^p)` has absolute value `|x|^p |τ|`, less than `δ^p = |x|^p |τ|^p`. -/
theorem absVal_pow_sub_lt_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    absVal (U ^ p - x ^ (p - 1)) < absVal U ^ p := by
  have : CharP (HahnSeries ℝ κ) p :=
    charP_of_injective_algebraMap (algebraMap κ (HahnSeries ℝ κ)).injective p
  have hx0 : x ≠ 0 := by
    rw [hx]
    exact single_ne_zero one_ne_zero
  have hτ1 := one_lt_absVal_artinSchreierRoot (κ := κ) (p := p)
  have hfp : absVal (f ^ p) < absVal (artinSchreierRoot κ p) := by
    rw [map_pow]
    exact (pow_lt_one₀ zero_le (absVal_lt_one_of_order_pos hf) hp.out.ne_zero).trans hτ1
  rw [pow_artinSchreierExample hx0 (pow_sub_artinSchreierRoot_eq_inv hx) hU, add_assoc,
    add_sub_cancel_left, ← mul_add, map_mul, absVal.map_add_eq_of_lt_left hfp,
    absVal_eq_mul_artinSchreierExample hU hf, mul_pow, map_pow]
  exact mul_lt_mul_of_pos_left (lt_self_pow₀ hτ1 hp.out.one_lt)
    (pow_pos ((Valuation.pos_iff _).2 hx0) p)

/-- **Example 16.5.5 of Volume 10, step 3, the approximant.** `(x^{p-1}, 1)` is a minimal power approximation of `U` over `l(x^{p-1}) = l` at radius `δ`: `|U^p - x^{p-1}| < δ^p`, and there is no level `0` approximant since `δ` is the distance. -/
theorem isMinimalPowerApproximation_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    IsMinimalPowerApproximation p
      (adjoinOne (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) (x ^ (p - 1))) U
      (distance (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U)
      (x ^ (p - 1)) 1 := by
  set l := adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x
  have ha : x ^ (p - 1) ∈ l := pow_mem mem_adjoinOne_self _
  have hδ := distance_artinSchreierExample (k := k) hx hU hf
  refine ⟨?_, ⟨mem_adjoinOne_self, ?_⟩, ?_⟩
  · rw [hδ]
    exact lt_of_le_of_lt zero_le (absVal_x_lt_artinSchreierExample hx hU hf)
  · rw [pow_one, hδ]
    exact absVal_pow_sub_lt_artinSchreierExample hx hU hf
  · rintro i hi c ⟨hc, hlt⟩
    obtain rfl : i = 0 := by omega
    rw [pow_zero, pow_one, pow_one] at hlt
    exact (distance_le (adjoinOne_le le_rfl ha hc)).not_gt hlt

/-- **Example 16.5.5 of Volume 10, step 3, the Krasner pair.** `(x^{p-1}, 1)` is a Krasner pair of `(l, U)`, with minimal polynomial `Y - x^{p-1}`. -/
theorem isKrasnerPair_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) (hfk : f ∈ ratSeries k κ)
    (hft : Transcendental (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) f) :
    IsKrasnerPair p (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U
      (x ^ (p - 1)) 1 := by
  set l := adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x
  have ha : x ^ (p - 1) ∈ l := pow_mem mem_adjoinOne_self _
  have hM := isMinimalPowerApproximation_artinSchreierExample (k := k) hx hU hf
  have hmin : minpoly l (x ^ (p - 1)) = X - Polynomial.C ⟨x ^ (p - 1), ha⟩ :=
    minpoly.eq_X_sub_C (HahnSeries ℝ κ) (⟨x ^ (p - 1), ha⟩ : l)
  refine ⟨isState_artinSchreierExample hx hU hf hfk hft, hM.1,
    isSeparable_algebraMap (⟨x ^ (p - 1), ha⟩ : l), ?_, ?_, hM,
    fun τ' _ _ => le_adjoinOne _ τ' (le_henselizationIn l ha)⟩
  · rw [(minpoly.natDegree_eq_one_iff (A := henselizationIn l) (x := x ^ (p - 1))).2
        ⟨⟨x ^ (p - 1), le_henselizationIn l ha⟩, rfl⟩,
      (minpoly.natDegree_eq_one_iff (A := l) (x := x ^ (p - 1))).2 ⟨⟨x ^ (p - 1), ha⟩, rfl⟩]
  · rw [hmin, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine ⟨pow_pos hM.1 _, X_sub_C_ne_zero _, root_X_sub_C.2 rfl, ?_, fun a' ha' hne => ?_⟩
    · rw [derivative_X_sub_C, eval_one]
      exact one_ne_zero
    · rw [roots_X_sub_C, Multiset.mem_singleton] at ha'
      exact (hne ha').elim

omit [CharP κ p] in
/-- **Example 16.5.5 of Volume 10, step 3, the case.** The Krasner pair `(x^{p-1}, 1)` is in case W-out, with `c_0 = 0`: `|U| ∉ |l(x^{p-1})^×| = |l^×|`. -/
theorem isCaseWOut_artinSchreierExample (hx : x = single 1 1)
    (hU : U = x * artinSchreierRoot κ p + x * f) (hf : 0 < f.order) :
    IsCaseWOut (adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x) U (x ^ (p - 1)) 1 := by
  set l := adjoinOne (⊥ : IntermediateField k (HahnSeries ℝ κ)) x
  have ha : x ^ (p - 1) ∈ l := pow_mem mem_adjoinOne_self _
  refine ⟨le_rfl, 0, zero_mem _, ?_⟩
  rw [sub_zero, le_antisymm (adjoinOne_le (le_refl l) ha) (le_adjoinOne l (x ^ (p - 1)))]
  exact absVal_not_mem_valueSet_artinSchreierExample hx hU hf

end Krasner

end Singularity.Monomialization

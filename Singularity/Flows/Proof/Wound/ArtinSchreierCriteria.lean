/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Wound.ArtinSchreierDisc

/-!
# Coefficient criteria for `Z^p - Z = b` over a valued field

Part of item R-W of the plan for Statement F (issue #1434), toward
`Singularity.Model.ArtinSchreierUniversal`. Let `P` be a field of characteristic `p` with an
absolute value `w : P → ℝ≥0`. This file gives two criteria on the coefficients of `b` for the
equation `Z^p - Z = b` to have a solution with `|Z_m| r^m → 0`, and the reduction of a bounded
series `F` to `g^p - g + G` with small coefficients of `G` at the multiples of `p`.

## Main results

* `Singularity.Polydisc.exists_pow_sub_eq_of_valuation_lt_one`: over an algebraically closed
  field, a solution exists when `|b_n| r^n → 0` and `|b_n| r^n < 1` for every `n ≥ 1`.
* `Singularity.Polydisc.not_exists_pow_sub_eq_of_one_le`: no solution exists when `D = |b_1| r` is
  at least `1` and `|b_(p^i)| r^(p^i) < D^(p^i)` for every `i ≥ 1`.
* `Singularity.Polydisc.exists_pow_sub_reduction_step`,
  `Singularity.Polydisc.exists_pow_sub_reduction` and
  `Singularity.Polydisc.exists_pow_sub_reduction_of_isUnitBounded`: for `1 < B` and a bounded `F`
  without constant term, `F = g^p - g + G` with `g`, `G` bounded and `|G_(pn)| ≤ B`.

## Proof

The first criterion is the one of `Proof/Wound/ArtinSchreierDisc.lean` for normed fields, read for
the norm `‖x‖ = w x`.

For the second, the coefficient of `Z^p` at `T^n` is `Z_(n/p)^p` when `p ∣ n` and `0` otherwise.
So `Z_1 = -b_1` and `Z_(p^(i+1)) = Z_(p^i)^p - b_(p^(i+1))`. By induction
`|Z_(p^i)| r^(p^i) = D^(p^i)`: the term `Z_(p^i)^p` has this size at `T^(p^(i+1))` and the term
`b_(p^(i+1))` is smaller. These terms are at least `1`, so they do not tend to `0`.

For the reduction, if the coefficients of `F` at the multiples of `p` are at most `b^p`, let `g`
have the coefficients `g_n = F_(pn)^(1/p)`. Then `g^p` is the part of `F` at the multiples of `p`,
so `F - (g^p - g)` has the coefficient `g_(pn)` at `T^(pn)`, of size at most `b`. Starting from a
bound `B^(p^k)` for the coefficients of `F`, `k` such rounds reach the bound `B`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open Filter Topology NNReal

namespace Singularity

namespace Polydisc

section Criteria

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {p : ℕ} [hp : Fact p.Prime] [CharP P p]

/-- Over an algebraically closed field, if `|b_n| r^n → 0` and `|b_n| r^n < 1` for every `n ≥ 1`,
then `Z^p - Z = b` has a solution with `|Z_m| r^m → 0`. -/
theorem exists_pow_sub_eq_of_valuation_lt_one [IsAlgClosed P] {b : PowerSeries P} {r : ℝ≥0}
    (hb : Tendsto (fun n => w (PowerSeries.coeff n b) * r ^ n) atTop (𝓝 0))
    (hlt : ∀ n, n ≠ 0 → w (PowerSeries.coeff n b) * r ^ n < 1) :
    ∃ Z : PowerSeries P, Z ^ p - Z = b ∧
      Tendsto (fun n => w (PowerSeries.coeff n Z) * r ^ n) atTop (𝓝 0) := by
  let v : AbsoluteValue P ℝ :=
    { toFun := fun x => w x
      map_mul' := fun x y => by simp
      nonneg' := fun x => (w x).2
      eq_zero' := fun x => by simp
      add_le' := fun x y => by
        have h := w.map_add x y
        calc (w (x + y) : ℝ) ≤ max (w x : ℝ) (w y) := by exact_mod_cast h
          _ ≤ w x + w y := max_le_add_of_nonneg (w x).2 (w y).2 }
  let : NormedField P := v.toNormedField
  have hnorm : ∀ x : P, ‖x‖ = (w x : ℝ) := fun _ => rfl
  have : IsUltrametricDist P :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
      rw [hnorm, hnorm, hnorm, ← NNReal.coe_max, NNReal.coe_le_coe]
      exact w.map_add x y
  have hcoe : ∀ (f : PowerSeries P) (n : ℕ),
      ‖PowerSeries.coeff n f‖ * (r : ℝ) ^ n = ((w (PowerSeries.coeff n f) * r ^ n : ℝ≥0) : ℝ) :=
    fun f n => by rw [hnorm, NNReal.coe_mul, NNReal.coe_pow]
  obtain ⟨Z, hZ, hZt⟩ := LineFlows.exists_pow_sub_eq_of_lt_one (p := p) r.coe_nonneg (F := b)
    (by
      rw [← NNReal.coe_zero]
      exact (NNReal.tendsto_coe.2 hb).congr fun n => (hcoe b n).symm)
    (fun n hn => by
      rw [hcoe]
      exact_mod_cast hlt n hn)
  refine ⟨Z, hZ, NNReal.tendsto_coe.1 ?_⟩
  rw [NNReal.coe_zero]
  exact hZt.congr (hcoe Z)

/-- If `D = |b_1| r ≥ 1` and `|b_(p^i)| r^(p^i) < D^(p^i)` for every `i ≥ 1`, then `Z^p - Z = b`
has no solution with `|Z_m| r^m → 0`. -/
theorem not_exists_pow_sub_eq_of_one_le {b : PowerSeries P} {r : ℝ≥0}
    (hD : 1 ≤ w (PowerSeries.coeff 1 b) * r)
    (hdom : ∀ i, 0 < i → w (PowerSeries.coeff (p ^ i) b) * r ^ p ^ i <
      (w (PowerSeries.coeff 1 b) * r) ^ p ^ i) :
    ¬ ∃ Z : PowerSeries P, Z ^ p - Z = b ∧
      Tendsto (fun n => w (PowerSeries.coeff n Z) * r ^ n) atTop (𝓝 0) := by
  rintro ⟨Z, hZ, hZt⟩
  have hp0 := hp.out.ne_zero
  have hb : ∀ n, PowerSeries.coeff n b = PowerSeries.coeff n (Z ^ p) - PowerSeries.coeff n Z :=
    fun n => by rw [← hZ, map_sub]
  have hterm : ∀ i, w (PowerSeries.coeff (p ^ i) Z) * r ^ p ^ i =
      (w (PowerSeries.coeff 1 b) * r) ^ p ^ i := by
    intro i
    induction i with
    | zero =>
      have h1 : PowerSeries.coeff 1 (Z ^ p) = 0 := by
        rw [← PowerSeries.map_frobenius_expand p hp0, PowerSeries.coeff_map,
          PowerSeries.coeff_expand_of_not_dvd p hp0 Z hp.out.not_dvd_one, map_zero]
      rw [pow_zero, pow_one, pow_one, hb 1, h1, zero_sub, Valuation.map_neg]
    | succ i ih =>
      have hlt := hdom (i + 1) i.succ_pos
      rw [pow_succ'] at hlt ⊢
      have hZp : PowerSeries.coeff (p * p ^ i) (Z ^ p) = PowerSeries.coeff (p ^ i) Z ^ p := by
        rw [← PowerSeries.map_frobenius_expand p hp0, PowerSeries.coeff_map,
          PowerSeries.coeff_expand_mul, frobenius_def]
      have hA : w (PowerSeries.coeff (p ^ i) Z ^ p) * r ^ (p * p ^ i) =
          (w (PowerSeries.coeff 1 b) * r) ^ (p * p ^ i) := by
        rw [map_pow, mul_comm p, pow_mul, pow_mul, ← mul_pow, ih]
      have hZe : PowerSeries.coeff (p * p ^ i) Z =
          PowerSeries.coeff (p ^ i) Z ^ p - PowerSeries.coeff (p * p ^ i) b := by
        rw [hb, hZp, sub_sub_cancel]
      rw [hZe, w.map_sub_eq_of_lt_left (lt_of_mul_lt_mul_right (hlt.trans_eq hA.symm) zero_le),
        hA]
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hZt).2 1 one_pos)
  have h := hN (p ^ N) (Nat.lt_pow_self (n := N) hp.out.one_lt).le
  rw [hterm] at h
  exact absurd h (not_lt.2 (one_le_pow₀ hD))

variable [PerfectRing P p]

/-- One round of the reduction. Let `F` have no constant term and coefficients at most `b^p` at
the multiples of `p`. The series `g` with `g_n = F_(pn)^(1/p)` has no constant term and
coefficients at most `b`, the coefficients of `g^p` are at most those of `F`, and
`F - (g^p - g)` has the coefficient `g_(pn)` at `T^(pn)`. -/
theorem exists_pow_sub_reduction_step {F : PowerSeries P} (hF0 : PowerSeries.constantCoeff F = 0)
    {b : ℝ≥0} (hb : ∀ n, w (PowerSeries.coeff (p * n) F) ≤ b ^ p) :
    ∃ g : PowerSeries P, PowerSeries.constantCoeff g = 0 ∧ (∀ n, w (PowerSeries.coeff n g) ≤ b) ∧
      (∀ n, w (PowerSeries.coeff n (g ^ p)) ≤ w (PowerSeries.coeff n F)) ∧
      ∀ n, PowerSeries.coeff (p * n) (F - (g ^ p - g)) = PowerSeries.coeff (p * n) g := by
  have hp0 := hp.out.ne_zero
  set g := PowerSeries.mk fun n => (frobeniusEquiv P p).symm (PowerSeries.coeff (p * n) F)
    with hg
  have hgp : ∀ n, PowerSeries.coeff n g ^ p = PowerSeries.coeff (p * n) F := fun n => by
    rw [hg, PowerSeries.coeff_mk, ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]
  have hpow : ∀ n, PowerSeries.coeff (p * n) (g ^ p) = PowerSeries.coeff (p * n) F := fun n => by
    rw [← PowerSeries.map_frobenius_expand p hp0, PowerSeries.coeff_map,
      PowerSeries.coeff_expand_mul, frobenius_def, hgp]
  refine ⟨g, ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, PowerSeries.coeff_mk, mul_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0, map_zero]
  · refine le_of_pow_le_pow_left₀ hp0 zero_le ?_
    rw [← map_pow, hgp]
    exact hb n
  · by_cases hn : p ∣ n
    · obtain ⟨d, rfl⟩ := hn
      rw [hpow]
    · rw [← PowerSeries.map_frobenius_expand p hp0, PowerSeries.coeff_map,
        PowerSeries.coeff_expand_of_not_dvd p hp0 g hn, map_zero, map_zero]
      exact zero_le
  · rw [map_sub, map_sub, hpow, sub_sub_cancel]

/-- The reduction in `k` rounds. Let `F` be bounded without constant term, with coefficients at
most `B^(p^k)` at the multiples of `p`. Then `F = g^p - g + G` with `g` and `G` bounded without
constant term, and the coefficients of `G` at the multiples of `p` are at most `B`. -/
theorem exists_pow_sub_reduction {B : ℝ≥0} (k : ℕ) : ∀ F : PowerSeries P,
    PowerSeries.constantCoeff F = 0 → (∃ C, ∀ n, w (PowerSeries.coeff n F) ≤ C) →
    (∀ n, w (PowerSeries.coeff (p * n) F) ≤ B ^ p ^ k) →
    ∃ g G : PowerSeries P, F = g ^ p - g + G ∧ PowerSeries.constantCoeff g = 0 ∧
      PowerSeries.constantCoeff G = 0 ∧ (∃ C, ∀ n, w (PowerSeries.coeff n g) ≤ C) ∧
      (∃ C, ∀ n, w (PowerSeries.coeff n G) ≤ C) ∧ ∀ n, w (PowerSeries.coeff (p * n) G) ≤ B := by
  have : CharP (PowerSeries P) p := charP_of_injective_ringHom PowerSeries.C_injective p
  induction k with
  | zero =>
    intro F hF0 hF hFp
    refine ⟨0, F, ?_, map_zero _, hF0, ⟨0, fun n => by simp⟩, hF, fun n => ?_⟩
    · rw [zero_pow hp.out.ne_zero, sub_zero, zero_add]
    · simpa using hFp n
  | succ k ih =>
    rintro F hF0 ⟨C, hC⟩ hFp
    obtain ⟨g, hg0, hgb, hgp, hgm⟩ := exists_pow_sub_reduction_step (w := w) hF0
      (b := B ^ p ^ k) fun n => by
        rw [← pow_mul, ← pow_succ]
        exact hFp n
    have hF'b : ∀ n, w (PowerSeries.coeff n (F - (g ^ p - g))) ≤ max C (B ^ p ^ k) :=
      fun n => by
        rw [map_sub (PowerSeries.coeff n), map_sub (PowerSeries.coeff n)]
        exact (w.map_sub _ _).trans (max_le (le_max_of_le_left (hC n))
          ((w.map_sub _ _).trans (max_le (le_max_of_le_left ((hgp n).trans (hC n)))
            (le_max_of_le_right (hgb n)))))
    obtain ⟨g', G, hFG, hg'0, hG0, ⟨C', hC'⟩, hGb, hGp⟩ := ih (F - (g ^ p - g))
      (by simp [hF0, hg0, zero_pow hp.out.ne_zero]) ⟨_, hF'b⟩
      fun n => by
        rw [hgm]
        exact hgb _
    refine ⟨g + g', G, ?_, by rw [map_add, hg0, hg'0, add_zero], hG0,
      ⟨max (B ^ p ^ k) C', fun n => ?_⟩, hGb, hGp⟩
    · rw [add_pow_char]
      linear_combination hFG
    · rw [map_add]
      exact (w.map_add _ _).trans (max_le_max (hgb n) (hC' n))

/-- **Finite reduction.** For `1 < B` and a bounded `F` without constant term, `F = g^p - g + G`
with `g` and `G` bounded without constant term and `|G_(pn)| ≤ B` for every `n`. -/
theorem exists_pow_sub_reduction_of_isUnitBounded {B : ℝ≥0} (hB : 1 < B) {F : PowerSeries P}
    (hF0 : PowerSeries.constantCoeff F = 0) (hF : IsUnitBounded w F) :
    ∃ g G : PowerSeries P, F = g ^ p - g + G ∧ PowerSeries.constantCoeff g = 0 ∧
      PowerSeries.constantCoeff G = 0 ∧ IsUnitBounded w g ∧ IsUnitBounded w G ∧
      ∀ n, w (PowerSeries.coeff (p * n) G) ≤ B := by
  have hbd : ∀ {f : PowerSeries P} {C : ℝ≥0}, (∀ n, w (PowerSeries.coeff n f) ≤ C) →
      IsUnitBounded w f := fun {f C} h => isUnitBounded_of_le (C := C) fun u => by
    have := h (u ())
    rwa [PowerSeries.coeff_def (s := u) rfl] at this
  obtain ⟨C, hC⟩ := hF.exists_le
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hB
  obtain ⟨g, G, hFG, hg0, hG0, ⟨Cg, hg⟩, ⟨CG, hG⟩, hGp⟩ := exists_pow_sub_reduction (w := w) k F
    hF0 ⟨C, fun n => hC (Finsupp.single () n)⟩ fun n => (hC (Finsupp.single () (p * n))).trans
      (hk.le.trans (pow_le_pow_right₀ hB.le (Nat.lt_pow_self (n := k) hp.out.one_lt).le))
  exact ⟨g, G, hFG, hg0, hG0, hbd hg, hbd hG, hGp⟩

end Criteria

end Polydisc

end Singularity

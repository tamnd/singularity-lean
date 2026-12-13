/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.KeyChainDigits

/-!
# Recursive dominance along a key chain

Item LC-lim-1 of the proof of Statement C. A polynomial `P` is dominated along a chain `Q_0, …, Q_n` from level `i` down when `|P(x)|` is the truncated value of `P` along `Q_i`, and each digit of `P` along `Q_i` is dominated from level `i - 1` down. Along `Q_0` only the first condition is asked. The index is clamped at `n`, as in `chainConstants`. In a key chain, every polynomial with coefficients in `L` of degree below `deg Q_{i+1}` is dominated from level `i` down.

## Main results

* `Charts.ChainDom`: recursive dominance along a chain.
* `Charts.natDegree_qAdicDigit_lt` and `Charts.coeff_qAdicDigit_mem`: a digit along a monic `Q` of positive degree has degree below `deg Q`, and it has coefficients in `L` when `P` and `Q` have.
* `Charts.IsKeyChain.chainDom_of_absVal_eq`: in a key chain, a polynomial with coefficients in `L` whose value is its truncated value along `Q_i` is dominated from level `i` down.
* `Charts.IsKeyChain.chainDom`: in a key chain, a polynomial with coefficients in `L` of degree below `deg Q_{i+1}` is dominated from level `i` down.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- `P` is dominated along `Q` from level `i` down: `|P(x)|` is the truncated value of `P` along `Q_i`, and every digit of `P` along `Q_i` is dominated from level `i - 1` down. Along `Q_0` only the value is asked. The index is clamped at `n`, as in `chainConstants`. -/
def ChainDom (x : HahnSeries ℝ κ) {n : ℕ} (Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)) :
    ℕ → Polynomial (HahnSeries ℝ κ) → Prop
  | 0, P => absVal (P.eval x) = qAdicAbs x (Q 0) P
  | i + 1, P =>
    absVal (P.eval x) = qAdicAbs x (Q ⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩) P ∧
      ∀ t, ChainDom x Q i
        (qAdicDigit (Q ⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩) P t)

section Digits

/-- A digit along a monic `Q` of positive degree has degree below `deg Q`. -/
theorem natDegree_qAdicDigit_lt {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (hQ1 : 0 < Q.natDegree) (P : Polynomial (HahnSeries ℝ κ)) (t : ℕ) :
    (qAdicDigit Q P t).natDegree < Q.natDegree := by
  by_cases h0 : qAdicDigit Q P t = 0
  · rw [h0, natDegree_zero]
    exact hQ1
  · exact natDegree_lt_natDegree h0 (degree_modByMonic_lt _ hQ)

variable {L : IntermediateField k (HahnSeries ℝ κ)}

/-- A digit of a polynomial with coefficients in `L` along a monic polynomial with coefficients in `L` has coefficients in `L`. -/
theorem coeff_qAdicDigit_mem {Q P : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (hQL : ∀ j, Q.coeff j ∈ L) (hPL : ∀ j, P.coeff j ∈ L) (t j : ℕ) :
    (qAdicDigit Q P t).coeff j ∈ L := by
  obtain ⟨a, rfl⟩ := (mem_lifts _).1 (lifts_algebraMap_of_coeff_mem hQL)
  obtain ⟨b, rfl⟩ := (mem_lifts _).1 (lifts_algebraMap_of_coeff_mem hPL)
  have ha : a.Monic := monic_of_injective (algebraMap L _).injective hQ
  rw [qAdicDigit, ← Polynomial.map_pow, ← map_divByMonic _ (ha.pow t), ← map_modByMonic _ ha,
    coeff_map]
  exact (((b /ₘ a ^ t) %ₘ a).coeff j).2

end Digits

namespace IsKeyChain

variable {L : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ} {n : ℕ}
  {Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)}

/-- In a key chain, a polynomial with coefficients in `L` whose value at `x` is its truncated value along `Q_i` is dominated from level `i` down. Its digits along `Q_i` have degree below `deg Q_i`, so dominance at the link `Q_{i-1}, Q_i` applies to them. -/
theorem chainDom_of_absVal_eq (hQ : IsKeyChain L x n Q) (i : ℕ) (hi : i ≤ n)
    {P : Polynomial (HahnSeries ℝ κ)} (hP : ∀ j, P.coeff j ∈ L)
    (hdom : absVal (P.eval x) = qAdicAbs x (Q ⟨i, Nat.lt_succ_of_le hi⟩) P) :
    ChainDom x Q i P := by
  induction i generalizing P with
  | zero =>
    rw [ChainDom]
    exact hdom
  | succ i ih =>
    have hm : (⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (n + 1)) =
        ⟨i + 1, Nat.lt_succ_of_le hi⟩ := Fin.ext (min_eq_left hi)
    rw [ChainDom]
    refine ⟨by rw [hm]; exact hdom, fun t => ?_⟩
    rw [hm]
    set I : Fin n := ⟨i, hi⟩
    have hsucc : I.succ = ⟨i + 1, Nat.lt_succ_of_le hi⟩ := rfl
    have hcast : I.castSucc = ⟨i, Nat.lt_succ_of_le (Nat.le_of_succ_le hi)⟩ := rfl
    have hD : ∀ j, (qAdicDigit (Q ⟨i + 1, Nat.lt_succ_of_le hi⟩) P t).coeff j ∈ L :=
      coeff_qAdicDigit_mem (hQ.monic _) (hQ.coeff_mem _) hP t
    refine ih (Nat.le_of_succ_le hi) hD ?_
    rw [← hcast]
    refine hQ.absVal_eval_eq I _ hD ?_
    rw [hsucc]
    exact natDegree_qAdicDigit_lt (hQ.monic _) (hQ.natDegree_pos _) P t

/-- In a key chain, a polynomial with coefficients in `L` of degree below `deg Q_{i+1}` is dominated from level `i` down. -/
theorem chainDom (hQ : IsKeyChain L x n Q) (i : Fin n) {P : Polynomial (HahnSeries ℝ κ)}
    (hP : ∀ j, P.coeff j ∈ L) (hdeg : P.natDegree < (Q i.succ).natDegree) :
    ChainDom x Q i P :=
  hQ.chainDom_of_absVal_eq i i.is_lt.le hP (hQ.absVal_eval_eq i P hP hdeg)

end IsKeyChain

end Singularity.Charts

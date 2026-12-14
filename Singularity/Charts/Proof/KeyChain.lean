/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.LevelChart

/-!
# Key chains in `HahnSeries` terms

Item LC4a of the proof of Statement C. The `Q`-adic expansion of a polynomial `P` along a monic `Q` of positive degree, its truncated value at `x`, the constants of the full expansion along a chain `Q_i, …, Q_0`, and MacLane chains of key polynomials of `x` over `L`, all stated with `HahnSeries` and `absVal`.

## Main results

* `Charts.qAdicDigit` and `Charts.sum_qAdicDigit`: the digits of the `Q`-adic expansion, which recover `P`.
* `Charts.qAdicAbs`: the truncated value `max_j |digit_j(x)| |Q(x)|^j`.
* `Charts.chainConstants`: the constants of the full expansion along a chain.
* `Charts.IsKeyChain`: a MacLane chain of key polynomials of `x` over `L`.
* `Charts.IsKeyLink`: one step of a key chain, with `IsKeyChain.isKeyLink`.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- Digit `j` of the `Q`-adic expansion of `P`: `(P /ₘ Q^j) %ₘ Q`. For monic `Q`, `P = Σ_j digit_j Q^j` with `deg digit_j < deg Q`. -/
noncomputable def qAdicDigit (Q P : Polynomial (HahnSeries ℝ κ)) (j : ℕ) :
    Polynomial (HahnSeries ℝ κ) :=
  (P /ₘ Q ^ j) %ₘ Q

/-- The truncated value of `P` at `x` along `Q`: `max_j |digit_j(x)| |Q(x)|^j`. -/
noncomputable def qAdicAbs (x : HahnSeries ℝ κ) (Q P : Polynomial (HahnSeries ℝ κ)) : ℝ≥0 :=
  (Finset.range (P.natDegree + 1)).sup fun j =>
    absVal ((qAdicDigit Q P j).eval x) * absVal (Q.eval x) ^ j

/-- Dividing by `Q^{j+1}` is dividing by `Q^j` and then by `Q`. -/
theorem divByMonic_pow_succ {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (P : Polynomial (HahnSeries ℝ κ)) (j : ℕ) : P /ₘ Q ^ (j + 1) = (P /ₘ Q ^ j) /ₘ Q := by
  have h1 := modByMonic_add_div P (Q ^ j)
  have h2 := modByMonic_add_div (P /ₘ Q ^ j) Q
  refine (div_modByMonic_unique ((P /ₘ Q ^ j) /ₘ Q) (P %ₘ Q ^ j + Q ^ j * ((P /ₘ Q ^ j) %ₘ Q))
    (hQ.pow (j + 1)) ⟨by linear_combination h1 + Q ^ j * h2, ?_⟩).1
  have hj : (Q ^ j).degree ≠ ⊥ := fun h => (hQ.pow j).ne_zero (degree_eq_bot.1 h)
  rw [pow_succ, degree_mul]
  refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · exact (degree_modByMonic_lt _ (hQ.pow j)).trans_le
      (le_add_of_nonneg_right (zero_le_degree_iff.2 hQ.ne_zero))
  · rw [degree_mul]
    exact WithBot.add_lt_add_left hj (degree_modByMonic_lt _ hQ)

/-- The first `m` digits of the `Q`-adic expansion and the quotient by `Q^m` recover `P`. -/
theorem sum_qAdicDigit_add {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (P : Polynomial (HahnSeries ℝ κ)) (m : ℕ) :
    P = ∑ j ∈ Finset.range m, qAdicDigit Q P j * Q ^ j + Q ^ m * (P /ₘ Q ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 := modByMonic_add_div (P /ₘ Q ^ m) Q
    have hd : qAdicDigit Q P m = (P /ₘ Q ^ m) %ₘ Q := rfl
    rw [Finset.sum_range_succ, divByMonic_pow_succ hQ]
    linear_combination ih - Q ^ m * h2 - Q ^ m * hd

/-- The `Q`-adic expansion recovers `P`. -/
theorem sum_qAdicDigit {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic) (hQ1 : 0 < Q.natDegree)
    (P : Polynomial (HahnSeries ℝ κ)) :
    P = ∑ j ∈ Finset.range (P.natDegree + 1), qAdicDigit Q P j * Q ^ j := by
  have h0 : P /ₘ Q ^ (P.natDegree + 1) = 0 := by
    refine (divByMonic_eq_zero_iff (hQ.pow _)).2 (degree_lt_degree ?_)
    rw [hQ.natDegree_pow]
    nlinarith
  have h := sum_qAdicDigit_add hQ P (P.natDegree + 1)
  rwa [h0, mul_zero, add_zero] at h

open Classical in
/-- The constants of the full expansion of `P` along `Q_i, Q_{i-1}, …, Q_0`: expand along `Q_i`, expand each digit along `Q_{i-1}`, and so on. Along `Q_0 = X - a` the digits are constants. These are the elements of `L` that a chart of `L` must have as adapted monomials before the dictionary applies. -/
noncomputable def chainConstants {n : ℕ} (Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)) :
    ℕ → Polynomial (HahnSeries ℝ κ) → Finset (HahnSeries ℝ κ)
  | 0, P => (Finset.range (P.natDegree + 1)).image fun t => (qAdicDigit (Q 0) P t).coeff 0
  | i + 1, P => (Finset.range (P.natDegree + 1)).biUnion fun t =>
      chainConstants Q i
        (qAdicDigit (Q ⟨min (i + 1) n, Nat.lt_succ_of_le (min_le_right _ _)⟩) P t)

/-- A MacLane chain `Q_0, …, Q_n` of key polynomials of `x` over `L`, in `HahnSeries` terms. The coefficients lie in `L`, each `Q_i` is monic, `Q_0 = X - a` with `|x - a| < 1`, and the degrees divide. Two conditions carry the key polynomial content: for `deg P < deg Q_{i+1}` the value `|P(x)|` equals the truncated value along `Q_i` (dominance), and `Q_{i+1}(x)` is strictly smaller than its truncated value (augmentation). A finite chain does not express a limit key polynomial. -/
structure IsKeyChain (L : IntermediateField k (HahnSeries ℝ κ)) (x : HahnSeries ℝ κ) (n : ℕ)
    (Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)) : Prop where
  coeff_mem : ∀ i j, (Q i).coeff j ∈ L
  monic : ∀ i, (Q i).Monic
  natDegree_zero : (Q 0).natDegree = 1
  absVal_eval_zero_lt_one : absVal ((Q 0).eval x) < 1
  natDegree_dvd : ∀ i : Fin n, (Q i.castSucc).natDegree ∣ (Q i.succ).natDegree
  absVal_eval_eq : ∀ i : Fin n, ∀ P : Polynomial (HahnSeries ℝ κ), (∀ j, P.coeff j ∈ L) →
    P.natDegree < (Q i.succ).natDegree → absVal (P.eval x) = qAdicAbs x (Q i.castSucc) P
  absVal_eval_lt : ∀ i : Fin n, absVal ((Q i.succ).eval x) < qAdicAbs x (Q i.castSucc) (Q i.succ)

/-- One link `P → Q` of a key chain of `x` over `L`: the degrees divide, every `F` over `L` of degree below `deg Q` has `|F(x)|` equal to its truncated value along `P` (dominance), and `Q(x)` is strictly smaller than its truncated value (augmentation). This is the content of `IsKeyChain` at one step. -/
structure IsKeyLink (L : IntermediateField k (HahnSeries ℝ κ)) (x : HahnSeries ℝ κ)
    (P Q : Polynomial (HahnSeries ℝ κ)) : Prop where
  natDegree_dvd : P.natDegree ∣ Q.natDegree
  absVal_eval_eq : ∀ F : Polynomial (HahnSeries ℝ κ), (∀ j, F.coeff j ∈ L) →
    F.natDegree < Q.natDegree → absVal (F.eval x) = qAdicAbs x P F
  absVal_eval_lt : absVal (Q.eval x) < qAdicAbs x P Q

/-- Each step `Q_i → Q_{i+1}` of a key chain is a key link. -/
theorem IsKeyChain.isKeyLink {L : IntermediateField k (HahnSeries ℝ κ)} {x : HahnSeries ℝ κ}
    {n : ℕ} {Q : Fin (n + 1) → Polynomial (HahnSeries ℝ κ)} (hQ : IsKeyChain L x n Q)
    (i : Fin n) : IsKeyLink L x (Q i.castSucc) (Q i.succ) :=
  ⟨hQ.natDegree_dvd i, hQ.absVal_eval_eq i, hQ.absVal_eval_lt i⟩

end Singularity.Charts

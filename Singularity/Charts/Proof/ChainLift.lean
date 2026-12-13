/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.HenselWindow
import Singularity.Charts.Proof.KeyChainDigits
import Singularity.Valuation.KeyPolynomial.Basic

/-!
# From key polynomials over `L` to key chains in `HahnSeries` terms

Item LC-ex-1 of the proof of Statement C. The valuation `F ↦ |F(x)|` on `L[X]`, and the bridge from the expansion and the augmented valuation of the key polynomial library to the digits and the truncated value of the charts. The start of the chain of MacLane-Vaquié towards `|F(x)|` is the monomial valuation centred at a point `a` of `L`: it sends `F` to the maximum of `|c_j| |x - a|^j`, where `c_j` are the coefficients of `F` in powers of `X - a`, so it is the truncated value along `X - a`.

## Main results

* `Charts.evalValuation`: the valuation `F ↦ |F(x)|` on `L[X]`.
* `Charts.map_expansionCoeff`: the coefficients of the expansion along a monic `P` over `L` map to the digits along `P`.
* `Charts.qAdicAbs_map_eq`: if a valuation `μ` agrees with `|·(x)|` below the degree of `P`, then the augmented value `[μ; P, |P(x)|]` is the truncated value along `P`.
* `Charts.qAdicDigit_X_sub_C` and `Charts.absVal_eval_le_qAdicAbs`: the digits along `X - b` are the Taylor coefficients at `b`, and `|P(x)|` is at most the truncated value.
* `Charts.startValuation`: the monomial valuation centred at `a ∈ L` with radius `|x - a|`, with `startValuation_eq_qAdicAbs`, `evalValuation_C_eq_startValuation` and `evalValuation_le_startValuation`.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Monomialization Polynomial

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- The truncated value along a monic `Q` of positive degree bounds `|P(x)|`. -/
theorem absVal_eval_le_qAdicAbs {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (hQ1 : 0 < Q.natDegree) (x : HahnSeries ℝ κ) (P : Polynomial (HahnSeries ℝ κ)) :
    absVal (P.eval x) ≤ qAdicAbs x Q P := by
  conv_lhs => rw [sum_qAdicDigit hQ hQ1 P]
  rw [eval_finset_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [eval_mul, eval_pow, map_mul, map_pow]
  exact absVal_digit_mul_le_qAdicAbs hQ hQ1 P j

/-- The digits along `X - b` are the Taylor coefficients at `b`. -/
theorem qAdicDigit_X_sub_C (b : HahnSeries ℝ κ) (P : Polynomial (HahnSeries ℝ κ)) (t : ℕ) :
    qAdicDigit (X - C b) P t = C ((taylor b P).coeff t) := by
  have hP : P = ∑ j ∈ Finset.range (P.natDegree + 1), C ((taylor b P).coeff j) * (X - C b) ^ j := by
    conv_lhs => rw [← sum_taylor_eq P b]
    rw [sum_over_range _ (fun n => by simp), natDegree_taylor]
  have hd : ∀ j < P.natDegree + 1, (C ((taylor b P).coeff j)).degree < (X - C b).degree :=
    fun j _ => degree_C_le.trans_lt (by rw [degree_X_sub_C]; exact zero_lt_one)
  conv_lhs => rw [hP]
  rw [qAdicDigit_sum_mul_pow (monic_X_sub_C b) hd]
  split_ifs with ht
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega), C_0]

section Lift

variable (L : IntermediateField k (HahnSeries ℝ κ)) (x : HahnSeries ℝ κ)

/-- The valuation `F ↦ |F(x)|` on `L[X]`. Its support is `0` when `x` is transcendental over `L`, and the ideal of the minimal polynomial of `x` otherwise. -/
noncomputable def evalValuation : Valuation L[X] ℝ≥0 :=
  absVal.comap (aeval x).toRingHom

variable {L x}

/-- The value of `evalValuation` is `|F(x)|`, computed in `HahnSeries`. -/
theorem evalValuation_apply (F : L[X]) :
    evalValuation L x F = absVal ((F.map (algebraMap L (HahnSeries ℝ κ))).eval x) := by
  show absVal (aeval x F) = _
  rw [aeval_def, eval₂_eq_eval_map]

/-- Repeated division by a monic `P` over `L` maps to division by a power of `P`. -/
theorem map_iterate_divByMonic {P : L[X]} (hP : P.Monic) (F : L[X]) (t : ℕ) :
    ((fun g => g /ₘ P)^[t] F).map (algebraMap L (HahnSeries ℝ κ)) =
      F.map (algebraMap L (HahnSeries ℝ κ)) /ₘ (P.map (algebraMap L (HahnSeries ℝ κ))) ^ t := by
  induction t with
  | zero => rw [Function.iterate_zero_apply, pow_zero, divByMonic_one]
  | succ t ih =>
    rw [Function.iterate_succ_apply', map_divByMonic _ hP, ih, divByMonic_pow_succ (hP.map _)]

/-- The coefficients of the expansion along a monic `P` over `L` map to the digits along `P`. -/
theorem map_expansionCoeff {P : L[X]} (hP : P.Monic) (F : L[X]) (t : ℕ) :
    (expansionCoeff P F t).map (algebraMap L (HahnSeries ℝ κ)) =
      qAdicDigit (P.map (algebraMap L (HahnSeries ℝ κ))) (F.map (algebraMap L (HahnSeries ℝ κ))) t := by
  rw [expansionCoeff, map_modByMonic _ hP, map_iterate_divByMonic hP, qAdicDigit]

/-- If `μ` agrees with `|·(x)|` below the degree of a monic `P`, then the augmented value `[μ; P, |P(x)|]` is the truncated value along `P`. -/
theorem qAdicAbs_map_eq {μ : Valuation L[X] ℝ≥0} {P : L[X]} (hP : P.Monic)
    (hlow : ∀ a : L[X], a.degree < P.degree → μ a = evalValuation L x a) (F : L[X]) :
    augmentedValuationFun μ P (evalValuation L x P) F =
      qAdicAbs x (P.map (algebraMap L (HahnSeries ℝ κ))) (F.map (algebraMap L (HahnSeries ℝ κ))) := by
  rw [augmentedValuationFun, qAdicAbs, natDegree_map_eq_of_injective (algebraMap L _).injective]
  refine Finset.sup_congr rfl fun j _ => ?_
  rw [hlow _ (degree_expansionCoeff_lt hP F j)]
  simp only [evalValuation_apply, map_expansionCoeff hP]

variable (L x)

/-- The start of the chain of MacLane-Vaquié towards `evalValuation L x`: the monomial valuation centred at `a ∈ L` with radius `|x - a|`. It sends `F` to the maximum of `|c_j| |x - a|^j`, where `c_j` are the Taylor coefficients of `F` at `a`. -/
noncomputable def startValuation (a : L) : Valuation L[X] ℝ≥0 :=
  (monomialValuation (absVal.comap (algebraMap L (HahnSeries ℝ κ)))
    (absVal (x - algebraMap L (HahnSeries ℝ κ) a))).comap (compRingHom (X + C a))

variable {L x}

/-- The value of `startValuation` is the monomial value of the Taylor expansion at `a`. -/
theorem startValuation_apply (a : L) (F : L[X]) :
    startValuation L x a F = monomialValuationFun (absVal.comap (algebraMap L (HahnSeries ℝ κ)))
      (absVal (x - algebraMap L (HahnSeries ℝ κ) a)) (taylor a F) := by
  rw [taylor_apply]
  rfl

/-- The start valuation is the truncated value along `X - a`. -/
theorem startValuation_eq_qAdicAbs (a : L) (F : L[X]) :
    startValuation L x a F = qAdicAbs x (X - C (algebraMap L (HahnSeries ℝ κ) a))
      (F.map (algebraMap L (HahnSeries ℝ κ))) := by
  have key : ∀ j, absVal.comap (algebraMap L (HahnSeries ℝ κ)) ((taylor a F).coeff j) *
      absVal (x - algebraMap L (HahnSeries ℝ κ) a) ^ j =
      absVal ((qAdicDigit (X - C (algebraMap L (HahnSeries ℝ κ) a))
        (F.map (algebraMap L (HahnSeries ℝ κ))) j).eval x) *
        absVal ((X - C (algebraMap L (HahnSeries ℝ κ) a)).eval x) ^ j := fun j => by
    rw [qAdicDigit_X_sub_C, ← map_taylor, coeff_map, eval_C, eval_sub, eval_X, eval_C,
      Valuation.comap_apply]
  have h1 : 0 < (X - C (algebraMap L (HahnSeries ℝ κ) a)).natDegree := by
    rw [natDegree_X_sub_C]
    exact zero_lt_one
  rw [startValuation_apply]
  refine le_antisymm (monomialValuationFun_le_iff.2 fun j => ?_) (Finset.sup_le fun j _ => ?_)
  · rw [key]
    exact absVal_digit_mul_le_qAdicAbs (monic_X_sub_C _) h1 _ j
  · rw [← key]
    exact le_monomialValuationFun _ j

/-- The start valuation agrees with `evalValuation` on the constants. -/
theorem evalValuation_C_eq_startValuation (a c : L) :
    evalValuation L x (C c) = startValuation L x a (C c) := by
  rw [startValuation_apply, taylor_C, monomialValuationFun_C, evalValuation_apply, Polynomial.map_C,
    eval_C, Valuation.comap_apply]

/-- The start valuation bounds `evalValuation`: `|F(x)| ≤ max_j |c_j| |x - a|^j`. -/
theorem evalValuation_le_startValuation (a : L) (F : L[X]) :
    evalValuation L x F ≤ startValuation L x a F := by
  rw [startValuation_eq_qAdicAbs, evalValuation_apply]
  exact absVal_eval_le_qAdicAbs (monic_X_sub_C _) (by rw [natDegree_X_sub_C]; exact zero_lt_one) x _

end Lift

end Singularity.Charts

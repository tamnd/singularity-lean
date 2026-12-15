/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Letter.Spec.Closure
import Singularity.Charts.Letter.Spec.Defs
import Singularity.Charts.Letter.System.Transformed
import Singularity.Charts.Proof.GaussComposition
import Singularity.Charts.Proof.HenselEstimate
import Singularity.Charts.Proof.ThetaInterface

/-!
# Estimates for evaluations on `K[X][1/U]`

Part D2b of block B3.4b (the Henselian specialization of a letter) in the proof of Statement C
(issue #1435), first part: the estimates behind the transport. Fix a subfield `K` of
`Ω = κ((t^ℝ))` over `k` and a polynomial `U` over `K`. At a Gauss point `(P₀, c₀)` every
coefficient of a polynomial `p` is at most `|p(P₀, c₀)|`. At any point `(Q, c)` with `|c| ≤ 1` the
value `|p(Q, c)|` is at most the largest coefficient
(`Singularity.Charts.absVal_eval₂_le_of_coeff`). So on `K[X][1/U]` the evaluation `ψ` at an
admissible `(Q, c)` is dominated by the evaluation `φ` at an admissible Gauss pair, which is the
hypothesis of the extension by continuity (part D2a). When `Q'` is `ϑ`-near `Q` and
`|c' - c| ≤ ϑ`, the two evaluations differ by at most `ϑ |φ(b)|`.

## Main results

* `Singularity.Charts.Letter.absVal_coeff_le_evalAt`: the Gauss bound on coefficients.
* `Singularity.Charts.Letter.awayEval_mk'`: the evaluation of a fraction `p / U^n`.
* `Singularity.Charts.Letter.absVal_evalAt_sub_le`: two near points and parameters give values
  within `ϑ` times a bound on the coefficients.
* `Singularity.Charts.Letter.awayEval_lipschitz`: `φ` dominates `ψ`.
* `Singularity.Charts.Letter.awayEval_sub_le_of_pointNear`: `|ψ'(b) - ψ(b)| ≤ ϑ |φ(b)|`.

## The choices

The bound of the last result is relative to the value `|φ(b)|` at the Gauss pair, not to
`|ψ(b)|`: for `p = X_i - f` with `c_i = Q f` the value `ψ(p)` is `0`, while `ψ'(p)` need not be.
The hypothesis on the parameters is the absolute bound `|c' i - c i| ≤ ϑ`, and `ϑ` is any real
number at least `0`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial NNReal

universe u

namespace Singularity.Charts.Letter

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

variable {K : IntermediateField k (HahnSeries ℝ κ)} {N : ℕ}

/-- At a Gauss point `(P, c)` every coefficient of `p` is at most `|p(P, c)|`. -/
theorem absVal_coeff_le_evalAt {P : K →ₐ[k] Ω} {c : Fin N → Ω} (hP : IsPt P)
    (hg : LargeField.IsGaussPoint absVal P.fieldRange.toSubfield c)
    (p : MvPolynomial (Fin N) K) (d : Fin N →₀ ℕ) :
    absVal ((p.coeff d : K) : Ω) ≤ absVal (evalAt P c p) := by
  let f : K →+* P.fieldRange.toSubfield :=
    (P : K →+* Ω).codRestrict P.fieldRange.toSubfield fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩
  have h := hg (p.map f) d
  rw [coeff_map] at h
  have e : aeval c (p.map f) = evalAt P c p := by
    rw [aeval_def, eval₂_map]
    rfl
  rw [e] at h
  calc absVal ((p.coeff d : K) : Ω) = absVal ((P : K →+* Ω) (p.coeff d)) := (hP _).symm
    _ ≤ absVal (evalAt P c p) := h

/-- The evaluation of the fraction `p / U^n`. -/
theorem awayEval_mk' (U : MvPolynomial (Fin N) K) {Q : K →ₐ[k] Ω} {c : Fin N → Ω}
    (h : evalAt Q c U ≠ 0) (p : MvPolynomial (Fin N) K) (n : ℕ) :
    awayEval U Q c h (IsLocalization.mk' _ p (⟨U ^ n, n, rfl⟩ : Submonoid.powers U)) =
      evalAt Q c p / evalAt Q c U ^ n := by
  refine eq_div_of_mul_eq (pow_ne_zero n h) ?_
  rw [← map_pow, ← awayEval_algebraMap U Q c h (U ^ n), ← awayEval_algebraMap U Q c h p,
    ← map_mul]
  exact congrArg _ (IsLocalization.mk'_spec _ _ _)

/-- Near points and parameters give near values: if `Q'` is `ϑ`-near the point `Q`, `|c|` and
`|c'|` are at most `1` and `|c' i - c i| ≤ ϑ`, then `|p(Q', c') - p(Q, c)| ≤ ϑ m` for a bound `m`
on the coefficients of `p`. -/
theorem absVal_evalAt_sub_le {Q Q' : K →ₐ[k] Ω} {c c' : Fin N → Ω} {ϑ : ℝ≥0} (hQ : IsPt Q)
    (hQQ' : PointNear K ϑ (Q : K →+* Ω) Q') (hc : ∀ i, absVal (c i) ≤ 1)
    (hc' : ∀ i, absVal (c' i) ≤ 1) (hcc' : ∀ i, absVal (c' i - c i) ≤ ϑ)
    {p : MvPolynomial (Fin N) K} {m : ℝ≥0} (hp : ∀ d, absVal ((p.coeff d : K) : Ω) ≤ m) :
    absVal (evalAt Q' c' p - evalAt Q c p) ≤ ϑ * m := by
  rw [evalAt_apply, evalAt_apply, eval₂_eq', eval₂_eq', ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_le _ fun d _ => ?_
  have hq : absVal ((Q : K →+* Ω) (p.coeff d)) ≤ m := (hQ _).trans_le (hp d)
  have e : (Q' : K →+* Ω) (p.coeff d) * ∏ i, c' i ^ d i - (Q : K →+* Ω) (p.coeff d) *
      ∏ i, c i ^ d i = ((Q' : K →+* Ω) (p.coeff d) - (Q : K →+* Ω) (p.coeff d)) *
      ∏ i, c' i ^ d i + (Q : K →+* Ω) (p.coeff d) * (∏ i, c' i ^ d i - ∏ i, c i ^ d i) := by
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul, map_prod]
    calc _ ≤ ϑ * m * 1 := by
          gcongr
          · exact (hQQ' _).trans (mul_le_mul' le_rfl hq)
          · exact Finset.prod_le_one fun i _ => by
              rw [map_pow]
              exact pow_le_one₀ zero_le (hc' i)
      _ = ϑ * m := mul_one _
  · rw [map_mul, mul_comm ϑ m]
    exact mul_le_mul' hq (absVal_prod_sub_prod_le _
      (fun i _ => by rw [map_pow]; exact pow_le_one₀ zero_le (hc' i))
      (fun i _ => by rw [map_pow]; exact pow_le_one₀ zero_le (hc i))
      fun i _ => (Charts.absVal_pow_sub_pow_le (hc' i) (hc i) (d i)).trans (hcc' i))

/-- At an admissible Gauss pair `(P₀, c₀)`, the evaluation on `K[X][1/U]` dominates the evaluation
at any admissible `(Q, c)`: `|ψ(b)| ≤ |φ(b)|`. This is the hypothesis of part D2a. -/
theorem awayEval_lipschitz {U : MvPolynomial (Fin N) K} {P₀ Q : K →ₐ[k] Ω} {c₀ c : Fin N → Ω}
    (h₀ : IsAdmissibleAt U P₀ c₀)
    (hg : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀)
    (h : IsAdmissibleAt U Q c) :
    AbsDominates (awayEval U P₀ c₀ h₀.ne_zero) (awayEval U Q c h.ne_zero) := by
  intro b
  obtain ⟨p, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers U) b
  rw [awayEval_mk', awayEval_mk', map_div₀, map_div₀, map_pow, map_pow, h.abs_eval,
    h₀.abs_eval]
  simp only [one_pow, div_one]
  exact Charts.absVal_eval₂_le_of_coeff (π := (Q : K →+* Ω)) (b := p) h.abs_le fun d =>
    (h.isPt _).trans_le (absVal_coeff_le_evalAt h₀.isPt hg p d)

/-- Near admissible pairs give near evaluations on `K[X][1/U]`, relative to the value at an
admissible Gauss pair: `|ψ'(b) - ψ(b)| ≤ ϑ |φ(b)|`. -/
theorem awayEval_sub_le_of_pointNear {U : MvPolynomial (Fin N) K} {P₀ Q Q' : K →ₐ[k] Ω}
    {c₀ c c' : Fin N → Ω} {ϑ : ℝ≥0} (h₀ : IsAdmissibleAt U P₀ c₀)
    (hg : LargeField.IsGaussPoint absVal P₀.fieldRange.toSubfield c₀)
    (h : IsAdmissibleAt U Q c) (h' : IsAdmissibleAt U Q' c')
    (hQ : PointNear K ϑ (Q : K →+* Ω) Q') (hc : ∀ i, absVal (c' i - c i) ≤ ϑ)
    (b : Localization.Away U) :
    absVal (awayEval U Q' c' h'.ne_zero b - awayEval U Q c h.ne_zero b) ≤
      ϑ * absVal (awayEval U P₀ c₀ h₀.ne_zero b) := by
  obtain ⟨p, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers U) b
  rw [awayEval_mk', awayEval_mk', awayEval_mk', map_div₀, map_pow, h₀.abs_eval, one_pow, div_one,
    div_sub_div _ _ (pow_ne_zero n h'.ne_zero) (pow_ne_zero n h.ne_zero), map_div₀, map_mul,
    map_pow, map_pow, h.abs_eval, h'.abs_eval, one_pow, mul_one, div_one]
  have hp := fun d => absVal_coeff_le_evalAt h₀.isPt hg p d
  have hU : absVal (evalAt Q' c' U - evalAt Q c U) ≤ ϑ := by
    have hU := absVal_evalAt_sub_le h.isPt hQ h.abs_le h'.abs_le hc
      fun d => absVal_coeff_le_evalAt h₀.isPt hg U d
    rwa [h₀.abs_eval, mul_one] at hU
  have e : evalAt Q' c' p * evalAt Q c U ^ n - evalAt Q' c' U ^ n * evalAt Q c p =
      (evalAt Q' c' p - evalAt Q c p) * evalAt Q c U ^ n +
        evalAt Q c p * (evalAt Q c U ^ n - evalAt Q' c' U ^ n) := by ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul, map_pow, h.abs_eval, one_pow, mul_one]
    exact absVal_evalAt_sub_le h.isPt hQ h.abs_le h'.abs_le hc hp
  · rw [map_mul, Valuation.map_sub_swap, mul_comm ϑ]
    exact mul_le_mul' (Charts.absVal_eval₂_le_of_coeff (π := (Q : K →+* Ω)) (b := p) h.abs_le
      fun d => (h.isPt _).trans_le (hp d))
      ((Charts.absVal_pow_sub_pow_le h'.abs_eval.le h.abs_eval.le n).trans hU)

end Singularity.Charts.Letter

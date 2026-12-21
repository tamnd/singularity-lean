/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.TightAxisHensel
import Singularity.Charts.Proof.TightAxisRing
import Singularity.Charts.Proof.CorankDrop
import Singularity.Charts.Proof.HenselRoots
import Singularity.Charts.Proof.BallStable
import Singularity.Charts.Proof.BallPointHensel
import Singularity.Charts.Proof.NearLiftPoint
import Singularity.Charts.HensClosure
import Singularity.Monomialization.Chart.HenselRootExists
import Singularity.Monomialization.OneVariable.AdjoinAlgebraic

/-!
# Tight axes: the tail of a Hensel generator

Let `Φ` be an isometric axis family of a formal flow `β` of `L` at `v a_{i₀}`, and let
`(t, θ, P)` be a polynomial model of `β`. For a Hensel closed subring `H` that holds `v`,
`a_{i₀}` and the local ring of `k[t, θ]`, the tails
`(Φ(θ) - Σ_{e < E} coeff_e β(θ) (v a_{i₀})^e) / v^E` lie in `H`. With the tails of the `t_i`
(`Charts.IsAxisFamily.tail_div_mem_of_eventually_zero`) this gives the tails of every element of
the model.

Write `P^Φ` for `P` with `t_i` replaced by `Φ(t_i)`, `p_E` for the partial sum and `y` for the
tail, so that `Φ(θ) = p_E + v^E y`. The tail `y` is a root of
`Q = v^{-E} P^Φ(p_E + v^E Y)`. The constant coefficient of `Q` is the element `w` of `H` with
`P^Φ(p_E) = v^E w` (`Charts.IsAxisFamily.exists_eval_partialSum_eq_pow_mul`), and the others
are Taylor coefficients of `P^Φ` at `p_E` times powers of `v^E`. The tail is within `|v| < 1` of
`c = coeff_E β(θ) a_{i₀}^E ∈ H`, where `Q'` takes the value `P^Φ'(p_{E+1})` of absolute value `1`.
So Newton's lemma over `H` (`Charts.IsHenselClosed.mem_of_eval_eq_zero`) puts `y` in `H`.

## Main results

* `Charts.IsAxisFamily.tail_div_mem_of_isPolynomialModel`: the tails of `θ` lie in `H`.
* `Charts.Configuration.AxisData.tail_div_mem_of_isPolynomialModel`: the same for axis data,
  with `H = H(C, a)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open NNReal Polynomial

universe u

namespace Singularity.Charts

noncomputable section

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- **S12-2c. Tails of a Hensel generator.** Let `Φ` be an isometric axis family of `β` on `R` at
`v a_{i₀}` with `0 < |v| < 1` and `|a_{i₀}| ≤ 1`, and `(t, θ, P)` a polynomial model of `β` with
`θ` and the `t_i` in `R`. If `H` is Hensel closed and holds `v`, `a_{i₀}` and the local ring of
`k[t, θ]`, then the tails `(Φ(θ) - Σ_{e < E} coeff_e β(θ) (v a_{i₀})^e) / v^E` lie in `H`. -/
theorem IsAxisFamily.tail_div_mem_of_isPolynomialModel {L : IntermediateField k Ω}
    {F : FormalFlow L} {R : Subalgebra k Ω} {v : Ω} {N : ℕ} {a : Fin N → Ω} {i₀ : Fin N}
    {Φ : Ω ≃+* Ω} (h : IsAxisFamily L F.toAlgHom R v a i₀ Φ) (hΦi : IsIsometric Φ) {D : ℕ}
    {t : Fin D → Ω} {θ : Ω} {P : Polynomial (MvPolynomial (Fin D) k)}
    (hpm : F.IsPolynomialModel t θ P) (hGR : insert θ (Set.range t) ⊆ R) {H : Subring Ω}
    (hH : IsHenselClosed H)
    (hloc : (localRing (Algebra.adjoin k (insert θ (Set.range t))) : Set Ω) ⊆ H)
    (hv : v ∈ H) (hv0 : v ≠ 0) (hv1 : absVal v < 1) (ha : a i₀ ∈ H) (ha1 : absVal (a i₀) ≤ 1)
    (E : ℕ) :
    (Φ θ - ∑ e ∈ Finset.range E, seriesCoeff L F.toAlgHom e θ * (v * a i₀) ^ e) / v ^ E ∈ H := by
  obtain ⟨-, hL, -, ht1, hθ1, hP, hP', hmod⟩ := hpm
  set A := Algebra.adjoin k (insert θ (Set.range t))
  have hti : ∀ i, t i ∈ insert θ (Set.range t) := fun i => Set.mem_insert_of_mem _ ⟨i, rfl⟩
  have hLsub : ∀ x ∈ insert θ (Set.range t), x ∈ L := fun x hx => by
    rw [hL]
    exact IntermediateField.subset_adjoin k _ hx
  have hθL : θ ∈ L := hLsub θ (Set.mem_insert _ _)
  have hA1 : ∀ x ∈ A, absVal x ≤ 1 := fun x hx =>
    Monomialization.absVal_le_one_of_mem_adjoin (by
      rintro y (rfl | ⟨i, rfl⟩)
      exacts [hθ1, ht1 i]) hx
  have hk : ∀ r : k, algebraMap k Ω r ∈ H := fun r =>
    hloc (mem_localRing_of_mem (A.algebraMap_mem r))
  -- The coefficients of `β` at `θ` and at the `t_i`, and the values `Φ(t_i)`.
  have hcθ : ∀ e, seriesCoeff L F.toAlgHom e θ ∈ localRing A := fun e =>
    F.seriesCoeff_mem_localRing hL hP hP' (fun i => (hmod i).1) (f := ⟨θ, hθL⟩)
      (mem_localRing_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))) e
  have hc1 : ∀ e, absVal (seriesCoeff L F.toAlgHom e θ) ≤ 1 := fun e =>
    absVal_le_one_of_mem_localRing hA1 (hcθ e)
  have hct : ∀ i e, seriesCoeff L F.toAlgHom e (t i) ∈ H := fun i e => hloc ((hmod i).1 e)
  have hΦt : ∀ i, Φ (t i) ∈ H := fun i => by
    obtain ⟨n, hn⟩ := (hmod i).2
    simpa using h.tail_div_mem_of_eventually_zero hv0 hv ha (hGR (hti i)) (hct i) hn 0
  obtain ⟨w, hwH, hw⟩ := h.exists_eval_partialSum_eq_pow_mul hv ha hk (fun i => hGR (hti i))
    (fun i => hLsub _ (hti i)) hθL hP hct (fun i => (hmod i).2) (fun e => hloc (hcθ e)) E
  -- The polynomial `P^Φ` and its value and derivative at `Φ(θ)`.
  set g := (MvPolynomial.aeval (R := k) fun i => Φ (t i)).toRingHom with hg
  have hΦa : Φ.toRingHom.comp (MvPolynomial.aeval t).toRingHom = g :=
    MvPolynomial.ringHom_ext (fun r => by simpa [hg] using h.map_algebraMap (R.algebraMap_mem r))
      (fun i => by simp [hg])
  have hΦP : ∀ Q : Polynomial (MvPolynomial (Fin D) k),
      Φ (Q.eval₂ (MvPolynomial.aeval t).toRingHom θ) = (Q.map g).eval (Φ θ) := fun Q => by
    rw [eval_map, ← hΦa]
    exact Polynomial.hom_eval₂ Q _ Φ.toRingHom θ
  have hGθ : (P.map g).eval (Φ θ) = 0 := by rw [← hΦP, hP, map_zero]
  have hG'θ : absVal ((P.map g).derivative.eval (Φ θ)) = 1 := by
    rw [derivative_map, ← hΦP, hΦi, hP']
  have hgH : ∀ q : MvPolynomial (Fin D) k, MvPolynomial.aeval (fun i => Φ (t i)) q ∈ H := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => rw [MvPolynomial.aeval_C]; exact hk r
    | add p q hp hq => rw [map_add]; exact H.add_mem hp hq
    | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact H.mul_mem hp (hΦt i)
  have hGH : ∀ i, (P.map g).coeff i ∈ H := fun i => by rw [coeff_map]; exact hgH _
  have hG1 : ∀ i, (P.map g).coeff i ∈ (absVal (κ := κ)).integer := fun i => by
    rw [coeff_map]
    exact absVal_aeval_le_one_of_le (fun j => (hΦi _).trans_le (ht1 j)) _
  have hG'1 : ∀ i, (P.map g).derivative.coeff i ∈ (absVal (κ := κ)).integer := fun i => by
    rw [coeff_derivative]
    exact mul_mem (hG1 _) (add_mem (natCast_mem _ _) (one_mem _))
  -- The partial sum `p`, the tail `y` and the centre `c₀`.
  set p := ∑ e ∈ Finset.range E, seriesCoeff L F.toAlgHom e θ * (v * a i₀) ^ e with hp_def
  set b := v ^ E with hb_def
  set y := (Φ θ - p) / b with hy_def
  set c₀ := seriesCoeff L F.toAlgHom E θ * a i₀ ^ E with hc₀_def
  have hb0 : b ≠ 0 := pow_ne_zero E hv0
  have hbH : b ∈ H := H.pow_mem hv E
  have hvpos : 0 < absVal v := absVal.pos_iff.2 hv0
  have hb1 : absVal b ≤ 1 := by rw [hb_def, map_pow]; exact pow_le_one' hv1.le E
  have hbpos : 0 < absVal b := absVal.pos_iff.2 hb0
  have hy : Φ θ = p + b * y := by rw [hy_def, mul_div_cancel₀ _ hb0]; ring
  have hpH : p ∈ H :=
    H.sum_mem fun e _ => H.mul_mem (hloc (hcθ e)) (H.pow_mem (H.mul_mem hv ha) e)
  have hc₀H : c₀ ∈ H := H.mul_mem (hloc (hcθ E)) (H.pow_mem ha E)
  have hc₀1 : absVal c₀ ≤ 1 := by
    rw [hc₀_def, map_mul, map_pow]; exact mul_le_one' (hc1 E) (pow_le_one' ha1 E)
  -- The tail bound: `|y - c₀| < 1`.
  have hyc : absVal (y - c₀) < 1 := by
    obtain ⟨hs, hΦθ⟩ := h.1 θ (hGR (Set.mem_insert _ _))
    have hlt := hs.absVal_hsum_sub_sum_lt (ε := absVal v ^ E) (pow_pos hvpos E)
      (I := Finset.range (E + 1)) fun e he => by
        rw [Finset.mem_range, not_lt] at he
        rw [axisTerm, map_mul, map_pow, map_mul, mul_pow]
        calc absVal (seriesCoeff L F.toAlgHom e θ) * (absVal v ^ e * absVal (a i₀) ^ e)
            _ ≤ absVal v ^ (E + 1) := (mul_le_of_le_one_left' (hc1 e)).trans
                ((mul_le_of_le_one_right' (pow_le_one' ha1 e)).trans
                  (pow_le_pow_of_le_one zero_le hv1.le he))
            _ < absVal v ^ E := by
              rw [pow_succ]
              exact mul_lt_of_lt_one_right (pow_pos hvpos E) hv1
    have he : y - c₀ = (hs.family.hsum -
        ∑ e ∈ Finset.range (E + 1), axisTerm L F.toAlgHom (v * a i₀) θ e) / b := by
      rw [← hΦθ, Finset.sum_range_succ]
      simp only [axisTerm]
      rw [← hp_def, hy_def, hc₀_def, hb_def]
      field_simp
      ring
    rw [he, map_div₀, hb_def, map_pow, div_lt_one (pow_pos hvpos E)]
    exact hlt
  have hy1 : absVal y ≤ 1 := by
    rw [← sub_add_cancel y c₀]
    exact (absVal.map_add _ _).trans (max_le hyc.le hc₀1)
  have hp1 : absVal p ≤ 1 := by
    rw [show p = Φ θ - b * y by rw [hy]; ring]
    refine (absVal.map_sub _ _).trans (max_le ((hΦi θ).trans_le hθ1) ?_)
    rw [map_mul]
    exact mul_le_one' hb1 hy1
  -- The polynomial `Q` of the tail.
  set T := taylor p (P.map g) with hT_def
  set Q := C b⁻¹ * T.comp (C b * X) with hQ_def
  have hTH : ∀ n, T.coeff n ∈ H := taylor_coeff_mem H hGH hpH
  have hT1 : ∀ n, T.coeff n ∈ (absVal (κ := κ)).integer :=
    taylor_coeff_mem (absVal (κ := κ)).integer hG1 hp1
  have hT0 : T.coeff 0 = b * w := by rw [hT_def, taylor_coeff_zero, eval_map, hw]
  have hQc : ∀ n, Q.coeff (n + 1) = T.coeff (n + 1) * b ^ n := fun n => by
    rw [hQ_def, coeff_C_mul, comp_C_mul_X_coeff, inv_mul_eq_iff_eq_mul₀ hb0]
    ring
  have hQ0 : Q.coeff 0 = w := by
    rw [hQ_def, coeff_C_mul, comp_C_mul_X_coeff, hT0, pow_zero, mul_one,
      inv_mul_cancel_left₀ hb0]
  have hQH : ∀ n, Q.coeff n ∈ H := fun n => by
    cases n with
    | zero => rw [hQ0]; exact hwH
    | succ n => rw [hQc]; exact H.mul_mem (hTH _) (H.pow_mem hbH n)
  have hw1 : absVal w ≤ 1 := by
    have hle := absVal_eval_sub_eval_le (P.map g) hG1 hp1 ((hΦi θ).trans_le hθ1)
    rw [hGθ, sub_zero, eval_map, hw, map_mul, hy, sub_add_cancel_left, Valuation.map_neg, map_mul] at hle
    exact (le_of_mul_le_mul_left hle hbpos).trans hy1
  have hQ1 : ∀ n, Q.coeff n ∈ (absVal (κ := κ)).integer := fun n => by
    cases n with
    | zero => rw [hQ0]; exact hw1
    | succ n =>
      rw [hQc]
      exact mul_mem (hT1 _) (pow_mem (show b ∈ (absVal (κ := κ)).integer from hb1) n)
  have hQy : Q.eval y = 0 := by
    rw [hQ_def, hT_def, eval_mul, eval_C, eval_comp, eval_mul, eval_C, eval_X, taylor_eval,
      show b * y + p = Φ θ by rw [hy]; ring, hGθ, mul_zero]
  have hQ' : ∀ x, Q.derivative.eval x = (P.map g).derivative.eval (b * x + p) := fun x => by
    rw [hQ_def, hT_def, derivative_C_mul, derivative_comp, derivative_C_mul_X, taylor_apply,
      derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
    simp only [eval_mul, eval_C, eval_comp, eval_add, eval_X]
    exact inv_mul_cancel_left₀ hb0 _
  -- Newton's lemma at `c₀`.
  have hd1 : absVal (Q.derivative.eval c₀) = 1 := by
    rw [hQ', ← hG'θ]
    refine absVal.map_eq_of_sub_lt ?_
    rw [hG'θ]
    refine (absVal_eval_sub_eval_le _ hG'1 ?_ ((hΦi θ).trans_le hθ1)).trans_lt ?_
    · refine (absVal.map_add _ _).trans (max_le ?_ hp1)
      rw [map_mul]
      exact mul_le_one' hb1 hc₀1
    · rw [hy, show b * c₀ + p - (p + b * y) = -(b * (y - c₀)) by ring, Valuation.map_neg, map_mul]
      exact (mul_le_of_le_one_left' hb1).trans_lt hyc
  have hdH : Q.derivative.eval c₀ ∈ H := eval_mem_of_coeff_mem H (fun n => by
    rw [coeff_derivative]
    exact H.mul_mem (hQH _) (H.add_mem (natCast_mem H _) H.one_mem)) hc₀H
  have hQc₀ : absVal (Q.eval c₀) < 1 := by
    have hle := absVal_eval_sub_eval_le Q hQ1 hc₀1 hy1
    rw [hQy, sub_zero, absVal.map_sub_swap] at hle
    exact hle.trans_lt hyc
  refine hH.mem_of_eval_eq_zero hQH hQ1 hc₀H hc₀1 (fun h0 => by simp [h0] at hd1) ?_
    (by rwa [hd1, one_pow]) hQy (by rwa [hd1])
  rw [div_eq_mul_inv, ← inv_pow]
  exact H.mul_mem (eval_mem_of_coeff_mem H hQH hc₀H) (H.pow_mem (hH.1 _ hdH hd1) 2)

namespace Configuration.AxisData

variable {Y : Configuration k κ} (hax : Y.AxisData) (l : Fin Y.m)

/-- **S12-2c for axis data.** For a polynomial model `(t, θ, P)` of `β_l` inside `R_l`, a chart
`C` whose ring holds the local ring of `k[t, θ]` and `T_{var l}`, and an isometric axis family
`Φ` of `β_l` at `T_{var l} a_{par}` with `0 < |T_{var l}| < 1` and `|a_{par}| ≤ 1`, the tails of
`θ` lie in `H(C, a)`. -/
theorem tail_div_mem_of_isPolynomialModel {D : ℕ} {t : Fin D → Ω} {θ : Ω}
    {P : Polynomial (MvPolynomial (Fin D) k)} (hpm : (hax.β l).IsPolynomialModel t θ P)
    (hGR : insert θ (Set.range t) ⊆ hax.R l) {C : Chart k κ}
    (hloc : (localRing (Algebra.adjoin k (insert θ (Set.range t))) : Set Ω) ⊆ C.ring)
    {Φ : Ω ≃+* Ω} (hΦ : IsAxisFamily hax.L (hax.β l).toAlgHom (hax.R l) (Y.T (hax.var l)) Y.a
      hax.par Φ) (hΦi : IsIsometric Φ) (hv : Y.T (hax.var l) ∈ C.ring)
    (hv0 : Y.T (hax.var l) ≠ 0) (hv1 : absVal (Y.T (hax.var l)) < 1)
    (ha1 : absVal (Y.a hax.par) ≤ 1) (E : ℕ) :
    (Φ θ - ∑ e ∈ Finset.range E, seriesCoeff hax.L (hax.β l).toAlgHom e θ *
        (Y.T (hax.var l) * Y.a hax.par) ^ e) / Y.T (hax.var l) ^ E ∈ chartHensel C Y.a :=
  hΦ.tail_div_mem_of_isPolynomialModel hΦi hpm hGR (isHenselClosed_hensClosure _)
    (fun _ hx => ring_le_chartHenselSubring C Y.a (hloc hx))
    (ring_le_chartHenselSubring C Y.a hv) hv0 hv1 (mem_chartHenselSubring_apply hax.par) ha1 E

end Configuration.AxisData

end

end Singularity.Charts

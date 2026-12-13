/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Singularity.Charts.Proof.ChainDom
import Singularity.Monomialization.Induction.GaussNorm

/-!
# The ball valuation at a point of the Hahn field

Item LC-ex-4a of issue #1435. For `x` in `HahnSeries ℝ κ` and a radius `r`, the ball valuation `ω_r(f)` is the Gauss norm of radius `r` of the Taylor expansion of `f` at `x`. It bounds `|f(y)|` on the closed ball of radius `r` around `x`. Over an algebraically closed Hahn field it is `|lc f| ∏_η max(r, |x - η|)` over the roots `η` of `f`, so it equals `|f(x)|` exactly when no root of `f` lies at distance below `r` from `x`. When a monic `Q` has a root in the closed ball and no digit of `f` along `Q` has one, the expansion of `f` along `Q` is orthogonal for `ω_r`. This gives (K) of the paper: along a monic `Q` over `L` whose nearest root is at distance `r`, and such that every nonzero polynomial over `L` of smaller degree has its roots at distance above `r`, the truncated value along `Q` is the ball valuation of radius `r`.

## Main results

* `Charts.ballVal`: the ball valuation `ω_r` at `x`, a valuation on polynomials over the Hahn field.
* `Charts.ballVal_X_sub_C`: `ω_r(X - η) = max(r, |x - η|)`.
* `Charts.absVal_eval_le_ballVal`: `|f(y)| ≤ ω_r(f)` for `|y - x| ≤ r`.
* `Charts.absVal_eval_sub_lt_of_ballVal_eq`: if `ω_r(f) = |f(x)|`, then `|f(y) - f(x)| < |f(x)|` for `|y - x| < r`.
* `Charts.ballVal_eq_prod_roots`: the product formula `ω_r(f) = |lc f| ∏_η max(r, |x - η|)`.
* `Charts.ballVal_eq_absVal_eval_iff`: `ω_r(f) = |f(x)|` if and only if every root of `f` is at distance at least `r` from `x`.
* `Charts.ballVal_sum_mul_pow`: (K0), orthogonality of `∑_t b_t a^t` for `ω_r` when `a` has a root in the ball and no `b_t` has one.
* `Charts.ballVal_eq_sup_qAdicDigit`: orthogonality of the expansion along `Q` for `ω_r`.
* `Charts.qAdicAbs_eq_ballVal`: (K), the truncated value is a ball valuation.
-/

universe u

open scoped NNReal

namespace Singularity.Charts

open Polynomial

variable {κ : Type u} [Field κ]

/-- At radius `0` the Gauss norm is the absolute value of the constant coefficient. -/
theorem gaussNorm_absVal_zero (P : Polynomial (HahnSeries ℝ κ)) :
    Monomialization.gaussNorm absVal 0 P = absVal (P.coeff 0) :=
  Monomialization.gaussNorm_eq_of (a := 0) (fun j => by
    rcases j with _ | j
    · simp
    · simp) (by simp)

/-- The Gauss norm of radius `r` on polynomials over the Hahn field, as a valuation. -/
noncomputable def gaussValuation (r : ℝ≥0) : Valuation (Polynomial (HahnSeries ℝ κ)) ℝ≥0 where
  toFun := Monomialization.gaussNorm absVal r
  map_zero' := by simp [Monomialization.gaussNorm]
  map_one' := by rw [← C_1, Monomialization.gaussNorm_C, map_one]
  map_mul' f g := by
    rcases eq_zero_or_pos r with rfl | hr
    · simp only [gaussNorm_absVal_zero, mul_coeff_zero, map_mul]
    by_cases hf : f = 0
    · simp [hf, Monomialization.gaussNorm]
    by_cases hg : g = 0
    · simp [hg, Monomialization.gaussNorm]
    exact Monomialization.gaussNorm_mul hr hf hg
  map_add_le_max' f g := by
    refine Monomialization.gaussNorm_le fun j => ?_
    rw [coeff_add]
    refine (mul_le_mul' (absVal.map_add _ _) le_rfl).trans ?_
    rw [max_mul_of_nonneg _ _ zero_le]
    exact max_le_max (Monomialization.le_gaussNorm _ j) (Monomialization.le_gaussNorm _ j)

/-- The ball valuation `ω_r` at `x`: the Gauss norm of radius `r` of the Taylor expansion at `x`. It is the supremum of `|f(y)|` over `|y - x| ≤ r` when the residue field is infinite. -/
noncomputable def ballVal (x : HahnSeries ℝ κ) (r : ℝ≥0) : Valuation (Polynomial (HahnSeries ℝ κ)) ℝ≥0 :=
  (gaussValuation r).comap (taylorAlgHom x).toRingHom

variable {x : HahnSeries ℝ κ} {r : ℝ≥0}

@[simp]
theorem ballVal_apply (f : Polynomial (HahnSeries ℝ κ)) :
    ballVal x r f = Monomialization.gaussNorm absVal r (taylor x f) :=
  rfl

theorem ballVal_C (c : HahnSeries ℝ κ) : ballVal x r (C c) = absVal c := by
  rw [ballVal_apply, taylor_C, Monomialization.gaussNorm_C]

theorem ballVal_X_sub_C (η : HahnSeries ℝ κ) : ballVal x r (X - C η) = max r (absVal (x - η)) := by
  have h : taylor x (X - C η) = X - C (η - x) := by
    rw [map_sub, taylor_X, taylor_C, C_sub]
    ring
  rw [ballVal_apply, h, Monomialization.gaussNorm_X_sub_C, Valuation.map_sub_swap]

/-- `|f(y)| ≤ ω_r(f)` on the closed ball of radius `r` around `x`. -/
theorem absVal_eval_le_ballVal (f : Polynomial (HahnSeries ℝ κ)) {y : HahnSeries ℝ κ}
    (hy : absVal (y - x) ≤ r) : absVal (f.eval y) ≤ ballVal x r f := by
  have h := Monomialization.valuation_eval_le_gaussNorm (taylor x f) hy
  rwa [taylor_eval, sub_add_cancel] at h

/-- `|f(x)| ≤ ω_r(f)`. -/
theorem absVal_eval_le_ballVal_self (f : Polynomial (HahnSeries ℝ κ)) :
    absVal (f.eval x) ≤ ballVal x r f :=
  absVal_eval_le_ballVal f (by rw [sub_self, map_zero]; exact zero_le)

/-- `ω_r` of a finite sum is at most the largest `ω_r` of a term. -/
theorem ballVal_sum_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial (HahnSeries ℝ κ)) :
    ballVal x r (∑ i ∈ s, f i) ≤ s.sup fun i => ballVal x r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, map_zero]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (Valuation.map_add _ _ _).trans (max_le_max le_rfl ih)

/-- If `ω_r(f) = |f(x)|` for `f ≠ 0`, then `f(y)` is close to `f(x)` on the open ball of radius `r`: `|f(y) - f(x)| < |f(x)|`. -/
theorem absVal_eval_sub_lt_of_ballVal_eq {f : Polynomial (HahnSeries ℝ κ)} (hf : f ≠ 0)
    (h : ballVal x r f = absVal (f.eval x)) {y : HahnSeries ℝ κ} (hy : absVal (y - x) < r) :
    absVal (f.eval y - f.eval x) < absVal (f.eval x) := by
  have hr : 0 < r := zero_le.trans_lt hy
  set g := taylor x f - C ((taylor x f).coeff 0)
  have hg0 : g.coeff 0 = 0 := by simp [g]
  have hgj : ∀ j, j ≠ 0 → g.coeff j = (taylor x f).coeff j := fun j hj => by
    simp [g, coeff_C, hj]
  have hfx : 0 < absVal (f.eval x) := by
    rw [← h, ballVal_apply]
    exact Monomialization.gaussNorm_pos hr (mt (taylor_eq_zero _ _).1 hf)
  have he : f.eval y - f.eval x = g.eval (y - x) := by
    simp only [g, eval_sub, eval_C, taylor_eval, sub_add_cancel, taylor_coeff_zero]
  rw [he, eval_eq_sum, sum_def]
  refine Valuation.map_sum_lt _ hfx.ne' fun j hj => ?_
  have hj0 : j ≠ 0 := fun h0 => mem_support_iff.1 hj (h0 ▸ hg0)
  rw [map_mul, map_pow, hgj j hj0]
  have hc : 0 < absVal ((taylor x f).coeff j) := by
    rw [← hgj j hj0]
    exact zero_lt_iff.2 ((_root_.map_ne_zero _).2 (mem_support_iff.1 hj))
  calc absVal ((taylor x f).coeff j) * absVal (y - x) ^ j
      < absVal ((taylor x f).coeff j) * r ^ j :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hy zero_le hj0) hc
    _ ≤ ballVal x r f := Monomialization.le_gaussNorm _ j
    _ = absVal (f.eval x) := h

section AlgClosed

variable [IsAlgClosed (HahnSeries ℝ κ)]

/-- The Taylor expansion at `x` of a polynomial over the algebraically closed Hahn field, as a product over its roots moved by `-x`. -/
theorem taylor_eq_C_mul_prod (f : Polynomial (HahnSeries ℝ κ)) :
    taylor x f = C f.leadingCoeff * ((f.roots.map fun η => η - x).map fun τ => X - C τ).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := f))]
  rw [taylor_mul, taylor_C, ← taylorAlgHom_apply, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  congr 2
  refine Multiset.map_congr rfl fun η _ => ?_
  simp only [Function.comp_apply, taylorAlgHom_apply, map_sub, taylor_X, taylor_C]
  ring

/-- **The product formula.** `ω_r(f) = |lc f| ∏_η max(r, |x - η|)` over the roots of `f`. -/
theorem ballVal_eq_prod_roots (hr : 0 < r) {f : Polynomial (HahnSeries ℝ κ)} (hf : f ≠ 0) :
    ballVal x r f = absVal f.leadingCoeff * (f.roots.map fun η => max r (absVal (x - η))).prod := by
  rw [ballVal_apply, taylor_eq_C_mul_prod, Monomialization.gaussNorm_C_mul_prod hr
    (leadingCoeff_ne_zero.2 hf), Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun η _ => by rw [Function.comp_apply, Valuation.map_sub_swap]

/-- `|f(x)| = |lc f| ∏_η |x - η|` over the roots of `f`. -/
theorem absVal_eval_eq_prod_roots (f : Polynomial (HahnSeries ℝ κ)) :
    absVal (f.eval x) = absVal f.leadingCoeff * (f.roots.map fun η => absVal (x - η)).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := f))]
  rw [eval_mul, eval_C, eval_multiset_prod, map_mul, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun η _ => by simp

/-- The index of the Gauss norm of radius `r` of the Taylor expansion at `x` counts the roots of `f` in the closed ball of radius `r` around `x`. -/
theorem gaussIndex_taylor (hr : 0 < r) {f : Polynomial (HahnSeries ℝ κ)} (hf : f ≠ 0) :
    Monomialization.gaussIndex absVal r (taylor x f) =
      Multiset.card (f.roots.filter fun η => absVal (x - η) ≤ r) := by
  rw [taylor_eq_C_mul_prod, Monomialization.gaussIndex_C_mul_prod hr (leadingCoeff_ne_zero.2 hf),
    Multiset.filter_map, Multiset.card_map]
  congr 2
  ext η
  simp [Valuation.map_sub_swap]

/-- `ω_r(f) = |f(x)|` if and only if every root of `f` is at distance at least `r` from `x`. -/
theorem ballVal_eq_absVal_eval_iff (hr : 0 < r) {f : Polynomial (HahnSeries ℝ κ)} (hf : f ≠ 0) :
    ballVal x r f = absVal (f.eval x) ↔ ∀ η ∈ f.roots, r ≤ absVal (x - η) := by
  rw [ballVal_eq_prod_roots hr hf, absVal_eval_eq_prod_roots]
  refine ⟨fun h η hη => ?_, fun h => ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hη
    rw [hs, Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons,
      max_eq_left hlt.le] at h
    have hc : 0 < absVal f.leadingCoeff :=
      zero_lt_iff.2 ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hf))
    have hp : 0 < (s.map fun η => max r (absVal (x - η))).prod :=
      Multiset.prod_pos fun a ha => by
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 ha
        exact hr.trans_le (le_max_left _ _)
    have hle : (s.map fun η => absVal (x - η)).prod ≤ (s.map fun η => max r (absVal (x - η))).prod :=
      Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun η _ => le_max_right _ _
    exact (mul_lt_mul_of_pos_left (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt hle zero_le hp)
      hc).ne' h
  · congr 2
    exact Multiset.map_congr rfl fun η hη => max_eq_right (h η hη)

theorem gaussIndex_taylor_eq_zero (hr : 0 < r) {f : Polynomial (HahnSeries ℝ κ)} (hf : f ≠ 0)
    (h : ∀ η ∈ f.roots, r < absVal (x - η)) :
    Monomialization.gaussIndex absVal r (taylor x f) = 0 := by
  rw [gaussIndex_taylor hr hf, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  exact fun η hη => (h η hη).not_ge

/-- **Orthogonality (K0).** Let `a` have a root in the closed ball of radius `r > 0` around `x`, and let no `b_t` have a root there. Then `ω_r(∑_t b_t a^t) = max_t ω_r(b_t) ω_r(a)^t`. The terms with `b_t ≠ 0` have distinct indices `t s`, where `s ≥ 1` counts the roots of `a` in the ball, so the largest index among the dominant terms survives in the sum. -/
theorem ballVal_sum_mul_pow (hr : 0 < r) {a : Polynomial (HahnSeries ℝ κ)}
    (ha : ∃ η ∈ a.roots, absVal (x - η) ≤ r) (S : Finset ℕ) (b : ℕ → Polynomial (HahnSeries ℝ κ))
    (hb : ∀ t, ∀ η ∈ (b t).roots, r < absVal (x - η)) :
    ballVal x r (∑ t ∈ S, b t * a ^ t) = S.sup fun t => ballVal x r (b t) * ballVal x r a ^ t := by
  classical
  have ha0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨η, hη, -⟩ := ha
    simp at hη
  have htn : ∀ p : Polynomial (HahnSeries ℝ κ), p ≠ 0 → taylor x p ≠ 0 := fun p hp =>
    mt (taylor_eq_zero _ _).1 hp
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ≥0, ∀ t, m t = ballVal x r (b t) * ballVal x r a ^ t :=
    ⟨fun t => ballVal x r (b t) * ballVal x r a ^ t, fun _ => rfl⟩
  have hterm : ∀ t, ballVal x r (b t * a ^ t) = m t := fun t => by rw [map_mul, map_pow, hm]
  obtain ⟨s, hsdef⟩ : ∃ s, Monomialization.gaussIndex absVal r (taylor x a) = s := ⟨_, rfl⟩
  have hs : 0 < s := by
    obtain ⟨η, hη, hle⟩ := ha
    rw [← hsdef, gaussIndex_taylor hr ha0, Multiset.card_pos_iff_exists_mem]
    exact ⟨η, Multiset.mem_filter.2 ⟨hη, hle⟩⟩
  have hidx : ∀ t, b t ≠ 0 →
      Monomialization.gaussIndex absVal r (taylor x (b t * a ^ t)) = t * s := fun t h => by
    have hpow : ∀ n, Monomialization.gaussIndex absVal r (taylor x (a ^ n)) = n * s := fun n => by
      induction n with
      | zero => rw [pow_zero, taylor_one, Monomialization.gaussIndex_C hr one_ne_zero, zero_mul]
      | succ n ih =>
        rw [pow_succ, taylor_mul, Monomialization.gaussIndex_mul hr (htn _ (pow_ne_zero n ha0))
          (htn _ ha0), ih, hsdef, add_mul, one_mul]
    rw [taylor_mul, Monomialization.gaussIndex_mul hr (htn _ h) (htn _ (pow_ne_zero t ha0)), hpow,
      gaussIndex_taylor_eq_zero hr h (hb t), zero_add]
  have hne : ∀ t, 0 < m t → b t ≠ 0 := fun t h h0 => by
    rw [hm, h0, map_zero, zero_mul] at h
    exact lt_irrefl _ h
  rw [Finset.sup_congr rfl fun t _ => (hm t).symm]
  refine le_antisymm ((ballVal_sum_le _ _).trans (Finset.sup_mono_fun fun t _ => (hterm t).le)) ?_
  obtain ⟨M, hM'⟩ : ∃ M, S.sup m = M := ⟨_, rfl⟩
  have hleM : ∀ t ∈ S, m t ≤ M := fun t ht => hM' ▸ Finset.le_sup ht
  rw [hM']
  rcases eq_zero_or_pos M with hM | hM
  · rw [hM]
    exact zero_le
  have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h => by
    rw [← hM', h, Finset.sup_empty] at hM
    exact not_lt_bot hM
  obtain ⟨t₀, ht₀S, ht₀⟩ := Finset.exists_mem_eq_sup S hS m
  rw [hM'] at ht₀
  set T := S.filter fun t => m t = M
  have hT : T.Nonempty := ⟨t₀, Finset.mem_filter.2 ⟨ht₀S, ht₀.symm⟩⟩
  obtain ⟨ht₁S, ht₁⟩ := Finset.mem_filter.1 (T.max'_mem hT)
  set t₁ := T.max' hT
  have hb₁ : b t₁ ≠ 0 := hne t₁ (ht₁ ▸ hM)
  obtain ⟨e, he⟩ : ∃ e, e = t₁ * s := ⟨_, rfl⟩
  have hc₁ : absVal ((taylor x (b t₁ * a ^ t₁)).coeff e) * r ^ e = M := by
    rw [← ht₁, ← hterm t₁, ballVal_apply, he, ← hidx t₁ hb₁]
    exact (Monomialization.gaussIndex_spec hr (htn _ (mul_ne_zero hb₁ (pow_ne_zero _ ha0)))).1
  have hlt : ∀ t ∈ S, t ≠ t₁ → absVal ((taylor x (b t * a ^ t)).coeff e) * r ^ e < M :=
    fun t htS ht => by
    have hle : absVal ((taylor x (b t * a ^ t)).coeff e) * r ^ e ≤ m t :=
      (hterm t) ▸ Monomialization.le_gaussNorm _ e
    rcases (hleM t htS).lt_or_eq with hmt | hmt
    · exact hle.trans_lt hmt
    have htt : t < t₁ := (T.le_max' t (Finset.mem_filter.2 ⟨htS, hmt⟩)).lt_of_ne ht
    have hbt : b t ≠ 0 := hne t (hmt ▸ hM)
    rw [← hmt, ← hterm t, ballVal_apply]
    refine (Monomialization.gaussIndex_spec hr (htn _ (mul_ne_zero hbt (pow_ne_zero _ ha0)))).2
      e ?_
    rw [hidx t hbt, he]
    exact Nat.mul_lt_mul_of_pos_right htt hs
  have hval : absVal ((taylor x (∑ t ∈ S, b t * a ^ t)).coeff e) =
      absVal ((taylor x (b t₁ * a ^ t₁)).coeff e) := by
    rw [map_sum, finsetSum_coeff]
    refine Valuation.map_sum_eq_of_lt _ ht₁S fun t ht => ?_
    obtain ⟨htS, hne⟩ := Finset.mem_sdiff.1 ht
    refine lt_of_mul_lt_mul_right (a := r ^ e) ?_ zero_le
    rw [hc₁]
    exact hlt t htS fun h => hne (Finset.mem_singleton.2 h)
  calc M = absVal ((taylor x (∑ t ∈ S, b t * a ^ t)).coeff e) * r ^ e := by rw [hval, hc₁]
    _ ≤ ballVal x r (∑ t ∈ S, b t * a ^ t) := Monomialization.le_gaussNorm _ e

/-- Orthogonality of the expansion along `Q`: if the monic `Q` has a root in the closed ball of radius `r > 0` around `x` and no digit of `f` along `Q` has one, then `ω_r(f) = max_t |a_t(x)| ω_r(Q)^t` over the digits `a_t`. -/
theorem ballVal_eq_sup_qAdicDigit (hr : 0 < r) {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (hQ1 : 0 < Q.natDegree) (hQr : ∃ η ∈ Q.roots, absVal (x - η) ≤ r)
    (f : Polynomial (HahnSeries ℝ κ))
    (hdig : ∀ t, ∀ η ∈ (qAdicDigit Q f t).roots, r < absVal (x - η)) :
    ballVal x r f = (Finset.range (f.natDegree + 1)).sup fun t =>
      absVal ((qAdicDigit Q f t).eval x) * ballVal x r Q ^ t := by
  conv_lhs => rw [sum_qAdicDigit hQ hQ1 f]
  rw [ballVal_sum_mul_pow hr hQr _ _ hdig]
  refine Finset.sup_congr rfl fun t _ => ?_
  by_cases h : qAdicDigit Q f t = 0
  · rw [h, map_zero, eval_zero, map_zero]
  · rw [(ballVal_eq_absVal_eval_iff hr h).2 fun η hη => (hdig t η hη).le]

variable {k : Type u} [Field k] [Algebra k κ] {L : IntermediateField k (HahnSeries ℝ κ)}

/-- **(K): truncation is a ball valuation.** Let `Q` be monic with coefficients in `L`, with every root at distance at least `r > 0` from `x` and some root at distance at most `r`, and let every root of every nonzero polynomial over `L` of smaller degree be at distance above `r`. Then the truncated value along `Q` is `ω_r` on polynomials over `L`. -/
theorem qAdicAbs_eq_ballVal (hr : 0 < r) {Q : Polynomial (HahnSeries ℝ κ)} (hQ : Q.Monic)
    (hQ1 : 0 < Q.natDegree) (hQL : ∀ j, Q.coeff j ∈ L)
    (hQr : ∀ η ∈ Q.roots, r ≤ absVal (x - η)) (hQr' : ∃ η ∈ Q.roots, absVal (x - η) ≤ r)
    (hlow : ∀ b : Polynomial (HahnSeries ℝ κ), (∀ j, b.coeff j ∈ L) → b ≠ 0 →
      b.natDegree < Q.natDegree → ∀ η ∈ b.roots, r < absVal (x - η))
    {f : Polynomial (HahnSeries ℝ κ)} (hfL : ∀ j, f.coeff j ∈ L) :
    qAdicAbs x Q f = ballVal x r f := by
  have hdig : ∀ t, ∀ η ∈ (qAdicDigit Q f t).roots, r < absVal (x - η) := fun t η hη => by
    have h0 : qAdicDigit Q f t ≠ 0 := fun h => by simp [h] at hη
    exact hlow _ (coeff_qAdicDigit_mem hQ hQL hfL t) h0 (natDegree_qAdicDigit_lt hQ hQ1 f t) η hη
  rw [ballVal_eq_sup_qAdicDigit hr hQ hQ1 hQr' f hdig,
    (ballVal_eq_absVal_eval_iff hr hQ.ne_zero).2 hQr]
  rfl

end AlgClosed

end Singularity.Charts

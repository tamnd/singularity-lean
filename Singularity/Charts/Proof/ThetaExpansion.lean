/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaTower
import Singularity.Charts.Proof.FarDistance

/-!
# Expansions of the chart tower at Gauss points

This file is item Θ4-b2 of route Θ for Statement C. The push of Θ4 evaluates the chart tower at a Gauss tuple `s` of common radius `t` over `L(a)`, with `-log t` outside the `ℚ`-span of the orders of `L(a)`. When the tower over the inclusion is a convergent power series `Σ_n b_n s^n` with coefficients `b_n` that are limits of elements of `L(a)` and constant term `b_0` near `f`, so that `|b_0| = |f|`, the value at `s` is the largest term `|b_n| t^{|n|}`. So if the value of `f` goes up, the largest term has `n ≠ 0`, and the order of the value is outside the span. This is the witness order that the corank drop of the push needs.

## Main definitions

* `Charts.ChartTowerθ.HasExpansion`: over the inclusion, the tower is a convergent power series in `s` on `|s| ≤ ρ`, with constant term near `f` and coefficients in the closure of `L(a)`.
* `Charts.ChartTowerθ.HasLaurentExpansion`: over the inclusion, at Gauss tuples of common radius `t ∈ (1, ρ]`, the tower is one convergent Laurent series in `s`, with coefficients bounded by `|f|` and in the closure of `L(a)`; the same series converges on the region `|s_{i₀}| = t ≥ |s_j|` of each outer patch, axis points included. This is the form that the split tower of Θ3 gives; `HasExpansion` is kept until its consumers move to it.

## Main statements

* `Charts.IsGaussTuple.absVal_sum_eq_of_approx`: at a Gauss tuple of common radius `t` over `F`, a finite sum `Σ_n b_n s^n` with coefficients that are limits of elements of `F` has the absolute value `max_n |b_n| t^{|n|}`.
* `Charts.IsGaussTuple.absVal_of_tendsto_sum`: the same for a convergent sum: every term is at most the value, and a non-zero value is attained by a term.
* `Charts.IsGaussTuple.order_not_mem_span_of_tendsto_sum`: if the value of the sum is larger than its constant term and `-log t` is outside the `ℚ`-span of the orders of `F`, the order of the value is outside that span.
* `Charts.IsGaussTuple.span_orders_adjoinTuple`: adjoining a Gauss tuple of radius `1` keeps the `ℚ`-span of the orders.
* `Charts.absVal_eq_of_sub_le_mul`: an element near `y` has the absolute value of `y`.
* `Charts.ChartTowerθ.absVal_eval_of_hasExpansion` and `Charts.ChartTowerθ.order_eval_not_mem_span`: the two statements for the chart tower.
* `Charts.IsGaussTuple.absVal_laurentSum`, `Charts.IsGaussTuple.absVal_of_tendsto_laurentSum`, `Charts.IsGaussTuple.order_not_mem_span_of_tendsto_laurentSum`: the same for Laurent sums, `n ∈ ℤ^e`. The dominant term now needs `|b_n| ≤ c < |v|` to have `Σ n ≠ 0`.
* `Charts.ChartTowerθ.absVal_eval_of_hasLaurentExpansion` and `Charts.ChartTowerθ.order_eval_not_mem_span_of_laurent`: the two statements for a chart tower with a Laurent expansion.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

local notation "Ω" => HahnSeries ℝ κ

/-- At a Gauss tuple `s` of common radius `t`, `|x s^n| = |x| t^{|n|}`. -/
theorem IsGaussTuple.absVal_mul_prod {F : IntermediateField k Ω} {e : ℕ} {s : Fin e → Ω}
    {t : ℝ≥0} (hs : IsGaussTuple F s fun _ => t) (x : Ω) (n : Fin e → ℕ) :
    absVal (x * ∏ i, s i ^ n i) = absVal x * t ^ (∑ i, n i) := by
  simp only [map_mul, map_prod, map_pow, hs.absVal_eq, Finset.prod_pow_eq_pow_sum]

/-- **Finite sums at a Gauss tuple.** At a Gauss tuple `s` of common radius `t` over `F`, a finite
sum `Σ_{n ∈ M} y_n s^n` with `y_n ∈ F` has the absolute value `max_{n ∈ M} |y_n| t^{|n|}`. -/
theorem IsGaussTuple.absVal_sum_eq {F : IntermediateField k Ω} {e : ℕ} {s : Fin e → Ω}
    {t : ℝ≥0} (hs : IsGaussTuple F s fun _ => t) (M : Finset (Fin e → ℕ)) (y : (Fin e → ℕ) → F) :
    absVal (∑ n ∈ M, (y n : Ω) * ∏ i, s i ^ n i) =
      M.sup fun n => absVal (y n : Ω) * t ^ (∑ i, n i) := by
  classical
  set P : MvPolynomial (Fin e) F :=
    ∑ n ∈ M, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm n) (y n) with hP
  have hval : MvPolynomial.aeval s P = ∑ n ∈ M, (y n : Ω) * ∏ i, s i ^ n i := by
    rw [hP, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_pow]
    rfl
  have hcoeff (d : Fin e →₀ ℕ) : P.coeff d = if (d : Fin e → ℕ) ∈ M then y d else 0 := by
    rw [hP, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Equiv.symm_apply_eq]
    exact Finset.sum_ite_eq' M (d : Fin e → ℕ) y
  rw [← hval, hs P]
  refine le_antisymm (Finset.sup_le fun d hd => ?_) (Finset.sup_le fun n hn => ?_)
  · have hd' := MvPolynomial.mem_support_iff.1 hd
    rw [hcoeff] at hd' ⊢
    split_ifs at hd' ⊢ with hM
    · rw [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum]
      exact Finset.le_sup (f := fun n => absVal (y n : Ω) * t ^ (∑ i, n i)) hM
    · exact absurd rfl hd'
  · have h := coeff_mul_le_gaussNorm P (fun _ => t) (Finsupp.equivFunOnFinite.symm n)
    rw [hcoeff, Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum] at h
    change _ ≤ gaussNorm P fun _ => t
    simpa [hn] using h

/-- **Finite sums of limits at a Gauss tuple.** At a Gauss tuple `s` of common radius `t` over
`F`, a finite sum `Σ_{n ∈ M} b_n s^n` whose coefficients `b_n` are limits of elements of `F` has
the absolute value `max_{n ∈ M} |b_n| t^{|n|}`: approximate each `b_n` closely enough that the
error is below that maximum. -/
theorem IsGaussTuple.absVal_sum_eq_of_approx {F : IntermediateField k Ω} {e : ℕ} {s : Fin e → Ω}
    {t : ℝ≥0} (hs : IsGaussTuple F s fun _ => t) {b : (Fin e → ℕ) → Ω}
    (hb : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ F, absVal (b n - y) < ε) (M : Finset (Fin e → ℕ)) :
    absVal (∑ n ∈ M, b n * ∏ i, s i ^ n i) = M.sup fun n => absVal (b n) * t ^ (∑ i, n i) := by
  set μ := M.sup fun n => absVal (b n) * t ^ (∑ i, n i) with hμdef
  have hle (n : Fin e → ℕ) (hn : n ∈ M) : absVal (b n * ∏ i, s i ^ n i) ≤ μ := by
    rw [hs.absVal_mul_prod]
    exact Finset.le_sup (f := fun n => absVal (b n) * t ^ (∑ i, n i)) hn
  rcases eq_zero_or_pos μ with hμ | hμ
  · rw [hμ]
    exact le_antisymm (Valuation.map_sum_le _ fun n hn => (hle n hn).trans hμ.le) zero_le
  have hε (n : Fin e → ℕ) : 0 < μ / (t ^ (∑ i, n i) + 1) := div_pos hμ (by positivity)
  choose y hyF hy using fun n => hb n _ (hε n)
  have herr (n : Fin e → ℕ) : absVal ((b n - y n) * ∏ i, s i ^ n i) < μ := by
    rw [hs.absVal_mul_prod]
    calc absVal (b n - y n) * t ^ (∑ i, n i)
        ≤ μ / (t ^ (∑ i, n i) + 1) * t ^ (∑ i, n i) := by gcongr; exact (hy n).le
      _ < μ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        exact mul_lt_mul_of_pos_left (lt_add_one _) hμ
  have hdiff : absVal (∑ n ∈ M, b n * ∏ i, s i ^ n i -
      ∑ n ∈ M, ((⟨y n, hyF n⟩ : F) : Ω) * ∏ i, s i ^ n i) < μ := by
    rw [← Finset.sum_sub_distrib]
    exact Valuation.map_sum_lt _ hμ.ne' fun n _ => by rw [← sub_mul]; exact herr n
  have hMne : M.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hμdef, h, Finset.sup_empty] at hμ
    exact lt_irrefl _ hμ
  have hY : absVal (∑ n ∈ M, ((⟨y n, hyF n⟩ : F) : Ω) * ∏ i, s i ^ n i) = μ := by
    rw [hs.absVal_sum_eq M fun n => ⟨y n, hyF n⟩]
    refine le_antisymm (Finset.sup_le fun n hn => ?_) ?_
    · rw [← hs.absVal_mul_prod]
      calc absVal (y n * ∏ i, s i ^ n i)
          = absVal (b n * ∏ i, s i ^ n i - (b n - y n) * ∏ i, s i ^ n i) := by
            congr 1; ring
        _ ≤ max (absVal (b n * ∏ i, s i ^ n i)) (absVal ((b n - y n) * ∏ i, s i ^ n i)) :=
          Valuation.map_sub _ _ _
        _ ≤ μ := max_le (hle n hn) (herr n).le
    · obtain ⟨n, hn, hmax⟩ := Finset.exists_mem_eq_sup M hMne
        fun n => absVal (b n) * t ^ (∑ i, n i)
      have hbn : absVal (b n * ∏ i, s i ^ n i) = μ := by rw [hs.absVal_mul_prod, hμdef, hmax]
      have hyn : absVal (y n * ∏ i, s i ^ n i) = μ := by
        rw [← hbn]
        refine Valuation.map_eq_of_sub_lt absVal ?_
        rw [← sub_mul, ← neg_sub, neg_mul, Valuation.map_neg, hbn]
        exact herr n
      calc μ = absVal (((⟨y n, hyF n⟩ : F) : Ω)) * t ^ (∑ i, n i) := by
            rw [← hs.absVal_mul_prod]; exact hyn.symm
        _ ≤ _ := Finset.le_sup (f := fun n =>
            absVal (((⟨y n, hyF n⟩ : F) : Ω)) * t ^ (∑ i, n i)) hn
  rw [← hY]
  exact Valuation.map_eq_of_sub_lt absVal (hY ▸ hdiff)

/-- **Convergent sums at a Gauss tuple.** Let `s` be a Gauss tuple of common radius `t` over `F`,
let each `b_n` be a limit of elements of `F`, and let `v` be the limit of the finite sums
`Σ_{n ∈ M} b_n s^n` along the finite sets `M`. Then every term has `|b_n| t^{|n|} ≤ |v|`, and if
`v ≠ 0` some term has `|b_n| t^{|n|} = |v|`. -/
theorem IsGaussTuple.absVal_of_tendsto_sum {F : IntermediateField k Ω} {e : ℕ} {s : Fin e → Ω}
    {t : ℝ≥0} (hs : IsGaussTuple F s fun _ => t) {b : (Fin e → ℕ) → Ω}
    (hb : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ F, absVal (b n - y) < ε) {v : Ω}
    (hv : ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℕ), ∀ M' : Finset (Fin e → ℕ), M ⊆ M' →
      absVal (v - ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε) :
    (∀ n, absVal (b n) * t ^ (∑ i, n i) ≤ absVal v) ∧
      (v ≠ 0 → ∃ n, absVal v = absVal (b n) * t ^ (∑ i, n i)) := by
  classical
  refine ⟨fun n => ?_, fun hv0 => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hc : 0 < absVal (b n) * t ^ (∑ i, n i) := lt_of_le_of_lt zero_le hlt
    obtain ⟨M, hM⟩ := hv _ hc
    have h1 := hM (insert n M) (Finset.subset_insert _ _)
    have h2 : absVal (b n) * t ^ (∑ i, n i) ≤
        absVal (∑ m ∈ insert n M, b m * ∏ i, s i ^ m i) := by
      rw [hs.absVal_sum_eq_of_approx hb]
      exact Finset.le_sup (f := fun m => absVal (b m) * t ^ (∑ i, m i)) (Finset.mem_insert_self _ _)
    have h3 : absVal (∑ m ∈ insert n M, b m * ∏ i, s i ^ m i) < absVal (b n) * t ^ (∑ i, n i) := by
      calc absVal (∑ m ∈ insert n M, b m * ∏ i, s i ^ m i)
          = absVal (v - (v - ∑ m ∈ insert n M, b m * ∏ i, s i ^ m i)) := by rw [sub_sub_cancel]
        _ ≤ max (absVal v) (absVal (v - ∑ m ∈ insert n M, b m * ∏ i, s i ^ m i)) :=
          Valuation.map_sub _ _ _
        _ < _ := max_lt hlt h1
    exact lt_irrefl _ (h2.trans_lt h3)
  · have hpos : 0 < absVal v := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hv0)
    obtain ⟨M, hM⟩ := hv _ hpos
    have hS : absVal (∑ m ∈ M, b m * ∏ i, s i ^ m i) = absVal v := by
      refine Valuation.map_eq_of_sub_lt absVal ?_
      rw [← neg_sub, Valuation.map_neg]
      exact hM M subset_rfl
    have hMne : M.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty, map_zero] at hS
      exact hpos.ne' hS.symm
    obtain ⟨n, -, hn⟩ := Finset.exists_mem_eq_sup M hMne fun m => absVal (b m) * t ^ (∑ i, m i)
    exact ⟨n, by rw [← hS, hs.absVal_sum_eq_of_approx hb, hn]⟩

/-- **The dominant term of a convergent sum.** Let `s` be a Gauss tuple of common radius `t` over
`F`, with `-log t` outside the `ℚ`-span of the orders of `F`, and let `v` be the limit of the sums
`Σ_n b_n s^n`, with coefficients `b_n` that are limits of elements of `F`. If `|b_0| < |v|`, the
order of `v` is outside that span: `|v| = |b_n| t^{|n|}` for some `n ≠ 0`, so
`ord v = ord b_n - |n| log t`. -/
theorem IsGaussTuple.order_not_mem_span_of_tendsto_sum {F : IntermediateField k Ω} {e : ℕ}
    {s : Fin e → Ω} {t : ℝ≥0} (hs : IsGaussTuple F s fun _ => t) {b : (Fin e → ℕ) → Ω}
    (hb : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ F, absVal (b n - y) < ε) {v : Ω}
    (hv : ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℕ), ∀ M' : Finset (Fin e → ℕ), M ⊆ M' →
      absVal (v - ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε)
    (hb0 : absVal (b 0) < absVal v)
    (hlog : -Real.log t ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x}) :
    v.order ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x} := by
  set S := Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x}
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hb0
    exact not_lt_zero hb0
  have hpos : 0 < absVal v := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hv0)
  obtain ⟨n, hn⟩ := (hs.absVal_of_tendsto_sum hb hv).2 hv0
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Pi.zero_apply, Finset.sum_const_zero, pow_zero, mul_one] at hn
    exact hb0.ne hn.symm
  have hm : (∑ i, n i) ≠ 0 := by
    intro h
    apply hn0
    funext i
    exact Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ i)
  have hbn : b n ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hn
    exact hpos.ne' hn
  have ht : t ≠ 0 := by
    intro h
    rw [h, zero_pow hm, mul_zero] at hn
    exact hpos.ne' hn
  obtain ⟨y, hyF, hy⟩ := hb n (absVal (b n)) (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hbn))
  have hyb : absVal y = absVal (b n) := by
    refine Valuation.map_eq_of_sub_lt absVal ?_
    rwa [← neg_sub, Valuation.map_neg]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hyb
    exact hbn ((Valuation.zero_iff _).1 hyb.symm)
  rw [← hyb, absVal_of_ne_zero hv0, absVal_of_ne_zero hy0] at hn
  have hreal := congrArg ((↑) : ℝ≥0 → ℝ) hn
  rw [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ (Real.exp_pos _).le,
    Real.coe_toNNReal _ (Real.exp_pos _).le] at hreal
  have hlogeq := congrArg Real.log hreal
  rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero _ (NNReal.coe_ne_zero.2 ht)),
    Real.log_exp, Real.log_pow] at hlogeq
  intro hmem
  apply hlog
  have hd : v.order - y.order ∈ S := S.sub_mem hmem (Submodule.subset_span ⟨y, hyF, hy0, rfl⟩)
  have hm' : ((∑ i, n i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have heq : -Real.log t = ((∑ i, n i : ℕ) : ℚ)⁻¹ • (v.order - y.order) := by
    rw [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast,
      show v.order - y.order = ((∑ i, n i : ℕ) : ℝ) * -Real.log t by linarith,
      inv_mul_cancel_left₀ hm']
  rw [heq]
  exact S.smul_mem _ hd

/-- **Orders after adjoining a Gauss tuple of radius `1`.** Every non-zero element of `L(a)`, for a
Gauss tuple `a` of radius `1` over `L`, has its order in the `ℚ`-span of the orders of `L`: the
value of a polynomial at `a` has the absolute value of one of its coefficients, and every element
of `L(a)` is a quotient of two such values. -/
theorem IsGaussTuple.order_mem_span_of_mem_adjoinTuple {L : IntermediateField k Ω} {ι : Type*}
    {a : ι → Ω} (ha : IsGaussTuple L a fun _ => 1) {z : Ω} (hz : z ∈ adjoinTuple L a)
    (hz0 : z ≠ 0) : z.order ∈ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} := by
  classical
  have key (P : MvPolynomial ι L) (hP : MvPolynomial.aeval a P ≠ 0) :
      ∃ c ∈ L, c ≠ 0 ∧ absVal (MvPolynomial.aeval a P) = absVal c := by
    have hne : P.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
      rintro rfl
      exact hP (map_zero _)
    have h1 : absVal (MvPolynomial.aeval a P) = P.support.sup fun d => absVal (P.coeff d : Ω) := by
      rw [ha P]
      simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup _ hne fun d => absVal (P.coeff d : Ω)
    refine ⟨P.coeff d, (P.coeff d).2, ?_, by rw [h1, hmax]⟩
    have := MvPolynomial.mem_support_iff.1 hd
    exact fun h => this (Subtype.ext h)
  obtain ⟨t, ht, ht0, htz⟩ := exists_mul_mem_range_aeval a hz
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 ht
  obtain ⟨P', hP'⟩ := (AlgHom.mem_range _).1 htz
  obtain ⟨c₁, hc₁L, hc₁0, hc₁⟩ := key P ht0
  obtain ⟨c₂, hc₂L, hc₂0, hc₂⟩ := key P' (hP' ▸ mul_ne_zero ht0 hz0)
  have h₁ := order_eq_of_absVal_eq ht0 hc₁0 hc₁
  have h₂ := order_eq_of_absVal_eq (mul_ne_zero ht0 hz0) hc₂0 (hP' ▸ hc₂)
  rw [HahnSeries.order_mul ht0 hz0, h₁] at h₂
  rw [show z.order = c₂.order - c₁.order by linarith]
  exact Submodule.sub_mem _ (Submodule.subset_span ⟨c₂, hc₂L, hc₂0, rfl⟩)
    (Submodule.subset_span ⟨c₁, hc₁L, hc₁0, rfl⟩)

/-- Adjoining a Gauss tuple of radius `1` keeps the `ℚ`-span of the orders. -/
theorem IsGaussTuple.span_orders_adjoinTuple {L : IntermediateField k Ω} {ι : Type*}
    {a : ι → Ω} (ha : IsGaussTuple L a fun _ => 1) :
    Submodule.span ℚ {x : ℝ | ∃ f ∈ adjoinTuple L a, f ≠ 0 ∧ f.order = x} =
      Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
  · rintro x ⟨z, hz, hz0, rfl⟩
    exact ha.order_mem_span_of_mem_adjoinTuple hz hz0
  · rintro x ⟨f, hf, hf0, rfl⟩
    exact ⟨f, le_adjoinTuple L a hf, hf0, rfl⟩

/-! ## Laurent sums

On the split tower of Θ3, the unit polydisc carries the formulas `H` and the open annulus
`1 < max |s_i| ≤ ρ` carries outer patch rings. There the tower is a Laurent series in `s`. Its
constant term is not `f`, but every coefficient is bounded by `|f|`. -/

/-- At a Gauss tuple `s` of common radius `t ≠ 0`, `|x s^n| = |x| t^{Σ n}` for `n ∈ ℤ^e`. -/
theorem IsGaussTuple.absVal_mul_zprod {F : IntermediateField k Ω} {e : ℕ} {s : Fin e → Ω}
    {t : ℝ≥0} (hs : IsGaussTuple F s fun _ => t) (ht : t ≠ 0) (x : Ω) (n : Fin e → ℤ) :
    absVal (x * ∏ i, s i ^ n i) = absVal x * t ^ (∑ i, n i) := by
  have hsum (S : Finset (Fin e)) : ∏ i ∈ S, t ^ n i = t ^ (∑ i ∈ S, n i) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zpow_add₀ ht, ih]
  rw [map_mul, map_prod, ← hsum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀, hs.absVal_eq]

/-- **Finite Laurent sums at a Gauss tuple.** At a Gauss tuple `s` of common radius `t ≠ 0` over
`F`, a finite sum `Σ_{n ∈ M} b_n s^n`, `n ∈ ℤ^e`, with coefficients that are limits of elements of
`F`, is at least each of its terms, and equal to one of them when `M` is non-empty: multiply by
`s^N` to clear the negative exponents. -/
theorem IsGaussTuple.absVal_laurentSum {F : IntermediateField k Ω} {e : ℕ} {s : Fin e → Ω}
    {t : ℝ≥0} (hs : IsGaussTuple F s fun _ => t) (ht : t ≠ 0) {b : (Fin e → ℤ) → Ω}
    (hb : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ F, absVal (b n - y) < ε) (M : Finset (Fin e → ℤ)) :
    (∀ n ∈ M, absVal (b n) * t ^ (∑ i, n i) ≤ absVal (∑ n ∈ M, b n * ∏ i, s i ^ n i)) ∧
      (M.Nonempty → ∃ n ∈ M,
        absVal (∑ n ∈ M, b n * ∏ i, s i ^ n i) = absVal (b n) * t ^ (∑ i, n i)) := by
  classical
  set N : Fin e → ℕ := fun i => M.sup fun n => (-(n i)).toNat with hNdef
  have hN (n : Fin e → ℤ) (hn : n ∈ M) (i : Fin e) : 0 ≤ n i + N i := by
    have h1 : (-(n i)).toNat ≤ N i := Finset.le_sup (f := fun n => (-(n i)).toNat) hn
    have h2 : -(n i) ≤ ((-(n i)).toNat : ℤ) := Int.self_le_toNat _
    omega
  set sh : (Fin e → ℤ) → (Fin e → ℕ) := fun n i => (n i + N i).toNat with hshdef
  have hsh (n : Fin e → ℤ) (hn : n ∈ M) (i : Fin e) : ((sh n i : ℕ) : ℤ) = n i + N i :=
    Int.toNat_of_nonneg (hN n hn i)
  have hinj : Set.InjOn sh M := by
    intro n hn n' hn' h
    funext i
    have := congrArg (fun m : Fin e → ℕ => ((m i : ℕ) : ℤ)) h
    simp only [hsh n hn, hsh n' hn'] at this
    omega
  set b' : (Fin e → ℕ) → Ω := fun m => b fun i => (m i : ℤ) - N i with hb'def
  have hb'sh (n : Fin e → ℤ) (hn : n ∈ M) : b' (sh n) = b n := by
    simp only [hb'def]
    congr 1
    funext i
    rw [hsh n hn i]
    ring
  have hb' (m : Fin e → ℕ) (ε : ℝ≥0) (hε : 0 < ε) : ∃ y ∈ F, absVal (b' m - y) < ε :=
    hb _ ε hε
  have hs0 (i : Fin e) : s i ≠ 0 := by
    intro h
    have := hs.absVal_eq i
    rw [h, map_zero] at this
    exact ht this.symm
  set u : Ω := ∏ i, s i ^ N i with hudef
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hs0 i)
  have hmono (n : Fin e → ℤ) (hn : n ∈ M) :
      b n * ∏ i, s i ^ n i = (b' (sh n) * ∏ i, s i ^ sh n i) * u⁻¹ := by
    rw [hb'sh n hn, mul_assoc, hudef, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ (hs0 i), hsh n hn i]
    congr 1
    ring
  have hsum : ∑ n ∈ M, b n * ∏ i, s i ^ n i =
      (∑ m ∈ M.image sh, b' m * ∏ i, s i ^ m i) * u⁻¹ := by
    rw [Finset.sum_image fun n hn n' hn' h => hinj hn hn' h, Finset.sum_mul]
    exact Finset.sum_congr rfl hmono
  have hterm (n : Fin e → ℤ) (hn : n ∈ M) :
      absVal (b n) * t ^ (∑ i, n i) =
        absVal (b' (sh n)) * t ^ (∑ i, sh n i) * absVal u⁻¹ := by
    rw [← hs.absVal_mul_zprod ht, hmono n hn, map_mul (absVal (κ := κ)), hs.absVal_mul_prod]
  have hS := hs.absVal_sum_eq_of_approx hb' (M.image sh)
  rw [hsum, map_mul (absVal (κ := κ)), hS]
  refine ⟨fun n hn => ?_, fun hM => ?_⟩
  · rw [hterm n hn]
    gcongr
    exact Finset.le_sup (f := fun m => absVal (b' m) * t ^ (∑ i, m i))
      (Finset.mem_image_of_mem sh hn)
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (M.image sh) (hM.image sh)
      fun m => absVal (b' m) * t ^ (∑ i, m i)
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    exact ⟨n, hn, by rw [hmax, hterm n hn]⟩

/-- **Convergent Laurent sums at a Gauss tuple.** Let `s` be a Gauss tuple of common radius
`t ≠ 0` over `F`, let each `b_n`, `n ∈ ℤ^e`, be a limit of elements of `F`, and let `v` be the limit
of the finite sums `Σ_{n ∈ M} b_n s^n`. Then every term has `|b_n| t^{Σ n} ≤ |v|`, and if `v ≠ 0`
some term has `|b_n| t^{Σ n} = |v|`. -/
theorem IsGaussTuple.absVal_of_tendsto_laurentSum {F : IntermediateField k Ω} {e : ℕ}
    {s : Fin e → Ω} {t : ℝ≥0} (hs : IsGaussTuple F s fun _ => t) (ht : t ≠ 0)
    {b : (Fin e → ℤ) → Ω} (hb : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ F, absVal (b n - y) < ε) {v : Ω}
    (hv : ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℤ), ∀ M' : Finset (Fin e → ℤ), M ⊆ M' →
      absVal (v - ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε) :
    (∀ n, absVal (b n) * t ^ (∑ i, n i) ≤ absVal v) ∧
      (v ≠ 0 → ∃ n, absVal v = absVal (b n) * t ^ (∑ i, n i)) := by
  classical
  refine ⟨fun n => ?_, fun hv0 => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hc : 0 < absVal (b n) * t ^ (∑ i, n i) := lt_of_le_of_lt zero_le hlt
    obtain ⟨M, hM⟩ := hv _ hc
    have h1 := hM (insert n M) (Finset.subset_insert _ _)
    have h2 := (hs.absVal_laurentSum ht hb (insert n M)).1 n (Finset.mem_insert_self _ _)
    have h3 : absVal (∑ m ∈ insert n M, b m * ∏ i, s i ^ m i) < absVal (b n) * t ^ (∑ i, n i) := by
      calc absVal (∑ m ∈ insert n M, b m * ∏ i, s i ^ m i)
          = absVal (v - (v - ∑ m ∈ insert n M, b m * ∏ i, s i ^ m i)) := by rw [sub_sub_cancel]
        _ ≤ max (absVal v) (absVal (v - ∑ m ∈ insert n M, b m * ∏ i, s i ^ m i)) :=
          Valuation.map_sub _ _ _
        _ < _ := max_lt hlt h1
    exact lt_irrefl _ (h2.trans_lt h3)
  · have hpos : 0 < absVal v := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hv0)
    obtain ⟨M, hM⟩ := hv _ hpos
    have hS : absVal (∑ m ∈ M, b m * ∏ i, s i ^ m i) = absVal v := by
      refine Valuation.map_eq_of_sub_lt absVal ?_
      rw [← neg_sub, Valuation.map_neg]
      exact hM M subset_rfl
    have hMne : M.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty, map_zero] at hS
      exact hpos.ne' hS.symm
    obtain ⟨n, -, hn⟩ := (hs.absVal_laurentSum ht hb M).2 hMne
    exact ⟨n, by rw [← hS, hn]⟩

/-- **The dominant term of a convergent Laurent sum.** Let `s` be a Gauss tuple of common radius
`t ≠ 0` over `F`, with `-log t` outside the `ℚ`-span of the orders of `F`, and let `v` be the limit
of the sums `Σ_n b_n s^n`, `n ∈ ℤ^e`, with coefficients that are limits of elements of `F`. If every
`|b_n|` is at most some `c < |v|`, the order of `v` is outside that span: `|v| = |b_n| t^{Σ n}` for
some `n` with `Σ n ≠ 0`, so `ord v = ord b_n - (Σ n) log t`. -/
theorem IsGaussTuple.order_not_mem_span_of_tendsto_laurentSum {F : IntermediateField k Ω}
    {e : ℕ} {s : Fin e → Ω} {t : ℝ≥0} (hs : IsGaussTuple F s fun _ => t) (ht : t ≠ 0)
    {b : (Fin e → ℤ) → Ω} (hb : ∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ F, absVal (b n - y) < ε) {v : Ω}
    (hv : ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℤ), ∀ M' : Finset (Fin e → ℤ), M ⊆ M' →
      absVal (v - ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε)
    {c : ℝ≥0} (hbc : ∀ n, absVal (b n) ≤ c) (hcv : c < absVal v)
    (hlog : -Real.log t ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x}) :
    v.order ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x} := by
  set S := Submodule.span ℚ {x : ℝ | ∃ f ∈ F, f ≠ 0 ∧ f.order = x}
  have hpos : 0 < absVal v := lt_of_le_of_lt zero_le hcv
  have hv0 : v ≠ 0 := (Valuation.ne_zero_iff _).1 hpos.ne'
  obtain ⟨n, hn⟩ := (hs.absVal_of_tendsto_laurentSum ht hb hv).2 hv0
  have hm : (∑ i, n i) ≠ 0 := by
    intro h
    rw [h, zpow_zero, mul_one] at hn
    exact lt_irrefl _ ((hbc n).trans_lt (hcv.trans_eq hn))
  have hbn : b n ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hn
    exact hpos.ne' hn
  obtain ⟨y, hyF, hy⟩ := hb n (absVal (b n)) (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hbn))
  have hyb : absVal y = absVal (b n) := by
    refine Valuation.map_eq_of_sub_lt absVal ?_
    rwa [← neg_sub, Valuation.map_neg]
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, map_zero] at hyb
    exact hbn ((Valuation.zero_iff _).1 hyb.symm)
  rw [← hyb, absVal_of_ne_zero hv0, absVal_of_ne_zero hy0] at hn
  have hreal := congrArg ((↑) : ℝ≥0 → ℝ) hn
  rw [NNReal.coe_mul, NNReal.coe_zpow, Real.coe_toNNReal _ (Real.exp_pos _).le,
    Real.coe_toNNReal _ (Real.exp_pos _).le] at hreal
  have hlogeq := congrArg Real.log hreal
  rw [Real.log_exp, Real.log_mul (Real.exp_pos _).ne' (zpow_ne_zero _ (NNReal.coe_ne_zero.2 ht)),
    Real.log_exp, Real.log_zpow] at hlogeq
  intro hmem
  apply hlog
  have hd : v.order - y.order ∈ S := S.sub_mem hmem (Submodule.subset_span ⟨y, hyF, hy0, rfl⟩)
  have hm' : ((∑ i, n i : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  have heq : -Real.log t = ((∑ i, n i : ℤ) : ℚ)⁻¹ • (v.order - y.order) := by
    rw [Rat.smul_def, Rat.cast_inv, Rat.cast_intCast,
      show v.order - y.order = ((∑ i, n i : ℤ) : ℝ) * -Real.log t by linarith,
      inv_mul_cancel_left₀ hm']
  rw [heq]
  exact S.smul_mem _ hd

/-- An element `x` within `θ |y|` of `y`, for some `θ < 1`, has the absolute value of `y`. -/
theorem absVal_eq_of_sub_le_mul {x y : Ω} {θ : ℝ≥0} (hθ : θ < 1)
    (h : absVal (x - y) ≤ θ * absVal y) : absVal x = absVal y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [map_zero, mul_zero, sub_zero, nonpos_iff_eq_zero] at h
    rw [h, map_zero]
  exact Valuation.map_eq_of_sub_lt _
    (h.trans_lt (mul_lt_of_lt_one_left ((absVal (κ := κ)).pos_iff.2 hy) hθ))

/-- **The expansion of the chart tower.** Over the inclusion, the tower is a convergent power
series in `s` on `|s| ≤ ρ`, with constant term `θ`-near `f` for some `θ < 1` and coefficients that
are limits of elements of `L(a)`. -/
def ChartTowerθ.HasExpansion {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ}
    {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (T : ChartTowerθ L a ϑ Θ) : Prop :=
  ∀ f : chartHenselSubring T.H.C a, ∃ b : (Fin e → ℕ) → Ω,
    (∃ θ : ℝ≥0, θ < 1 ∧ absVal (b 0 - (f : Ω)) ≤ θ * absVal (f : Ω)) ∧
    (∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ adjoinTuple L a, absVal (b n - y) < ε) ∧
    ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ T.ρ) → ∀ ε : ℝ≥0, 0 < ε →
      ∃ M : Finset (Fin e → ℕ), ∀ M' : Finset (Fin e → ℕ), M ⊆ M' →
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f -
          ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε

/-- **The value of the tower at a Gauss point.** If the tower has an expansion, then at a Gauss
tuple `s` of common radius `t ≤ ρ` over `L(a)` the coefficients `b` of `f` satisfy
`|b_n| t^{|n|} ≤ |eval s f|`, with equality for some `n` when the value is non-zero, and
`|b_0| = |f|`. -/
theorem ChartTowerθ.absVal_eval_of_hasExpansion {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)}
    {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion) (f : chartHenselSubring T.H.C a) {t : ℝ≥0}
    {s : Fin e → Ω} (hs : IsGaussTuple (adjoinTuple L a) s fun _ => t) (ht : t ≤ T.ρ) :
    ∃ b : (Fin e → ℕ) → Ω, absVal (b 0) = absVal (f : Ω) ∧
      (∀ n, absVal (b n) * t ^ (∑ i, n i) ≤
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f)) ∧
      (T.eval (chartHenselSubring T.H.C' a).subtype s f ≠ 0 → ∃ n,
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f) = absVal (b n) * t ^ (∑ i, n i)) := by
  obtain ⟨b, ⟨θ, hθ, hb0⟩, hcl, hsum⟩ := hT f
  exact ⟨b, absVal_eq_of_sub_le_mul hθ hb0, hs.absVal_of_tendsto_sum hcl
    (hsum s fun i => (hs.absVal_eq i).trans_le ht)⟩

/-- **The witness order of the push.** If the tower has an expansion and its value at a Gauss tuple
`s` of common radius `t ≤ ρ` over `L(a)` is larger than `|f|`, with `-log t` outside the `ℚ`-span
of the orders of `L(a)`, then the order of the value is outside that span. -/
theorem ChartTowerθ.order_eval_not_mem_span {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)}
    {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion) (f : chartHenselSubring T.H.C a) {t : ℝ≥0}
    {s : Fin e → Ω} (hs : IsGaussTuple (adjoinTuple L a) s fun _ => t) (ht : t ≤ T.ρ)
    (hlog : -Real.log t ∉
      Submodule.span ℚ {x : ℝ | ∃ g ∈ adjoinTuple L a, g ≠ 0 ∧ g.order = x})
    (hlt : absVal (f : Ω) < absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f)) :
    (T.eval (chartHenselSubring T.H.C' a).subtype s f).order ∉
      Submodule.span ℚ {x : ℝ | ∃ g ∈ adjoinTuple L a, g ≠ 0 ∧ g.order = x} := by
  obtain ⟨b, ⟨θ, hθ, hb0⟩, hcl, hsum⟩ := hT f
  exact hs.order_not_mem_span_of_tendsto_sum hcl (hsum s fun i => (hs.absVal_eq i).trans_le ht)
    ((absVal_eq_of_sub_le_mul hθ hb0).trans_lt hlt) hlog

/-- **The Laurent expansion of the chart tower.** Over the inclusion, at every Gauss tuple `s` of
common radius `t ∈ (1, ρ]` over `L(a)`, the tower is the sum of one Laurent series
`Σ_n b_n s^n`, `n ∈ ℤ^e`, whose coefficients are limits of elements of `L(a)` and are bounded by
`|f|`. The same series converges to the tower at every `s` with `|s_{i₀}| = t` and `|s_j| ≤ t` for
all `j`, the region of the outer patch `i₀`; this region contains the axis points. This is the form
of the split tower: on `1 < |s| ≤ ρ` the series is not linked to the formulas on the unit polydisc,
and the constant term is only near `f`. -/
def ChartTowerθ.HasLaurentExpansion {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ}
    {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (T : ChartTowerθ L a ϑ Θ) : Prop :=
  ∀ f : chartHenselSubring T.H.C a, ∃ b : (Fin e → ℤ) → Ω,
    (∀ n, absVal (b n) ≤ absVal (f : Ω)) ∧
    (∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ adjoinTuple L a, absVal (b n - y) < ε) ∧
    (∀ t : ℝ≥0, 1 < t → t ≤ T.ρ → ∀ s : Fin e → Ω, IsGaussTuple (adjoinTuple L a) s (fun _ => t) →
      ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℤ), ∀ M' : Finset (Fin e → ℤ), M ⊆ M' →
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f -
          ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε) ∧
    ∀ t : ℝ≥0, 1 < t → t ≤ T.ρ → ∀ (i₀ : Fin e) (s : Fin e → Ω), absVal (s i₀) = t →
      (∀ j, absVal (s j) ≤ t) →
      ∀ ε : ℝ≥0, 0 < ε → ∃ M : Finset (Fin e → ℤ), ∀ M' : Finset (Fin e → ℤ), M ⊆ M' →
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f -
          ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε

/-- **The value of the tower at a Gauss point, Laurent form.** If the tower has a Laurent
expansion, then at a Gauss tuple `s` of common radius `t ∈ (1, ρ]` over `L(a)` the coefficients
`b` of `f` satisfy `|b_n| ≤ |f|` and `|b_n| t^{Σ n} ≤ |eval s f|`, with equality for some `n` when
the value is non-zero. -/
theorem ChartTowerθ.absVal_eval_of_hasLaurentExpansion {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)}
    {T : ChartTowerθ L a ϑ Θ} (hT : T.HasLaurentExpansion) (f : chartHenselSubring T.H.C a)
    {t : ℝ≥0} {s : Fin e → Ω} (hs : IsGaussTuple (adjoinTuple L a) s fun _ => t) (ht1 : 1 < t)
    (ht : t ≤ T.ρ) :
    ∃ b : (Fin e → ℤ) → Ω, (∀ n, absVal (b n) ≤ absVal (f : Ω)) ∧
      (∀ n, absVal (b n) * t ^ (∑ i, n i) ≤
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f)) ∧
      (T.eval (chartHenselSubring T.H.C' a).subtype s f ≠ 0 → ∃ n,
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f) = absVal (b n) * t ^ (∑ i, n i)) := by
  obtain ⟨b, hbf, hcl, hsum, -⟩ := hT f
  exact ⟨b, hbf, hs.absVal_of_tendsto_laurentSum (zero_lt_one.trans ht1).ne' hcl
    (hsum t ht1 ht s hs)⟩

/-- **The witness order of the push, Laurent form.** If the tower has a Laurent expansion and its
value at a Gauss tuple `s` of common radius `t ∈ (1, ρ]` over `L(a)` is larger than `|f|`, with
`-log t` outside the `ℚ`-span of the orders of `L(a)`, then the order of the value is outside that
span: the dominant term has `|b_n| t^{Σ n} > |f| ≥ |b_n|`, so `Σ n ≠ 0`. -/
theorem ChartTowerθ.order_eval_not_mem_span_of_laurent {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)}
    {T : ChartTowerθ L a ϑ Θ} (hT : T.HasLaurentExpansion) (f : chartHenselSubring T.H.C a)
    {t : ℝ≥0} {s : Fin e → Ω} (hs : IsGaussTuple (adjoinTuple L a) s fun _ => t) (ht1 : 1 < t)
    (ht : t ≤ T.ρ)
    (hlog : -Real.log t ∉
      Submodule.span ℚ {x : ℝ | ∃ g ∈ adjoinTuple L a, g ≠ 0 ∧ g.order = x})
    (hlt : absVal (f : Ω) < absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f)) :
    (T.eval (chartHenselSubring T.H.C' a).subtype s f).order ∉
      Submodule.span ℚ {x : ℝ | ∃ g ∈ adjoinTuple L a, g ≠ 0 ∧ g.order = x} := by
  obtain ⟨b, hbf, hcl, hsum, -⟩ := hT f
  exact hs.order_not_mem_span_of_tendsto_laurentSum (zero_lt_one.trans ht1).ne' hcl
    (hsum t ht1 ht s hs) hbf hlt hlog

end Singularity.Charts

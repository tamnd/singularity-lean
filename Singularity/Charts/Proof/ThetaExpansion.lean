/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.Proof.ThetaTower
import Singularity.Charts.Proof.FarDistance

/-!
# Expansions of the chart tower at Gauss points

This file is item Θ4-b2 of route Θ for Statement C. The push of Θ4 evaluates the chart tower at a Gauss tuple `s` of common radius `t` over `L(a)`, with `-log t` outside the `ℚ`-span of the orders of `L(a)`. When the tower over the inclusion is a convergent power series `Σ_n b_n s^n` with coefficients `b_n` that are limits of elements of `L(a)` and constant term `b_0 = f`, the value at `s` is the largest term `|b_n| t^{|n|}`. So if the value of `f` goes up, the largest term has `n ≠ 0`, and the order of the value is outside the span. This is the witness order that the corank drop of the push needs.

## Main definitions

* `Charts.ChartTowerθ.HasExpansion`: over the inclusion, the tower is a convergent power series in `s` on `|s| ≤ ρ`, with constant term `f` and coefficients in the closure of `L(a)`.

## Main statements

* `Charts.IsGaussTuple.absVal_sum_eq_of_approx`: at a Gauss tuple of common radius `t` over `F`, a finite sum `Σ_n b_n s^n` with coefficients that are limits of elements of `F` has the absolute value `max_n |b_n| t^{|n|}`.
* `Charts.IsGaussTuple.absVal_of_tendsto_sum`: the same for a convergent sum: every term is at most the value, and a non-zero value is attained by a term.
* `Charts.IsGaussTuple.order_not_mem_span_of_tendsto_sum`: if the value of the sum is larger than its constant term and `-log t` is outside the `ℚ`-span of the orders of `F`, the order of the value is outside that span.
* `Charts.IsGaussTuple.span_orders_adjoinTuple`: adjoining a Gauss tuple of radius `1` keeps the `ℚ`-span of the orders.
* `Charts.ChartTowerθ.absVal_eval_of_hasExpansion` and `Charts.ChartTowerθ.order_eval_not_mem_span`: the two statements for the chart tower.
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

/-- **The expansion of the chart tower.** Over the inclusion, the tower is a convergent power
series in `s` on `|s| ≤ ρ`, with constant term `f` and coefficients that are limits of elements of
`L(a)`. -/
def ChartTowerθ.HasExpansion {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {e : ℕ}
    {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)} (T : ChartTowerθ L a ϑ Θ) : Prop :=
  ∀ f : chartHenselSubring T.H.C a, ∃ b : (Fin e → ℕ) → Ω, b 0 = f ∧
    (∀ n, ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ adjoinTuple L a, absVal (b n - y) < ε) ∧
    ∀ s : Fin e → Ω, (∀ i, absVal (s i) ≤ T.ρ) → ∀ ε : ℝ≥0, 0 < ε →
      ∃ M : Finset (Fin e → ℕ), ∀ M' : Finset (Fin e → ℕ), M ⊆ M' →
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f -
          ∑ n ∈ M', b n * ∏ i, s i ^ n i) < ε

/-- **The value of the tower at a Gauss point.** If the tower has an expansion, then at a Gauss
tuple `s` of common radius `t ≤ ρ` over `L(a)` the coefficients `b` of `f` satisfy
`|b_n| t^{|n|} ≤ |eval s f|`, with equality for some `n` when the value is non-zero. -/
theorem ChartTowerθ.absVal_eval_of_hasExpansion {L : IntermediateField k Ω} {N : ℕ}
    {a : Fin N → Ω} {e : ℕ} {ϑ : ℝ≥0} {Θ : (L →+* Ω) → (Fin e → Ω) → (L →+* Ω)}
    {T : ChartTowerθ L a ϑ Θ} (hT : T.HasExpansion) (f : chartHenselSubring T.H.C a) {t : ℝ≥0}
    {s : Fin e → Ω} (hs : IsGaussTuple (adjoinTuple L a) s fun _ => t) (ht : t ≤ T.ρ) :
    ∃ b : (Fin e → ℕ) → Ω, b 0 = f ∧
      (∀ n, absVal (b n) * t ^ (∑ i, n i) ≤
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f)) ∧
      (T.eval (chartHenselSubring T.H.C' a).subtype s f ≠ 0 → ∃ n,
        absVal (T.eval (chartHenselSubring T.H.C' a).subtype s f) = absVal (b n) * t ^ (∑ i, n i)) := by
  obtain ⟨b, hb0, hcl, hsum⟩ := hT f
  exact ⟨b, hb0, hs.absVal_of_tendsto_sum hcl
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
  obtain ⟨b, hb0, hcl, hsum⟩ := hT f
  exact hs.order_not_mem_span_of_tendsto_sum hcl (hsum s fun i => (hs.absVal_eq i).trans_le ht)
    (by rwa [hb0]) hlog

end Singularity.Charts

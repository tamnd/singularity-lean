/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Statements.StableChartFlat
import Singularity.Charts.ModelLarge
import Singularity.Charts.GaussRadius
import Singularity.Charts.Proof.CorankZeroStable
import Singularity.Charts.Proof.CorankZeroTight
import Singularity.Charts.Proof.FormalFlowExtension
import Singularity.Charts.Proof.Push
import Singularity.Charts.Proof.RescaledIntegral
import Singularity.Charts.RadiusPos
import Singularity.Monomialization.Wild.ChartsUpDownValue

/-!
# Tools for Lemma TR (tiny radius)

Lemmas for `Charts.Datum.exists_isFlatSolution_of_dropTranslations`:

* the units `x` of `L` with `w^e coeff_e α(x) / x ∈ R` for every `e` form a subgroup (`Charts.rescaledUnits`), so this property passes to products, inverses and Laurent monomials;
* stability passes from a chart to its Gauss chart at `v` for an automorphism that agrees with a stable one on a field containing the chart ring (`Charts.isStableAt_gaussChart_of_eqOn`);
* a radius `c` below finitely many positive reals with `-log c` outside the `ℚ`-span of the orders of a finitely generated field (`Charts.exists_tinyRadius`);
* clause (3b) of Statement C at the chart built from a Gauss variable `v` of tiny radius (`Charts.rescaled_integral_tinyRadius`): `v^e coeff_e α(f) / b = (v / (d b)) (v / d)^(e-1) d^e coeff_e α(f)`.
-/

open NNReal

universe u

namespace Singularity.Charts

open scoped Classical

open Monomialization

section Local

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

section Rescaling

variable {L : IntermediateField k (HahnSeries ℝ κ)} (α : L →+* PowerSeries L)
  (hα0 : ∀ f : L, PowerSeries.constantCoeff (α f) = f) (w : L)
  (R : Subalgebra k (HahnSeries ℝ κ))

include hα0 in
/-- The coefficient of `X^0` in `α(x)` is `x` when `α` has constant coefficient the identity. -/
theorem seriesCoeff_zero_of_mem {x : HahnSeries ℝ κ} (hx : x ∈ L) : seriesCoeff L α 0 x = x := by
  rw [seriesCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0, ofAmbient_of_mem hx]

/-- The series `α(x)(wX) y` lies in `R[[X]]` exactly when `w^e coeff_e α(x) y ∈ R` for every `e`. -/
theorem rescale_mul_C_mem_seriesSubring_iff (x y : L) :
    PowerSeries.rescale w (α x) * PowerSeries.C y ∈ seriesSubring L R ↔
      ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e x * y ∈ R := by
  refine forall_congr' fun e => ?_
  rw [PowerSeries.coeff_mul_C, IntermediateField.coe_mul, coe_coeff_rescale]

include hα0 in
/-- The constant coefficient of `α(x)(wX) y` is `x y`. -/
theorem constantCoeff_rescale_mul_C (x y : L) :
    PowerSeries.constantCoeff (PowerSeries.rescale w (α x) * PowerSeries.C y) = x * y := by
  rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hα0]

include hα0 in
/-- The units `x` of `L` with `w^e coeff_e α(x) / x ∈ R` for every `e`, those for which `α(x)(wX) / x` lies in `R[[X]]`. They form a subgroup of `Lˣ`. -/
def rescaledUnits : Subgroup Lˣ where
  carrier := {x | PowerSeries.rescale w (α x) * PowerSeries.C ((x⁻¹ : Lˣ) : L) ∈ seriesSubring L R}
  one_mem' := by
    simp only [Set.mem_ofPred_eq]
    rw [inv_one, Units.val_one, map_one, map_one, map_one, mul_one]
    exact one_mem _
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at hx hy ⊢
    have h := mul_mem hx hy
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul]
    convert h using 1
    ring
  inv_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have hF0 := constantCoeff_rescale_mul_C α hα0 w (x : L) ((x⁻¹ : Lˣ) : L)
    rw [Units.mul_inv] at hF0
    refine mem_seriesSubring_of_mul_eq (F := PowerSeries.rescale w (α x) *
      PowerSeries.C ((x⁻¹ : Lˣ) : L)) ?_ hx (one_mem _) (by rw [hF0]; exact one_ne_zero)
      (by rw [hF0]; simp)
    rw [inv_inv]
    calc _ = PowerSeries.rescale w (α ((x * x⁻¹ : Lˣ) : L)) *
          PowerSeries.C ((x⁻¹ * x : Lˣ) : L) := by
          rw [Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul]
          ring
      _ = 1 := by simp

include hα0 in
/-- A unit `x` of `L` lies in `Charts.rescaledUnits` exactly when `w^e coeff_e α(x) / x ∈ R` for every `e`. -/
theorem mem_rescaledUnits {x : Lˣ} : x ∈ rescaledUnits α hα0 w R ↔
    ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (x : L) / (x : L) ∈ R := by
  change PowerSeries.rescale w (α x) * PowerSeries.C ((x⁻¹ : Lˣ) : L) ∈ seriesSubring L R ↔ _
  refine (rescale_mul_C_mem_seriesSubring_iff α w R _ _).trans (forall_congr' fun e => ?_)
  rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv, div_eq_mul_inv]

include hα0 in
/-- If `w^e coeff_e α(b) / b ∈ R` and `w^e coeff_e α(x b) / b ∈ R` for every `e`, then `w^e coeff_e α(x) ∈ R` for every `e`: `α(x)(wX)` is the quotient of `α(x b)(wX) / b` by `α(b)(wX) / b`, whose constant coefficient is `1`. -/
theorem rescaled_mem_of_mul {x b : L} (hb0 : b ≠ 0)
    (hb : ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e b / b ∈ R)
    (h : ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e ((x : HahnSeries ℝ κ) * b) / b ∈ R)
    (e : ℕ) : (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e x ∈ R := by
  have hF0 := constantCoeff_rescale_mul_C α hα0 w b b⁻¹
  rw [mul_inv_cancel₀ hb0] at hF0
  have hG : PowerSeries.rescale w (α x) ∈ seriesSubring L R := by
    refine mem_seriesSubring_of_mul_eq (F := PowerSeries.rescale w (α b) * PowerSeries.C b⁻¹)
      (H := PowerSeries.rescale w (α (x * b)) * PowerSeries.C b⁻¹) ?_ ?_ ?_
      (by rw [hF0]; exact one_ne_zero) (by rw [hF0]; simp)
    · rw [map_mul, map_mul]
      ring
    · refine (rescale_mul_C_mem_seriesSubring_iff α w R _ _).2 fun e => ?_
      rw [IntermediateField.coe_inv, ← div_eq_mul_inv]
      exact hb e
    · refine (rescale_mul_C_mem_seriesSubring_iff α w R _ _).2 fun e => ?_
      rw [IntermediateField.coe_inv, ← div_eq_mul_inv, IntermediateField.coe_mul]
      exact h e
  have := hG e
  rwa [coe_coeff_rescale] at this

include hα0 in
/-- If `w^e coeff_e α(b) / b ∈ R` and `w^e coeff_e α(x b) / (x b) ∈ R` for every `e`, with `x, b ≠ 0`, then `w^e coeff_e α(x) / x ∈ R` for every `e`. -/
theorem rescaled_div_mem_of_mul_div {x b : L} (hx : x ≠ 0) (hb : b ≠ 0)
    (hbR : ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e b / b ∈ R)
    (hxb : ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e ((x : HahnSeries ℝ κ) * b) /
      ((x : HahnSeries ℝ κ) * b) ∈ R) (e : ℕ) :
    (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e x / x ∈ R := by
  have hB : Units.mk0 b hb ∈ rescaledUnits α hα0 w R := (mem_rescaledUnits α hα0 w R).2 hbR
  have hXB : Units.mk0 x hx * Units.mk0 b hb ∈ rescaledUnits α hα0 w R :=
    (mem_rescaledUnits α hα0 w R).2 hxb
  have hX := mul_mem hXB (inv_mem hB)
  rw [mul_inv_cancel_right] at hX
  exact (mem_rescaledUnits α hα0 w R).1 hX e

include hα0 in
/-- If `w^e coeff_e α(x) / x ∈ R` and `w^e coeff_e α(y) / y ∈ R` for every `e`, with `x, y ≠ 0` in `L`, then the same holds for `x y`. -/
theorem rescaled_div_mem_mul {x y : HahnSeries ℝ κ} (hxL : x ∈ L) (hyL : y ∈ L) (hx : x ≠ 0)
    (hy : y ≠ 0) (hxR : ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e x / x ∈ R)
    (hyR : ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e y / y ∈ R) (e : ℕ) :
    (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (x * y) / (x * y) ∈ R := by
  have hX : Units.mk0 (⟨x, hxL⟩ : L) (fun h => hx (congrArg Subtype.val h)) ∈
      rescaledUnits α hα0 w R := (mem_rescaledUnits α hα0 w R).2 hxR
  have hY : Units.mk0 (⟨y, hyL⟩ : L) (fun h => hy (congrArg Subtype.val h)) ∈
      rescaledUnits α hα0 w R := (mem_rescaledUnits α hα0 w R).2 hyR
  have h := (mem_rescaledUnits α hα0 w R).1 (mul_mem hX hY) e
  rwa [Units.val_mul, Units.val_mk0, Units.val_mk0, IntermediateField.coe_mul] at h

include hα0 in
/-- If `w^e coeff_e α(x) / x ∈ R` for every `e`, with `x ≠ 0` in `L`, then the same holds for every power `x^n`, `n ∈ ℤ`. -/
theorem rescaled_div_mem_zpow {x : HahnSeries ℝ κ} (hxL : x ∈ L) (hx : x ≠ 0)
    (hxR : ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e x / x ∈ R) (n : ℤ) (e : ℕ) :
    (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (x ^ n) / x ^ n ∈ R := by
  have hX : Units.mk0 (⟨x, hxL⟩ : L) (fun h => hx (congrArg Subtype.val h)) ∈
      rescaledUnits α hα0 w R := (mem_rescaledUnits α hα0 w R).2 hxR
  have hz : (((⟨x, hxL⟩ : L) ^ n : L) : HahnSeries ℝ κ) = x ^ n := map_zpow₀ L.val _ n
  have h := (mem_rescaledUnits α hα0 w R).1 (zpow_mem hX n) e
  rwa [Units.val_zpow_eq_zpow_val, Units.val_mk0, hz] at h

include hα0 in
/-- If `w^e coeff_e α(z_i) / z_i ∈ R` for every `i` and `e`, with `z_i ≠ 0` in `L`, then the same holds for every Laurent monomial `∏ z_i^(m_i)`. -/
theorem rescaled_div_mem_prod_zpow {ι : Type*} [Fintype ι] {z : ι → HahnSeries ℝ κ}
    (hzL : ∀ i, z i ∈ L) (hz : ∀ i, z i ≠ 0)
    (h : ∀ i e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (z i) / z i ∈ R) (m : ι → ℤ)
    (e : ℕ) :
    (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e (∏ i, z i ^ m i) / ∏ i, z i ^ m i ∈ R := by
  have h1 : ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e 1 / 1 ∈ R := fun e => by
    have h := (mem_rescaledUnits α hα0 w R).1 (one_mem (rescaledUnits α hα0 w R)) e
    rwa [Units.val_one, IntermediateField.coe_one] at h
  refine (Finset.prod_induction (fun i => z i ^ m i) (fun x => x ∈ L ∧ x ≠ 0 ∧
    ∀ e, (w : HahnSeries ℝ κ) ^ e * seriesCoeff L α e x / x ∈ R) ?_ ⟨one_mem _, one_ne_zero, h1⟩
    fun i _ => ⟨zpow_mem (hzL i) _, zpow_ne_zero _ (hz i),
      rescaled_div_mem_zpow α hα0 w R (hzL i) (hz i) (h i) (m i)⟩).2.2 e
  rintro x y ⟨hxL, hx0, hx⟩ ⟨hyL, hy0, hy⟩
  exact ⟨mul_mem hxL hyL, mul_ne_zero hx0 hy0, rescaled_div_mem_mul α hα0 w R hxL hyL hx0 hy0 hx hy⟩

end Rescaling

/-- A flow `g` that agrees on a set `E ⊇ R_{C₀}` with a flow `g₀` stable at `C₀` and mapping `E` onto itself, and that fixes `a`, is stable at the Gauss chart `C₀[v]` once `g(v) / v` and `g⁻¹(v) / v` lie in its ring `H`. -/
theorem isStableAt_gaussChart_of_eqOn {N : ℕ} {a : Fin N → HahnSeries ℝ κ} {C₀ : Chart k κ}
    {E : Set (HahnSeries ℝ κ)} {g g₀ : HahnSeries ℝ κ ≃+* HahnSeries ℝ κ} {v : HahnSeries ℝ κ}
    (h₀ : IsStableAt C₀ a g₀) (hRE : (C₀.ring : Set (HahnSeries ℝ κ)) ⊆ E) (hE : g₀ '' E = E)
    (hgE : ∀ x ∈ E, g x = g₀ x) (hg : IsIsometric g) (ha : ∀ i, g (a i) = a i)
    (hz : ∀ i, C₀.z i ≠ 0) (hzR : ∀ i, C₀.z i ∈ C₀.ring) (hv : v ≠ 0)
    (hgv : g v / v ∈ chartHensel (gaussChart C₀ v) a)
    (hgv' : g.symm v / v ∈ chartHensel (gaussChart C₀ v) a) :
    IsStableAt (gaussChart C₀ v) a g := by
  have hRH : ∀ x ∈ C₀.ring, x ∈ chartHensel C₀ a := fun x hx =>
    le_hensClosure _ (Subring.subset_closure (Or.inl hx))
  have hsymm : ∀ x ∈ E, g.symm x = g₀.symm x := by
    intro x hx
    rw [← hE] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [RingEquiv.symm_apply_apply, ← hgE y hy, RingEquiv.symm_apply_apply]
  have hH : ∀ x ∈ chartHensel C₀ a, g₀.symm x ∈ chartHensel C₀ a := by
    intro x hx
    rw [← h₀.1] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [RingEquiv.symm_apply_apply]
  refine isStableAt_gaussChart ⟨image_chartHensel_eq_of_le_localRing (D := C₀.model) le_rfl hg
    ha (fun x hx => ?_) (fun x hx => ?_), fun i => ?_⟩ hg ha hz hv hgv hgv'
  · have hxR := mem_localRing_of_mem hx
    rw [hgE x (hRE hxR), ← h₀.1]
    exact ⟨x, hRH x hxR, rfl⟩
  · have hxR := mem_localRing_of_mem hx
    rw [hsymm x (hRE hxR)]
    exact hH x (hRH x hxR)
  · rw [hgE _ (hRE (hzR i))]
    exact h₀.2 i

/-- If `d^e s_e ∈ R` for every `e`, `s_0 / b ∈ R`, `v / (d b) ∈ R` and `v / d ∈ R`, then `v^e s_e / b ∈ R` for every `e`: for `e ≥ 1` it is `(v / (d b)) (v / d)^(e-1) d^e s_e`. -/
theorem pow_mul_div_mem {R : Subalgebra k (HahnSeries ℝ κ)} {d b v : HahnSeries ℝ κ}
    {s : ℕ → HahnSeries ℝ κ} (hd : d ≠ 0) (hs : ∀ e, d ^ e * s e ∈ R) (h0 : s 0 / b ∈ R)
    (hvdb : v / (d * b) ∈ R) (hvd : v / d ∈ R) (e : ℕ) : v ^ e * s e / b ∈ R := by
  rcases e with _ | n
  · simpa using h0
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have : v ^ (n + 1) * s (n + 1) / b = v / (d * b) * (v / d) ^ n * (d ^ (n + 1) * s (n + 1)) := by
    rw [div_pow]
    field_simp
    ring
  rw [this]
  exact mul_mem (mul_mem hvdb (pow_mem hvd n)) (hs _)

/-- If `|u| = c > 0` and `-log c` is outside the `ℚ`-span of the orders of the non-zero elements of `L`, then no positive power of `|u|` is an absolute value of `L`. -/
theorem absVal_pow_notMem_valueSet {L : IntermediateField k (HahnSeries ℝ κ)}
    {u : HahnSeries ℝ κ} {c : ℝ≥0} (hu : absVal u = c) (hc : 0 < c)
    (hlog : -Real.log c ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x})
    (e : ℕ) (he : 0 < e) : absVal u ^ e ∉ valueSet L := by
  rintro ⟨f, hf, hf0, hfe⟩
  apply hlog
  have h1 : Real.exp (-f.order) = (c : ℝ) ^ e := by
    have := congrArg (fun t : ℝ≥0 => (t : ℝ)) hfe
    simpa only [absVal_of_ne_zero hf0, hu, NNReal.coe_pow,
      Real.coe_toNNReal _ (Real.exp_pos _).le] using this
  have hc' : (0 : ℝ) < c := hc
  have h2 : -Real.log c = (((1 : ℚ) / e : ℚ) : ℝ) * f.order := by
    have := congrArg Real.log h1
    rw [Real.log_exp, Real.log_pow] at this
    have he' : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 he.ne'
    push_cast
    field_simp
    linarith
  have := Submodule.smul_mem (Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x})
    ((1 : ℚ) / e) (Submodule.subset_span ⟨f, hf, hf0, rfl⟩)
  rwa [Rat.smul_def, ← h2] at this

/-- A radius `0 < c < 1` below finitely many positive reals `t_i`, with `-log c` outside the `ℚ`-span of the orders of a finitely generated field `L`. -/
theorem exists_tinyRadius {L : IntermediateField k (HahnSeries ℝ κ)} (hL : L.FG) {ι : Type*}
    [Finite ι] (t : ι → ℝ≥0) (ht : ∀ i, 0 < t i) :
    ∃ c : ℝ≥0, 0 < c ∧ c < 1 ∧ (∀ i, c < t i) ∧
      -Real.log c ∉ Submodule.span ℚ {x : ℝ | ∃ f ∈ L, f ≠ 0 ∧ f.order = x} := by
  obtain ⟨ε, hε0, hε1, hεt⟩ : ∃ ε : ℝ≥0, 0 < ε ∧ ε ≤ 1 ∧ ∀ i, ε ≤ t i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, le_rfl, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min t
      exact ⟨min 1 (t i₀), lt_min one_pos (ht i₀), min_le_left _ _,
        fun i => (min_le_right _ _).trans (hi₀ i)⟩
  obtain ⟨c, hc0, hcε, hlog⟩ := exists_lt_lt_neg_log_not_mem (countable_span_orders hL) hε0
  exact ⟨c, hc0, hcε.trans_le hε1, fun i => hcε.trans_le (hεt i), hlog⟩

/-- **Clause (3b) at the tiny radius.** Let `α : L → L[[X]]` have constant coefficient the identity, fix `k` and fix `v ∈ L`. Let `C` be a chart whose model is generated by a finite set `s` and the coordinates of charts `C₁` and `C`, where each coordinate of `C₁` is `v` or a coordinate of a chart `C₀`, and each coordinate of `C` is a Laurent monomial in those of `C₁`. Suppose `d^e coeff_e α(y) ∈ R` for `y` in a subalgebra `A₁`, and that `B ⊆ A₁` is a finite set of non-zero denominators, containing `1`, with `v / (d b) ∈ R` for `b ∈ B`, such that `x b_x ∈ A₁` for `x ∈ s` and `z b_z ∈ B` for the coordinates `z` of `C₀`. Then `v^e coeff_e α(f) ∈ R` for `f ∈ R` and `v^e coeff_e α(z) / z ∈ R` for the coordinates `z` of `C`. -/
theorem rescaled_integral_tinyRadius {L : IntermediateField k (HahnSeries ℝ κ)}
    {α : L →+* PowerSeries L} (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hk : ∀ c : k, α (algebraMap k L c) = PowerSeries.C (algebraMap k L c))
    {v d : HahnSeries ℝ κ} (hvL : v ∈ L) (hd : d ≠ 0)
    (hfixv : α (ofAmbient L v) = PowerSeries.C (ofAmbient L v))
    {C₀ C₁ C : Chart k κ} {A₁ : Subalgebra k (HahnSeries ℝ κ)} {s B : Finset (HahnSeries ℝ κ)}
    {bf : HahnSeries ℝ κ → HahnSeries ℝ κ} (hCL : (C.model : Set (HahnSeries ℝ κ)) ⊆ L)
    (hSC : Algebra.adjoin k ((s : Set (HahnSeries ℝ κ)) ∪ Set.range C₁.z ∪ Set.range C.z) =
      C.model)
    (hA₁L : ∀ y ∈ A₁, y ∈ L) (hA : ∀ y ∈ A₁, ∀ e, d ^ e * seriesCoeff L α e y ∈ C.ring)
    (hB : ∀ b ∈ B, b ∈ A₁ ∧ b ≠ 0) (hB1 : (1 : HahnSeries ℝ κ) ∈ B)
    (hvdb : ∀ b ∈ B, v / (d * b) ∈ C.ring)
    (hs : ∀ x ∈ s, x ∈ L ∧ x ∈ C.ring ∧ bf x ∈ B ∧ x * bf x ∈ A₁)
    (hz₀ : ∀ i, C₀.z i ∈ L ∧ C₀.z i ≠ 0 ∧ bf (C₀.z i) ∈ B ∧ C₀.z i * bf (C₀.z i) ∈ B)
    (hz₁ : ∀ i, C₁.z i = v ∨ C₁.z i ∈ Set.range C₀.z) (hz₁C : ∀ i, C₁.z i ∈ C.ring)
    (hz₁0 : ∀ i, C₁.z i ≠ 0) {M : Fin C.r → Fin C₁.r → ℤ}
    (hCz : ∀ j, C.z j = ∏ i, C₁.z i ^ M j i) (hzC : ∀ j, C.z j ∈ C.ring)
    (hz0 : ∀ j, C.z j ≠ 0) :
    (∀ f ∈ C.ring, ∀ e, v ^ e * seriesCoeff L α e f ∈ C.ring) ∧
      ∀ j e, v ^ e * seriesCoeff L α e (C.z j) / C.z j ∈ C.ring := by
  have hvd : v / d ∈ C.ring := by simpa using hvdb 1 hB1
  have hgood : ∀ b ∈ B, ∀ h ∈ A₁, h / b ∈ C.ring → ∀ e,
      v ^ e * seriesCoeff L α e h / b ∈ C.ring := fun b hb h hh hhb =>
    pow_mul_div_mem hd (hA h hh) (by rw [seriesCoeff_zero_of_mem α hα0 (hA₁L h hh)]; exact hhb)
      (hvdb b hb) hvd
  have hBu : ∀ b ∈ B, ∀ e, v ^ e * seriesCoeff L α e b / b ∈ C.ring := fun b hb =>
    hgood b hb b (hB b hb).1 (by rw [div_self (hB b hb).2]; exact one_mem _)
  have hz₀u : ∀ i e, v ^ e * seriesCoeff L α e (C₀.z i) / C₀.z i ∈ C.ring := fun i => by
    obtain ⟨hzL, hz0', hb, hzb⟩ := hz₀ i
    exact rescaled_div_mem_of_mul_div α hα0 ⟨v, hvL⟩ C.ring (x := ⟨C₀.z i, hzL⟩)
      (b := ⟨bf (C₀.z i), hA₁L _ (hB _ hb).1⟩) (fun h => hz0' (congrArg Subtype.val h))
      (fun h => (hB _ hb).2 (congrArg Subtype.val h)) (hBu _ hb) (hBu _ hzb)
  have hz₁u : ∀ i e, v ^ e * seriesCoeff L α e (C₁.z i) / C₁.z i ∈ C.ring := fun i => by
    rcases hz₁ i with h | ⟨j, h⟩
    · rw [h]; exact rescaled_div_mem_of_fixed hvL hfixv
    · rw [← h]; exact hz₀u j
  have hz₁L : ∀ i, C₁.z i ∈ L := fun i => by
    rcases hz₁ i with h | ⟨j, h⟩
    · rw [h]; exact hvL
    · rw [← h]; exact (hz₀ j).1
  have hzu : ∀ j e, v ^ e * seriesCoeff L α e (C.z j) / C.z j ∈ C.ring := fun j e => by
    rw [hCz]
    exact rescaled_div_mem_prod_zpow α hα0 ⟨v, hvL⟩ C.ring hz₁L hz₁0 hz₁u (M j) e
  refine ⟨fun f hf e => rescaled_mem_ring (v := ⟨v, hvL⟩) hα0 hk hCL hSC ?_ hf e, hzu⟩
  rintro x ((hx | ⟨i, rfl⟩) | ⟨j, rfl⟩) e
  · obtain ⟨hxL, hxC, hb, hxb⟩ := hs x hx
    exact rescaled_mem_of_mul α hα0 ⟨v, hvL⟩ C.ring (x := ⟨x, hxL⟩)
      (b := ⟨bf x, hA₁L _ (hB _ hb).1⟩) (fun h => (hB _ hb).2 (congrArg Subtype.val h))
      (hBu _ hb) (hgood _ hb _ hxb (by rw [mul_div_assoc, div_self (hB _ hb).2, mul_one]; exact hxC)) e
  · have := mul_mem (hz₁u i e) (hz₁C i)
    rwa [div_mul_cancel₀ _ (hz₁0 i)] at this
  · have := mul_mem (hzu j e) (hzC j)
    rwa [div_mul_cancel₀ _ (hz0 j)] at this

/-- **Clause (3b) at a kept variable.** Let `α : L → L[[X]]` have constant coefficient the identity, fix `k` and fix `v ∈ L`, and let `w ∈ L`. Let `C` be a chart whose model is generated by a finite set `s` and the coordinates of charts `C₁` and `C`, where each coordinate of `C₁` is `v` or a coordinate of a chart `C₀`, and each coordinate of `C` is a Laurent monomial in those of `C₁`. Suppose `w^e coeff_e α(x) ∈ R` for `x ∈ s` and `w^e coeff_e α(z) / z ∈ R` for the coordinates `z` of `C₀`. Then `w^e coeff_e α(f) ∈ R` for `f ∈ R` and `w^e coeff_e α(z) / z ∈ R` for the coordinates `z` of `C`. -/
theorem rescaled_integral_kept {L : IntermediateField k (HahnSeries ℝ κ)}
    {α : L →+* PowerSeries L} (hα0 : ∀ f, PowerSeries.constantCoeff (α f) = f)
    (hk : ∀ c : k, α (algebraMap k L c) = PowerSeries.C (algebraMap k L c))
    {v w : HahnSeries ℝ κ} (hvL : v ∈ L) (hwL : w ∈ L)
    (hfixv : α (ofAmbient L v) = PowerSeries.C (ofAmbient L v))
    {C₀ C₁ C : Chart k κ} {s : Finset (HahnSeries ℝ κ)}
    (hCL : (C.model : Set (HahnSeries ℝ κ)) ⊆ L)
    (hSC : Algebra.adjoin k ((s : Set (HahnSeries ℝ κ)) ∪ Set.range C₁.z ∪ Set.range C.z) =
      C.model)
    (hs : ∀ x ∈ s, ∀ e, w ^ e * seriesCoeff L α e x ∈ C.ring)
    (hz₀ : ∀ i, C₀.z i ∈ L ∧ C₀.z i ≠ 0 ∧
      ∀ e, w ^ e * seriesCoeff L α e (C₀.z i) / C₀.z i ∈ C.ring)
    (hz₁ : ∀ i, C₁.z i = v ∨ C₁.z i ∈ Set.range C₀.z) (hz₁C : ∀ i, C₁.z i ∈ C.ring)
    (hz₁0 : ∀ i, C₁.z i ≠ 0) {M : Fin C.r → Fin C₁.r → ℤ}
    (hCz : ∀ j, C.z j = ∏ i, C₁.z i ^ M j i) (hzC : ∀ j, C.z j ∈ C.ring)
    (hz0 : ∀ j, C.z j ≠ 0) :
    (∀ f ∈ C.ring, ∀ e, w ^ e * seriesCoeff L α e f ∈ C.ring) ∧
      ∀ j e, w ^ e * seriesCoeff L α e (C.z j) / C.z j ∈ C.ring := by
  have hz₁u : ∀ i e, w ^ e * seriesCoeff L α e (C₁.z i) / C₁.z i ∈ C.ring := fun i => by
    rcases hz₁ i with h | ⟨j, h⟩
    · rw [h]; exact rescaled_div_mem_of_fixed hvL hfixv
    · rw [← h]; exact (hz₀ j).2.2
  have hz₁L : ∀ i, C₁.z i ∈ L := fun i => by
    rcases hz₁ i with h | ⟨j, h⟩
    · rw [h]; exact hvL
    · rw [← h]; exact (hz₀ j).1
  have hzu : ∀ j e, w ^ e * seriesCoeff L α e (C.z j) / C.z j ∈ C.ring := fun j e => by
    rw [hCz]
    exact rescaled_div_mem_prod_zpow α hα0 ⟨w, hwL⟩ C.ring hz₁L hz₁0 hz₁u (M j) e
  refine ⟨fun f hf e => rescaled_mem_ring (v := ⟨w, hwL⟩) hα0 hk hCL hSC ?_ hf e, hzu⟩
  rintro x ((hx | ⟨i, rfl⟩) | ⟨j, rfl⟩) e
  · exact hs x hx e
  · have := mul_mem (hz₁u i e) (hz₁C i)
    rwa [div_mul_cancel₀ _ (hz₁0 i)] at this
  · have := mul_mem (hzu j e) (hzC j)
    rwa [div_mul_cancel₀ _ (hz0 j)] at this

/-- Let `a` be algebraically independent over `L`, let `β` be a ring map on `L(a)` and `β'` one on a field `F' ⊇ L(a)`, both with values in power series. If `β` and `β'` have the same coefficients on `L` and both fix every `a_i`, they have the same coefficients on `L(a)` (`Charts.ringHom_ext_adjoinTuple`). -/
theorem seriesCoeff_eq_of_adjoinTuple {ι : Type*} {L F' : IntermediateField k (HahnSeries ℝ κ)}
    {a : ι → HahnSeries ℝ κ} (hind : AlgebraicIndependent L a) (hle : adjoinTuple L a ≤ F')
    {β : adjoinTuple L a →+* PowerSeries (adjoinTuple L a)} {β' : F' →+* PowerSeries F'}
    (hL : ∀ f ∈ L, ∀ e, seriesCoeff F' β' e f = seriesCoeff (adjoinTuple L a) β e f)
    (hβ : ∀ i, β (ofAmbient _ (a i)) = PowerSeries.C (ofAmbient _ (a i)))
    (hβ' : ∀ i, β' (ofAmbient F' (a i)) = PowerSeries.C (ofAmbient F' (a i)))
    {x : HahnSeries ℝ κ} (hx : x ∈ adjoinTuple L a) (e : ℕ) :
    seriesCoeff F' β' e x = seriesCoeff (adjoinTuple L a) β e x := by
  set ι' := (IntermediateField.inclusion hle).toRingHom
  have hι : ∀ y : adjoinTuple L a, ofAmbient F' (y : HahnSeries ℝ κ) = ι' y := fun y =>
    ofAmbient_of_mem (hle y.2)
  have key : (PowerSeries.map ι').comp β = β'.comp ι' := by
    refine ringHom_ext_adjoinTuple hind (fun f => ?_) (fun i => ?_)
    · refine PowerSeries.ext fun n => Subtype.ext ?_
      have h1 := hL f f.2 n
      rw [seriesCoeff, seriesCoeff, ofAmbient_of_mem (hle (le_adjoinTuple L a f.2)),
        ofAmbient_of_mem (le_adjoinTuple L a f.2)] at h1
      simp only [RingHom.comp_apply, PowerSeries.coeff_map]
      exact h1.symm
    · have h1 := hβ i
      have h2 := hβ' i
      rw [ofAmbient_of_mem (mem_adjoinTuple L a i)] at h1
      rw [hι (genAdjoinTuple L a i)] at h2
      simp only [RingHom.comp_apply]
      rw [h1, h2, PowerSeries.map_C]
  have h := congrArg (fun γ => ((PowerSeries.coeff e (γ ⟨x, hx⟩) : F') : HahnSeries ℝ κ)) key
  simp only [RingHom.comp_apply, PowerSeries.coeff_map] at h
  rw [seriesCoeff, seriesCoeff, hι ⟨x, hx⟩, ofAmbient_of_mem hx]
  exact h.symm

end Local

end Singularity.Charts

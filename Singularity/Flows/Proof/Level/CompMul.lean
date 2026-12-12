/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation

/-!
# Composition of power series is multiplicative

This file is part L3a of item F23 of the plan for Statement F (issue #1434). Over a spherically
complete field, the composition `f ∘ δ` of a bounded series `f` in `j` variables with a family `δ`
of `j` series with integral coefficients and constant terms in the open unit disc
(`Singularity.Polydisc.comp`) is multiplicative. Composition of families is then associative, and
the deck transformations of a power series model are closed under composition
(`Level/DeckComp.lean`).

## Main results

* `Singularity.Polydisc.HasValuedSum.mul`: a product of two sums is the sum of the products, when
  these tend to `0`.
* `Singularity.Polydisc.hasValuedSum_coeff_comp`: the coefficient of `f ∘ δ` at `u` is the sum of
  the terms `a_v (δ^v)_u`.
* `Singularity.Polydisc.IsUnitBounded.comp` and `Singularity.Polydisc.HasIntegralCoeffs.comp`:
  composition keeps bounded series bounded and integral series integral.
* `Singularity.Polydisc.comp_one` and `Singularity.Polydisc.comp_mul`: composition is
  multiplicative on bounded series.
* `Singularity.Polydisc.comp_prod`: composition commutes with finite products of integral series.

## Proof

All identities are proved coefficientwise, by grouping a family indexed by pairs of exponents in
two ways (`Singularity.Polydisc.HasValuedSum.prod_fst`, `Singularity.Polydisc.HasValuedSum.fibres`).
The families tend to `0` by the weighted bounds `|(δ^v)_u| s^|u| ≤ s^|v|`, for `s < 1` bounding the
constant terms of `δ`.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Sum

variable {P ι κ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- A family bounded by `C r^(d i) / a` with `r < 1` and `a > 0` tends to `0` when the sets
`{i | d i ≤ N}` are finite. -/
theorem tendsToZero_of_mul_le_pow {g : ι → P} (d : ι → ℕ) (hd : ∀ N, {i | d i ≤ N}.Finite)
    {C r a : ℝ≥0} (ha : 0 < a) (hr : r < 1) (h : ∀ i, w (g i) * a ≤ C * r ^ d i) :
    TendsToZero w g :=
  tendsToZero_of_le_pow d hd hr (C := C / a) fun i => by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    exact h i

/-- **Products of sums.** Over a spherically complete field, the product of the sums of `g` and
`g'` is the sum of the products `g i g' k`, when these tend to `0`. -/
theorem HasValuedSum.mul (hsc : IsSphericallyComplete w) {g : ι → P} {g' : κ → P} {y y' : P}
    (h : HasValuedSum w g y) (h' : HasValuedSum w g' y')
    (hg : TendsToZero w fun x : ι × κ => g x.1 * g' x.2) :
    HasValuedSum w (fun x : ι × κ => g x.1 * g' x.2) (y * y') := by
  obtain ⟨Y, hY⟩ := hg.exists_hasValuedSum hsc
  rwa [(hY.prod_fst hg fun i => h'.mul_left (g i)).unique (h.mul_right y')] at hY

/-- Finite sums of sums are sums. -/
theorem HasValuedSum.finsetSum {s : Finset κ} {g : κ → ι → P} {y : κ → P}
    (h : ∀ k ∈ s, HasValuedSum w (g k) (y k)) :
    HasValuedSum w (fun i => ∑ k ∈ s, g k i) (∑ k ∈ s, y k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasValuedSum_of_support_subset (w := w) (g := fun _ : ι => (0 : P)) ∅
      fun _ _ => rfl
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Sum

section Comp

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- A point of the open unit polydisc lies in the polydisc of radius `s^2` for some `0 < s < 1`. -/
theorem InOpenUnitPolydisc.exists_le_sq {σ : Type*} [Fintype σ] {z : σ → P}
    (hz : InOpenUnitPolydisc w z) : ∃ s : ℝ≥0, 0 < s ∧ s < 1 ∧ ∀ i, w (z i) ≤ s ^ 2 := by
  obtain ⟨r, hr, hzr⟩ := hz.exists_le
  set ρ : ℝ≥0 := max r (1 / 2)
  refine ⟨NNReal.sqrt ρ, NNReal.sqrt_pos.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _)), ?_,
    fun i => ?_⟩
  · rw [show (1 : ℝ≥0) = NNReal.sqrt 1 by simp]
    exact NNReal.sqrt_lt_sqrt.2 (max_lt hr (by norm_num))
  · rw [NNReal.sq_sqrt]
    exact (hzr i).trans (le_max_left _ _)

/-- **Weighted terms of a composition.** If the integral family `δ` has constant terms of absolute
value at most `s ≤ 1` and the coefficients of `f` are at most `B`, then
`|a_v (δ^v)_u| s^|u| ≤ B s^|v|`. -/
theorem valuation_coeff_mul_coeff_mul_pow_le {δ : Fin j → MvPowerSeries (Fin j) P} {s : ℝ≥0}
    (hs : s ≤ 1) (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδs : ∀ m, w (constantCoeff (δ m)) ≤ s)
    {f : MvPowerSeries (Fin j) P} {B : ℝ≥0} (hf : ∀ v, w (coeff v f) ≤ B) (u v : Fin j →₀ ℕ) :
    w (coeff v f * coeff u (v.prod fun i e => δ i ^ e)) * s ^ u.degree ≤ B * s ^ v.degree := by
  rw [map_mul, mul_assoc]
  exact mul_le_mul (hf v) (valuation_coeff_finsuppProd_mul_pow_le
    (fun m => valuation_coeff_mul_pow_le_of_integral hs (hδ m) (hδs m)) v u) zero_le zero_le

/-- The terms `a_v (δ^v)_u` of the coefficient at `u` of a composition tend to `0`. -/
theorem tendsToZero_coeff_comp {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) (u : Fin j →₀ ℕ) :
    TendsToZero w fun v => coeff v f * coeff u (v.prod fun i e => δ i ^ e) := by
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨s, hs0, hs1, hδs⟩ :=
    InOpenUnitPolydisc.exists_le_sq (w := w) (z := fun m => constantCoeff (δ m)) hδ0
  exact tendsToZero_of_mul_le_pow (fun v => v.degree) Finsupp.finite_of_degree_le
    (pow_pos hs0 u.degree) hs1 fun v => valuation_coeff_mul_coeff_mul_pow_le hs1.le hδ
      (fun m => (hδs m).trans (pow_le_of_le_one zero_le hs1.le two_ne_zero)) hC u v

/-- **Coefficients of a composition.** The coefficient of `f ∘ δ` at `u` is the sum of the terms
`a_v (δ^v)_u`. -/
theorem hasValuedSum_coeff_comp (hsc : IsSphericallyComplete w)
    {δ : Fin j → MvPowerSeries (Fin j) P} (hδ : ∀ m, HasIntegralCoeffs w (δ m))
    (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1) {f : MvPowerSeries (Fin j) P}
    (hf : IsUnitBounded w f) (u : Fin j →₀ ℕ) :
    HasValuedSum w (fun v => coeff v f * coeff u (v.prod fun i e => δ i ^ e))
      (coeff u (comp w δ f)) := by
  obtain ⟨z, hz⟩ := (tendsToZero_coeff_comp hδ hδ0 hf u).exists_hasValuedSum hsc
  change HasValuedSum w _ (valuedSum w _)
  rwa [hz.valuedSum_eq]

/-- The coefficients of a composition with an integral family are bounded by those of `f`. -/
theorem valuation_coeff_comp_le {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) {f : MvPowerSeries (Fin j) P} {C : ℝ≥0}
    (hf : ∀ v, w (coeff v f) ≤ C) (u : Fin j →₀ ℕ) : w (coeff u (comp w δ f)) ≤ C := by
  change w (valuedSum w _) ≤ C
  rw [valuedSum]
  split_ifs with h
  · exact h.choose_spec.valuation_le fun v => by
      rw [map_mul]
      simpa using mul_le_mul (hf v) (HasIntegralCoeffs.finsuppProd hδ v u) zero_le zero_le
  · simp

/-- Composition with an integral family keeps bounded series bounded. -/
theorem IsUnitBounded.comp {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) {f : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) :
    IsUnitBounded w (Polydisc.comp w δ f) := by
  obtain ⟨C, hC⟩ := hf.exists_le
  exact isUnitBounded_of_le (valuation_coeff_comp_le hδ hC)

/-- Composition with an integral family keeps integral series integral. -/
theorem HasIntegralCoeffs.comp {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) {f : MvPowerSeries (Fin j) P}
    (hf : HasIntegralCoeffs w f) : HasIntegralCoeffs w (Polydisc.comp w δ f) :=
  valuation_coeff_comp_le hδ hf

/-- The composition of `1` is `1`. -/
theorem comp_one (δ : Fin j → MvPowerSeries (Fin j) P) : comp w δ 1 = 1 := by
  classical
  ext u
  change valuedSum w _ = _
  have h := hasValuedSum_of_support_subset (w := w) (g := fun v : Fin j →₀ ℕ =>
    coeff v (1 : MvPowerSeries (Fin j) P) * coeff u (v.prod fun i e => δ i ^ e)) {0}
    fun v hv => by
      rw [Finset.mem_singleton] at hv
      simp [coeff_one, hv]
  rw [Finset.sum_singleton] at h
  simpa using h.valuedSum_eq

/-- **Composition is multiplicative.** For bounded `f` and `g`, `(f g) ∘ δ = (f ∘ δ) (g ∘ δ)`. -/
theorem comp_mul (hsc : IsSphericallyComplete w) {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    {f g : MvPowerSeries (Fin j) P} (hf : IsUnitBounded w f) (hg : IsUnitBounded w g) :
    comp w δ (f * g) = comp w δ f * comp w δ g := by
  classical
  ext u
  obtain ⟨C, hC⟩ := hf.exists_le
  obtain ⟨C', hC'⟩ := hg.exists_le
  obtain ⟨s, hs0, hs1, hδs⟩ :=
    InOpenUnitPolydisc.exists_le_sq (w := w) (z := fun m => constantCoeff (δ m)) hδ0
  have hδs' : ∀ m, w (constantCoeff (δ m)) ≤ s :=
    fun m => (hδs m).trans (pow_le_of_le_one zero_le hs1.le two_ne_zero)
  have hfin : ∀ N, {x : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) | x.1.degree + x.2.degree ≤ N}.Finite :=
    fun N => ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset
      fun x hx => ⟨le_trans (Nat.le_add_right _ _) hx, le_trans (Nat.le_add_left _ _) hx⟩
  have hD : ∀ a b : Fin j →₀ ℕ, ((a + b).prod fun i e => δ i ^ e) =
      (a.prod fun i e => δ i ^ e) * b.prod fun i e => δ i ^ e :=
    fun a b => Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
  let h : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) → P := fun x =>
    coeff x.1 f * coeff x.2 g * coeff u ((x.1 + x.2).prod fun i e => δ i ^ e)
  have hh : TendsToZero w h := tendsToZero_of_mul_le_pow (fun x => x.1.degree + x.2.degree) hfin
      (pow_pos hs0 u.degree) hs1 (C := C * C') fun x => by
    have hmon := valuation_coeff_finsuppProd_mul_pow_le
      (fun m => valuation_coeff_mul_pow_le_of_integral hs1.le (hδ m) (hδs' m)) (x.1 + x.2) u
    rw [map_add] at hmon
    calc w (h x) * s ^ u.degree = w (coeff x.1 f) * w (coeff x.2 g) *
          (w (coeff u ((x.1 + x.2).prod fun i e => δ i ^ e)) * s ^ u.degree) := by
          simp only [h, map_mul]; ring
      _ ≤ C * C' * s ^ (x.1.degree + x.2.degree) :=
          mul_le_mul (mul_le_mul (hC _) (hC' _) zero_le zero_le) hmon zero_le zero_le
  obtain ⟨Y, hY⟩ := hh.exists_hasValuedSum hsc
  -- grouped by `v = x.1 + x.2`, the sum is the coefficient of `(f g) ∘ δ`
  have hL := hY.fibres hh (fun x => x.1 + x.2)
    (s := fun v => coeff v (f * g) * coeff u (v.prod fun i e => δ i ^ e)) fun v => by
    have hsupp : ∀ x ∉ Finset.HasAntidiagonal.antidiagonal v,
        (if x.1 + x.2 = v then h x else 0) = 0 :=
      fun x hx => ite_eq_right (by rwa [Finset.HasAntidiagonal.mem_antidiagonal] at hx)
    convert hasValuedSum_of_support_subset (w := w) _ hsupp using 1
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ite_eq_left hx]
    simp only [h, hx]
  -- grouped by the coefficients of `f ∘ δ` and `g ∘ δ`, it is the coefficient of their product
  have hpair : ∀ u₁ u₂ : Fin j →₀ ℕ, TendsToZero w fun x : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) =>
      coeff x.1 f * coeff u₁ (x.1.prod fun i e => δ i ^ e) *
        (coeff x.2 g * coeff u₂ (x.2.prod fun i e => δ i ^ e)) := fun u₁ u₂ =>
    tendsToZero_of_mul_le_pow (fun x => x.1.degree + x.2.degree) hfin
      (mul_pos (pow_pos hs0 u₁.degree) (pow_pos hs0 u₂.degree)) hs1 (C := C * C') fun x => by
      calc _ = (w (coeff x.1 f * coeff u₁ (x.1.prod fun i e => δ i ^ e)) * s ^ u₁.degree) *
            (w (coeff x.2 g * coeff u₂ (x.2.prod fun i e => δ i ^ e)) * s ^ u₂.degree) := by
            rw [map_mul]; ring
        _ ≤ (C * s ^ x.1.degree) * (C' * s ^ x.2.degree) :=
            mul_le_mul (valuation_coeff_mul_coeff_mul_pow_le hs1.le hδ hδs' hC u₁ x.1)
              (valuation_coeff_mul_coeff_mul_pow_le hs1.le hδ hδs' hC' u₂ x.2) zero_le zero_le
        _ = C * C' * s ^ (x.1.degree + x.2.degree) := by ring
  have hR : HasValuedSum w h (coeff u (comp w δ f * comp w δ g)) := by
    rw [coeff_mul]
    refine (HasValuedSum.finsetSum fun p _ => (hasValuedSum_coeff_comp hsc hδ hδ0 hf p.1).mul hsc
      (hasValuedSum_coeff_comp hsc hδ hδ0 hg p.2) (hpair p.1 p.2)).congr fun x => ?_
    simp only [h, hD, coeff_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [(hasValuedSum_coeff_comp hsc hδ hδ0 (hf.mul hg) u).unique hL]
  exact hY.unique hR

/-- Composition commutes with finite products of integral series. -/
theorem comp_prod (hsc : IsSphericallyComplete w) {δ : Fin j → MvPowerSeries (Fin j) P}
    (hδ : ∀ m, HasIntegralCoeffs w (δ m)) (hδ0 : ∀ m, w (constantCoeff (δ m)) < 1)
    {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries (Fin j) P}
    (hF : ∀ i ∈ s, HasIntegralCoeffs w (F i)) :
    comp w δ (∏ i ∈ s, F i) = ∏ i ∈ s, comp w δ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using comp_one δ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, comp_mul hsc hδ hδ0
      (hF a (Finset.mem_insert_self a s)).isUnitBounded
      (HasIntegralCoeffs.prod s fun i hi => hF i (Finset.mem_insert_of_mem hi)).isUnitBounded,
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

end Comp

end Polydisc

end Singularity

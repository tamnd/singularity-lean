/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Expand
import Singularity.Flows.Proof.Large.Defs
import Singularity.Flows.Proof.Polydisc.Inverse
import Singularity.Flows.Proof.Polydisc.Reduction

/-!
# The `p`-th root chart

Item F35 (a) of the plan for Statement F (issue #1434). Let `P` be a perfect field of characteristic `p` with a valuation `w : P → ℝ≥0`, and let `f` be a power series over `P` in finitely many variables `X_σ` with bounded coefficients. Suppose that the linear coefficient `a` of `f` at `X_i` is nonzero and that `|a|` bounds every coefficient of every partial derivative of `f`. Then there is a coordinate change `c`, with coefficients of norm at most `1`, no constant terms and a linear part whose determinant has norm `1`, such that after the substitution `X_i ↦ X_i^p` the series `f(c)` is the `p`-th power of a bounded series `g` with a nonzero linear coefficient at `X_i`.

The construction. Let `h` be the series of `p`-th roots of the coefficients of `f` at the exponents divisible by `p`, so that `f - h^p` only has monomials with an exponent prime to `p`. Such a coefficient `f_J` with `p ∤ J_m` appears in `∂f/∂X_m` multiplied by `J_m`, which has norm `1`, so `|f_J| ≤ |a|`. Hence `R = a⁻¹ (f - h^p)` has coefficients of norm at most `1` and linear coefficient `1` at `X_i`. The substitution `X_i ↦ R`, `X_m ↦ X_m` for `m ≠ i` has a unipotent linear part, and its inverse `c` (item F8) satisfies `f(c) = a X_i + h(c)^p`. Then `g = a^{1/p} X_i + h(c)(X_i^p)`.

## Main results

* `Singularity.Polydisc.coeff_single_subst`: the linear part of `f(a)` is the product of the linear parts of `f` and `a`.
* `Singularity.LineFlows.exists_pthRootChart`: the `p`-th root chart.
* `Singularity.LineFlows.exists_pthRootChart_of_isLargeValuedField`: the same over a large valued field of characteristic `p`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

section LinearPart

variable {A σ τ : Type*} [CommRing A]

/-- An exponent of degree `1` is a single variable. -/
theorem exists_eq_single_of_degree_eq_one {u : σ →₀ ℕ} (hu : u.degree = 1) :
    ∃ j, u = Finsupp.single j 1 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hu0
  have hj' : u j ≠ 0 := by simpa using hj
  refine ⟨j, ?_⟩
  have hle : Finsupp.single j 1 ≤ u := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj')
  have hd : (u - Finsupp.single j 1).degree = 0 := by
    have h := map_add Finsupp.degree (u - Finsupp.single j 1) (Finsupp.single j 1)
    rw [tsub_add_cancel_of_le hle, Finsupp.degree_single, hu] at h
    omega
  exact le_antisymm (tsub_eq_zero_iff_le.1 ((Finsupp.degree_eq_zero_iff _).1 hd)) hle

variable [Fintype σ]

/-- A series minus its constant and linear terms has order at least `2`. -/
theorem two_le_order_sub_linear (f : MvPowerSeries σ A) :
    2 ≤ (f - C (constantCoeff f) - ∑ k, coeff (Finsupp.single k 1) f • X k).order := by
  classical
  have h : ((2 : ℕ) : ℕ∞) ≤
      (f - C (constantCoeff f) - ∑ k, coeff (Finsupp.single k 1) f • X k).order := by
    refine nat_le_order fun u hu => ?_
    simp only [map_sub, map_sum, map_smul, coeff_C, coeff_X, smul_eq_mul]
    by_cases h0 : u.degree = 0
    · obtain rfl := (Finsupp.degree_eq_zero_iff u).1 h0
      have hne : ∀ k : σ, (0 : σ →₀ ℕ) ≠ Finsupp.single k 1 := fun k h => by
        simpa using h.symm
      simp [hne, coeff_zero_eq_constantCoeff_apply]
    · obtain ⟨j, rfl⟩ := exists_eq_single_of_degree_eq_one (u := u) (by omega)
      simp [Finsupp.single_left_inj one_ne_zero]
  exact_mod_cast h

/-- The linear coefficients of a substitution: if the `a_k` have zero constant terms, the linear
coefficient of `f(a)` at `X_m` is `∑_k f_k (a_k)_m`, where `f_k` is the linear coefficient of `f`
at `X_k`. -/
theorem coeff_single_subst {a : σ → MvPowerSeries τ A} (ha : ∀ k, constantCoeff (a k) = 0)
    (f : MvPowerSeries σ A) (m : τ) :
    coeff (Finsupp.single m 1) (subst a f) =
      ∑ k, coeff (Finsupp.single k 1) f * coeff (Finsupp.single m 1) (a k) := by
  classical
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have he := two_le_order_subst ha (two_le_order_sub_linear f)
  have hsum : subst a (∑ k, coeff (Finsupp.single k 1) f • (X k : MvPowerSeries σ A)) =
      ∑ k, coeff (Finsupp.single k 1) f • a k := by
    rw [← substAlgHom_apply hs, map_sum]
    simp only [map_smul, substAlgHom_apply, subst_X hs]
  have hc := coeff_eq_zero_of_le_order (k := 2) (by exact_mod_cast he)
    (u := Finsupp.single m 1) (by simp)
  have hne : (Finsupp.single m 1 : τ →₀ ℕ) ≠ 0 := by simp
  rw [subst_sub hs, subst_sub hs, subst_C, hsum, map_sub, map_sub, coeff_C, map_sum] at hc
  simp only [hne, ↓reduceIte, sub_zero, map_smul, smul_eq_mul] at hc
  exact sub_eq_zero.1 hc

end LinearPart

end Singularity.Polydisc

namespace Singularity.LineFlows

open Polydisc

section Bounds

variable {P σ τ : Type*} [Field P] (w : Valuation P ℝ≥0)

/-- A coefficientwise bound gives the Gauss norm bound on the unit polydisc. -/
theorem isGaussBounded_of_coeff_le {f : MvPowerSeries σ P} {B : ℝ≥0}
    (h : ∀ u, w (coeff u f) ≤ B) :
    IsGaussBounded (seminormOfValuation w (RingHom.id P)) 1 f ∧
      gaussNorm (seminormOfValuation w (RingHom.id P)) 1 f ≤ B := by
  have h' : ∀ u, gaussTerm (seminormOfValuation w (RingHom.id P)) 1 f u ≤ B := fun u => by
    rw [gaussTerm_one]
    exact_mod_cast h u
  exact ⟨⟨(B : ℝ), h'⟩, gaussNorm_le_of_forall_le B.coe_nonneg h'⟩

/-- Each coefficient is bounded by the Gauss norm on the unit polydisc. -/
theorem coeff_le_gaussNorm {f : MvPowerSeries σ P}
    (hf : IsGaussBounded (seminormOfValuation w (RingHom.id P)) 1 f) (u : σ →₀ ℕ) :
    (w (coeff u f) : ℝ) ≤ gaussNorm (seminormOfValuation w (RingHom.id P)) 1 f := by
  rw [← gaussTerm_one]
  exact hf.gaussTerm_le u

/-- A series bounded on the unit polydisc has uniformly bounded coefficients. -/
theorem exists_coeff_le {f : MvPowerSeries σ P}
    (hf : IsGaussBounded (seminormOfValuation w (RingHom.id P)) 1 f) :
    ∃ B : ℝ≥0, ∀ u, w (coeff u f) ≤ B := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M.toNNReal, fun u => ?_⟩
  have h := hM u
  rw [gaussTerm_one] at h
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
  exact h.trans (le_max_left _ _)

/-- Substituting series with coefficients of norm at most `1` and no constant terms preserves a
coefficient bound. -/
theorem coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ P}
    (ha0 : ∀ k, constantCoeff (a k) = 0) (ha : ∀ k u, w (coeff u (a k)) ≤ 1)
    {f : MvPowerSeries σ P} {B : ℝ≥0} (hf : ∀ u, w (coeff u f) ≤ B) (u : τ →₀ ℕ) :
    w (coeff u (subst a f)) ≤ B := by
  have hb := fun k => isGaussBounded_of_coeff_le w (ha k)
  have hfb := isGaussBounded_of_coeff_le w hf
  have hle : ∀ k, gaussNorm (seminormOfValuation w (RingHom.id P)) 1 (a k) ≤ (1 : σ → ℝ) k :=
    fun k => by simpa using (hb k).2
  have hs := hasSubst_of_constantCoeff_zero ha0
  have h := gaussNorm_subst_le (r := 1) (ρ := 1) (isNonarchimedean_seminormOfValuation w)
    (fun _ => one_pos) hs (fun k => (hb k).1) hle hfb.1
  have h2 := coeff_le_gaussNorm w
    (hfb.1.subst (r := 1) (ρ := 1) (isNonarchimedean_seminormOfValuation w) (fun _ => one_pos)
      hs (fun k => (hb k).1) hle) u
  exact_mod_cast h2.trans (h.trans hfb.2)

/-- A square matrix with entries of norm at most `1` has determinant of norm at most `1`. -/
theorem valuation_det_le_one [Fintype σ] [DecidableEq σ] {A : Matrix σ σ P}
    (h : ∀ l k, w (A l k) ≤ 1) : w A.det ≤ 1 := by
  let A' : Matrix σ σ w.valuationSubring := Matrix.of fun l k =>
    ⟨A l k, (Valuation.mem_valuationSubring_iff w _).2 (h l k)⟩
  have hA : A = w.valuationSubring.subtype.mapMatrix A' := by
    ext l k
    rfl
  rw [hA, ← RingHom.map_det]
  exact (Valuation.mem_valuationSubring_iff w _).1 A'.det.2

theorem valuation_coeff_X_le_one [DecidableEq σ] (k : σ) (u : σ →₀ ℕ) :
    w (coeff u (X k : MvPowerSeries σ P)) ≤ 1 := by
  rw [coeff_X]
  split_ifs <;> simp

end Bounds

section Chart

variable {P σ : Type*} [Field P]

/-- The series of `p`-th roots of the coefficients of `f` at the exponents divisible by `p`:
its `p`-th power is the part of `f` with exponents divisible by `p`. -/
noncomputable def pthRootSeries (p : ℕ) [Fact p.Prime] [CharP P p] [PerfectRing P p]
    (f : MvPowerSeries σ P) : MvPowerSeries σ P :=
  fun I => (frobeniusEquiv P p).symm (coeff (p • I) f)

variable {p : ℕ} [hp : Fact p.Prime] [CharP P p] (w : Valuation P ℝ≥0)

/-- A natural number prime to `p` has norm `1` in a field of characteristic `p`. -/
theorem valuation_natCast_eq_one {n : ℕ} (hn : ¬ p ∣ n) : w (n : P) = 1 := by
  have hx : (n : P) ≠ 0 := fun h => hn ((CharP.cast_eq_zero_iff P p n).1 h)
  have hfr : (n : P) ^ p = n := by
    rw [← frobenius_def, map_natCast]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.out.one_lt.le
  have h1 : (n : P) ^ (p - 1) = 1 := by
    refine mul_right_cancel₀ hx ?_
    rw [← pow_succ, hp1, hfr, one_mul]
  have h2 : w (n : P) ^ (p - 1) = 1 := by rw [← map_pow, h1, map_one]
  exact (pow_eq_one_iff_of_nonneg (zero_le) (by have := hp.out.two_le; omega)).1 h2

variable [PerfectRing P p]

theorem coeff_pthRootSeries (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    coeff I (pthRootSeries p f) = (frobeniusEquiv P p).symm (coeff (p • I) f) :=
  rfl

theorem coeff_pthRootSeries_pow_smul (f : MvPowerSeries σ P) (I : σ →₀ ℕ) :
    coeff (p • I) (pthRootSeries p f ^ p) = coeff (p • I) f := by
  rw [← map_frobenius_expand p hp.out.ne_zero (f := pthRootSeries p f), coeff_map,
    coeff_expand_smul, coeff_pthRootSeries,
    frobenius_apply_frobeniusEquiv_symm]

theorem coeff_pthRootSeries_pow_of_not_dvd (f : MvPowerSeries σ P) {J : σ →₀ ℕ} {m : σ}
    (hm : ¬ p ∣ J m) : coeff J (pthRootSeries p f ^ p) = 0 := by
  rw [← map_frobenius_expand p hp.out.ne_zero (f := pthRootSeries p f), coeff_map,
    coeff_expand_of_not_dvd _ _ _ hm,
    map_zero]

omit hp in
/-- An exponent all of whose entries are divisible by `p` is `p` times an exponent. -/
theorem exists_eq_smul_of_forall_dvd {J : σ →₀ ℕ} (hJ : ∀ m, p ∣ J m) : ∃ I, J = p • I := by
  refine ⟨J.mapRange (fun n => n / p) (Nat.zero_div p), ?_⟩
  ext m
  simp [Nat.mul_div_cancel' (hJ m)]

/-- The coefficients of `f - h^p` at the exponents with an entry prime to `p` are bounded by the
coefficients of the partial derivatives. -/
theorem valuation_coeff_sub_pthRootSeries_pow_le {f : MvPowerSeries σ P} {B : ℝ≥0}
    (hd : ∀ m u, w (coeff u (pderiv m f)) ≤ B) (J : σ →₀ ℕ) :
    w (coeff J (f - pthRootSeries p f ^ p)) ≤ B := by
  classical
  by_cases hJ : ∀ m, p ∣ J m
  · obtain ⟨I, rfl⟩ := exists_eq_smul_of_forall_dvd hJ
    rw [map_sub, coeff_pthRootSeries_pow_smul, sub_self, map_zero]
    exact zero_le
  obtain ⟨m, hm⟩ := not_forall.1 hJ
  rw [map_sub, coeff_pthRootSeries_pow_of_not_dvd f hm, sub_zero]
  have hJm : 1 ≤ J m := Nat.one_le_iff_ne_zero.2 fun h => hm (h ▸ dvd_zero p)
  have hle : Finsupp.single m 1 ≤ J := Finsupp.single_le_iff.2 hJm
  have h := coeff_pderiv (i := m) f (J - Finsupp.single m 1)
  rw [tsub_add_cancel_of_le hle] at h
  have hn : (J - Finsupp.single m 1 : σ →₀ ℕ) m + 1 = J m := by
    rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
    omega
  have h' : coeff J f * ((J m : ℕ) : P) = coeff (J - Finsupp.single m 1) (pderiv m f) := by
    simp only [h, ← hn, Nat.cast_add, Nat.cast_one]
  have h1 := congrArg w h'
  rw [map_mul, valuation_natCast_eq_one w hm, mul_one] at h1
  rw [h1]
  exact hd m _

variable [Fintype σ] [DecidableEq σ]

/-- **The `p`-th root chart.** Let `f` be a bounded power series over a perfect field `P` of
characteristic `p` with a nonzero linear coefficient `a` at `X_i`, such that `|a|` bounds every
coefficient of every partial derivative of `f`. Then there are a coordinate change `c`, with
coefficients of norm at most `1`, no constant terms, `c_m = X_m` for `m ≠ i` and a linear part of
determinant of norm `1`, and a bounded series `g` with a nonzero linear coefficient at `X_i`, such
that substituting `X_i ↦ X_i^p` in `f(c)` gives `g^p`. -/
theorem exists_pthRootChart {f : MvPowerSeries σ P} {i : σ}
    (hf : IsGaussBounded (seminormOfValuation w (RingHom.id P)) 1 f)
    (ha : coeff (Finsupp.single i 1) f ≠ 0)
    (hd : ∀ m u, w (coeff u (pderiv m f)) ≤ w (coeff (Finsupp.single i 1) f)) :
    ∃ (c : σ → MvPowerSeries σ P) (g : MvPowerSeries σ P),
      (∀ m u, w (coeff u (c m)) ≤ 1) ∧ (∀ m, constantCoeff (c m) = 0) ∧
      (∀ m, m ≠ i → c m = X m) ∧
      w (Matrix.of fun l m => coeff (Finsupp.single m 1) (c l)).det = 1 ∧
      IsGaussBounded (seminormOfValuation w (RingHom.id P)) 1 g ∧
      coeff (Finsupp.single i 1) g ≠ 0 ∧
      g ^ p = subst (fun m => if m = i then X m ^ p else X m) (subst c f) := by
  set a := coeff (Finsupp.single i 1) f with ha_def
  set s := pthRootSeries p f
  have hwa : w a ≠ 0 := (Valuation.ne_zero_iff w).2 ha
  have hp1 : ¬ p ∣ 1 := hp.out.not_dvd_one
  -- the remainder `R = a⁻¹ (f - h^p)`
  set R : MvPowerSeries σ P := C a⁻¹ * (f - s ^ p) with hR_def
  have hR : ∀ u, w (coeff u R) ≤ 1 := fun u => by
    rw [hR_def, coeff_C_mul, map_mul, map_inv₀]
    calc (w a)⁻¹ * w (coeff u (f - s ^ p)) ≤ (w a)⁻¹ * w a :=
          mul_le_mul_of_nonneg_left (valuation_coeff_sub_pthRootSeries_pow_le w hd u) (zero_le)
      _ = 1 := inv_mul_cancel₀ hwa
  have hR0 : constantCoeff R = 0 := by
    rw [hR_def, ← coeff_zero_eq_constantCoeff_apply, coeff_C_mul, map_sub,
      show (0 : σ →₀ ℕ) = p • 0 by simp, coeff_pthRootSeries_pow_smul, sub_self, mul_zero]
  have hRi : coeff (Finsupp.single i 1) R = 1 := by
    rw [hR_def, coeff_C_mul, map_sub,
      coeff_pthRootSeries_pow_of_not_dvd f (J := Finsupp.single i 1) (m := i)
        (by simpa using hp1), sub_zero, ← ha_def, inv_mul_cancel₀ ha]
  have hfR : f = C a * R + s ^ p := by
    rw [hR_def, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
    ring
  -- the substitution `Ψ`: `X_i ↦ R`, `X_m ↦ X_m`
  set Ψ : σ → MvPowerSeries σ P := fun l => if l = i then R else X l with hΨ_def
  have hΨ0 : ∀ l, constantCoeff (Ψ l) = 0 := fun l => by
    simp only [hΨ_def]
    split_ifs
    · exact hR0
    · exact constantCoeff_X l
  have hΨb : ∀ l u, w (coeff u (Ψ l)) ≤ 1 := fun l u => by
    simp only [hΨ_def]
    split_ifs
    · exact hR u
    · exact valuation_coeff_X_le_one w l u
  -- its linear part `M = 1 + E` is unipotent, with inverse `N = 1 - E`
  set M : Matrix σ σ P := Matrix.of fun l k => coeff (Finsupp.single k 1) (Ψ l) with hM_def
  set E : Matrix σ σ P := Matrix.of fun l k =>
    if l = i then coeff (Finsupp.single k 1) R - (if i = k then 1 else 0) else 0 with hE_def
  have hME : M = 1 + E := by
    ext l k
    by_cases hl : l = i
    · subst hl
      simp [hM_def, hE_def, hΨ_def, Matrix.one_apply]
    · by_cases hlk : l = k
      · subst hlk
        simp [hM_def, hE_def, hΨ_def, hl, coeff_X]
      · have hkl : Finsupp.single k 1 ≠ Finsupp.single l 1 := fun h1 =>
          hlk ((Finsupp.single_left_inj one_ne_zero).1 h1).symm
        simp [hM_def, hE_def, hΨ_def, hl, coeff_X, hkl, hlk]
  have hEE : E * E = 0 := by
    ext l k
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · simp [hE_def, hj, hRi]
    · simp [hE_def, hj]
  set N : Matrix σ σ P := 1 - E with hN_def
  have hMN : M * N = 1 := by
    rw [hME, hN_def, add_mul, mul_sub, mul_sub, hEE]
    simp
  have hNM : N * M = 1 := by
    rw [hME, hN_def, sub_mul, mul_add, mul_add, hEE]
    simp
  have hNb : ∀ l k, w (N l k) ≤ 1 := fun l k => by
    have h1 : w ((1 : Matrix σ σ P) l k) ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    have h2 : w (E l k) ≤ 1 := by
      simp only [hE_def, Matrix.of_apply]
      split_ifs
      · exact w.map_sub_le (hR _) (by simp)
      · exact w.map_sub_le (hR _) (by simp)
      · simp
    simpa [hN_def] using w.map_sub_le h1 h2
  have hg : ∀ l, 2 ≤ (Ψ l - linearSubst M l).order := fun l => by
    have h2 := two_le_order_sub_linear (Ψ l)
    rwa [hΨ0, map_zero, sub_zero] at h2
  -- the coordinate change `c`, the inverse of `Ψ`
  set c := inverseLinear N Ψ with hc_def
  obtain ⟨hc0, hcΨ, -⟩ := inverseLinear_spec hMN hNM hg
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hlin : ∀ l u, w (coeff u (linearSubst N l)) ≤ 1 := fun l u => by
    rw [linearSubst, map_sum]
    refine w.map_sum_le fun j _ => ?_
    rw [map_smul, smul_eq_mul, map_mul]
    exact mul_le_one' (hNb l j) (valuation_coeff_X_le_one w j u)
  set e : σ → MvPowerSeries σ P := fun j => subst (linearSubst N) (Ψ j) - X j with he_def
  have he : ∀ j, 2 ≤ (e j).order := fun j => by
    have h2 := two_le_order_subst (constantCoeff_linearSubst N) (hg j)
    rwa [subst_sub (hasSubst_linearSubst N), subst_linearSubst_linearSubst, hMN,
      linearSubst_one] at h2
  have heb : ∀ j u, w (coeff u (e j)) ≤ 1 := fun j u => by
    show w (coeff u (subst (linearSubst N) (Ψ j) - X j)) ≤ 1
    rw [map_sub]
    exact w.map_sub_le
      (coeff_subst_le w (constantCoeff_linearSubst N) hlin (hΨb j) u)
      (valuation_coeff_X_le_one w j u)
  have hinv : ∀ j u, w (coeff u (inverse e j)) ≤ 1 := fun j u => by
    have hb := fun k => isGaussBounded_of_coeff_le w (heb k)
    have h := gaussNorm_inverse_le (r := 1) (isNonarchimedean_seminormOfValuation w)
      (fun _ => one_pos) he (fun k => (hb k).1) (fun k => by simpa using (hb k).2) j
    have h2 : (w (coeff u (inverse e j)) : ℝ) ≤ 1 := (coeff_le_gaussNorm w h.1 u).trans h.2
    exact_mod_cast h2
  have hcb : ∀ m u, w (coeff u (c m)) ≤ 1 := fun m u =>
    coeff_subst_le w (constantCoeff_inverse he) hinv (hlin m) u
  have hci : subst c R = X i := by
    simpa [hΨ_def] using hcΨ i
  have hcX : ∀ m, m ≠ i → c m = X m := fun m hm => by
    have h1 := hcΨ m
    simp only [hΨ_def, hm, ↓reduceIte] at h1
    rwa [subst_X hcs] at h1
  -- the determinant of the linear part of `c`
  set L : Matrix σ σ P := Matrix.of fun l m => coeff (Finsupp.single m 1) (c l) with hL_def
  have hML : M * L = 1 := by
    ext l m
    rw [Matrix.mul_apply]
    simp only [hM_def, hL_def, Matrix.of_apply]
    rw [← coeff_single_subst hc0, hcΨ l, coeff_X, Matrix.one_apply]
    by_cases hlm : l = m
    · subst hlm
      simp
    · have hml : Finsupp.single m 1 ≠ Finsupp.single l 1 := fun h1 =>
        hlm ((Finsupp.single_left_inj one_ne_zero).1 h1).symm
      simp only [hml, hlm, ↓reduceIte]
  have hdet : w L.det = 1 := by
    have h1 : w M.det * w L.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, hML, Matrix.det_one, map_one]
    have hMb : w M.det ≤ 1 := valuation_det_le_one w fun l k => hΨb l _
    have hLb : w L.det ≤ 1 := valuation_det_le_one w fun l k => hcb l _
    refine le_antisymm hLb ?_
    calc (1 : ℝ≥0) = w M.det * w L.det := h1.symm
      _ ≤ w L.det := mul_le_of_le_one_left (zero_le) hMb
  -- the substitution `T`: `X_i ↦ X_i^p`
  set T : σ → MvPowerSeries σ P := fun m => if m = i then X m ^ p else X m with hT_def
  have hT0 : ∀ m, constantCoeff (T m) = 0 := fun m => by
    simp only [hT_def]
    split_ifs
    · rw [map_pow, constantCoeff_X, zero_pow hp.out.ne_zero]
    · exact constantCoeff_X m
  have hTs : HasSubst T := hasSubst_of_constantCoeff_zero hT0
  have hTb : ∀ m u, w (coeff u (T m)) ≤ 1 := fun m u => by
    simp only [hT_def]
    split_ifs
    · rw [coeff_X_pow]
      split_ifs <;> simp
    · exact valuation_coeff_X_le_one w m u
  have hTi : ∀ m, coeff (Finsupp.single i 1) (T m) = 0 := fun m => by
    simp only [hT_def]
    split_ifs with hm
    · subst hm
      rw [coeff_X_pow, ite_eq_right_iff]
      intro h1
      exfalso
      have h2 := congrArg (fun u : σ →₀ ℕ => u m) h1
      simp only [Finsupp.single_eq_same] at h2
      exact hp.out.one_lt.ne h2
    · rw [coeff_X, ite_eq_right_iff]
      intro h1
      exact absurd ((Finsupp.single_left_inj one_ne_zero).1 h1).symm hm
  -- the `p`-th root `b` of `a` and the series `g`
  set b := (frobeniusEquiv P p).symm a with hb_def
  have hbp : b ^ p = a := frobeniusEquiv_symm_pow_p P p a
  have hb0 : b ≠ 0 := fun h0 => ha (by rw [← hbp, h0, zero_pow hp.out.ne_zero])
  set g := C b * X i + subst T (subst c s) with hg_def
  -- bounds
  obtain ⟨B, hB⟩ := exists_coeff_le w hf
  have hh : ∀ u, w (coeff u s) ≤ max 1 B := fun u => by
    by_cases h1 : w (coeff u s) ≤ 1
    · exact h1.trans (le_max_left _ _)
    · rw [not_le] at h1
      have h2 : coeff u s ^ p = coeff (p • u) f := frobeniusEquiv_symm_pow_p P p _
      calc w (coeff u s) ≤ w (coeff u s) ^ p := le_self_pow₀ h1.le hp.out.ne_zero
        _ = w (coeff (p • u) f) := by rw [← map_pow, h2]
        _ ≤ max 1 B := (hB _).trans (le_max_right _ _)
  have hq : ∀ u, w (coeff u (subst T (subst c s))) ≤ max 1 B :=
    coeff_subst_le w hT0 hTb (coeff_subst_le w hc0 hcb hh)
  have hgb : ∀ u, w (coeff u g) ≤ max (w b) (max 1 B) := fun u => by
    rw [hg_def, map_add]
    refine w.map_add_le ?_ ((hq u).trans (le_max_right _ _))
    rw [coeff_C_mul, map_mul]
    exact (mul_le_of_le_one_right (zero_le) (valuation_coeff_X_le_one w i u)).trans
      (le_max_left _ _)
  refine ⟨c, g, hcb, hc0, hcX, hdet, (isGaussBounded_of_coeff_le w hgb).1, ?_, ?_⟩
  · have hz : ∑ m, coeff (Finsupp.single m 1) (subst c s) * coeff (Finsupp.single i 1) (T m) =
        0 := Finset.sum_eq_zero fun m _ => by rw [hTi m, mul_zero]
    rw [hg_def, map_add, coeff_C_mul, coeff_X, coeff_single_subst hT0, hz, add_zero]
    simpa using hb0
  · have : CharP (MvPowerSeries σ P) p :=
      charP_of_injective_algebraMap (algebraMap P (MvPowerSeries σ P)).injective p
    rw [hg_def, add_pow_char, mul_pow, ← map_pow, hbp, ← subst_pow hTs, hfR, subst_add hcs,
      subst_mul hcs, subst_C, hci, subst_pow hcs, subst_add hTs, subst_mul hTs, subst_C,
      subst_X hTs]
    simp [hT_def]

end Chart

section Large

variable {P σ : Type*} [Field P] {p : ℕ} [Fact p.Prime] (w : Valuation P ℝ≥0) [Fintype σ]
  [DecidableEq σ]

/-- **The `p`-th root chart** over a large valued field `P` over a field `k` of characteristic
`p`: `P` is algebraically closed, hence perfect. -/
theorem exists_pthRootChart_of_isLargeValuedField {k : Type*} [Field k] [CharP k p]
    [Algebra k P] (hP : IsLargeValuedField k w) {f : MvPowerSeries σ P} {i : σ}
    (hf : IsGaussBounded (seminormOfValuation w (RingHom.id P)) 1 f)
    (ha : coeff (Finsupp.single i 1) f ≠ 0)
    (hd : ∀ m u, w (coeff u (pderiv m f)) ≤ w (coeff (Finsupp.single i 1) f)) :
    ∃ (c : σ → MvPowerSeries σ P) (g : MvPowerSeries σ P),
      (∀ m u, w (coeff u (c m)) ≤ 1) ∧ (∀ m, constantCoeff (c m) = 0) ∧
      (∀ m, m ≠ i → c m = X m) ∧
      w (Matrix.of fun l m => coeff (Finsupp.single m 1) (c l)).det = 1 ∧
      IsGaussBounded (seminormOfValuation w (RingHom.id P)) 1 g ∧
      coeff (Finsupp.single i 1) g ≠ 0 ∧
      g ^ p = subst (fun m => if m = i then X m ^ p else X m) (subst c f) := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hP.isAlgClosed
  have : PerfectRing P p := IsAlgClosed.perfectRing P p
  exact exists_pthRootChart w hf ha hd

end Large

end Singularity.LineFlows

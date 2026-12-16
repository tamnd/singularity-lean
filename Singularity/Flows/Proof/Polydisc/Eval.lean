/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.UniformSpace.UniformApproximation
import Singularity.Flows.Proof.Polydisc.SupNorm

/-!
# Evaluation of restricted series on a closed polydisc

Item F6 of the plan for Statement F (issue #1434). Let `K` be a field with an ultrametric norm
and `f = ∑ a_t T^t` a power series over `K` in the variables `T_i`, restricted on the polydisc of
radii `r`: the terms `|a_t| r^t` tend to `0`. At a point `x` of the closed polydisc
`|x_i| ≤ r_i` the terms `a_t x^t` tend to `0` as well, so when `K` is complete they are summable,
and `f(x) = ∑ a_t x^t` is defined as their sum.

## Main results

* `Singularity.Polydisc.summable_evalTerm`: the terms `a_t x^t` are summable.
* `Singularity.Polydisc.norm_eval_le`: `|f(x)| ≤ |f|_r`, the sup norm of item F5.
* `Singularity.Polydisc.eval_coe`: on polynomials the evaluation is the usual one.
* `Singularity.Polydisc.eval_add`, `Singularity.Polydisc.eval_mul`: evaluation is additive and
  multiplicative on restricted series, so it is a ring map from the restricted series
  (`Singularity.Polydisc.evalRingHom`). The product uses the Cauchy product of two summable
  families, which is summable over an ultrametric field.
* `Singularity.Polydisc.norm_eval_sub_eval_le`: if `|x_i - y_i| ≤ δ r_i` for every `i`, then
  `|f(x) - f(y)| ≤ δ |f|_r`.
* `Singularity.Polydisc.continuousOn_eval`: `x ↦ f(x)` is continuous on the polydisc, as a
  uniform limit of polynomials.
* `Singularity.Polydisc.continuousOn_eval_comp` and `Singularity.Polydisc.eval_mem_polydisc`:
  composition with a polynomial map `p` from a polydisc of radii `r'` into the polydisc of radii
  `r`, which holds as soon as `|p_i|_{r'} ≤ r_i`.

The norm of `K` enters the sup norm of item F5 as the multiplicative seminorm
`Singularity.Polydisc.normSeminorm`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology

namespace Singularity.Polydisc

section Restricted

variable {A σ : Type*} [CommRing A] {v : MulRingSeminorm A} {r : σ → ℝ}

/-- The terms `v(a_t) r^t` of a restricted series tend to `0`. -/
theorem tendsto_gaussTerm (hr : ∀ i, 0 < r i) {f : MvPowerSeries σ A}
    (hf : IsGaussRestricted v r f) : Tendsto (gaussTerm v r f) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  refine Filter.eventually_cofinite.2 ((hf ε hε).subset fun t ht => ?_)
  simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at ht ⊢
  rwa [abs_of_nonneg (gaussTerm_nonneg hr f t)] at ht

end Restricted

variable {K σ : Type*} [NormedField K]

section Point

variable (K) in
/-- The norm of a normed field as a multiplicative seminorm, the `v` of the polydisc norms. -/
def normSeminorm : MulRingSeminorm K :=
  (NormedField.toMulRingNorm K).toMulRingSeminorm

@[simp]
theorem normSeminorm_apply (a : K) : normSeminorm K a = ‖a‖ :=
  rfl

theorem isNonarchimedean_normSeminorm [IsUltrametricDist K] :
    IsNonarchimedean (normSeminorm K) :=
  fun a b => IsUltrametricDist.norm_add_le_max a b

variable (K) in
/-- A field with an ultrametric norm is a nonarchimedean topological ring. -/
theorem nonarchimedeanRing [IsUltrametricDist K] : NonarchimedeanRing K :=
  { toIsTopologicalRing := inferInstance
    is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }

/-- The closed polydisc `|x_i| ≤ r_i` of radii `r`. -/
def polydisc (r : σ → ℝ) : Set (σ → K) :=
  {x | ∀ i, ‖x i‖ ≤ r i}

theorem mem_polydisc {r : σ → ℝ} {x : σ → K} : x ∈ polydisc r ↔ ∀ i, ‖x i‖ ≤ r i :=
  Iff.rfl

/-- The value `x^t = ∏ x_i^{t_i}` of the monomial of exponent `t` at the point `x`. -/
def monomialValue (x : σ → K) (t : σ →₀ ℕ) : K :=
  t.prod (x · ^ ·)

@[simp]
theorem monomialValue_zero (x : σ → K) : monomialValue x 0 = 1 :=
  Finsupp.prod_zero_index

theorem monomialValue_add (x : σ → K) (s t : σ →₀ ℕ) :
    monomialValue x (s + t) = monomialValue x s * monomialValue x t :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _

theorem monomialValue_of_ne_zero {t : σ →₀ ℕ} (ht : t ≠ 0) : monomialValue (0 : σ → K) t = 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 ht
  exact Finset.prod_eq_zero hi (zero_pow (Finsupp.mem_support_iff.1 hi))

theorem continuous_monomialValue (t : σ →₀ ℕ) : Continuous fun x : σ → K => monomialValue x t :=
  continuous_finsetProd _ fun i _ => (continuous_apply i).pow _

theorem norm_monomialValue_le {r : σ → ℝ} {x : σ → K} (hx : x ∈ polydisc r) (t : σ →₀ ℕ) :
    ‖monomialValue x t‖ ≤ t.prod (r · ^ ·) := by
  rw [monomialValue, Finsupp.prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

/-- In an ultrametric field, if `|a|, |b| ≤ R` and `|a - b| ≤ δ R`, then
`|a^n - b^n| ≤ δ R^n`. -/
theorem norm_pow_sub_pow_le [IsUltrametricDist K] {a b : K} {R δ : ℝ} (ha : ‖a‖ ≤ R)
    (hb : ‖b‖ ≤ R) (hab : ‖a - b‖ ≤ δ * R) (hδ : 0 ≤ δ) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ δ * R ^ n := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ha
  induction n with
  | zero => simpa using hδ
  | succ n ih =>
    have h : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [h]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖a‖ * ‖a ^ n - b ^ n‖ ≤ R * (δ * R ^ n) := mul_le_mul ha ih (norm_nonneg _) hR
        _ = δ * R ^ (n + 1) := by ring
    · rw [norm_mul, norm_pow]
      calc ‖a - b‖ * ‖b‖ ^ n ≤ (δ * R) * R ^ n :=
            mul_le_mul hab (pow_le_pow_left₀ (norm_nonneg _) hb n) (pow_nonneg (norm_nonneg _) n)
              (mul_nonneg hδ hR)
        _ = δ * R ^ (n + 1) := by ring

/-- In an ultrametric field, if `|a_i|, |b_i| ≤ R_i` and `|a_i - b_i| ≤ δ R_i` for every `i`,
then `|∏ a_i - ∏ b_i| ≤ δ ∏ R_i`. -/
theorem norm_prod_sub_prod_le [IsUltrametricDist K] {ι : Type*} (s : Finset ι) {a b : ι → K}
    {R : ι → ℝ} {δ : ℝ} (ha : ∀ i, ‖a i‖ ≤ R i) (hb : ∀ i, ‖b i‖ ≤ R i)
    (hab : ∀ i, ‖a i - b i‖ ≤ δ * R i) (hδ : 0 ≤ δ) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ δ * ∏ i ∈ s, R i := by
  classical
  have hR : ∀ i, 0 ≤ R i := fun i => (norm_nonneg _).trans (ha i)
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
    have h : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [h]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ R j * (δ * ∏ i ∈ s, R i) :=
            mul_le_mul (ha j) ih (norm_nonneg _) (hR j)
        _ = δ * (R j * ∏ i ∈ s, R i) := by ring
    · rw [norm_mul, norm_prod]
      calc ‖a j - b j‖ * ∏ i ∈ s, ‖b i‖ ≤ (δ * R j) * ∏ i ∈ s, R i :=
            mul_le_mul (hab j) (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hb i)
              (Finset.prod_nonneg fun i _ => norm_nonneg _) (mul_nonneg hδ (hR j))
        _ = δ * (R j * ∏ i ∈ s, R i) := by ring

/-- If `|x_i - y_i| ≤ δ r_i` for every `i`, on the polydisc of radii `r`, then
`|x^t - y^t| ≤ δ r^t`. -/
theorem norm_monomialValue_sub_le [IsUltrametricDist K] {r : σ → ℝ} {x y : σ → K} {δ : ℝ}
    (hx : x ∈ polydisc r) (hy : y ∈ polydisc r) (hxy : ∀ i, ‖x i - y i‖ ≤ δ * r i)
    (hδ : 0 ≤ δ) (t : σ →₀ ℕ) :
    ‖monomialValue x t - monomialValue y t‖ ≤ δ * t.prod (r · ^ ·) :=
  norm_prod_sub_prod_le t.support (a := fun i => x i ^ t i) (b := fun i => y i ^ t i)
    (R := fun i => r i ^ t i)
    (fun i => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hx i) _))
    (fun i => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (hy i) _))
    (fun i => norm_pow_sub_pow_le (hx i) (hy i) (hxy i) hδ (t i)) hδ

end Point

section Eval

variable {r : σ → ℝ} {f g : MvPowerSeries σ K} {x : σ → K}

/-- The term `a_t x^t` of the value at `x` of `f = ∑ a_t T^t`. -/
def evalTerm (f : MvPowerSeries σ K) (x : σ → K) (t : σ →₀ ℕ) : K :=
  coeff t f * monomialValue x t

/-- The value `f(x) = ∑ a_t x^t` of a power series at a point, as the sum of its terms. It is
the expected value when the terms are summable (`Singularity.Polydisc.summable_evalTerm`). -/
noncomputable def eval (x : σ → K) (f : MvPowerSeries σ K) : K :=
  ∑' t, evalTerm f x t

theorem evalTerm_add (f g : MvPowerSeries σ K) (x : σ → K) (t : σ →₀ ℕ) :
    evalTerm (f + g) x t = evalTerm f x t + evalTerm g x t := by
  simp [evalTerm, add_mul]

theorem evalTerm_neg (f : MvPowerSeries σ K) (x : σ → K) (t : σ →₀ ℕ) :
    evalTerm (-f) x t = -evalTerm f x t := by
  simp [evalTerm]

theorem evalTerm_sub (f g : MvPowerSeries σ K) (x : σ → K) (t : σ →₀ ℕ) :
    evalTerm (f - g) x t = evalTerm f x t - evalTerm g x t := by
  simp [evalTerm, sub_mul]

theorem evalTerm_C_mul (a : K) (f : MvPowerSeries σ K) (x : σ → K) (t : σ →₀ ℕ) :
    evalTerm (C a * f) x t = a * evalTerm f x t := by
  rw [evalTerm, evalTerm, coeff_C_mul, mul_assoc]

/-- The terms of `f g` at `x` are the sums of products of terms along the antidiagonal. -/
theorem evalTerm_mul [DecidableEq σ] (f g : MvPowerSeries σ K) (x : σ → K) (t : σ →₀ ℕ) :
    evalTerm (f * g) x t = ∑ p ∈ Finset.antidiagonal t, evalTerm f x p.1 * evalTerm g x p.2 := by
  rw [evalTerm, coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.1 hp, monomialValue_add, evalTerm, evalTerm]
  ring

theorem norm_evalTerm_le (hx : x ∈ polydisc r) (f : MvPowerSeries σ K) (t : σ →₀ ℕ) :
    ‖evalTerm f x t‖ ≤ gaussTerm (normSeminorm K) r f t := by
  rw [evalTerm, norm_mul, gaussTerm, normSeminorm_apply]
  exact mul_le_mul_of_nonneg_left (norm_monomialValue_le hx t) (norm_nonneg _)

/-- At a point of the polydisc, the terms `a_t x^t` of a restricted series tend to `0`. -/
theorem tendsto_evalTerm (hr : ∀ i, 0 < r i) (hf : IsGaussRestricted (normSeminorm K) r f)
    (hx : x ∈ polydisc r) : Tendsto (evalTerm f x) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun t => norm_nonneg _) (norm_evalTerm_le hx f) (tendsto_gaussTerm hr hf)

/-- Over a complete ultrametric field, the terms `a_t x^t` of a restricted series at a point of
the polydisc are summable. -/
theorem summable_evalTerm [IsUltrametricDist K] [CompleteSpace K] (hr : ∀ i, 0 < r i)
    (hf : IsGaussRestricted (normSeminorm K) r f) (hx : x ∈ polydisc r) :
    Summable (evalTerm f x) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tendsto_evalTerm hr hf hx)

/-- `|f(x)| ≤ |f|_r` at every point `x` of the polydisc of radii `r`. -/
theorem norm_eval_le [IsUltrametricDist K] (hr : ∀ i, 0 < r i)
    (hf : IsGaussRestricted (normSeminorm K) r f) (hx : x ∈ polydisc r) :
    ‖eval x f‖ ≤ gaussNorm (normSeminorm K) r f :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (gaussNorm_nonneg _ _ _ fun a => apply_nonneg _ a)
    fun t => (norm_evalTerm_le hx f t).trans (gaussTerm_le hr hf t)

/-- On a polynomial, the evaluation is the usual one. -/
theorem eval_coe (x : σ → K) (p : MvPolynomial σ K) :
    eval x (p : MvPowerSeries σ K) = MvPolynomial.eval x p := by
  have h0 : ∀ t ∉ p.support, evalTerm (p : MvPowerSeries σ K) x t = 0 := fun t ht => by
    rw [evalTerm, MvPolynomial.coeff_coe, not_not.1 (mt MvPolynomial.mem_support_iff.2 ht),
      zero_mul]
  rw [eval, tsum_eq_sum h0, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [evalTerm, MvPolynomial.coeff_coe]
  rfl

@[simp]
theorem eval_C (x : σ → K) (a : K) : eval x (C a : MvPowerSeries σ K) = a := by
  rw [← MvPolynomial.coe_C, eval_coe, MvPolynomial.eval_C]

@[simp]
theorem eval_X (x : σ → K) (i : σ) : eval x (X i : MvPowerSeries σ K) = x i := by
  rw [← MvPolynomial.coe_X, eval_coe, MvPolynomial.eval_X]

@[simp]
theorem eval_zero (x : σ → K) : eval x (0 : MvPowerSeries σ K) = 0 := by
  rw [← MvPolynomial.coe_zero, eval_coe, map_zero]

@[simp]
theorem eval_one (x : σ → K) : eval x (1 : MvPowerSeries σ K) = 1 := by
  rw [← MvPolynomial.coe_one, eval_coe, map_one]

/-- At the origin, the value of a series is its constant coefficient. -/
theorem eval_zero_point (f : MvPowerSeries σ K) : eval 0 f = constantCoeff f := by
  rw [eval, tsum_eq_single 0 fun t ht => by rw [evalTerm, monomialValue_of_ne_zero ht, mul_zero],
    evalTerm, monomialValue_zero, mul_one, coeff_zero_eq_constantCoeff_apply]

theorem eval_neg (x : σ → K) (f : MvPowerSeries σ K) : eval x (-f) = -eval x f := by
  simp only [eval, evalTerm_neg, tsum_neg]

theorem eval_C_mul (x : σ → K) (a : K) (f : MvPowerSeries σ K) :
    eval x (C a * f) = a * eval x f := by
  simp only [eval, evalTerm_C_mul, tsum_mul_left]

variable [IsUltrametricDist K] [CompleteSpace K]

theorem eval_add (hr : ∀ i, 0 < r i) (hf : IsGaussRestricted (normSeminorm K) r f)
    (hg : IsGaussRestricted (normSeminorm K) r g) (hx : x ∈ polydisc r) :
    eval x (f + g) = eval x f + eval x g := by
  simp only [eval, evalTerm_add]
  exact (summable_evalTerm hr hf hx).tsum_add (summable_evalTerm hr hg hx)

theorem eval_sub (hr : ∀ i, 0 < r i) (hf : IsGaussRestricted (normSeminorm K) r f)
    (hg : IsGaussRestricted (normSeminorm K) r g) (hx : x ∈ polydisc r) :
    eval x (f - g) = eval x f - eval x g := by
  simp only [eval, evalTerm_sub]
  exact (summable_evalTerm hr hf hx).tsum_sub (summable_evalTerm hr hg hx)

/-- `(f g)(x) = f(x) g(x)` for restricted series `f` and `g`: the Cauchy product of the two
summable families of terms is summable over an ultrametric field. -/
theorem eval_mul (hr : ∀ i, 0 < r i) (hf : IsGaussRestricted (normSeminorm K) r f)
    (hg : IsGaussRestricted (normSeminorm K) r g) (hx : x ∈ polydisc r) :
    eval x (f * g) = eval x f * eval x g := by
  classical
  have := nonarchimedeanRing K
  have h1 := summable_evalTerm hr hf hx
  have h2 := summable_evalTerm hr hg hx
  unfold eval
  rw [h1.tsum_mul_tsum_eq_tsum_sum_antidiagonal h2 (h1.mul_of_nonarchimedean h2)]
  exact tsum_congr fun t => evalTerm_mul f g x t

theorem eval_pow (hr : ∀ i, 0 < r i) (hf : IsGaussRestricted (normSeminorm K) r f)
    (hx : x ∈ polydisc r) (n : ℕ) : eval x (f ^ n) = eval x f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfn : IsGaussRestricted (normSeminorm K) r (f ^ n) :=
      Subring.pow_mem (gaussRestricted _ isNonarchimedean_normSeminorm r hr) hf n
    rw [pow_succ, eval_mul hr hfn hf hx, ih, pow_succ]

variable (r) in
/-- Evaluation at a point `x` of the polydisc, as a ring map from the restricted series. -/
noncomputable def evalRingHom (hr : ∀ i, 0 < r i) (x : σ → K) (hx : x ∈ polydisc r) :
    gaussRestricted (normSeminorm K) isNonarchimedean_normSeminorm r hr →+* K where
  toFun f := eval x f
  map_one' := eval_one x
  map_mul' f g := eval_mul hr f.2 g.2 hx
  map_zero' := eval_zero x
  map_add' f g := eval_add hr f.2 g.2 hx

@[simp]
theorem evalRingHom_apply (hr : ∀ i, 0 < r i) (hx : x ∈ polydisc r)
    (f : gaussRestricted (normSeminorm K) isNonarchimedean_normSeminorm r hr) :
    evalRingHom r hr x hx f = eval x f :=
  rfl

/-- If `|x_i - y_i| ≤ δ r_i` for every `i`, then `|f(x) - f(y)| ≤ δ |f|_r`. -/
theorem norm_eval_sub_eval_le (hr : ∀ i, 0 < r i) (hf : IsGaussRestricted (normSeminorm K) r f)
    {y : σ → K} (hx : x ∈ polydisc r) (hy : y ∈ polydisc r) {δ : ℝ} (hδ : 0 ≤ δ)
    (hxy : ∀ i, ‖x i - y i‖ ≤ δ * r i) :
    ‖eval x f - eval y f‖ ≤ δ * gaussNorm (normSeminorm K) r f := by
  unfold eval
  rw [← (summable_evalTerm hr hf hx).tsum_sub (summable_evalTerm hr hf hy)]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg
    (mul_nonneg hδ (gaussNorm_nonneg _ _ _ fun a => apply_nonneg _ a)) fun t => ?_
  rw [evalTerm, evalTerm, ← mul_sub, norm_mul]
  calc ‖coeff t f‖ * ‖monomialValue x t - monomialValue y t‖
      ≤ ‖coeff t f‖ * (δ * t.prod (r · ^ ·)) :=
        mul_le_mul_of_nonneg_left (norm_monomialValue_sub_le hx hy hxy hδ t) (norm_nonneg _)
    _ = δ * gaussTerm (normSeminorm K) r f t := by rw [gaussTerm, normSeminorm_apply]; ring
    _ ≤ δ * gaussNorm (normSeminorm K) r f := mul_le_mul_of_nonneg_left (gaussTerm_le hr hf t) hδ

/-- A restricted series is continuous on the closed polydisc: it is the uniform limit there of
its partial sums over finite sets of exponents. -/
theorem continuousOn_eval (hr : ∀ i, 0 < r i) (hf : IsGaussRestricted (normSeminorm K) r f) :
    ContinuousOn (fun x => eval x f) (polydisc r) := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  set S := (hf (ε / 2) (half_pos hε)).toFinset
  refine ⟨fun x => ∑ t ∈ S, evalTerm f x t, ?_, fun x hx => hεu ?_⟩
  · exact (continuous_finsetSum _ fun t _ =>
      continuous_const.mul (continuous_monomialValue t)).continuousOn
  · rw [dist_eq_norm, eval, ← (summable_evalTerm hr hf hx).sum_add_tsum_compl (s := S),
      add_sub_cancel_left]
    refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hε).le
      fun t => ?_).trans_lt (half_lt_self hε)
    have ht : (t : σ →₀ ℕ) ∉ S := fun h => t.2 (Finset.mem_coe.2 h)
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at ht
    exact (norm_evalTerm_le hx f t).trans ht.le

end Eval

section Comp

variable {τ : Type*} {r : σ → ℝ} {r' : τ → ℝ}

/-- A polynomial map `p` with `|p_i|_{r'} ≤ r_i` sends the polydisc of radii `r'` into the
polydisc of radii `r`. -/
theorem eval_mem_polydisc [IsUltrametricDist K] (hr' : ∀ i, 0 < r' i)
    (p : σ → MvPolynomial τ K)
    (hp : ∀ i, gaussNorm (normSeminorm K) r' (p i : MvPowerSeries τ K) ≤ r i) {x : τ → K}
    (hx : x ∈ polydisc r') : (fun i => MvPolynomial.eval x (p i)) ∈ polydisc r := fun i => by
  show ‖MvPolynomial.eval x (p i)‖ ≤ r i
  rw [← eval_coe]
  exact (norm_eval_le hr' (isGaussRestricted_coe _) hx).trans (hp i)

/-- Composition with a polynomial map: if the polynomials `p_i` send the polydisc of radii `r'`
into the polydisc of radii `r`, then `x ↦ f(p(x))` is continuous on the polydisc of radii `r'`
for every restricted series `f`. -/
theorem continuousOn_eval_comp [IsUltrametricDist K] [CompleteSpace K] (hr : ∀ i, 0 < r i)
    {f : MvPowerSeries σ K} (hf : IsGaussRestricted (normSeminorm K) r f)
    (p : σ → MvPolynomial τ K)
    (hp : ∀ x ∈ polydisc r', (fun i => MvPolynomial.eval x (p i)) ∈ polydisc r) :
    ContinuousOn (fun x => eval (fun i => MvPolynomial.eval x (p i)) f) (polydisc r') :=
  (continuousOn_eval hr hf).comp
    (continuous_pi fun i => MvPolynomial.continuous_eval (p i)).continuousOn fun x hx => hp x hx

end Comp

end Singularity.Polydisc

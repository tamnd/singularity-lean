/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Polydisc.Eval

/-!
# Sup norms of power series over an ultrametric normed field

Let `K` be a normed field. For a power series `f = ∑ a_t T^t` in the variables `σ` over `K`, the
sup norm is `|f| = sup_t ‖a_t‖`, and for a real number `r` the weighted sup norm is
`|f|_r = sup_t ‖a_t‖ r^|t|`, where `|t|` is the total degree of `t`. Both are special cases of the
Gauss norm of `Singularity/Flows/Proof/Polydisc/SupNorm.lean`: the seminorm is the norm of `K`
(`Singularity.Polydisc.normSeminorm`) and all radii are `1`, respectively `r`. This file sets up
the names used by the later parts of the power-series layer of Statement F (issue #1434) and states
the basic facts in the language of norms. The level files of the proof state the same sup norm for
a real valuation `w` as `Singularity.Polydisc.unitNorm w`; for the norm valuation of `K` the two
agree (`Singularity.Polydisc.unitNorm_valuation` in `PBasis/NormForm.lean`).

## Main definitions

* `Singularity.Polydisc.supNorm f`: the sup norm `sup_t ‖a_t‖`.
* `Singularity.Polydisc.weightedSupNorm r f`: the weighted sup norm `sup_t ‖a_t‖ r^|t|`.
* `Singularity.Polydisc.IsBoundedSeries f`: the coefficients of `f` are bounded.
* `Singularity.Polydisc.IsRestrictedSeries f`: the coefficients of `f` tend to `0`.
* `Singularity.Polydisc.boundedSeries K σ` and `Singularity.Polydisc.restrictedSeries K σ`: the
  subrings of bounded and of restricted series, when `K` is ultrametric.

## Main results

* `Singularity.Polydisc.isBoundedSeries_iff`, `Singularity.Polydisc.isRestrictedSeries_iff`: the
  two classes in terms of the norms of the coefficients.
* `Singularity.Polydisc.supNorm_add_le`, `Singularity.Polydisc.supNorm_mul_le`: the sup norm is
  ultrametric and submultiplicative on bounded series.
* `Singularity.Polydisc.supNorm_mul`, `Singularity.Polydisc.weightedSupNorm_mul`: with finitely
  many variables both norms are multiplicative on bounded series (the Gauss lemma).
* `Singularity.Polydisc.exists_weightedTerm_eq_weightedSupNorm`: for `0 < r < 1` and finitely many
  variables, a bounded series attains its weighted sup norm at some exponent.

## Proof

Every statement is the case of a statement on Gauss norms of `Polydisc/SupNorm.lean` and
`Link/GaussRestricted.lean`. At radius `1` the term `v(a_t) r^t` is `‖a_t‖`, because the product of
the radii is a product of ones, and at a constant radius `r` it is `‖a_t‖ r^|t|`. The attained
weighted norm uses that a series bounded at radius `1` is restricted at every radius `0 ≤ r < 1`
(`Singularity.Polydisc.IsGaussBounded.isGaussRestricted_mul_radius`), and that a restricted series
of positive norm attains it (`Singularity.IsGaussRestricted.finite_attained`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

noncomputable section

namespace Singularity.Polydisc

variable {K σ : Type*} [NormedField K]

section Defs

/-- The **sup norm** `sup_t ‖a_t‖` of a power series `f = ∑ a_t T^t`: the Gauss norm with all
radii `1`. As for every Gauss norm, it is `0` when the coefficients are unbounded. -/
abbrev supNorm (f : MvPowerSeries σ K) : ℝ :=
  gaussNorm (normSeminorm K) 1 f

/-- The **weighted sup norm** `sup_t ‖a_t‖ r^|t|` of a power series `f = ∑ a_t T^t`: the Gauss norm
with all radii `r`. -/
abbrev weightedSupNorm (r : ℝ) (f : MvPowerSeries σ K) : ℝ :=
  gaussNorm (normSeminorm K) (fun _ => r) f

/-- The power series `f` has **bounded coefficients**: the norms `‖a_t‖` are bounded. -/
abbrev IsBoundedSeries (f : MvPowerSeries σ K) : Prop :=
  IsGaussBounded (normSeminorm K) 1 f

/-- The power series `f` is **restricted**: its coefficients tend to `0`, that is, for every
`ε > 0` only finitely many coefficients have norm at least `ε`. -/
abbrev IsRestrictedSeries (f : MvPowerSeries σ K) : Prop :=
  IsGaussRestricted (normSeminorm K) 1 f

/-- All radii `1` are positive. -/
theorem one_radius_pos : ∀ i : σ, 0 < (1 : σ → ℝ) i :=
  fun _ => one_pos

variable (K σ)

/-- The **bounded series** over an ultrametric field, a subring of the power series. -/
abbrev boundedSeries [IsUltrametricDist K] : Subring (MvPowerSeries σ K) :=
  gaussBounded (normSeminorm K) isNonarchimedean_normSeminorm 1 one_radius_pos

/-- The **restricted series** over an ultrametric field, a subring of the power series. -/
abbrev restrictedSeries [IsUltrametricDist K] : Subring (MvPowerSeries σ K) :=
  gaussRestricted (normSeminorm K) isNonarchimedean_normSeminorm 1 one_radius_pos

end Defs

section Terms

/-- At radius `1` the term of exponent `t` is the norm of the coefficient. -/
@[simp]
theorem gaussTerm_normSeminorm_one (f : MvPowerSeries σ K) (t : σ →₀ ℕ) :
    gaussTerm (normSeminorm K) 1 f t = ‖coeff t f‖ := by
  simp [gaussTerm, Finsupp.prod]

/-- At the constant radius `r` the product of the radii is `r^|t|`. -/
theorem prod_constRadius_pow (r : ℝ) (t : σ →₀ ℕ) :
    t.prod ((fun _ : σ => r) · ^ ·) = r ^ t.degree := by
  simp only [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

/-- At the constant radius `r` the term of exponent `t` is `‖a_t‖ r^|t|`. -/
theorem gaussTerm_normSeminorm_const (r : ℝ) (f : MvPowerSeries σ K) (t : σ →₀ ℕ) :
    gaussTerm (normSeminorm K) (fun _ => r) f t = ‖coeff t f‖ * r ^ t.degree := by
  rw [gaussTerm, prod_constRadius_pow, normSeminorm_apply]

/-- The sup norm is the supremum of the norms of the coefficients. -/
theorem supNorm_eq_iSup (f : MvPowerSeries σ K) : supNorm f = ⨆ t, ‖coeff t f‖ := by
  rw [supNorm, gaussNorm_eq_iSup_gaussTerm]
  exact iSup_congr fun t => gaussTerm_normSeminorm_one f t

/-- A power series is bounded when some `C` bounds the norms of all its coefficients. -/
theorem isBoundedSeries_iff {f : MvPowerSeries σ K} :
    IsBoundedSeries f ↔ ∃ C, ∀ t, ‖coeff t f‖ ≤ C := by
  unfold IsBoundedSeries IsGaussBounded
  simp only [gaussTerm_normSeminorm_one]

/-- A power series is restricted when, for every `ε > 0`, only finitely many coefficients have
norm at least `ε`. -/
theorem isRestrictedSeries_iff {f : MvPowerSeries σ K} :
    IsRestrictedSeries f ↔ ∀ ε : ℝ, 0 < ε → {t | ε ≤ ‖coeff t f‖}.Finite := by
  unfold IsRestrictedSeries IsGaussRestricted
  simp only [gaussTerm_normSeminorm_one]

/-- A restricted series is bounded. -/
theorem IsRestrictedSeries.isBoundedSeries {f : MvPowerSeries σ K} (hf : IsRestrictedSeries f) :
    IsBoundedSeries f :=
  IsGaussRestricted.isGaussBounded one_radius_pos hf

end Terms

section SupNorm

variable {f g : MvPowerSeries σ K}

/-- The sup norm is nonnegative. -/
theorem supNorm_nonneg (f : MvPowerSeries σ K) : 0 ≤ supNorm f :=
  gaussNorm_nonneg _ _ _ (apply_nonneg (normSeminorm K))

/-- The sup norm of `0` is `0`. -/
@[simp]
theorem supNorm_zero : supNorm (0 : MvPowerSeries σ K) = 0 :=
  gaussNorm_zero _ _ (map_zero (normSeminorm K))

/-- Every coefficient of a bounded series has norm at most the sup norm. -/
theorem norm_coeff_le_supNorm (hf : IsBoundedSeries f) (t : σ →₀ ℕ) :
    ‖coeff t f‖ ≤ supNorm f := by
  have h := IsGaussBounded.gaussTerm_le hf t
  rwa [gaussTerm_normSeminorm_one] at h

/-- A nonnegative bound of the norms of all coefficients bounds the sup norm. -/
theorem supNorm_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, ‖coeff t f‖ ≤ C) : supNorm f ≤ C :=
  gaussNorm_le_of_forall_le hC fun t => by
    rw [gaussTerm_normSeminorm_one]
    exact h t

/-- Below the sup norm there is the norm of a coefficient. -/
theorem exists_lt_norm_coeff_of_lt_supNorm {c : ℝ} (h : c < supNorm f) :
    ∃ t, c < ‖coeff t f‖ := by
  by_contra hne
  push_neg at hne
  exact absurd h (not_lt.2 (supNorm_le ((norm_nonneg _).trans (hne 0)) hne))

/-- A bounded series has sup norm `0` exactly when it is `0`. -/
theorem supNorm_eq_zero_iff (hf : IsBoundedSeries f) : supNorm f = 0 ↔ f = 0 :=
  gaussNorm_eq_zero_iff _ _ f (map_zero (normSeminorm K)) (apply_nonneg (normSeminorm K))
    (fun x hx => by simpa using hx) one_radius_pos (IsGaussBounded.hasGaussNorm hf)

/-- A nonzero bounded series has positive sup norm. -/
theorem supNorm_pos (hf : IsBoundedSeries f) (h : f ≠ 0) : 0 < supNorm f :=
  (supNorm_nonneg f).lt_of_ne fun h0 => h ((supNorm_eq_zero_iff hf).1 h0.symm)

/-- The sup norm of a constant is its norm. -/
@[simp]
theorem supNorm_C (a : K) : supNorm (C a : MvPowerSeries σ K) = ‖a‖ := by
  rw [supNorm, gaussNorm_C one_radius_pos, normSeminorm_apply]

/-- The sup norm of `1` is `1`. -/
@[simp]
theorem supNorm_one : supNorm (1 : MvPowerSeries σ K) = 1 :=
  gaussNorm_one one_radius_pos

/-- The sup norm of a variable is `1`. -/
@[simp]
theorem supNorm_X (i : σ) : supNorm (X i : MvPowerSeries σ K) = 1 :=
  gaussNorm_X one_radius_pos i

/-- The sup norm is invariant under negation. -/
@[simp]
theorem supNorm_neg (f : MvPowerSeries σ K) : supNorm (-f) = supNorm f :=
  gaussNorm_neg _ _ (map_neg_eq_map (normSeminorm K)) f

/-- Multiplying by the constant `a` multiplies the sup norm by `‖a‖`. -/
theorem supNorm_C_mul (a : K) (f : MvPowerSeries σ K) : supNorm (C a * f) = ‖a‖ * supNorm f := by
  rw [supNorm, gaussNorm_C_mul, normSeminorm_apply]

end SupNorm

section Bounded

variable [IsUltrametricDist K] {f g : MvPowerSeries σ K}

/-- Polynomials are bounded series. -/
theorem isBoundedSeries_coe (p : MvPolynomial σ K) : IsBoundedSeries (p : MvPowerSeries σ K) :=
  isGaussBounded_coe one_radius_pos p

/-- The series `0` is bounded. -/
theorem isBoundedSeries_zero : IsBoundedSeries (0 : MvPowerSeries σ K) :=
  (boundedSeries K σ).zero_mem

/-- The series `1` is bounded. -/
theorem isBoundedSeries_one : IsBoundedSeries (1 : MvPowerSeries σ K) :=
  (boundedSeries K σ).one_mem

/-- Constants are bounded series. -/
theorem isBoundedSeries_C (a : K) : IsBoundedSeries (C a : MvPowerSeries σ K) := by
  simpa using isBoundedSeries_coe (σ := σ) (MvPolynomial.C a)

/-- Variables are bounded series. -/
theorem isBoundedSeries_X (i : σ) : IsBoundedSeries (X i : MvPowerSeries σ K) := by
  simpa using isBoundedSeries_coe (K := K) (MvPolynomial.X i)

/-- A sum of bounded series is bounded. -/
theorem IsBoundedSeries.add (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) :
    IsBoundedSeries (f + g) :=
  IsGaussBounded.add isNonarchimedean_normSeminorm one_radius_pos hf hg

/-- The negative of a bounded series is bounded. -/
theorem IsBoundedSeries.neg (hf : IsBoundedSeries f) : IsBoundedSeries (-f) :=
  IsGaussBounded.neg hf

/-- A difference of bounded series is bounded. -/
theorem IsBoundedSeries.sub (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) :
    IsBoundedSeries (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- A product of bounded series is bounded. -/
theorem IsBoundedSeries.mul (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) :
    IsBoundedSeries (f * g) :=
  IsGaussBounded.mul isNonarchimedean_normSeminorm one_radius_pos hf hg

/-- A power of a bounded series is bounded. -/
theorem IsBoundedSeries.pow (hf : IsBoundedSeries f) (n : ℕ) : IsBoundedSeries (f ^ n) :=
  IsGaussBounded.pow isNonarchimedean_normSeminorm one_radius_pos hf n

/-- The sup norm is ultrametric on bounded series. -/
theorem supNorm_add_le (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) :
    supNorm (f + g) ≤ max (supNorm f) (supNorm g) :=
  gaussNorm_add_le_of_isGaussBounded isNonarchimedean_normSeminorm one_radius_pos hf hg

/-- The ultrametric inequality for a difference of bounded series. -/
theorem supNorm_sub_le (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) :
    supNorm (f - g) ≤ max (supNorm f) (supNorm g) := by
  rw [sub_eq_add_neg, ← supNorm_neg g]
  exact supNorm_add_le hf hg.neg

/-- The sup norm is submultiplicative on bounded series. -/
theorem supNorm_mul_le (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) :
    supNorm (f * g) ≤ supNorm f * supNorm g :=
  gaussNorm_mul_le_of_isGaussBounded isNonarchimedean_normSeminorm one_radius_pos hf hg

/-- A coefficient of a product of bounded series has norm at most the product of the sup norms. -/
theorem norm_coeff_mul_le (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) (t : σ →₀ ℕ) :
    ‖coeff t (f * g)‖ ≤ supNorm f * supNorm g :=
  (norm_coeff_le_supNorm (hf.mul hg) t).trans (supNorm_mul_le hf hg)

/-- **The Gauss lemma.** With finitely many variables the sup norm is multiplicative on bounded
series. -/
theorem supNorm_mul [Finite σ] (hf : IsBoundedSeries f) (hg : IsBoundedSeries g) :
    supNorm (f * g) = supNorm f * supNorm g :=
  gaussNorm_mul_of_isGaussBounded isNonarchimedean_normSeminorm one_radius_pos hf hg

/-- With finitely many variables the sup norm of a power of a bounded series is the power of the
sup norm. -/
theorem supNorm_pow [Finite σ] (hf : IsBoundedSeries f) (n : ℕ) :
    supNorm (f ^ n) = supNorm f ^ n :=
  gaussNorm_pow_of_isGaussBounded isNonarchimedean_normSeminorm one_radius_pos hf n

end Bounded

section Weighted

variable {r : ℝ} {f g : MvPowerSeries σ K}

/-- At radius `1` the weighted sup norm is the sup norm. -/
@[simp]
theorem weightedSupNorm_one_left (f : MvPowerSeries σ K) : weightedSupNorm 1 f = supNorm f :=
  rfl

/-- The weighted sup norm is nonnegative. -/
theorem weightedSupNorm_nonneg (r : ℝ) (f : MvPowerSeries σ K) : 0 ≤ weightedSupNorm r f :=
  gaussNorm_nonneg _ _ _ (apply_nonneg (normSeminorm K))

/-- For a series bounded at radius `r`, every weighted term `‖a_t‖ r^|t|` is at most the weighted
sup norm. -/
theorem norm_coeff_mul_pow_le_weightedSupNorm
    (hf : IsGaussBounded (normSeminorm K) (fun _ => r) f) (t : σ →₀ ℕ) :
    ‖coeff t f‖ * r ^ t.degree ≤ weightedSupNorm r f := by
  have h := IsGaussBounded.gaussTerm_le hf t
  rwa [gaussTerm_normSeminorm_const] at h

/-- A nonnegative bound of all weighted terms bounds the weighted sup norm. -/
theorem weightedSupNorm_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ t, ‖coeff t f‖ * r ^ t.degree ≤ C) :
    weightedSupNorm r f ≤ C :=
  gaussNorm_le_of_forall_le hC fun t => by
    rw [gaussTerm_normSeminorm_const]
    exact h t

/-- For `0 ≤ r ≤ 1` a bounded series is bounded at radius `r`. -/
theorem IsBoundedSeries.isGaussBounded_const (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hf : IsBoundedSeries f) : IsGaussBounded (normSeminorm K) (fun _ => r) f :=
  IsGaussBounded.of_le_radius (fun _ => hr0) (fun _ => hr1) hf

/-- For `0 ≤ r ≤ 1` the weighted sup norm of a bounded series is at most its sup norm. -/
theorem weightedSupNorm_le_supNorm (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hf : IsBoundedSeries f) :
    weightedSupNorm r f ≤ supNorm f :=
  gaussNorm_le_of_le_radius (fun _ => hr0) (fun _ => hr1) hf

/-- The weighted sup norm of a constant is its norm. -/
@[simp]
theorem weightedSupNorm_C (hr : 0 < r) (a : K) :
    weightedSupNorm r (C a : MvPowerSeries σ K) = ‖a‖ := by
  rw [weightedSupNorm, gaussNorm_C (fun _ => hr), normSeminorm_apply]

/-- The weighted sup norm of `1` is `1`. -/
theorem weightedSupNorm_one (hr : 0 < r) : weightedSupNorm r (1 : MvPowerSeries σ K) = 1 :=
  gaussNorm_one fun _ => hr

/-- The weighted sup norm of a variable is `r`. -/
theorem weightedSupNorm_X (hr : 0 < r) (i : σ) :
    weightedSupNorm r (X i : MvPowerSeries σ K) = r :=
  gaussNorm_X (fun _ => hr) i

/-- A series bounded at radius `r > 0` has weighted sup norm `0` exactly when it is `0`. -/
theorem weightedSupNorm_eq_zero_iff (hr : 0 < r)
    (hf : IsGaussBounded (normSeminorm K) (fun _ => r) f) : weightedSupNorm r f = 0 ↔ f = 0 :=
  gaussNorm_eq_zero_iff _ _ f (map_zero (normSeminorm K)) (apply_nonneg (normSeminorm K))
    (fun x hx => by simpa using hx) (fun _ => hr) hf.hasGaussNorm

/-- For `0 < r < 1` and finitely many variables, a nonzero bounded series attains its weighted sup
norm: some exponent `t` has `‖a_t‖ r^|t| = |f|_r`. -/
theorem exists_weightedTerm_eq_weightedSupNorm [Finite σ] (hr0 : 0 < r) (hr1 : r < 1)
    (hf : IsBoundedSeries f) (hne : f ≠ 0) :
    ∃ t, ‖coeff t f‖ * r ^ t.degree = weightedSupNorm r f := by
  have hrad : (fun i : σ => r * (1 : σ → ℝ) i) = fun _ => r := funext fun _ => mul_one r
  have hres : IsGaussRestricted (normSeminorm K) (fun _ => r) f := by
    rw [← hrad]
    exact IsGaussBounded.isGaussRestricted_mul_radius hr0.le hr1 hf
  have hpos : 0 < weightedSupNorm r f :=
    (weightedSupNorm_nonneg r f).lt_of_ne fun h0 =>
      hne (((weightedSupNorm_eq_zero_iff hr0 (hres.isGaussBounded fun _ => hr0)).1 h0.symm))
  obtain ⟨t, ht⟩ := (hres.finite_attained (fun _ => hr0) hpos).2
  exact ⟨t, by rw [← gaussTerm_normSeminorm_const]; exact ht⟩

variable [IsUltrametricDist K]

/-- The weighted sup norm is ultrametric on series bounded at radius `r > 0`. -/
theorem weightedSupNorm_add_le (hr : 0 < r) (hf : IsGaussBounded (normSeminorm K) (fun _ => r) f)
    (hg : IsGaussBounded (normSeminorm K) (fun _ => r) g) :
    weightedSupNorm r (f + g) ≤ max (weightedSupNorm r f) (weightedSupNorm r g) :=
  gaussNorm_add_le_of_isGaussBounded isNonarchimedean_normSeminorm (fun _ => hr) hf hg

/-- **The Gauss lemma at radius `r`.** With finitely many variables the weighted sup norm is
multiplicative on series bounded at radius `r > 0`. -/
theorem weightedSupNorm_mul [Finite σ] (hr : 0 < r)
    (hf : IsGaussBounded (normSeminorm K) (fun _ => r) f)
    (hg : IsGaussBounded (normSeminorm K) (fun _ => r) g) :
    weightedSupNorm r (f * g) = weightedSupNorm r f * weightedSupNorm r g :=
  gaussNorm_mul_of_isGaussBounded isNonarchimedean_normSeminorm (fun _ => hr) hf hg

/-- With finitely many variables the weighted sup norm of a power is the power of the weighted
sup norm, for a series bounded at radius `r > 0`. -/
theorem weightedSupNorm_pow [Finite σ] (hr : 0 < r)
    (hf : IsGaussBounded (normSeminorm K) (fun _ => r) f) (n : ℕ) :
    weightedSupNorm r (f ^ n) = weightedSupNorm r f ^ n :=
  gaussNorm_pow_of_isGaussBounded isNonarchimedean_normSeminorm (fun _ => hr) hf n

end Weighted

end Singularity.Polydisc

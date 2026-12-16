/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.GaussRestricted

/-!
# The sup norm of power series on a polydisc

This file is item F5 of the plan for Statement F: the weighted sup norm of power series in several
variables, on the bounded series of a closed polydisc. It extends `Singularity/Flows/GaussNorm.lean`
from one variable to several, and adds the bounded series to the restricted series of
`Singularity/Link/GaussRestricted.lean`.

Let `v` be an ultrametric multiplicative seminorm on a commutative ring `A`, for instance a real
valuation of a field (`Singularity.seminormOfValuation v (RingHom.id K)`), and let `r` be a family of
positive radii. For `f = ∑ a_t T^t` in `A[[T]]` the sup norm `|f|_r = sup_t v(a_t) r^t` is Mathlib's
`MvPowerSeries.gaussNorm`. The series `f` is bounded on the polydisc of radii `r` when the terms
`v(a_t) r^t` are bounded, and restricted when they tend to `0`
(`Singularity.IsGaussRestricted`).

## Main definitions

* `Singularity.Polydisc.IsGaussBounded v r f`: the terms `v(a_t) r^t` of `f` are bounded.
* `Singularity.Polydisc.gaussBounded v hv r hr`: the bounded series, a subring of `A[[T]]` that
  contains the restricted series (`Singularity.Polydisc.gaussRestricted_le_gaussBounded`).
* `Singularity.Polydisc.gaussBoundedSeminorm v hv r hr`: for finitely many variables, the sup norm
  on the bounded series, as an ultrametric `MulRingSeminorm`.

## Main results

* `Singularity.Polydisc.gaussTerm_mul_le`: each term of `fg` is at most `|f|_r |g|_r`, so the
  bounded series are closed under products (`Singularity.Polydisc.IsGaussBounded.mul`).
* `Singularity.Polydisc.gaussNorm_le_of_le_radius`: a series bounded on a polydisc is bounded on
  every smaller polydisc, with a smaller norm.
* `Singularity.Polydisc.gaussTerm_mul_radius`: shrinking all radii by `s` multiplies the term of
  exponent `t` by `s^|t|`.
* `Singularity.Polydisc.IsGaussBounded.isGaussRestricted_mul_radius`: for finitely many variables,
  a series bounded on a polydisc is restricted on the polydisc shrunk by any `s < 1`.
* `Singularity.Polydisc.gaussNorm_mul_of_isGaussBounded`: for finitely many variables, the sup norm
  is multiplicative on bounded series, `|fg|_r = |f|_r |g|_r`.
* `Singularity.Polydisc.gaussNorm_C_mul`, `Singularity.Polydisc.gaussNorm_monomial`,
  `Singularity.Polydisc.gaussNorm_C`, `Singularity.Polydisc.gaussNorm_X`: the norms of scalar
  multiples, monomials, constants and variables.

## The proof

The ring properties are those of the restricted series: the term of exponent `t` of `f + g` is at
most the larger of the terms of `f` and `g`, and the term of `fg` is at most the product of the
terms of `f` and `g` at some `b + c = t`.

Multiplicativity is the Gauss lemma for restricted series, applied on the shrunken polydisc, then a
limit. Let `0 < s < 1`. The terms of `f` on the polydisc of radii `s r` are `s^|t|` times those on
radii `r`, so they are at most `|f|_r s^|t|`. With finitely many variables there are finitely many
exponents of degree below any bound, so `f` and `g` are restricted on radii `s r`, and the Gauss lemma
gives `|f|_{sr} |g|_{sr} = |fg|_{sr} ≤ |fg|_r`. For exponents `i` and `j` this gives
`s^{|i| + |j|} v(a_i) r^i v(b_j) r^j ≤ |fg|_r`, and letting `s` tend to `1` gives
`v(a_i) r^i v(b_j) r^j ≤ |fg|_r`. Taking the supremum over `i` and `j` gives
`|f|_r |g|_r ≤ |fg|_r`, and the other inequality is Mathlib's `MvPowerSeries.gaussNorm_mul_le`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries Filter Topology

namespace Singularity.Polydisc

variable {A σ : Type*} [CommRing A]

section Bounded

variable (v : MulRingSeminorm A) (r : σ → ℝ)

/-- The power series `f = ∑ a_t T^t` is bounded on the polydisc of radii `r` when its terms
`v(a_t) r^t` are bounded. -/
def IsGaussBounded (f : MvPowerSeries σ A) : Prop :=
  ∃ M, ∀ t, gaussTerm v r f t ≤ M

variable {v r}

theorem gaussNorm_eq_iSup_gaussTerm (f : MvPowerSeries σ A) :
    gaussNorm v r f = ⨆ t, gaussTerm v r f t :=
  rfl

theorem isGaussBounded_iff_hasGaussNorm {f : MvPowerSeries σ A} :
    IsGaussBounded v r f ↔ HasGaussNorm v r f := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, Set.forall_mem_range.2 hM⟩
  · rintro ⟨M, hM⟩
    exact ⟨M, fun t => hM ⟨t, rfl⟩⟩

theorem IsGaussBounded.hasGaussNorm {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f) :
    HasGaussNorm v r f :=
  isGaussBounded_iff_hasGaussNorm.1 hf

/-- Each term of a bounded series is at most its sup norm. -/
theorem IsGaussBounded.gaussTerm_le {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f)
    (t : σ →₀ ℕ) : gaussTerm v r f t ≤ gaussNorm v r f :=
  le_gaussNorm v r f hf.hasGaussNorm t

/-- The sup norm is at most every nonnegative bound of the terms. -/
theorem gaussNorm_le_of_forall_le {f : MvPowerSeries σ A} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t, gaussTerm v r f t ≤ M) : gaussNorm v r f ≤ M := by
  rw [gaussNorm_eq_iSup_gaussTerm]
  exact Real.iSup_le h hM

theorem _root_.Singularity.IsGaussRestricted.isGaussBounded (hr : ∀ i, 0 < r i)
    {f : MvPowerSeries σ A} (hf : IsGaussRestricted v r f) : IsGaussBounded v r f :=
  isGaussBounded_iff_hasGaussNorm.2 (hf.hasGaussNorm hr)

/-- Polynomials are bounded series. -/
theorem isGaussBounded_coe (hr : ∀ i, 0 < r i) (p : MvPolynomial σ A) :
    IsGaussBounded v r (p : MvPowerSeries σ A) :=
  (isGaussRestricted_coe p).isGaussBounded hr

theorem IsGaussBounded.neg {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f) :
    IsGaussBounded v r (-f) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun t => by simpa only [gaussTerm, map_neg, map_neg_eq_map] using hM t⟩

/-- The term of exponent `t` of `C a * f` is `v(a)` times that of `f`. -/
theorem gaussTerm_C_mul (a : A) (f : MvPowerSeries σ A) (t : σ →₀ ℕ) :
    gaussTerm v r (C a * f) t = v a * gaussTerm v r f t := by
  rw [gaussTerm, gaussTerm, coeff_C_mul, map_mul, mul_assoc]

theorem IsGaussBounded.C_mul {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f) (a : A) :
    IsGaussBounded v r (C a * f) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨v a * M, fun t => by
    rw [gaussTerm_C_mul]
    exact mul_le_mul_of_nonneg_left (hM t) (apply_nonneg v a)⟩

/-- `|C a * f|_r = v(a) |f|_r`, for every series `f`. If `f` is not bounded and `v(a) ≠ 0`, both
sides are the value `0` that Mathlib's `gaussNorm` gives an unbounded series. -/
theorem gaussNorm_C_mul (a : A) (f : MvPowerSeries σ A) :
    gaussNorm v r (C a * f) = v a * gaussNorm v r f := by
  rw [gaussNorm_eq_iSup_gaussTerm, gaussNorm_eq_iSup_gaussTerm,
    Real.mul_iSup_of_nonneg (apply_nonneg v a)]
  exact iSup_congr fun t => gaussTerm_C_mul a f t

/-- The norm of a monomial: `|a T^n|_r = v(a) r^n`. -/
theorem gaussNorm_monomial (hr : ∀ i, 0 < r i) (n : σ →₀ ℕ) (a : A) :
    gaussNorm v r (monomial n a) = v a * n.prod (r · ^ ·) := by
  classical
  have h0 : 0 ≤ v a * n.prod (r · ^ ·) := mul_nonneg (apply_nonneg v a) (prod_radius_pos hr n).le
  have hterm : ∀ t, gaussTerm v r (monomial n a) t ≤ v a * n.prod (r · ^ ·) := fun t => by
    rw [gaussTerm, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [map_zero, zero_mul]
      exact h0
  refine le_antisymm (gaussNorm_le_of_forall_le h0 hterm) ?_
  have h := IsGaussBounded.gaussTerm_le ⟨_, hterm⟩ n
  rwa [gaussTerm, coeff_monomial_same] at h

theorem gaussNorm_C (hr : ∀ i, 0 < r i) (a : A) : gaussNorm v r (C a : MvPowerSeries σ A) = v a := by
  rw [← monomial_zero_eq_C_apply, gaussNorm_monomial hr, Finsupp.prod_zero_index, mul_one]

theorem gaussNorm_X (hr : ∀ i, 0 < r i) (i : σ) : gaussNorm v r (X i : MvPowerSeries σ A) = r i := by
  rw [X_def, gaussNorm_monomial hr, map_one, one_mul]
  simp [Finsupp.prod_single_index]

end Bounded

section Radius

variable {v : MulRingSeminorm A}

/-- `r^t ≤ r'^t` when `0 ≤ r ≤ r'`. -/
theorem prod_radius_le {r r' : σ → ℝ} (hr : ∀ i, 0 ≤ r i) (hle : ∀ i, r i ≤ r' i)
    (t : σ →₀ ℕ) : t.prod (r · ^ ·) ≤ t.prod (r' · ^ ·) :=
  Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hr i) _) fun i _ =>
    pow_le_pow_left₀ (hr i) (hle i) _

theorem gaussTerm_le_of_le_radius {r r' : σ → ℝ} (hr : ∀ i, 0 ≤ r i) (hle : ∀ i, r i ≤ r' i)
    (f : MvPowerSeries σ A) (t : σ →₀ ℕ) : gaussTerm v r f t ≤ gaussTerm v r' f t :=
  mul_le_mul_of_nonneg_left (prod_radius_le hr hle t) (apply_nonneg v _)

/-- A series bounded on a polydisc is bounded on every smaller polydisc. -/
theorem IsGaussBounded.of_le_radius {r r' : σ → ℝ} (hr : ∀ i, 0 ≤ r i) (hle : ∀ i, r i ≤ r' i)
    {f : MvPowerSeries σ A} (hf : IsGaussBounded v r' f) : IsGaussBounded v r f := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, fun t => (gaussTerm_le_of_le_radius hr hle f t).trans (hM t)⟩

/-- On a smaller polydisc a bounded series has a smaller norm. -/
theorem gaussNorm_le_of_le_radius {r r' : σ → ℝ} (hr : ∀ i, 0 ≤ r i) (hle : ∀ i, r i ≤ r' i)
    {f : MvPowerSeries σ A} (hf : IsGaussBounded v r' f) : gaussNorm v r f ≤ gaussNorm v r' f :=
  gaussNorm_le_of_forall_le (gaussNorm_nonneg _ _ _ (apply_nonneg v)) fun t =>
    (gaussTerm_le_of_le_radius hr hle f t).trans (hf.gaussTerm_le t)

/-- Shrinking every radius by `s` multiplies `r^t` by `s^|t|`. -/
theorem prod_mul_radius (s : ℝ) (r : σ → ℝ) (t : σ →₀ ℕ) :
    t.prod (fun i k => (s * r i) ^ k) = s ^ t.degree * t.prod (r · ^ ·) := by
  rw [Finsupp.degree_apply, Finsupp.prod, Finsupp.prod, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => mul_pow s (r i) (t i)

/-- Shrinking every radius by `s` multiplies the term of exponent `t` by `s^|t|`. -/
theorem gaussTerm_mul_radius (v : MulRingSeminorm A) (s : ℝ) (r : σ → ℝ) (f : MvPowerSeries σ A)
    (t : σ →₀ ℕ) : gaussTerm v (fun i => s * r i) f t = s ^ t.degree * gaussTerm v r f t := by
  unfold gaussTerm
  rw [prod_mul_radius]
  ring

/-- With finitely many variables, a series bounded on a polydisc is restricted on the polydisc
shrunk by any `0 ≤ s < 1`: its terms there are at most `M s^|t|`, and only finitely many exponents
have degree below a given bound. -/
theorem IsGaussBounded.isGaussRestricted_mul_radius [Finite σ] {r : σ → ℝ} {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f) :
    IsGaussRestricted v (fun i => s * r i) f := by
  intro ε hε
  obtain ⟨M, hM⟩ := hf
  have htend : Tendsto (fun n : ℕ => M * s ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hs0 hs1).const_mul M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hε))
  refine (Finsupp.finite_of_degree_lt N).subset fun t ht => ?_
  have ht' : ε ≤ gaussTerm v (fun i => s * r i) f t := ht
  show t.degree < N
  by_contra hlt
  have h1 : gaussTerm v (fun i => s * r i) f t ≤ M * s ^ t.degree := by
    rw [gaussTerm_mul_radius, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM t) (pow_nonneg hs0 _)
  have h2 := hN t.degree (not_lt.1 hlt)
  linarith

end Radius

section Ring

variable {v : MulRingSeminorm A} {r : σ → ℝ}

theorem gaussTerm_add_le (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    (f g : MvPowerSeries σ A) (t : σ →₀ ℕ) :
    gaussTerm v r (f + g) t ≤ max (gaussTerm v r f t) (gaussTerm v r g t) := by
  rw [gaussTerm, gaussTerm, gaussTerm, map_add, ← max_mul_of_nonneg _ _ (prod_radius_pos hr t).le]
  exact mul_le_mul_of_nonneg_right (hv _ _) (prod_radius_pos hr t).le

theorem IsGaussBounded.add (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    {f g : MvPowerSeries σ A} (hf : IsGaussBounded v r f) (hg : IsGaussBounded v r g) :
    IsGaussBounded v r (f + g) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  exact ⟨max M N, fun t => (gaussTerm_add_le hv hr f g t).trans (max_le_max (hM t) (hN t))⟩

/-- The term of exponent `t` of `fg` is at most the product of the terms of `f` and `g` at some
`b + c = t`. -/
theorem exists_gaussTerm_mul_le [DecidableEq σ] (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    (f g : MvPowerSeries σ A) (t : σ →₀ ℕ) : ∃ p ∈ Finset.antidiagonal t,
      gaussTerm v r (f * g) t ≤ gaussTerm v r f p.1 * gaussTerm v r g p.2 := by
  classical
  obtain ⟨p, hp, hle⟩ := hv.finset_image_add
    (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff p.1 f * coeff p.2 g) (Finset.antidiagonal t)
    (fun x => (map_zero v).le.trans (apply_nonneg v x))
  have hp' : p ∈ Finset.antidiagonal t := hp ⟨(t, 0), by simp⟩
  refine ⟨p, hp', ?_⟩
  have e : t.prod (r · ^ ·) = p.1.prod (r · ^ ·) * p.2.prod (r · ^ ·) := by
    rw [← Finset.mem_antidiagonal.1 hp']
    simp [Finsupp.prod_add_index', pow_add]
  rw [gaussTerm, gaussTerm, gaussTerm, coeff_mul, e]
  calc v (∑ q ∈ Finset.antidiagonal t, coeff q.1 f * coeff q.2 g) *
        (p.1.prod (r · ^ ·) * p.2.prod (r · ^ ·))
      ≤ v (coeff p.1 f * coeff p.2 g) * (p.1.prod (r · ^ ·) * p.2.prod (r · ^ ·)) :=
        mul_le_mul_of_nonneg_right hle
          (mul_nonneg (prod_radius_pos hr _).le (prod_radius_pos hr _).le)
    _ = _ := by rw [map_mul]; ring

/-- Each term of a product of bounded series is at most the product of their norms. -/
theorem gaussTerm_mul_le (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    {f g : MvPowerSeries σ A} (hf : IsGaussBounded v r f) (hg : IsGaussBounded v r g)
    (t : σ →₀ ℕ) : gaussTerm v r (f * g) t ≤ gaussNorm v r f * gaussNorm v r g := by
  classical
  obtain ⟨p, -, hle⟩ := exists_gaussTerm_mul_le hv hr f g t
  exact hle.trans (mul_le_mul (hf.gaussTerm_le _) (hg.gaussTerm_le _) (gaussTerm_nonneg hr _ _)
    (gaussNorm_nonneg _ _ _ (apply_nonneg v)))

/-- The bounded series are closed under products. -/
theorem IsGaussBounded.mul (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    {f g : MvPowerSeries σ A} (hf : IsGaussBounded v r f) (hg : IsGaussBounded v r g) :
    IsGaussBounded v r (f * g) :=
  ⟨_, gaussTerm_mul_le hv hr hf hg⟩

/-- The sup norm is submultiplicative on bounded series. -/
theorem gaussNorm_mul_le_of_isGaussBounded (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    {f g : MvPowerSeries σ A} (hf : IsGaussBounded v r f) (hg : IsGaussBounded v r g) :
    gaussNorm v r (f * g) ≤ gaussNorm v r f * gaussNorm v r g :=
  gaussNorm_le_of_forall_le (mul_nonneg (gaussNorm_nonneg _ _ _ (apply_nonneg v))
    (gaussNorm_nonneg _ _ _ (apply_nonneg v))) (gaussTerm_mul_le hv hr hf hg)

/-- The sup norm is ultrametric on bounded series. -/
theorem gaussNorm_add_le_of_isGaussBounded (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    {f g : MvPowerSeries σ A} (hf : IsGaussBounded v r f) (hg : IsGaussBounded v r g) :
    gaussNorm v r (f + g) ≤ max (gaussNorm v r f) (gaussNorm v r g) :=
  gaussNorm_add_le_max _ _ _ _ (fun i => (hr i).le) (apply_nonneg v) hv hf.hasGaussNorm
    hg.hasGaussNorm

/-- **The Gauss lemma for bounded series.** With finitely many variables, the sup norm is
multiplicative on bounded series: `|fg|_r = |f|_r |g|_r`. -/
theorem gaussNorm_mul_of_isGaussBounded [Finite σ] (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    {f g : MvPowerSeries σ A} (hf : IsGaussBounded v r f) (hg : IsGaussBounded v r g) :
    gaussNorm v r (f * g) = gaussNorm v r f * gaussNorm v r g := by
  refine le_antisymm (gaussNorm_mul_le_of_isGaussBounded hv hr hf hg) ?_
  have hfg := hf.mul hv hr hg
  rw [gaussNorm_eq_iSup_gaussTerm (r := r) f, gaussNorm_eq_iSup_gaussTerm (r := r) g,
    Real.iSup_mul_of_nonneg (Real.iSup_nonneg fun t => gaussTerm_nonneg hr g t)]
  refine ciSup_le fun i => ?_
  rw [Real.mul_iSup_of_nonneg (gaussTerm_nonneg hr f i)]
  refine ciSup_le fun j => ?_
  have hle : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      s ^ i.degree * gaussTerm v r f i * (s ^ j.degree * gaussTerm v r g j) ≤
        gaussNorm v r (f * g) := by
    rintro s ⟨hs0, hs1⟩
    have hrs : ∀ k, 0 < s * r k := fun k => mul_pos hs0 (hr k)
    have hfs := hf.isGaussRestricted_mul_radius hs0.le hs1
    have hgs := hg.isGaussRestricted_mul_radius hs0.le hs1
    rw [← gaussTerm_mul_radius v s r f i, ← gaussTerm_mul_radius v s r g j]
    calc gaussTerm v (fun k => s * r k) f i * gaussTerm v (fun k => s * r k) g j
        ≤ gaussNorm v (fun k => s * r k) f * gaussNorm v (fun k => s * r k) g :=
          mul_le_mul (gaussTerm_le hrs hfs i) (gaussTerm_le hrs hgs j) (gaussTerm_nonneg hrs g j)
            (gaussNorm_nonneg _ _ _ (apply_nonneg v))
      _ = gaussNorm v (fun k => s * r k) (f * g) :=
          (gaussNorm_mul_of_isGaussRestricted hv hrs hfs hgs).symm
      _ ≤ gaussNorm v r (f * g) :=
          gaussNorm_le_of_le_radius (fun k => (hrs k).le)
            (fun k => mul_le_of_le_one_left (hr k).le hs1.le) hfg
  have htend : Tendsto (fun s : ℝ => s ^ i.degree * gaussTerm v r f i *
      (s ^ j.degree * gaussTerm v r g j)) (𝓝[<] 1)
      (𝓝 (1 ^ i.degree * gaussTerm v r f i * (1 ^ j.degree * gaussTerm v r g j))) :=
    ((by fun_prop : Continuous fun s : ℝ => s ^ i.degree * gaussTerm v r f i *
      (s ^ j.degree * gaussTerm v r g j)).tendsto 1).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto htend (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) hle)
  simpa using h

theorem gaussNorm_one (hr : ∀ i, 0 < r i) : gaussNorm v r (1 : MvPowerSeries σ A) = 1 := by
  rw [← (C : A →+* MvPowerSeries σ A).map_one, gaussNorm_C hr, map_one]

theorem IsGaussBounded.pow (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f) (n : ℕ) : IsGaussBounded v r (f ^ n) := by
  induction n with
  | zero =>
    have h := isGaussBounded_coe (v := v) hr (1 : MvPolynomial σ A)
    rwa [MvPolynomial.coe_one, ← pow_zero f] at h
  | succ n ih => rw [pow_succ]; exact ih.mul hv hr hf

/-- The norm of a power of a bounded series, with finitely many variables. -/
theorem gaussNorm_pow_of_isGaussBounded [Finite σ] (hv : IsNonarchimedean v) (hr : ∀ i, 0 < r i)
    {f : MvPowerSeries σ A} (hf : IsGaussBounded v r f) (n : ℕ) :
    gaussNorm v r (f ^ n) = gaussNorm v r f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, gaussNorm_one hr]
  | succ n ih =>
    rw [pow_succ, gaussNorm_mul_of_isGaussBounded hv hr (hf.pow hv hr n) hf, ih, pow_succ]

end Ring

section Subring

variable (v : MulRingSeminorm A) (hv : IsNonarchimedean v) (r : σ → ℝ) (hr : ∀ i, 0 < r i)

/-- The series bounded on the polydisc of radii `r`, a subring of `A[[T]]`. -/
def gaussBounded : Subring (MvPowerSeries σ A) where
  carrier := {f | IsGaussBounded v r f}
  zero_mem' := by
    have h := isGaussBounded_coe (v := v) hr (0 : MvPolynomial σ A)
    rwa [MvPolynomial.coe_zero] at h
  one_mem' := by
    have h := isGaussBounded_coe (v := v) hr (1 : MvPolynomial σ A)
    rwa [MvPolynomial.coe_one] at h
  add_mem' hf hg := IsGaussBounded.add hv hr hf hg
  neg_mem' hf := IsGaussBounded.neg hf
  mul_mem' hf hg := IsGaussBounded.mul hv hr hf hg

variable {v hv r hr}

theorem mem_gaussBounded {f : MvPowerSeries σ A} :
    f ∈ gaussBounded v hv r hr ↔ IsGaussBounded v r f :=
  Iff.rfl

/-- The restricted series are bounded. -/
theorem gaussRestricted_le_gaussBounded : gaussRestricted v hv r hr ≤ gaussBounded v hv r hr :=
  fun _ hf => ((mem_gaussRestricted hv hr).1 hf).isGaussBounded hr

variable (v hv r hr)

/-- With finitely many variables, the sup norm with radii `r` on the bounded series,
`∑ a_t T^t ↦ sup_t v(a_t) r^t`. It is multiplicative by the Gauss lemma for bounded series. -/
noncomputable def gaussBoundedSeminorm [Finite σ] : MulRingSeminorm (gaussBounded v hv r hr) where
  toFun f := gaussNorm v r (f : MvPowerSeries σ A)
  map_zero' := by simp [gaussNorm_zero]
  add_le' f g := (gaussNorm_add_le_of_isGaussBounded hv hr (mem_gaussBounded.1 f.2)
      (mem_gaussBounded.1 g.2)).trans
    (max_le_add_of_nonneg (gaussNorm_nonneg _ _ _ (apply_nonneg v))
      (gaussNorm_nonneg _ _ _ (apply_nonneg v)))
  neg' f := gaussNorm_neg _ _ (map_neg_eq_map v) (f : MvPowerSeries σ A)
  map_one' := gaussNorm_one hr
  map_mul' f g := gaussNorm_mul_of_isGaussBounded hv hr (mem_gaussBounded.1 f.2)
    (mem_gaussBounded.1 g.2)

variable {v hv r hr}

theorem gaussBoundedSeminorm_apply [Finite σ] (f : gaussBounded v hv r hr) :
    gaussBoundedSeminorm v hv r hr f = gaussNorm v r (f : MvPowerSeries σ A) :=
  rfl

/-- The sup norm on the bounded series is ultrametric. -/
theorem isNonarchimedean_gaussBoundedSeminorm [Finite σ] :
    IsNonarchimedean (gaussBoundedSeminorm v hv r hr) := fun f g =>
  gaussNorm_add_le_of_isGaussBounded hv hr (mem_gaussBounded.1 f.2) (mem_gaussBounded.1 g.2)

end Subring

end Singularity.Polydisc

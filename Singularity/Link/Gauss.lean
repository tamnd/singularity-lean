/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Data.Finsupp.Lex
import Mathlib.RingTheory.MvPowerSeries.GaussNorm
import Mathlib.SetTheory.Cardinal.Order

/-!
# The Gauss lemma

This file proves Theorem 7.2.4 of Volume 10 (the Gauss lemma) for polynomials. Let `v` be an ultrametric multiplicative seminorm on a commutative ring `A` and let `r` be a family of positive radii. The Gauss seminorm with radii `r` (Definition 7.2.2) sends `∑ a_β T^β` to `max_β v(a_β) r^β`. It is a multiplicative seminorm on `A[T]`, its restriction to `A` is `v`, it sends `T_i` to `r_i`, and it is bounded by `1` when `v` is and every `r_i ≤ 1`.

## Main definitions

* `Singularity.gaussSeminorm v hv r hr`: the Gauss seminorm on `MvPolynomial σ A`.

## Main results

* `Singularity.gaussSeminorm_apply`: the value of the Gauss seminorm is Mathlib's `MvPowerSeries.gaussNorm` of the polynomial.
* `Singularity.gaussSeminorm_mul`: the Gauss lemma, the Gauss seminorm is multiplicative (it is a `MulRingSeminorm`).
* `Singularity.gaussSeminorm_C`, `Singularity.gaussSeminorm_X`: the values on constants and on the variables.
* `Singularity.isNonarchimedean_gaussSeminorm`: the Gauss seminorm is ultrametric.
* `Singularity.gaussSeminorm_le_one`: it is bounded if `v` is bounded and every `r_i ≤ 1`.

## The proof

Mathlib proves `gaussNorm (f g) ≤ gaussNorm f gaussNorm g` (`MvPowerSeries.gaussNorm_mul_le`), and the reverse inequality given a dominant pair of indices (`MvPowerSeries.gaussNorm_le_mul`). The dominant pair is the argument of the book. Order the exponents lexicographically, after a choice of a linear order on the variables. Let `β₀` be the least exponent where the norm of `f` is attained and `γ₀` the same for `g`. For any other pair `(β, γ)` with `β + γ = β₀ + γ₀`, either `β < β₀` or `γ < γ₀`, so the product of the terms at `(β, γ)` is smaller than at `(β₀, γ₀)`. The case where `f` or `g` has norm `0` is trivial.

The book also treats the ring `A⟨T⟩_r` of restricted power series. Only polynomials are treated here.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPolynomial

namespace Singularity

variable {A σ : Type*} [CommRing A]

section Term

variable (v : MulRingSeminorm A) (r : σ → ℝ)

/-- The value of the term of exponent `t` of `p`: `v(a_t) r^t`. -/
private noncomputable def term (p : MvPolynomial σ A) (t : σ →₀ ℕ) : ℝ :=
  v (p.coeff t) * t.prod (r · ^ ·)

variable {v r}

private lemma prod_pos (hr : ∀ i, 0 < r i) (t : σ →₀ ℕ) : 0 < t.prod (r · ^ ·) :=
  Finset.prod_pos fun i _ => pow_pos (hr i) _

private lemma term_nonneg (hr : ∀ i, 0 < r i) (p : MvPolynomial σ A) (t : σ →₀ ℕ) :
    0 ≤ term v r p t :=
  mul_nonneg (apply_nonneg v _) (prod_pos hr t).le

private lemma gaussNorm_coe (p : MvPolynomial σ A) :
    MvPowerSeries.gaussNorm v r (p : MvPowerSeries σ A) = ⨆ t, term v r p t := by
  simp [MvPowerSeries.gaussNorm, term]

private lemma term_le_sum (hr : ∀ i, 0 < r i) (p : MvPolynomial σ A) (t : σ →₀ ℕ) :
    term v r p t ≤ ∑ s ∈ p.support, term v r p s := by
  by_cases ht : t ∈ p.support
  · exact Finset.single_le_sum (fun s _ => term_nonneg hr p s) ht
  · rw [term, notMem_support_iff.1 ht, map_zero, zero_mul]
    exact Finset.sum_nonneg fun s _ => term_nonneg hr p s

private lemma hasGaussNorm (hr : ∀ i, 0 < r i) (p : MvPolynomial σ A) :
    MvPowerSeries.HasGaussNorm v r (p : MvPowerSeries σ A) :=
  ⟨_, Set.forall_mem_range.2 fun t => by simpa [term] using term_le_sum hr p t⟩

private lemma term_le (hr : ∀ i, 0 < r i) (p : MvPolynomial σ A) (t : σ →₀ ℕ) :
    term v r p t ≤ MvPowerSeries.gaussNorm v r (p : MvPowerSeries σ A) := by
  simpa [term] using MvPowerSeries.le_gaussNorm v r _ (hasGaussNorm hr p) t

/-- A nonzero polynomial attains its Gauss norm at an exponent of its support. -/
private lemma exists_term_eq (hr : ∀ i, 0 < r i) {p : MvPolynomial σ A} (hp : p ≠ 0) :
    ∃ t ∈ p.support, term v r p t = MvPowerSeries.gaussNorm v r (p : MvPowerSeries σ A) := by
  obtain ⟨t, ht, hmax⟩ := p.support.exists_max_image (term v r p) (support_nonempty.2 hp)
  refine ⟨t, ht, le_antisymm (term_le hr p t) ?_⟩
  rw [gaussNorm_coe]
  refine Real.iSup_le (fun s => ?_) (term_nonneg hr p t)
  by_cases hs : s ∈ p.support
  · exact hmax s hs
  · rw [term, notMem_support_iff.1 hs, map_zero, zero_mul]
    exact term_nonneg hr p t

/-- For the lexicographic order, there is a least exponent where a polynomial of positive Gauss norm attains it: every lexicographically smaller exponent has a smaller term. -/
private lemma exists_lexMin [LinearOrder σ] (hr : ∀ i, 0 < r i) {p : MvPolynomial σ A}
    (hp : 0 < MvPowerSeries.gaussNorm v r (p : MvPowerSeries σ A)) :
    ∃ i, term v r p i = MvPowerSeries.gaussNorm v r (p : MvPowerSeries σ A) ∧
      ∀ t, toLex t < toLex i →
        term v r p t < MvPowerSeries.gaussNorm v r (p : MvPowerSeries σ A) := by
  classical
  set M := MvPowerSeries.gaussNorm v r (p : MvPowerSeries σ A)
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp [M, MvPowerSeries.gaussNorm_zero] at hp
  set S := (p.support.filter fun t => term v r p t = M).image toLex
  have hS : S.Nonempty := by
    obtain ⟨t, ht, hteq⟩ := exists_term_eq hr hp0
    exact ⟨toLex t, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨ht, hteq⟩)⟩
  obtain ⟨i, hi, hieq⟩ := Finset.mem_image.1 (S.min'_mem hS)
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun t ht => (term_le hr p t).lt_of_ne fun hteq => ?_⟩
  have htS : toLex t ∈ S := by
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨?_, hteq⟩)
    rw [mem_support_iff]
    intro h0
    rw [term, h0, map_zero, zero_mul] at hteq
    exact hp.ne hteq
  exact (S.min'_le _ htS).not_gt (hieq ▸ ht)

/-- The dominant pair of the Gauss lemma: for the lexicographically least exponents `i` and `j` where `f` and `g` attain their Gauss norms, every other pair `(a, b)` with `a + b = i + j` has a smaller product of coefficients. -/
private lemma exists_dominant [LinearOrder σ] (hr : ∀ i, 0 < r i) {f g : MvPolynomial σ A}
    (hf : 0 < MvPowerSeries.gaussNorm v r (f : MvPowerSeries σ A))
    (hg : 0 < MvPowerSeries.gaussNorm v r (g : MvPowerSeries σ A)) :
    ∃ i j, MvPowerSeries.AchievesGaussNorm v r (f : MvPowerSeries σ A) i ∧
      MvPowerSeries.AchievesGaussNorm v r (g : MvPowerSeries σ A) j ∧
      ∀ p ∈ Finset.antidiagonal (i + j), p ≠ (i, j) →
        v (MvPowerSeries.coeff p.1 (f : MvPowerSeries σ A) *
            MvPowerSeries.coeff p.2 (g : MvPowerSeries σ A)) <
          v (MvPowerSeries.coeff i (f : MvPowerSeries σ A)) *
            v (MvPowerSeries.coeff j (g : MvPowerSeries σ A)) := by
  obtain ⟨i, hi, hilt⟩ := exists_lexMin hr hf
  obtain ⟨j, hj, hjlt⟩ := exists_lexMin hr hg
  refine ⟨i, j, by rw [MvPowerSeries.AchievesGaussNorm, coeff_coe]; exact hi,
    by rw [MvPowerSeries.AchievesGaussNorm, coeff_coe]; exact hj, fun ⟨a, b⟩ hab hne => ?_⟩
  rw [Finset.mem_antidiagonal] at hab
  simp only [MvPolynomial.coeff_coe, map_mul]
  -- Either `a` or `b` is lexicographically below `i` or `j`.
  have hlt : toLex a < toLex i ∨ toLex b < toLex j := by
    by_contra! h
    rcases h.1.lt_or_eq with hia | hia
    · have := add_lt_add_of_lt_of_le hia h.2
      rw [← toLex_add, ← toLex_add, hab] at this
      exact this.false
    · have hai : a = i := toLex.injective hia.symm
      subst hai
      exact hne (Prod.ext rfl (add_left_cancel hab))
  have hw : (i + j).prod (r · ^ ·) = a.prod (r · ^ ·) * b.prod (r · ^ ·) := by
    rw [← hab]
    simp [Finsupp.prod_add_index', pow_add]
  have hw' : (i + j).prod (r · ^ ·) = i.prod (r · ^ ·) * j.prod (r · ^ ·) := by
    simp [Finsupp.prod_add_index', pow_add]
  -- Compare the products of the two terms.
  have key : term v r f a * term v r g b < term v r f i * term v r g j := by
    rw [hi, hj]
    rcases hlt with h | h
    · calc term v r f a * term v r g b
          ≤ term v r f a * MvPowerSeries.gaussNorm v r (g : MvPowerSeries σ A) :=
            mul_le_mul_of_nonneg_left (term_le hr g b) (term_nonneg hr f a)
        _ < _ := mul_lt_mul_of_pos_right (hilt a h) hg
    · calc term v r f a * term v r g b
          ≤ MvPowerSeries.gaussNorm v r (f : MvPowerSeries σ A) * term v r g b :=
            mul_le_mul_of_nonneg_right (term_le hr f a) (term_nonneg hr g b)
        _ < _ := mul_lt_mul_of_pos_left (hjlt b h) hf
  have e1 : term v r f a * term v r g b =
      v (f.coeff a) * v (g.coeff b) * (i + j).prod (r · ^ ·) := by
    rw [hw, term, term]; ring
  have e2 : term v r f i * term v r g j =
      v (f.coeff i) * v (g.coeff j) * (i + j).prod (r · ^ ·) := by
    rw [hw', term, term]; ring
  rw [e1, e2] at key
  exact lt_of_mul_lt_mul_right key (prod_pos hr _).le

/-- The Gauss norm of the monomial `a T^t` is `v(a) r^t`. -/
private lemma gaussNorm_monomial (hr : ∀ i, 0 < r i) (t : σ →₀ ℕ) (a : A) :
    MvPowerSeries.gaussNorm v r ((monomial t a : MvPolynomial σ A) : MvPowerSeries σ A) =
      v a * t.prod (r · ^ ·) := by
  classical
  refine le_antisymm ?_ (by simpa [term] using term_le (v := v) hr (monomial t a) t)
  rw [gaussNorm_coe]
  refine Real.iSup_le (fun s => ?_) (mul_nonneg (apply_nonneg v a) (prod_pos hr t).le)
  by_cases hs : t = s
  · subst hs
    simp [term]
  · simpa [term, coeff_monomial, hs] using mul_nonneg (apply_nonneg v a) (prod_pos hr t).le

end Term

variable (v : MulRingSeminorm A) (hv : IsNonarchimedean v) (r : σ → ℝ) (hr : ∀ i, 0 < r i)

include hv hr in
/-- The Gauss lemma: the Gauss norm of a product of polynomials is the product of the Gauss norms. -/
theorem gaussNorm_coe_mul (f g : MvPolynomial σ A) :
    MvPowerSeries.gaussNorm v r ((f * g : MvPolynomial σ A) : MvPowerSeries σ A) =
      MvPowerSeries.gaussNorm v r (f : MvPowerSeries σ A) *
        MvPowerSeries.gaussNorm v r (g : MvPowerSeries σ A) := by
  let _ : LinearOrder σ := WellOrderingRel.isWellOrder.linearOrder
  have hc : 0 ≤ r := fun i => (hr i).le
  have h0 : ∀ a, 0 ≤ v a := apply_nonneg v
  refine le_antisymm ?_ ?_
  · rw [coe_mul]
    exact MvPowerSeries.gaussNorm_mul_le _ _ _ _ hc h0 (fun a b => (map_mul v a b).le) hv
      (map_zero v) (hasGaussNorm hr f) (hasGaussNorm hr g)
  rcases (MvPowerSeries.gaussNorm_nonneg _ r (f : MvPowerSeries σ A) h0).lt_or_eq with hf | hf
  · rcases (MvPowerSeries.gaussNorm_nonneg _ r (g : MvPowerSeries σ A) h0).lt_or_eq with hg | hg
    · rw [coe_mul]
      exact MvPowerSeries.gaussNorm_le_mul _ _ _ _ (map_mul v) hv
        (fun a => (map_neg_eq_map v a).symm) (by rw [← coe_mul]; exact hasGaussNorm hr _)
        (exists_dominant hr hf hg)
    · rw [← hg, mul_zero]
      exact MvPowerSeries.gaussNorm_nonneg _ _ _ h0
  · rw [← hf, zero_mul]
    exact MvPowerSeries.gaussNorm_nonneg _ _ _ h0

/-- The Gauss seminorm with radii `r` on `A[T]` built on the ultrametric multiplicative seminorm `v` (Definition 7.2.2): `∑ a_β T^β ↦ max_β v(a_β) r^β`. It is multiplicative by the Gauss lemma (Theorem 7.2.4). -/
noncomputable def gaussSeminorm : MulRingSeminorm (MvPolynomial σ A) where
  toFun p := MvPowerSeries.gaussNorm v r (p : MvPowerSeries σ A)
  map_zero' := by simp [MvPowerSeries.gaussNorm_zero]
  add_le' f g := by
    rw [coe_add]
    refine (MvPowerSeries.gaussNorm_add_le_max _ _ _ _ (fun i => (hr i).le) (apply_nonneg v) hv
      (hasGaussNorm hr f) (hasGaussNorm hr g)).trans (max_le_add_of_nonneg ?_ ?_) <;>
    exact MvPowerSeries.gaussNorm_nonneg _ _ _ (apply_nonneg v)
  neg' p := by simp [gaussNorm_coe, term]
  map_one' := by simpa using gaussNorm_monomial (v := v) hr (0 : σ →₀ ℕ) 1
  map_mul' := gaussNorm_coe_mul v hv r hr

theorem gaussSeminorm_apply (p : MvPolynomial σ A) :
    gaussSeminorm v hv r hr p = MvPowerSeries.gaussNorm v r (p : MvPowerSeries σ A) :=
  rfl

/-- The Gauss lemma (Theorem 7.2.4): the Gauss seminorm is multiplicative. -/
theorem gaussSeminorm_mul (f g : MvPolynomial σ A) :
    gaussSeminorm v hv r hr (f * g) = gaussSeminorm v hv r hr f * gaussSeminorm v hv r hr g :=
  map_mul _ f g

/-- The Gauss seminorm of the monomial `a T^t` is `v(a) r^t`. -/
theorem gaussSeminorm_monomial (t : σ →₀ ℕ) (a : A) :
    gaussSeminorm v hv r hr (monomial t a) = v a * t.prod (r · ^ ·) :=
  gaussNorm_monomial hr t a

/-- The restriction of the Gauss seminorm to `A` is `v`. -/
theorem gaussSeminorm_C (a : A) : gaussSeminorm v hv r hr (C a) = v a := by
  simpa using gaussSeminorm_monomial v hv r hr 0 a

/-- The Gauss seminorm of the variable `T_i` is the radius `r_i`. -/
theorem gaussSeminorm_X (i : σ) : gaussSeminorm v hv r hr (X i) = r i := by
  exact (gaussSeminorm_monomial v hv r hr (Finsupp.single i 1) 1).trans (by simp)

/-- The Gauss seminorm is ultrametric. -/
theorem isNonarchimedean_gaussSeminorm : IsNonarchimedean (gaussSeminorm v hv r hr) :=
  fun f g => by
    simp only [gaussSeminorm_apply, coe_add]
    exact MvPowerSeries.gaussNorm_add_le_max _ _ _ _ (fun i => (hr i).le) (apply_nonneg v) hv
      (hasGaussNorm hr f) (hasGaussNorm hr g)

/-- The Gauss seminorm is bounded if `v` is bounded and every radius is at most `1`. -/
theorem gaussSeminorm_le_one (hv1 : ∀ a, v a ≤ 1) (hr1 : ∀ i, r i ≤ 1) (p : MvPolynomial σ A) :
    gaussSeminorm v hv r hr p ≤ 1 := by
  rw [gaussSeminorm_apply, gaussNorm_coe]
  refine Real.iSup_le (fun t => ?_) zero_le_one
  have hprod : t.prod (r · ^ ·) ≤ 1 := Finset.prod_le_one₀
    (fun i _ => pow_nonneg (hr i).le _) fun i _ => pow_le_one₀ (hr i).le (hr1 i)
  simpa [term] using mul_le_mul (hv1 _) hprod (prod_pos hr t).le zero_le_one

end Singularity

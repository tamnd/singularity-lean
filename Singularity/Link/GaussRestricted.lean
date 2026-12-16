/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Link.Gauss

/-!
# The Gauss lemma for restricted power series

This file proves Theorem 7.2.4 of Volume 10 for the ring `A⟨T⟩_r` of restricted power series of
Definition 7.2.2. `Singularity/Link/Gauss.lean` treats polynomials.

Let `v` be an ultrametric multiplicative seminorm on a commutative ring `A` and let `r` be a family
of positive radii. For a power series `f = ∑ a_t T^t` put `|f|_r = sup_t v(a_t) r^t`, Mathlib's
`MvPowerSeries.gaussNorm`. The power series `f` is restricted (`Singularity.IsGaussRestricted`)
when for every `ε > 0` only finitely many `t` have `v(a_t) r^t ≥ ε`.

## Main definitions

* `Singularity.gaussTerm v r f t`: the value `v(a_t) r^t` of the term of exponent `t`.
* `Singularity.IsGaussRestricted v r f`: `f` lies in `A⟨T⟩_r`.
* `Singularity.gaussRestricted v hv r hr`: `A⟨T⟩_r`, as a subring of `A[[T]]`.
* `Singularity.gaussRestrictedSeminorm v hv r hr`: the Gauss seminorm on `A⟨T⟩_r`, as a
  `MulRingSeminorm`.

## Main results

* `Singularity.coe_mem_gaussRestricted`: `A[T] ⊆ A⟨T⟩_r`, and on polynomials the Gauss seminorm
  of `A⟨T⟩_r` is that of `A[T]` (`Singularity.gaussRestrictedSeminorm_coe`), whose restriction to
  `A` is `v` (`Singularity.gaussSeminorm_C`).
* `Singularity.gaussNorm_mul_of_isGaussRestricted`: the Gauss lemma, `|fg|_r = |f|_r |g|_r` on
  `A⟨T⟩_r`.
* `Singularity.isNonarchimedean_gaussRestrictedSeminorm`: the Gauss seminorm is ultrametric.
* `Singularity.gaussNorm_le_one_of_le_one`: it is bounded if `v` is bounded and every `r_i ≤ 1`.

## The proof

The proof is that of the book. Sums and negatives of restricted series are restricted, since
`v(a_t + b_t) r^t ≤ max(v(a_t) r^t, v(b_t) r^t)`. The coefficient of `T^d` in `fg` is a finite sum
over `b + c = d`, so `v(c_d) r^d ≤ v(a_b) r^b v(b_c) r^c` for some `b + c = d`. If the left side is
at least `ε`, then `v(a_b) r^b ≥ ε / B_g` and `v(b_c) r^c ≥ ε / B_f` for bounds `B_f`, `B_g` of
the terms of `f` and `g`, and there are finitely many such `b` and `c`. So `fg` is restricted.

For the Gauss lemma, the Gauss norm of a restricted series of positive norm is attained, and only
at finitely many exponents (`Singularity.IsGaussRestricted.finite_attained`). Order the exponents
lexicographically and take the least exponents `i` and `j` where `f` and `g` attain their norms.
Every other pair `(b, c)` with `b + c = i + j` has `b < i` or `c < j`, so its product of terms is
smaller (`Singularity.exists_dominant_of_isGaussRestricted`), and Mathlib's
`MvPowerSeries.gaussNorm_le_mul` gives `|f|_r |g|_r ≤ |fg|_r`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity

variable {A σ : Type*} [CommRing A]

section Term

variable (v : MulRingSeminorm A) (r : σ → ℝ)

/-- The value `v(a_t) r^t` of the term of exponent `t` of a power series `f = ∑ a_t T^t`. -/
noncomputable def gaussTerm (f : MvPowerSeries σ A) (t : σ →₀ ℕ) : ℝ :=
  v (coeff t f) * t.prod (r · ^ ·)

/-- Definition 7.2.2 of Volume 10: the power series `f = ∑ a_t T^t` lies in `A⟨T⟩_r` when for
every `ε > 0` only finitely many `t` have `v(a_t) r^t ≥ ε`. -/
def IsGaussRestricted (f : MvPowerSeries σ A) : Prop :=
  ∀ ε : ℝ, 0 < ε → {t | ε ≤ gaussTerm v r f t}.Finite

variable {v r}

theorem prod_radius_pos (hr : ∀ i, 0 < r i) (t : σ →₀ ℕ) : 0 < t.prod (r · ^ ·) :=
  Finset.prod_pos fun i _ => pow_pos (hr i) _

theorem gaussTerm_nonneg (hr : ∀ i, 0 < r i) (f : MvPowerSeries σ A) (t : σ →₀ ℕ) :
    0 ≤ gaussTerm v r f t :=
  mul_nonneg (apply_nonneg v _) (prod_radius_pos hr t).le

/-- Polynomials are restricted power series. -/
theorem isGaussRestricted_coe (p : MvPolynomial σ A) :
    IsGaussRestricted v r (p : MvPowerSeries σ A) := fun ε hε =>
  p.support.finite_toSet.subset fun t (ht : ε ≤ gaussTerm v r (p : MvPowerSeries σ A) t) => by
    rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
    intro h0
    rw [gaussTerm, MvPolynomial.coeff_coe, h0, map_zero, zero_mul] at ht
    exact absurd ht (not_le.2 hε)

/-- A restricted power series has a Gauss norm: its terms are bounded. -/
theorem IsGaussRestricted.hasGaussNorm (hr : ∀ i, 0 < r i) {f : MvPowerSeries σ A}
    (hf : IsGaussRestricted v r f) : HasGaussNorm v r f := by
  classical
  have h0 : 0 ≤ ∑ s ∈ (hf 1 one_pos).toFinset, gaussTerm v r f s :=
    Finset.sum_nonneg fun s _ => gaussTerm_nonneg hr f s
  refine ⟨1 + ∑ s ∈ (hf 1 one_pos).toFinset, gaussTerm v r f s,
    Set.forall_mem_range.2 fun t => ?_⟩
  show gaussTerm v r f t ≤ _
  by_cases ht : 1 ≤ gaussTerm v r f t
  · have : gaussTerm v r f t ≤ ∑ s ∈ (hf 1 one_pos).toFinset, gaussTerm v r f s :=
      Finset.single_le_sum (fun s _ => gaussTerm_nonneg hr f s) ((hf 1 one_pos).mem_toFinset.2 ht)
    linarith
  · rw [not_le] at ht
    linarith

theorem gaussTerm_le (hr : ∀ i, 0 < r i) {f : MvPowerSeries σ A} (hf : IsGaussRestricted v r f)
    (t : σ →₀ ℕ) : gaussTerm v r f t ≤ gaussNorm v r f :=
  le_gaussNorm v r f (hf.hasGaussNorm hr) t

/-- A restricted power series of positive Gauss norm attains it, at finitely many exponents. -/
theorem IsGaussRestricted.finite_attained (hr : ∀ i, 0 < r i) {f : MvPowerSeries σ A}
    (hf : IsGaussRestricted v r f) (hM : 0 < gaussNorm v r f) :
    {t | gaussTerm v r f t = gaussNorm v r f}.Finite ∧
      {t | gaussTerm v r f t = gaussNorm v r f}.Nonempty := by
  have hfin := hf (gaussNorm v r f / 2) (half_pos hM)
  refine ⟨hfin.subset fun t (ht : gaussTerm v r f t = gaussNorm v r f) =>
    (show gaussNorm v r f / 2 ≤ gaussTerm v r f t by rw [ht]; linarith), ?_⟩
  obtain ⟨t₀, ht₀⟩ : ∃ t, gaussNorm v r f / 2 < gaussTerm v r f t :=
    exists_lt_of_lt_ciSup (show gaussNorm v r f / 2 < ⨆ t, gaussTerm v r f t from half_lt_self hM)
  obtain ⟨t, -, hmax⟩ :=
    hfin.toFinset.exists_max_image (gaussTerm v r f) ⟨t₀, hfin.mem_toFinset.2 ht₀.le⟩
  refine ⟨t, le_antisymm (gaussTerm_le hr hf t) ?_⟩
  rw [gaussNorm]
  refine ciSup_le fun s => ?_
  show gaussTerm v r f s ≤ gaussTerm v r f t
  by_cases hs : gaussNorm v r f / 2 ≤ gaussTerm v r f s
  · exact hmax s (hfin.mem_toFinset.2 hs)
  · rw [not_le] at hs
    have := hmax t₀ (hfin.mem_toFinset.2 ht₀.le)
    linarith

/-- For the lexicographic order, a function that attains its bound `M` on a finite nonempty set
has a least exponent where it attains it: every lexicographically smaller exponent has a smaller
value. -/
theorem exists_lexMin_of_finite [LinearOrder σ] {φ : (σ →₀ ℕ) → ℝ} {M : ℝ} (hle : ∀ t, φ t ≤ M)
    (hfin : {t | φ t = M}.Finite) (hne : {t | φ t = M}.Nonempty) :
    ∃ i, φ i = M ∧ ∀ t, toLex t < toLex i → φ t < M := by
  classical
  set S := hfin.toFinset.image toLex
  have hS : S.Nonempty := (hfin.toFinset_nonempty.2 hne).image _
  obtain ⟨i, hi, hieq⟩ := Finset.mem_image.1 (S.min'_mem hS)
  refine ⟨i, hfin.mem_toFinset.1 hi, fun t ht => (hle t).lt_of_ne fun hteq => ?_⟩
  have htS : toLex t ∈ S := Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hteq)
  rw [hieq] at ht
  exact not_lt_of_ge (S.min'_le _ htS) ht

/-- The dominant pair of the Gauss lemma for restricted power series: for the lexicographically
least exponents `i` and `j` where `f` and `g` attain their Gauss norms, every other pair `(b, c)`
with `b + c = i + j` has a smaller product of coefficients. -/
theorem exists_dominant_of_isGaussRestricted [LinearOrder σ] (hr : ∀ i, 0 < r i)
    {f g : MvPowerSeries σ A} (hf : IsGaussRestricted v r f) (hg : IsGaussRestricted v r g)
    (hf0 : 0 < gaussNorm v r f) (hg0 : 0 < gaussNorm v r g) :
    ∃ i j, AchievesGaussNorm v r f i ∧ AchievesGaussNorm v r g j ∧
      ∀ p ∈ Finset.antidiagonal (i + j), p ≠ (i, j) →
        v (coeff p.1 f * coeff p.2 g) < v (coeff i f) * v (coeff j g) := by
  obtain ⟨hfF, hfN⟩ := hf.finite_attained hr hf0
  obtain ⟨hgF, hgN⟩ := hg.finite_attained hr hg0
  obtain ⟨i, hi, hilt⟩ := exists_lexMin_of_finite (gaussTerm_le hr hf) hfF hfN
  obtain ⟨j, hj, hjlt⟩ := exists_lexMin_of_finite (gaussTerm_le hr hg) hgF hgN
  refine ⟨i, j, hi, hj, fun ⟨a, b⟩ hab hne => ?_⟩
  rw [Finset.mem_antidiagonal] at hab
  simp only [map_mul]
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
  have key : gaussTerm v r f a * gaussTerm v r g b < gaussTerm v r f i * gaussTerm v r g j := by
    rw [hi, hj]
    rcases hlt with h | h
    · calc gaussTerm v r f a * gaussTerm v r g b
          ≤ gaussTerm v r f a * gaussNorm v r g :=
            mul_le_mul_of_nonneg_left (gaussTerm_le hr hg b) (gaussTerm_nonneg hr f a)
        _ < _ := mul_lt_mul_of_pos_right (hilt a h) hg0
    · calc gaussTerm v r f a * gaussTerm v r g b
          ≤ gaussNorm v r f * gaussTerm v r g b :=
            mul_le_mul_of_nonneg_right (gaussTerm_le hr hf a) (gaussTerm_nonneg hr g b)
        _ < _ := mul_lt_mul_of_pos_left (hjlt b h) hf0
  have e1 : gaussTerm v r f a * gaussTerm v r g b =
      v (coeff a f) * v (coeff b g) * (i + j).prod (r · ^ ·) := by
    rw [hw, gaussTerm, gaussTerm]; ring
  have e2 : gaussTerm v r f i * gaussTerm v r g j =
      v (coeff i f) * v (coeff j g) * (i + j).prod (r · ^ ·) := by
    rw [hw', gaussTerm, gaussTerm]; ring
  rw [e1, e2] at key
  exact lt_of_mul_lt_mul_right key (prod_radius_pos hr _).le

theorem IsGaussRestricted.neg {f : MvPowerSeries σ A} (hf : IsGaussRestricted v r f) :
    IsGaussRestricted v r (-f) := fun ε hε => by
  simpa only [gaussTerm, map_neg, map_neg_eq_map] using hf ε hε

end Term

section Ring

variable {v : MulRingSeminorm A} (hv : IsNonarchimedean v) {r : σ → ℝ} (hr : ∀ i, 0 < r i)
include hv

include hr in
theorem IsGaussRestricted.add {f g : MvPowerSeries σ A} (hf : IsGaussRestricted v r f)
    (hg : IsGaussRestricted v r g) : IsGaussRestricted v r (f + g) := fun ε hε => by
  have h : ∀ t, gaussTerm v r (f + g) t ≤ max (gaussTerm v r f t) (gaussTerm v r g t) :=
    fun t => by
      rw [gaussTerm, gaussTerm, gaussTerm, map_add,
        ← max_mul_of_nonneg _ _ (prod_radius_pos hr t).le]
      exact mul_le_mul_of_nonneg_right (hv _ _) (prod_radius_pos hr t).le
  exact ((hf ε hε).union (hg ε hε)).subset fun t ht =>
    le_max_iff.1 ((show ε ≤ gaussTerm v r (f + g) t from ht).trans (h t))

include hr in
/-- The product of two restricted power series is restricted (Theorem 7.2.4 of Volume 10). -/
theorem IsGaussRestricted.mul {f g : MvPowerSeries σ A} (hf : IsGaussRestricted v r f)
    (hg : IsGaussRestricted v r g) : IsGaussRestricted v r (f * g) := fun ε hε => by
  classical
  have hprodmul : ∀ a b : σ →₀ ℕ,
      (a + b).prod (r · ^ ·) = a.prod (r · ^ ·) * b.prod (r · ^ ·) := fun a b => by
    simp [Finsupp.prod_add_index', pow_add]
  have h : ∀ t, ∃ p ∈ Finset.antidiagonal t,
      gaussTerm v r (f * g) t ≤ gaussTerm v r f p.1 * gaussTerm v r g p.2 := fun t => by
    obtain ⟨p, hp, hle⟩ := hv.finset_image_add
      (fun p : (σ →₀ ℕ) × (σ →₀ ℕ) => coeff p.1 f * coeff p.2 g) (Finset.antidiagonal t)
      (fun x => (map_zero v).le.trans (apply_nonneg v x))
    have hp' : p ∈ Finset.antidiagonal t := hp ⟨(t, 0), by simp⟩
    refine ⟨p, hp', ?_⟩
    have e : t.prod (r · ^ ·) = p.1.prod (r · ^ ·) * p.2.prod (r · ^ ·) := by
      rw [← (Finset.mem_antidiagonal.1 hp'), hprodmul]
    rw [gaussTerm, gaussTerm, gaussTerm, coeff_mul, e]
    calc v (∑ q ∈ Finset.antidiagonal t, coeff q.1 f * coeff q.2 g) *
          (p.1.prod (r · ^ ·) * p.2.prod (r · ^ ·))
        ≤ v (coeff p.1 f * coeff p.2 g) * (p.1.prod (r · ^ ·) * p.2.prod (r · ^ ·)) :=
          mul_le_mul_of_nonneg_right hle
            (mul_nonneg (prod_radius_pos hr _).le (prod_radius_pos hr _).le)
      _ = _ := by rw [map_mul]; ring
  obtain ⟨Bf, hBf, hfB⟩ : ∃ B, 0 < B ∧ ∀ t, gaussTerm v r f t ≤ B :=
    ⟨gaussNorm v r f + 1, add_pos_of_nonneg_of_pos (gaussNorm_nonneg _ _ _ (apply_nonneg v))
      one_pos, fun t => (gaussTerm_le hr hf t).trans (le_add_of_nonneg_right zero_le_one)⟩
  obtain ⟨Bg, hBg, hgB⟩ : ∃ B, 0 < B ∧ ∀ t, gaussTerm v r g t ≤ B :=
    ⟨gaussNorm v r g + 1, add_pos_of_nonneg_of_pos (gaussNorm_nonneg _ _ _ (apply_nonneg v))
      one_pos, fun t => (gaussTerm_le hr hg t).trans (le_add_of_nonneg_right zero_le_one)⟩
  refine (((hf (ε / Bg) (div_pos hε hBg)).prod (hg (ε / Bf) (div_pos hε hBf))).image
    fun p => p.1 + p.2).subset fun t ht => ?_
  obtain ⟨p, hp, hle⟩ := h t
  have h1 : ε ≤ gaussTerm v r f p.1 * gaussTerm v r g p.2 :=
    (show ε ≤ gaussTerm v r (f * g) t from ht).trans hle
  have nf := gaussTerm_nonneg (v := v) hr f p.1
  have ng := gaussTerm_nonneg (v := v) hr g p.2
  refine ⟨p, ⟨?_, ?_⟩, Finset.mem_antidiagonal.1 hp⟩
  · show ε / Bg ≤ gaussTerm v r f p.1
    rw [div_le_iff₀ hBg]
    exact h1.trans (mul_le_mul_of_nonneg_left (hgB _) nf)
  · show ε / Bf ≤ gaussTerm v r g p.2
    rw [div_le_iff₀ hBf, mul_comm]
    exact h1.trans (mul_le_mul_of_nonneg_right (hfB _) ng)

variable (v r) in
/-- Definition 7.2.2 and Theorem 7.2.4 of Volume 10: the restricted power series form a subring
`A⟨T⟩_r` of `A[[T]]`. -/
def gaussRestricted : Subring (MvPowerSeries σ A) where
  carrier := {f | IsGaussRestricted v r f}
  zero_mem' := by
    have h := isGaussRestricted_coe (v := v) (r := r) (0 : MvPolynomial σ A)
    rwa [MvPolynomial.coe_zero] at h
  one_mem' := by
    have h := isGaussRestricted_coe (v := v) (r := r) (1 : MvPolynomial σ A)
    rwa [MvPolynomial.coe_one] at h
  add_mem' hf hg := hf.add hv hr hg
  neg_mem' hf := hf.neg
  mul_mem' hf hg := hf.mul hv hr hg

theorem mem_gaussRestricted {f : MvPowerSeries σ A} :
    f ∈ gaussRestricted v hv r hr ↔ IsGaussRestricted v r f :=
  Iff.rfl

/-- Theorem 7.2.4 of Volume 10: `A[T] ⊆ A⟨T⟩_r`. -/
theorem coe_mem_gaussRestricted (p : MvPolynomial σ A) :
    (p : MvPowerSeries σ A) ∈ gaussRestricted v hv r hr :=
  isGaussRestricted_coe p

include hr in
/-- **Theorem 7.2.4** of Volume 10 (the Gauss lemma) for restricted power series: the Gauss norm
of a product is the product of the Gauss norms. -/
theorem gaussNorm_mul_of_isGaussRestricted {f g : MvPowerSeries σ A}
    (hf : IsGaussRestricted v r f) (hg : IsGaussRestricted v r g) :
    gaussNorm v r (f * g) = gaussNorm v r f * gaussNorm v r g := by
  let _ : LinearOrder σ := WellOrderingRel.isWellOrder.linearOrder
  have hc : 0 ≤ r := fun i => (hr i).le
  have h0 : ∀ a, 0 ≤ v a := apply_nonneg v
  refine le_antisymm (gaussNorm_mul_le _ _ _ _ hc h0 (fun a b => (map_mul v a b).le) hv
    (map_zero v) (hf.hasGaussNorm hr) (hg.hasGaussNorm hr)) ?_
  rcases (gaussNorm_nonneg _ r f h0).lt_or_eq with hf0 | hf0
  · rcases (gaussNorm_nonneg _ r g h0).lt_or_eq with hg0 | hg0
    · exact gaussNorm_le_mul _ _ _ _ (map_mul v) hv (fun a => (map_neg_eq_map v a).symm)
        ((hf.mul hv hr hg).hasGaussNorm hr) (exists_dominant_of_isGaussRestricted hr hf hg hf0 hg0)
    · rw [← hg0, mul_zero]
      exact gaussNorm_nonneg _ _ _ h0
  · rw [← hf0, zero_mul]
    exact gaussNorm_nonneg _ _ _ h0

variable (v r) in
/-- The Gauss seminorm with radii `r` on `A⟨T⟩_r` (Definition 7.2.2 of Volume 10),
`∑ a_t T^t ↦ max_t v(a_t) r^t`. It is multiplicative by the Gauss lemma (Theorem 7.2.4). -/
noncomputable def gaussRestrictedSeminorm : MulRingSeminorm (gaussRestricted v hv r hr) where
  toFun f := gaussNorm v r (f : MvPowerSeries σ A)
  map_zero' := by simp [gaussNorm_zero]
  add_le' f g := (gaussNorm_add_le_max _ _ _ _ (fun i => (hr i).le) (apply_nonneg v) hv
    (((mem_gaussRestricted hv hr).1 f.2).hasGaussNorm hr)
    (((mem_gaussRestricted hv hr).1 g.2).hasGaussNorm hr)).trans
    (max_le_add_of_nonneg (gaussNorm_nonneg _ _ _ (apply_nonneg v))
      (gaussNorm_nonneg _ _ _ (apply_nonneg v)))
  neg' f := gaussNorm_neg _ _ (map_neg_eq_map v) (f : MvPowerSeries σ A)
  map_one' := by
    have h := map_one (gaussSeminorm v hv r hr)
    rw [gaussSeminorm_apply, MvPolynomial.coe_one] at h
    exact h
  map_mul' f g := gaussNorm_mul_of_isGaussRestricted hv hr ((mem_gaussRestricted hv hr).1 f.2)
    ((mem_gaussRestricted hv hr).1 g.2)

theorem gaussRestrictedSeminorm_apply (f : gaussRestricted v hv r hr) :
    gaussRestrictedSeminorm v hv r hr f = gaussNorm v r (f : MvPowerSeries σ A) :=
  rfl

/-- On polynomials, the Gauss seminorm of `A⟨T⟩_r` is the Gauss seminorm of `A[T]`. Its
restriction to `A` is `v` (`Singularity.gaussSeminorm_C`). -/
theorem gaussRestrictedSeminorm_coe (p : MvPolynomial σ A) :
    gaussRestrictedSeminorm v hv r hr ⟨p, coe_mem_gaussRestricted hv hr p⟩ =
      gaussSeminorm v hv r hr p :=
  rfl

/-- **Theorem 7.2.4** of Volume 10: the Gauss seminorm on `A⟨T⟩_r` is multiplicative. -/
theorem gaussRestrictedSeminorm_mul (f g : gaussRestricted v hv r hr) :
    gaussRestrictedSeminorm v hv r hr (f * g) =
      gaussRestrictedSeminorm v hv r hr f * gaussRestrictedSeminorm v hv r hr g :=
  map_mul _ f g

/-- The Gauss seminorm on `A⟨T⟩_r` is ultrametric. -/
theorem isNonarchimedean_gaussRestrictedSeminorm :
    IsNonarchimedean (gaussRestrictedSeminorm v hv r hr) := fun f g =>
  gaussNorm_add_le_max _ _ _ _ (fun i => (hr i).le) (apply_nonneg v) hv
    (((mem_gaussRestricted hv hr).1 f.2).hasGaussNorm hr)
    (((mem_gaussRestricted hv hr).1 g.2).hasGaussNorm hr)

end Ring

/-- Theorem 7.2.4 of Volume 10: the Gauss norm is bounded by `1` if `v` is bounded and every radius
is at most `1`. -/
theorem gaussNorm_le_one_of_le_one {v : MulRingSeminorm A} {r : σ → ℝ} (hr : ∀ i, 0 < r i)
    (hv1 : ∀ a, v a ≤ 1) (hr1 : ∀ i, r i ≤ 1) (f : MvPowerSeries σ A) :
    gaussNorm v r f ≤ 1 := by
  rw [gaussNorm]
  refine Real.iSup_le (fun t => ?_) zero_le_one
  have hprod : t.prod (r · ^ ·) ≤ 1 := Finset.prod_le_one₀
    (fun i _ => pow_nonneg (hr i).le _) fun i _ => pow_le_one₀ (hr i).le (hr1 i)
  exact mul_le_mul (hv1 _) hprod (prod_radius_pos hr t).le zero_le_one |>.trans_eq (one_mul 1)

end Singularity

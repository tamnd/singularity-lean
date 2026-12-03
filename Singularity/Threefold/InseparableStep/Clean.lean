/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Invariant.Residual
import Singularity.Valuation.UniformizationCorollaries
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.MvPowerSeries.Expand

/-!
# The cleaning of `z ^ p + g` for power series

In Step 3 of the reduction of Cossart and Piltant (Volume 6, Proposition 2.2.1 of the handbook), the equation of a purely inseparable step is `z ^ p + g` with `g` in the completion `k[[x, y, w]]` of a regular local ring. The coordinate change `z ↦ z + φ` gives `z ^ p + (g + φ ^ p)`, since `(z + φ) ^ p = z ^ p + φ ^ p` in characteristic `p`. Over a perfect field `k` one chooses `φ` so that `g + φ ^ p` is clean: no monomial of `g + φ ^ p` has an exponent in `p ℕ ^ n`. The file `Singularity/Invariant/Residual.lean` proves this for polynomials (`Singularity.exists_add_pow_eq_cleanPart`). This file proves it for power series in any set of variables, with `q = p ^ e`.

The key fact is that the Frobenius is a ring map in characteristic `p`. So `(∑ c_a x ^ a) ^ q = ∑ c_a ^ q x ^ (q a)` for a power series. Mathlib states this as `MvPowerSeries.map_iterateFrobenius_expand`. The series `φ` is defined coefficientwise: its coefficient at `a` is the `q`-th root of the coefficient of `-g` at `q a`.

## Main definitions

* `Singularity.IsSeriesClean q g`: the coefficient of `g` at each exponent in `q ℕ ^ σ` is zero.
* `Singularity.seriesCleanPart q g`: `g` without its terms with exponent in `q ℕ ^ σ`.

## Main results

* `Singularity.coeff_series_pow_eq_zero_of_not_dvd` and `Singularity.coeff_series_pow_nsmul`: the coefficient of `h ^ q` at `d` is zero if `d ∉ q ℕ ^ σ`, and it is `c ^ q` at `q a` if `c` is the coefficient of `h` at `a`.
* `Singularity.exists_add_pow_eq_seriesCleanPart`: over a perfect ring, each `g` has a `φ` with `g + φ ^ q` equal to the clean part of `g`. So `g + φ ^ q` is clean (`Singularity.exists_isSeriesClean_add_pow`).
* `Singularity.pow_eq_zero_of_isSeriesClean`: if `g` and `g + h ^ q` are both clean, then `h ^ q = 0`. So the clean representative is unique.
* `Singularity.isSeriesClean_coe_iff` and `Singularity.seriesCleanPart_coe`: for a polynomial the definitions agree with `Singularity.IsClean` and `Singularity.cleanPart`.
* `Singularity.exists_taylor_X_pow_sub_C_eq_seriesCleanPart`: the equation `X ^ p - f` over a ring of power series becomes `X ^ p - f'` with `f'` the clean part of `f` after the shift `X ↦ X + φ` for some power series `φ`.

## What is not proved

The reduction itself (Volume 6, Proposition 2.2.1) is not proved. This file does not prove Theorem 1.2.6 of Volume 6, the passage from a regular local ring `S` to its completion `k[[x, y, w]]`, or the patching. The bound on the order of `g` after one blowup at the origin of a chart is in `Singularity/Threefold/InseparableStep/Chart.lean`. The bound at the other points of the exceptional divisor is not proved for power series.

## References

* [CP19] V. Cossart and O. Piltant, *Resolution of singularities of arithmetical threefolds*, J. Algebra 529 (2019).
* [HP19a] H. Hauser, S. Perlega, *Cycles of singularities appearing in the resolution problem in positive characteristic*, J. Algebraic Geom. 28 (2019), §2.
-/

open MvPowerSeries (coeff)

namespace Singularity

section Clean

variable {σ k : Type*} [CommRing k]

/-- A power series is clean for `q` if its coefficient at each exponent in `q ℕ ^ σ` is zero, that is, if no term of `g` is a `q`-th power up to its coefficient. -/
def IsSeriesClean (q : ℕ) (g : MvPowerSeries σ k) : Prop :=
  ∀ d : σ →₀ ℕ, (∀ i, q ∣ d i) → coeff d g = 0

open Classical in
/-- The clean part of a power series `g` for `q`: the terms of `g` whose exponent is not in `q ℕ ^ σ`. -/
noncomputable def seriesCleanPart (q : ℕ) (g : MvPowerSeries σ k) : MvPowerSeries σ k :=
  fun d => if ∀ i, q ∣ d i then 0 else coeff d g

open Classical in
theorem coeff_seriesCleanPart (q : ℕ) (g : MvPowerSeries σ k) (d : σ →₀ ℕ) :
    coeff d (seriesCleanPart q g) = if ∀ i, q ∣ d i then 0 else coeff d g :=
  rfl

theorem isSeriesClean_seriesCleanPart (q : ℕ) (g : MvPowerSeries σ k) :
    IsSeriesClean q (seriesCleanPart q g) := by
  intro d hd
  rw [coeff_seriesCleanPart, if_pos hd]

theorem seriesCleanPart_eq_self {q : ℕ} {g : MvPowerSeries σ k} (hg : IsSeriesClean q g) :
    seriesCleanPart q g = g := by
  ext d
  rw [coeff_seriesCleanPart]
  by_cases hd : ∀ i, q ∣ d i
  · rw [if_pos hd]
    exact (hg d hd).symm
  · rw [if_neg hd]

theorem isSeriesClean_iff_seriesCleanPart_eq {q : ℕ} {g : MvPowerSeries σ k} :
    IsSeriesClean q g ↔ seriesCleanPart q g = g := by
  constructor
  · exact seriesCleanPart_eq_self
  · intro h
    rw [← h]
    exact isSeriesClean_seriesCleanPart q g

/-- For a polynomial, cleanness as a power series is cleanness as a polynomial. -/
theorem isSeriesClean_coe_iff {q : ℕ} {F : MvPolynomial σ k} :
    IsSeriesClean q (F : MvPowerSeries σ k) ↔ IsClean q F := by
  constructor
  · intro h d hd hdiv
    have h0 := h d hdiv
    rw [MvPolynomial.coeff_coe] at h0
    exact (MvPolynomial.mem_support_iff.mp hd) h0
  · intro h d hdiv
    rw [MvPolynomial.coeff_coe]
    by_contra hd
    exact h d (MvPolynomial.mem_support_iff.mpr hd) hdiv

/-- For a polynomial, the clean part as a power series is the clean part as a polynomial. -/
theorem seriesCleanPart_coe (q : ℕ) (F : MvPolynomial σ k) :
    seriesCleanPart q (F : MvPowerSeries σ k) = (cleanPart q F : MvPowerSeries σ k) := by
  ext d
  simp only [coeff_seriesCleanPart, MvPolynomial.coeff_coe, coeff_cleanPart]

end Clean

section ExpChar

variable {σ k : Type*} [CommRing k] (p : ℕ) [ExpChar k p]

/-- A `p ^ e`-th power of a power series has no term outside `p ^ e ℕ ^ σ`. -/
theorem coeff_series_pow_eq_zero_of_not_dvd (e : ℕ) (h : MvPowerSeries σ k) {d : σ →₀ ℕ}
    (hd : ¬ ∀ i, p ^ e ∣ d i) : coeff d (h ^ p ^ e) = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp hd
  rw [← MvPowerSeries.map_iterateFrobenius_expand p (expChar_ne_zero k p) h e,
    MvPowerSeries.coeff_map,
    MvPowerSeries.coeff_expand_of_not_dvd (p ^ e) (pow_ne_zero e (expChar_ne_zero k p)) h hi,
    map_zero]

/-- The Frobenius on coefficients: the coefficient of `h ^ (p ^ e)` at `p ^ e • a` is the `p ^ e`-th power of the coefficient of `h` at `a`. -/
theorem coeff_series_pow_nsmul (e : ℕ) (h : MvPowerSeries σ k) (a : σ →₀ ℕ) :
    coeff (p ^ e • a) (h ^ p ^ e) = coeff a h ^ p ^ e := by
  rw [← MvPowerSeries.map_iterateFrobenius_expand p (expChar_ne_zero k p) h e,
    MvPowerSeries.coeff_map, MvPowerSeries.coeff_expand_smul, iterateFrobenius_def]

open Classical in
/-- Over a perfect ring each power series `g` has a `φ` such that `φ ^ (p ^ e)` is the part of `g` with exponents in `p ^ e ℕ ^ σ`. The coefficient of `φ` at `a` is the `p ^ e`-th root of the coefficient of `g` at `p ^ e • a`. -/
theorem exists_coeff_series_pow_eq [PerfectRing k p] (e : ℕ) (g : MvPowerSeries σ k) :
    ∃ φ : MvPowerSeries σ k, ∀ d : σ →₀ ℕ,
      coeff d (φ ^ p ^ e) = if ∀ i, p ^ e ∣ d i then coeff d g else 0 := by
  let root : k → k := fun c => (iterateFrobeniusEquiv k p e).symm c
  have hroot : ∀ c, root c ^ p ^ e = c := fun c =>
    (iterateFrobeniusEquiv k p e).apply_symm_apply c
  let φ : MvPowerSeries σ k := fun a => root (coeff (p ^ e • a) g)
  have hφ : ∀ a, coeff a φ = root (coeff (p ^ e • a) g) := fun a => rfl
  refine ⟨φ, fun d => ?_⟩
  by_cases hd : ∀ i, p ^ e ∣ d i
  · rw [if_pos hd]
    obtain ⟨a, rfl⟩ : ∃ a : σ →₀ ℕ, p ^ e • a = d :=
      ⟨Finsupp.mapRange (fun n => n / p ^ e) (Nat.zero_div _) d, by
        ext i
        simp [Nat.mul_div_cancel' (hd i)]⟩
    rw [coeff_series_pow_nsmul p e φ a, hφ, hroot]
  · rw [if_neg hd]
    exact coeff_series_pow_eq_zero_of_not_dvd p e φ hd

/-- **Cleaning a power series (Volume 6, Proposition 2.2.1, Step 3).** Over a perfect ring of characteristic `p`, each power series `g` has a `φ` such that `g + φ ^ (p ^ e)` is the clean part of `g`. This is the power series form of `Singularity.exists_add_pow_eq_cleanPart`. -/
theorem exists_add_pow_eq_seriesCleanPart [PerfectRing k p] (e : ℕ) (g : MvPowerSeries σ k) :
    ∃ φ : MvPowerSeries σ k, g + φ ^ p ^ e = seriesCleanPart (p ^ e) g := by
  obtain ⟨φ, hφ⟩ := exists_coeff_series_pow_eq p e (-g)
  refine ⟨φ, ?_⟩
  ext d
  rw [map_add, hφ d, coeff_seriesCleanPart]
  by_cases hd : ∀ i, p ^ e ∣ d i
  · rw [if_pos hd, if_pos hd, map_neg, add_neg_cancel]
  · rw [if_neg hd, if_neg hd, add_zero]

/-- The same cleaning with a minus sign: some `g - φ ^ (p ^ e)` is the clean part of `g`. -/
theorem exists_sub_pow_eq_seriesCleanPart [PerfectRing k p] (e : ℕ) (g : MvPowerSeries σ k) :
    ∃ φ : MvPowerSeries σ k, g - φ ^ p ^ e = seriesCleanPart (p ^ e) g := by
  obtain ⟨φ, hφ⟩ := exists_coeff_series_pow_eq p e g
  refine ⟨φ, ?_⟩
  ext d
  rw [map_sub, hφ d, coeff_seriesCleanPart]
  by_cases hd : ∀ i, p ^ e ∣ d i
  · rw [if_pos hd, if_pos hd, sub_self]
  · rw [if_neg hd, if_neg hd, sub_zero]

/-- Over a perfect ring, some `g + φ ^ (p ^ e)` is clean. -/
theorem exists_isSeriesClean_add_pow [PerfectRing k p] (e : ℕ) (g : MvPowerSeries σ k) :
    ∃ φ : MvPowerSeries σ k, IsSeriesClean (p ^ e) (g + φ ^ p ^ e) := by
  obtain ⟨φ, hφ⟩ := exists_add_pow_eq_seriesCleanPart p e g
  refine ⟨φ, ?_⟩
  rw [hφ]
  exact isSeriesClean_seriesCleanPart _ g

/-- If `g` and `g + h ^ (p ^ e)` are both clean, then `h ^ (p ^ e) = 0`. So the clean representative of `g` modulo `p ^ e`-th powers is unique. -/
theorem pow_eq_zero_of_isSeriesClean (e : ℕ) {g h : MvPowerSeries σ k}
    (hg : IsSeriesClean (p ^ e) g) (hg' : IsSeriesClean (p ^ e) (g + h ^ p ^ e)) :
    h ^ p ^ e = 0 := by
  ext d
  rw [map_zero]
  by_cases hd : ∀ i, p ^ e ∣ d i
  · have h2 := hg' d hd
    rw [map_add, hg d hd, zero_add] at h2
    exact h2
  · exact coeff_series_pow_eq_zero_of_not_dvd p e h hd

end ExpChar

section Equation

variable {σ k : Type*} [CommRing k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- **The clean equation of a purely inseparable step (Volume 6, Proposition 2.2.1, Step 3).** Let `k` be a perfect ring of characteristic `p`, and let `f` be a power series over `k`. Then there is a power series `φ` such that the shift `X ↦ X + φ` sends `X ^ p - f` to `X ^ p - f'`, with `f'` the clean part of `f`. So the equation `z ^ p + g` with `g = -f` becomes `z ^ p + g'` with `g'` clean. -/
theorem exists_taylor_X_pow_sub_C_eq_seriesCleanPart (f : MvPowerSeries σ k) :
    ∃ φ : MvPowerSeries σ k, Polynomial.taylor φ (Polynomial.X ^ p - Polynomial.C f) =
      Polynomial.X ^ p - Polynomial.C (seriesCleanPart p f) := by
  haveI : CharP (MvPowerSeries σ k) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := σ) (R := k)) p
  obtain ⟨φ, hφ⟩ := exists_sub_pow_eq_seriesCleanPart p 1 f
  simp only [pow_one] at hφ
  refine ⟨φ, ?_⟩
  rw [taylor_X_pow_sub_C_char (p := p) φ f, hφ]

end Equation

end Singularity

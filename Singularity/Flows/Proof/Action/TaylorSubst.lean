/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.PowerSeries.Expand
import Singularity.Flows.Proof.Level.Isometric.ArtinSchreierDivision

/-!
# The Frobenius root of an arc, and substitutions near the constant term

This file is the first step of the Taylor substitution route of item F36 of the plan for
Statement F (issue #1434). That route bounds the coefficients of an arc `φ : A' → Q⟦t⟧` on a
subring `A'` through an arc on a larger subring `A0` whose `q`-th powers lie in `A'`, for
`q = p^N`.

* The Frobenius root. Over a perfect field `Q` of characteristic `p`, taking `p^N`-th roots of the
  coefficients is a ring map of `Q⟦t⟧` (`Singularity.Polydisc.rootSeries`). For subrings `A0` and
  `A'` with `y^(p^N) ∈ A'` for `y ∈ A0`, the map `y ↦ root(φ(y^(p^N)))` is a ring map
  `A0 → Q⟦t⟧` (`Singularity.Polydisc.rootArc`). Its constant terms are the identity if those of
  `φ` are, its coefficients are bounded by `C^(1/p^N) |y|` if those of `φ` are bounded by
  `C |x|`, and on `A'` it is the expansion `t ↦ t^(p^N)` of `φ`. So a bound on the coefficients
  of the root on `A0` gives the same bound for `φ` on `A'`.
* Substitutions near the constant term. Substituting series with constant terms `0` and
  coefficients at most `ρ ≤ 1` into a series with coefficients at most `B` gives a series that
  differs from its constant term by coefficients at most `B ρ`
  (`Singularity.Polydisc.valuation_coeff_subst_sub_C_le`).

## Main definitions

* `Singularity.Polydisc.rootSeries`: the coefficientwise `p^N`-th root of a power series.
* `Singularity.Polydisc.rootArc`: the Frobenius root of an arc.

## Main results

* `Singularity.Polydisc.valuation_coeff_rootArc_le`: the bound on the coefficients of the root.
* `Singularity.Polydisc.rootArc_of_mem`: on `A'` the root is the expansion of the arc.
* `Singularity.Polydisc.valuation_coeff_le_of_rootArc`: a bound on the root gives a bound on the
  arc.
* `Singularity.Polydisc.valuation_coeff_subst_sub_C_le`: the bound for substitutions near the
  constant term.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Root

variable {Q : Type*} [Field Q] (p : ℕ) [ExpChar Q p] [PerfectRing Q p] (N : ℕ)

/-- The coefficientwise `p^N`-th root of a power series over a perfect field of characteristic
`p`. -/
def rootSeries : PowerSeries Q →+* PowerSeries Q :=
  PowerSeries.map ((iterateFrobeniusEquiv Q p N).symm : Q →+* Q)

variable {p N}

theorem coeff_rootSeries (f : PowerSeries Q) (m : ℕ) :
    PowerSeries.coeff m (rootSeries p N f) =
      (iterateFrobeniusEquiv Q p N).symm (PowerSeries.coeff m f) :=
  PowerSeries.coeff_map _ _ _

theorem rootSeries_coeff_pow (f : PowerSeries Q) (m : ℕ) :
    PowerSeries.coeff m (rootSeries p N f) ^ p ^ N = PowerSeries.coeff m f := by
  rw [coeff_rootSeries, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]

/-- The root of a `p^N`-th power is the expansion `t ↦ t^(p^N)`. -/
theorem rootSeries_pow (f : PowerSeries Q) :
    rootSeries p N (f ^ p ^ N) =
      PowerSeries.expand (p ^ N) (pow_ne_zero N (expChar_ne_zero Q p)) f := by
  rw [← PowerSeries.map_iterateFrobenius_expand p (expChar_ne_zero Q p)]
  ext m
  rw [coeff_rootSeries, PowerSeries.coeff_map]
  exact (iterateFrobeniusEquiv Q p N).symm_apply_apply _

variable (p N) {A0 A' : Subring Q}

/-- The ring map `y ↦ y^(p^N)` from `A0` to `A'`, for subrings with `y^(p^N) ∈ A'` for
`y ∈ A0`. -/
def powHom (hq : ∀ y ∈ A0, y ^ p ^ N ∈ A') : A0 →+* A' :=
  ((iterateFrobenius Q p N).comp A0.subtype).codRestrict A' fun y => hq y y.2

/-- **The Frobenius root of an arc.** For subrings `A0` and `A'` with `y^(p^N) ∈ A'` for `y ∈ A0`
and an arc `φ : A' → Q⟦t⟧`, the ring map `y ↦ root(φ(y^(p^N)))` with coefficientwise
`p^N`-th roots. -/
def rootArc (φ : A' →+* PowerSeries Q) (hq : ∀ y ∈ A0, y ^ p ^ N ∈ A') :
    A0 →+* PowerSeries Q :=
  (rootSeries p N).comp (φ.comp (powHom p N hq))

variable {p N} {φ : A' →+* PowerSeries Q} {hq : ∀ y ∈ A0, y ^ p ^ N ∈ A'}

theorem rootArc_apply (y : A0) :
    rootArc p N φ hq y = rootSeries p N (φ ⟨(y : Q) ^ p ^ N, hq y y.2⟩) :=
  rfl

/-- The constant terms of the root are the identity if those of the arc are. -/
theorem constantCoeff_rootArc (hφ : ∀ x, PowerSeries.constantCoeff (φ x) = x) (y : A0) :
    PowerSeries.constantCoeff (rootArc p N φ hq y) = y := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, rootArc_apply, coeff_rootSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ]
  exact (iterateFrobeniusEquiv Q p N).symm_apply_apply _

variable {w : Valuation Q ℝ≥0}

theorem valuation_coeff_rootArc_pow (y : A0) (m : ℕ) :
    w (PowerSeries.coeff m (rootArc p N φ hq y)) ^ p ^ N =
      w (PowerSeries.coeff m (φ ⟨(y : Q) ^ p ^ N, hq y y.2⟩)) := by
  rw [← map_pow, rootArc_apply, rootSeries_coeff_pow]

/-- **The bound on the root.** If the `m`-th coefficients of the arc are at most `C |x|`, then
those of the root are at most `C^(1/p^N) |y|`. -/
theorem valuation_coeff_rootArc_le {m : ℕ} {C : ℝ≥0}
    (hφ : ∀ x, w (PowerSeries.coeff m (φ x)) ≤ C * w x) (y : A0) :
    w (PowerSeries.coeff m (rootArc p N φ hq y)) ≤ C ^ ((p ^ N : ℕ) : ℝ)⁻¹ * w y := by
  have hq0 : p ^ N ≠ 0 := pow_ne_zero N (expChar_ne_zero Q p)
  refine le_of_pow_le_pow_left₀ hq0 zero_le ?_
  rw [valuation_coeff_rootArc_pow, mul_pow, NNReal.rpow_inv_natCast_pow C hq0, ← map_pow]
  exact hφ _

/-- If the coefficients of the arc are at most `|x|`, then those of the root are at most `|y|`. -/
theorem valuation_coeff_rootArc_le_self {m : ℕ}
    (hφ : ∀ x, w (PowerSeries.coeff m (φ x)) ≤ w x) (y : A0) :
    w (PowerSeries.coeff m (rootArc p N φ hq y)) ≤ w y := by
  simpa using valuation_coeff_rootArc_le (C := 1) (fun x => (hφ x).trans_eq (one_mul _).symm) y

/-- On `A'` the root is the expansion `t ↦ t^(p^N)` of the arc. -/
theorem rootArc_of_mem (y : A0) (hy : (y : Q) ∈ A') :
    rootArc p N φ hq y =
      PowerSeries.expand (p ^ N) (pow_ne_zero N (expChar_ne_zero Q p)) (φ ⟨y, hy⟩) := by
  rw [rootArc_apply, ← rootSeries_pow, ← map_pow]
  rfl

theorem coeff_rootArc_mul (y : A0) (hy : (y : Q) ∈ A') (m : ℕ) :
    PowerSeries.coeff (p ^ N * m) (rootArc p N φ hq y) = PowerSeries.coeff m (φ ⟨y, hy⟩) := by
  rw [rootArc_of_mem y hy, PowerSeries.coeff_expand_mul]

theorem coeff_rootArc_of_not_dvd (y : A0) (hy : (y : Q) ∈ A') {m : ℕ} (hm : ¬ p ^ N ∣ m) :
    PowerSeries.coeff m (rootArc p N φ hq y) = 0 := by
  rw [rootArc_of_mem y hy, PowerSeries.coeff_expand_of_not_dvd _ _ _ hm]

/-- **A bound on the root gives a bound on the arc.** If `A' ≤ A0` and the coefficients of
positive degree of the root are at most `ρ |y|` on `A0`, then those of the arc are at most
`ρ |x|` on `A'`. -/
theorem valuation_coeff_le_of_rootArc (hA : A' ≤ A0) {ρ : ℝ≥0}
    (h : ∀ (y : A0) (m : ℕ), 0 < m → w (PowerSeries.coeff m (rootArc p N φ hq y)) ≤ ρ * w y)
    (x : A') {m : ℕ} (hm : 0 < m) : w (PowerSeries.coeff m (φ x)) ≤ ρ * w x := by
  have := h ⟨x, hA x.2⟩ (p ^ N * m)
    (Nat.mul_pos (pow_pos (expChar_pos Q p) N) hm)
  rw [coeff_rootArc_mul (φ := φ) (hq := hq) (⟨x, hA x.2⟩ : A0) x.2] at this
  exact this

end Root

section Subst

open MvPowerSeries

variable {P σ τ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- **Substitutions near the constant term.** Substituting series with constant terms `0` and
coefficients of absolute value at most `ρ ≤ 1` into a series with coefficients of absolute value
at most `B` gives a series that differs from its constant term by coefficients of absolute value
at most `B ρ`. -/
theorem valuation_coeff_subst_sub_C_le [Finite σ] {U : σ → MvPowerSeries τ P}
    (hU0 : ∀ m, constantCoeff (U m) = 0) {ρ : ℝ≥0} (hρ : ρ ≤ 1)
    (hU : ∀ m u, w (coeff u (U m)) ≤ ρ) {f : MvPowerSeries σ P} {B : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ B) (d : τ →₀ ℕ) :
    w (coeff d (subst U f - C (constantCoeff f))) ≤ B * ρ := by
  have h := valuation_coeff_subst_sub_le (w := w) (V := (0 : σ → MvPowerSeries τ P)) hU0
    (fun _ => map_zero _) (fun m u => (hU m u).trans hρ) (fun _ u => by simp)
    (fun m u => by simpa using hU m u) hf d
  rw [subst_zero_eq_C_constantCoeff, Algebra.algebraMap_self, map_id] at h
  exact h

end Subst

end Polydisc

end Singularity

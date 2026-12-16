/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.GenericTranslate
import Singularity.Flows.Proof.Level.Isometric.MaxModulus
import Singularity.Flows.Proof.Polydisc.IntegralInjective
import Singularity.Flows.Proof.Polydisc.SubringNewton

/-!
# Rescaled Jacobians and local uniqueness of zeros

Part of item F25 of the plan for Statement F (issue #1434), the analytic input of the proof that
the zeros of an integral family with a Jacobian of constant absolute value are separable.

Let `f` be a family of `j` series in `j` variables with integral coefficients whose Jacobian
determinant has constant absolute value `|J₀|`. A truncation `g` of `f` at a high total degree has
a Jacobian that agrees with the Jacobian of `f` in low degrees, since the series without terms of
low degree form an ideal (`Singularity.Polydisc.lowIdeal`). The Jacobian of `g` need not have
constant absolute value, but the Jacobian of the rescaled family `X ↦ g(cX)` has, once `|c|` is
small: rescaling multiplies the terms of degree `d` by `c^d`.

Two zeros of `f` in the open unit polydisc at distance `η < |J₀|` coincide. The Taylor formula of
order two at one of them bounds the image of their difference under the Jacobian matrix by `η^2`,
and this matrix has integral entries and a determinant of absolute value `|J₀|`, so `η |J₀| ≤ η^2`.

## Main results

* `Singularity.Polydisc.hasValueAt_rescale_iff`: the value of `φ(cX)` at `x` is the value of `φ`
  at `c x`.
* `Singularity.Polydisc.jacobian_rescale`: the Jacobian of `X ↦ g(cX)` is `c^j` times the rescaled
  Jacobian of `g`.
* `Singularity.Polydisc.jacobian_sub_mem_lowIdeal`: families that agree below degree `n + 1` have
  Jacobians that agree below degree `n`.
* `Singularity.Polydisc.hasConstantNorm_jacobian_rescale`: the rescaled family has a Jacobian of
  constant absolute value.
* `Singularity.Polydisc.valuation_sub_le_of_sub_mem_lowIdeal`: values of integral series that
  agree below degree `n` differ by at most `t^n` on the polydisc of radius `t ≤ 1`.
* `Singularity.Polydisc.eq_of_valueAt_eq_zero_of_lt`: local uniqueness of zeros.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

section Rescale

variable {σ : Type*}

/-- **Values of a rescaled series.** The series `φ(cX)` has the value `y` at `x` if and only if
`φ` has the value `y` at `c x`. -/
theorem hasValueAt_rescale_iff {c : P} {x : σ → P} {φ : MvPowerSeries σ P} {y : P} :
    HasValueAt w x (rescale (fun _ => c) φ) y ↔ HasValueAt w (c • x) φ y := by
  rw [hasValueAt_iff_hasValuedSum, hasValueAt_iff_hasValuedSum]
  refine Iff.of_eq (congrArg (HasValuedSum w · y) (funext fun u => ?_))
  simp only [coeff_rescale, pointMonomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  ring

/-- The value of `φ(cX)` at `x` is the value of `φ` at `c x`. -/
theorem valueAt_rescale (c : P) (x : σ → P) (φ : MvPowerSeries σ P) :
    valueAt w x (rescale (fun _ => c) φ) = valueAt w (c • x) φ := by
  by_cases h : ∃ y, HasValueAt w (c • x) φ y
  · obtain ⟨y, hy⟩ := h
    rw [(hasValueAt_rescale_iff.2 hy).valueAt_eq, hy.valueAt_eq]
  · have h' : ¬∃ y, HasValueAt w x (rescale (fun _ => c) φ) y :=
      fun ⟨y, hy⟩ => h ⟨y, hasValueAt_rescale_iff.1 hy⟩
    simp only [valueAt, h, h', dite_false]

/-- The monomial weights of a rescaling by a constant are powers of the total degree. -/
theorem prod_const_pow (c : P) (u : σ →₀ ℕ) : (u.prod fun _ e => c ^ e) = c ^ u.degree := by
  rw [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

/-- `∂_l (φ(cX)) = c (∂_l φ)(cX)`. -/
theorem pderiv_rescale (c : P) (φ : MvPowerSeries σ P) (l : σ) :
    pderiv l (rescale (fun _ => c) φ) = C c * rescale (fun _ => c) (pderiv l φ) := by
  ext u
  rw [coeff_pderiv, coeff_rescale, coeff_C_mul, coeff_rescale, coeff_pderiv, prod_const_pow,
    prod_const_pow, map_add, Finsupp.degree_single, pow_succ]
  ring

/-- **The Jacobian of a rescaled family.** The Jacobian of `X ↦ g(cX)` is `c^j` times the
Jacobian of `g` rescaled. -/
theorem jacobian_rescale (c : P) (g : Fin j → MvPowerSeries (Fin j) P) :
    jacobian (fun m => rescale (fun _ => c) (g m)) =
      C (c ^ j) * rescale (fun _ => c) (jacobian g) := by
  have e : (Matrix.of fun a b => pderiv b (rescale (fun _ => c) (g a))) =
      (C c : MvPowerSeries (Fin j) P) •
        (rescale fun _ : Fin j => c).mapMatrix (Matrix.of fun a b => pderiv b (g a)) := by
    ext a b
    simp [pderiv_rescale]
  rw [jacobian, e, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, map_pow]
  rfl

end Rescale

section LowIdeal

variable {σ : Type*}

/-- A partial derivative of a series without terms below degree `n + 1` has no terms below
degree `n`. -/
theorem pderiv_mem_lowIdeal {n : ℕ} {φ : MvPowerSeries σ P} (h : φ ∈ lowIdeal σ P (n + 1))
    (l : σ) : pderiv l φ ∈ lowIdeal σ P n := by
  intro u hu
  rw [coeff_pderiv, h _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul]

/-- **Jacobians of families agreeing in low degrees.** If `τ_m` and `τ'_m` agree below degree
`n + 1` for every `m`, the Jacobians agree below degree `n`. -/
theorem jacobian_sub_mem_lowIdeal {n : ℕ} {τ τ' : Fin j → MvPowerSeries (Fin j) P}
    (h : ∀ m, τ m - τ' m ∈ lowIdeal (Fin j) P (n + 1)) :
    jacobian τ - jacobian τ' ∈ lowIdeal (Fin j) P n := by
  rw [← Ideal.Quotient.eq, jacobian, jacobian, RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  refine Ideal.Quotient.eq.2 ?_
  simp only [Matrix.of_apply]
  rw [← map_sub]
  exact pderiv_mem_lowIdeal (h a) b

/-- **Rescaling gives a Jacobian of constant norm.** Let `g` be an integral family whose Jacobian
agrees below degree `n + 1` with the Jacobian of `f`, which has constant absolute value
`|J₀|`. If `0 < |c| ≤ 1` and `|c|^(n + 1) ≤ |J₀|`, the Jacobian of `X ↦ g(cX)` has constant
absolute value, with constant term `c^j J₀`. -/
theorem hasConstantNorm_jacobian_rescale {f g : Fin j → MvPowerSeries (Fin j) P}
    (hg : ∀ m, HasIntegralCoeffs w (g m)) (hJ : HasConstantNorm w (jacobian f)) {n : ℕ}
    (hgf : jacobian g - jacobian f ∈ lowIdeal (Fin j) P (n + 1)) {c : P} (hc0 : c ≠ 0)
    (hc : w c ≤ 1) (hcn : w c ^ (n + 1) ≤ w (constantCoeff (jacobian f))) :
    HasConstantNorm w (jacobian fun m => rescale (fun _ => c) (g m)) ∧
      constantCoeff (jacobian fun m => rescale (fun _ => c) (g m)) =
        c ^ j * constantCoeff (jacobian f) := by
  have hcoeff : ∀ u, coeff u (jacobian fun m => rescale (fun _ => c) (g m)) =
      c ^ j * (c ^ u.degree * coeff u (jacobian g)) := fun u => by
    rw [jacobian_rescale, coeff_C_mul, coeff_rescale, prod_const_pow]
  have hlow : ∀ u : Fin j →₀ ℕ, u.degree < n + 1 → coeff u (jacobian g) = coeff u (jacobian f) :=
    fun u hu => sub_eq_zero.1 (by rw [← map_sub]; exact hgf u hu)
  have h0 : constantCoeff (jacobian fun m => rescale (fun _ => c) (g m)) =
      c ^ j * constantCoeff (jacobian f) := by
    have := hcoeff 0
    rw [hlow 0 (by simp)] at this
    simpa only [coeff_zero_eq_constantCoeff_apply, map_zero, pow_zero, one_mul] using this
  have hint : HasIntegralCoeffs w (jacobian g) :=
    hasIntegralCoeffs_det fun a b => valuation_coeff_pderiv_le (hg a) b
  refine ⟨⟨by rw [h0]; exact mul_ne_zero (pow_ne_zero _ hc0) hJ.1, fun u => ?_⟩, h0⟩
  rw [h0, hcoeff, map_mul, map_mul, map_mul]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  by_cases hu : u.degree < n + 1
  · rw [hlow u hu, map_pow]
    exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hc)).trans (hJ.2 u)
  · calc w (c ^ u.degree) * w (coeff u (jacobian g)) ≤ w c ^ (n + 1) * 1 := by
          rw [map_pow]
          exact mul_le_mul' (pow_le_pow_of_le_one zero_le hc (not_lt.1 hu)) (hint u)
      _ ≤ _ := by rw [mul_one]; exact hcn

/-- **Values of series agreeing in low degrees.** Values of two integral series that agree below
degree `n`, at a point of the polydisc of radius `t ≤ 1`, differ by at most `t^n`. -/
theorem valuation_sub_le_of_sub_mem_lowIdeal {φ ψ : MvPowerSeries σ P}
    (hφ : HasIntegralCoeffs w φ) (hψ : HasIntegralCoeffs w ψ) {n : ℕ}
    (h : φ - ψ ∈ lowIdeal σ P n) {t : ℝ≥0} (ht : t ≤ 1) {x : σ → P} (hx : ∀ i, w (x i) ≤ t)
    {y y' : P} (hy : HasValueAt w x φ y) (hy' : HasValueAt w x ψ y') : w (y - y') ≤ t ^ n := by
  refine ((hasValueAt_iff_hasValuedSum.1 hy).sub
    (hasValueAt_iff_hasValuedSum.1 hy')).valuation_le fun u => ?_
  show w (coeff u φ * pointMonomial x u - coeff u ψ * pointMonomial x u) ≤ t ^ n
  rw [← sub_mul, map_mul]
  by_cases hu : u.degree < n
  · rw [← map_sub, h u hu, map_zero, zero_mul]
    exact zero_le
  · calc w (coeff u φ - coeff u ψ) * w (pointMonomial x u) ≤ 1 * t ^ n :=
          mul_le_mul' ((w.map_sub _ _).trans (max_le (hφ u) (hψ u)))
            ((valuation_pointMonomial_le hx u).trans
              (pow_le_pow_of_le_one zero_le ht (not_lt.1 hu)))
      _ = t ^ n := one_mul _

end LowIdeal

/-- **Local uniqueness of zeros.** Over a spherically complete field, two zeros in the open unit
polydisc of an integral family with a Jacobian of constant absolute value `|J₀|` whose coordinates
are at distance less than `|J₀|` are equal. -/
theorem eq_of_valueAt_eq_zero_of_lt (hsc : IsSphericallyComplete w)
    {f : Fin j → MvPowerSeries (Fin j) P} (hf : ∀ m, HasIntegralCoeffs w (f m))
    (hJ : HasConstantNorm w (jacobian f)) {z z' : Fin j → P}
    (hz : InOpenUnitPolydisc w z) (hz' : InOpenUnitPolydisc w z')
    (h0 : ∀ m, valueAt w z (f m) = 0) (h0' : ∀ m, valueAt w z' (f m) = 0)
    (hlt : ∀ i, w (z i - z' i) < w (constantCoeff (jacobian f))) : z = z' := by
  set η : ℝ≥0 := Finset.univ.sup fun i => w (z' i - z i)
  set M : Matrix (Fin j) (Fin j) P := Matrix.of fun a b => valueAt w z (pderiv b (f a))
  have hM : ∀ a b, w (M a b) ≤ 1 := fun a b => valuation_valueAt_pderiv_le hsc (hf a) hz b
  have hdet : w M.det = w (constantCoeff (jacobian f)) := valuation_valueAt_jacobian hsc hf hJ hz
  have hδ : 0 < w (constantCoeff (jacobian f)) :=
    pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hJ.1)
  have hdet0 : M.det ≠ 0 := fun h => by
    rw [h, map_zero] at hdet
    exact hδ.ne hdet
  have hle : ∀ i, w (z' i - z i) ≤ η := fun i =>
    Finset.le_sup (f := fun i => w (z' i - z i)) (Finset.mem_univ i)
  have he : z + (z' - z) = z' := by
    ext i
    simp
  have hv : ∀ a, w (M.mulVec (z' - z) a) ≤ η ^ 2 := fun a => by
    have ht := valuation_taylor_le hsc (hf a) hz (h := z' - z) (by rw [he]; exact hz') hle
    rw [he, h0, h0', sub_zero, zero_sub, Valuation.map_neg, one_mul] at ht
    refine le_trans (le_of_eq (congrArg w ?_)) ht
    simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hη : η = 0 := by
    by_contra hne
    have hpos : 0 < η := pos_iff_ne_zero.2 hne
    have hηδ : η < w (constantCoeff (jacobian f)) :=
      (Finset.sup_lt_iff (by simpa using hδ)).2 fun i _ => by
        rw [Valuation.map_sub_swap]
        exact hlt i
    refine lt_irrefl η ((Finset.sup_lt_iff (by simpa using hpos)).2 fun b _ => ?_)
    have h1 := valuation_mul_det_le_of_mulVec hM hdet0 hv b
    rw [hdet] at h1
    exact lt_of_mul_lt_mul_right (h1.trans_lt (by rw [sq]; exact mul_lt_mul_of_pos_left hηδ hpos))
      zero_le
  funext i
  have h1 := hle i
  rw [hη] at h1
  exact (sub_eq_zero.1 ((Valuation.zero_iff w).1 (le_antisymm h1 zero_le))).symm

end Singularity.Polydisc

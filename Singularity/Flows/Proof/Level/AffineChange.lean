/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.SupValue
import Singularity.Flows.Proof.Level.Isometric.GenericTaylor

/-!
# Affine changes of variables of the closed unit polydisc

This file is the second part of step F26-3d of item F26 of the plan for Statement F (issue #1434).
It gives the substitution `f ↦ f(z + u X)` for a point `z` of the closed unit polydisc and scalars
`|u_i| ≤ 1`. The series it acts on are the series bounded on a polydisc of radius `|c| > 1`, so that
their values at the points of the closed unit polydisc exist. On these series the substitution is
a ring map, its values are the values of `f` at `z + u x`, and for `|u_i| = 1` it keeps the sup
norm on the closed unit polydisc.

## Main results

* `Singularity.Hull.IsWideBounded` and `Singularity.Hull.wideBoundedSubring`: the series bounded
  on the polydisc of radius `|c|`, a subring.
* `Singularity.Hull.IsWideBounded.exists_hasValueAt`: for `|c| > 1` these series have values at the
  points of the closed unit polydisc.
* `Singularity.Hull.affineChange`: the ring map `f ↦ f(z + u X)`, whose coefficient of `X^ν` is
  `u^ν D^(ν) f (z)`.
* `Singularity.Hull.hasValueAt_affineChange_iff`: the value of `f(z + u X)` at `x` is the value of
  `f` at `z + u x`.
* `Singularity.Hull.unitNorm_affineChange`: for `|u_i| = 1` the substitution keeps the sup norm on
  the closed unit polydisc.
* `Singularity.Hull.valuation_coeff_affineChange_le`: a bound on the nonconstant coefficients of
  `f` bounds the nonconstant coefficients of `f(z + u X)`.

## Proof

The substitution is `rescale u` after the values at `z` of the divided derivatives
`∑_ν D^(ν) f Y^ν`. The value of `f(z + u X)` at `x` and the value of `f` at `z + u x` are two
groupings of the sum of the family `D^(ν) f_J z^J (u x)^ν` over pairs `(ν, J)`, which tends to `0`
since `|f_μ| ≤ M |c|^(-|μ|)`. Summing over `J` first gives the first value, summing over
`μ = ν + J` gives the second by the binomial theorem.
-/

open MvPowerSeries NNReal Finset

noncomputable section

namespace Singularity

namespace Hull

open Polydisc

variable {σ P : Type*} [Field P] {w : Valuation P ℝ≥0}

section Monomial

theorem prod_const_pow (c : P) (u : σ →₀ ℕ) : (u.prod fun _ e => c ^ e) = c ^ u.degree := by
  rw [Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

theorem pointMonomial_mul (z y : σ → P) (u : σ →₀ ℕ) :
    pointMonomial (fun i => z i * y i) u = pointMonomial z u * pointMonomial y u := by
  simp only [pointMonomial, mul_pow]
  exact Finsupp.prod_mul

theorem pointMonomial_const_mul (a : P) (z : σ → P) (u : σ →₀ ℕ) :
    pointMonomial (fun i => a * z i) u = a ^ u.degree * pointMonomial z u := by
  rw [pointMonomial_mul]
  congr 1
  exact prod_const_pow a u

theorem pointMonomial_zero (z : σ → P) : pointMonomial z 0 = 1 :=
  Finsupp.prod_zero_index

theorem coeff_rescale_const (c : P) (f : MvPowerSeries σ P) (u : σ →₀ ℕ) :
    coeff u (rescale (fun _ => c) f) = c ^ u.degree * coeff u f := by
  rw [coeff_rescale, prod_const_pow]

theorem rescale_C_eq (u : σ → P) (a : P) : rescale u (C a : MvPowerSeries σ P) = C a := by
  classical
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · rw [h, Finsupp.prod_zero_index, one_mul]
  · rw [mul_zero]

theorem rescale_X_eq [DecidableEq σ] (u : σ → P) (i : σ) :
    rescale u (X i : MvPowerSeries σ P) = C (u i) * X i := by
  ext n
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · rw [h, Finsupp.prod_single_index (h := fun s m => u s ^ m) (pow_zero (u i)), pow_one]
  · rw [mul_zero, mul_zero]

/-- **The binomial theorem** in several variables:
`∑_(ν + J = μ) C(ν + J, ν) z^J y^ν = (z + y)^μ`. -/
theorem sum_antidiagonal_pointMonomial [Fintype σ] [DecidableEq σ] (z y : σ → P) (μ : σ →₀ ℕ) :
    ∑ p ∈ antidiagonal μ, (∏ s, ((p.2 s + p.1 s).choose (p.1 s) : P)) * pointMonomial z p.2 *
      pointMonomial y p.1 = pointMonomial (fun i => z i + y i) μ := by
  have hpm : ∀ (x : σ → P) (n : σ →₀ ℕ), pointMonomial x n = ∏ s, x s ^ n s := fun x n =>
    Finsupp.prod_fintype _ _ fun _ => pow_zero _
  simp_rw [hpm, add_pow]
  rw [Finset.prod_univ_sum]
  symm
  refine Finset.sum_nbij' (fun k => (Finsupp.equivFunOnFinite.symm fun s => μ s - k s,
    Finsupp.equivFunOnFinite.symm k)) (fun p => ⇑p.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hk
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext s
    simp only [Finsupp.add_apply, Finsupp.coe_equivFunOnFinite_symm]
    have := hk s
    omega
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    intro s
    have := congrArg (fun q => q s) hp
    simp only [Finsupp.add_apply] at this
    omega
  · intro k _
    simp
  · intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    refine Prod.ext (Finsupp.ext fun s => ?_) (Finsupp.ext fun s => ?_)
    · have := congrArg (fun q => q s) hp
      simp only [Finsupp.add_apply] at this
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      omega
    · simp
  · intro k hk
    simp only [Fintype.mem_piFinset, Finset.mem_range] at hk
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hks : k s ≤ μ s := Nat.lt_succ_iff.1 (hk s)
    rw [Nat.add_sub_cancel' hks, Nat.choose_symm hks]
    ring

end Monomial

section Bound

/-- A value at a point of the closed unit polydisc, times `a`, is at most every bound of the
coefficients times `a`. -/
theorem valuation_mul_le_of_hasValueAt {z : σ → P} (hz : ∀ i, w (z i) ≤ 1)
    {g : MvPowerSeries σ P} {y : P} (h : HasValueAt w z g y) (a : P) {M : ℝ≥0}
    (hM : ∀ J, w a * w (coeff J g) ≤ M) : w a * w y ≤ M := by
  rw [← map_mul]
  refine ((hasValueAt_iff_hasValuedSum.1 h).mul_left a).valuation_le fun J => ?_
  rw [map_mul, map_mul, ← mul_assoc]
  calc w a * w (coeff J g) * w (pointMonomial z J) ≤ M * 1 :=
        mul_le_mul (hM J) (by simpa using valuation_pointMonomial_le hz J) zero_le zero_le
    _ = M := mul_one M

/-- A value at a point of the closed unit polydisc is at most every bound of the coefficients. -/
theorem valuation_le_of_hasValueAt {z : σ → P} (hz : ∀ i, w (z i) ≤ 1)
    {g : MvPowerSeries σ P} {y : P} (h : HasValueAt w z g y) {M : ℝ≥0}
    (hM : ∀ J, w (coeff J g) ≤ M) : w y ≤ M := by
  simpa using valuation_mul_le_of_hasValueAt hz h 1 fun J => by simpa using hM J

end Bound

section Wide

variable (w) in
/-- The series `f` is bounded on the polydisc of radius `|c|`: the series `f(c X)` is bounded on
the closed unit polydisc. -/
def IsWideBounded (c : P) (f : MvPowerSeries σ P) : Prop :=
  IsUnitBounded w (rescale (fun _ => c) f)

theorem isWideBounded_iff {c : P} {f : MvPowerSeries σ P} :
    IsWideBounded w c f ↔ ∃ M : ℝ≥0, ∀ u, w c ^ u.degree * w (coeff u f) ≤ M := by
  constructor
  · intro h
    obtain ⟨M, hM⟩ := IsUnitBounded.exists_le h
    exact ⟨M, fun u => by simpa only [coeff_rescale_const, map_mul, map_pow] using hM u⟩
  · rintro ⟨M, hM⟩
    exact isUnitBounded_of_le fun u => by
      simpa only [coeff_rescale_const, map_mul, map_pow] using hM u

variable (σ w) in
/-- The series bounded on the polydisc of radius `|c|`, a subring. -/
def wideBoundedSubring (c : P) : Subring (MvPowerSeries σ P) :=
  (unitBoundedSubring σ w).comap (rescale fun _ => c)

theorem mem_wideBoundedSubring {c : P} {f : MvPowerSeries σ P} :
    f ∈ wideBoundedSubring σ w c ↔ IsWideBounded w c f :=
  Iff.rfl

theorem isWideBounded_val {c : P} (f : wideBoundedSubring σ w c) : IsWideBounded w c f.1 :=
  mem_wideBoundedSubring.1 f.2

theorem isWideBounded_C (c a : P) : IsWideBounded w c (C a : MvPowerSeries σ P) := by
  classical
  refine isWideBounded_iff.2 ⟨w a, fun u => ?_⟩
  rw [coeff_C]
  split_ifs with h
  · rw [h, map_zero, pow_zero, one_mul]
  · rw [map_zero, mul_zero]
    exact zero_le

theorem isWideBounded_X (c : P) (i : σ) : IsWideBounded w c (X i : MvPowerSeries σ P) := by
  classical
  refine isWideBounded_iff.2 ⟨w c, fun u => ?_⟩
  rw [coeff_X]
  split_ifs with h
  · rw [h, map_one, mul_one, Finsupp.degree_single, pow_one]
  · rw [map_zero, mul_zero]
    exact zero_le

/-- For `|c| ≥ 1` the series bounded on the polydisc of radius `|c|` are bounded on the closed unit
polydisc. -/
theorem IsWideBounded.isUnitBounded {c : P} (hc : 1 ≤ w c) {f : MvPowerSeries σ P}
    (hf : IsWideBounded w c f) : IsUnitBounded w f := by
  obtain ⟨M, hM⟩ := isWideBounded_iff.1 hf
  exact isUnitBounded_of_le fun u => (le_mul_of_one_le_left zero_le (one_le_pow₀ hc)).trans (hM u)

theorem ne_zero_of_one_lt_valuation {c : P} (hc : 1 < w c) : c ≠ 0 := by
  rintro rfl
  simp at hc

theorem inOpenUnitPolydisc_inv_mul {c : P} (hc : 1 < w c) {z : σ → P}
    (hz : ∀ i, w (z i) ≤ 1) : InOpenUnitPolydisc w fun i => c⁻¹ * z i := fun i => by
  rw [map_mul, map_inv₀]
  calc (w c)⁻¹ * w (z i) ≤ (w c)⁻¹ * 1 := mul_le_mul_of_nonneg_left (hz i) zero_le
    _ < 1 := by rw [mul_one]; exact inv_lt_one_of_one_lt₀ hc

/-- Values of `f` at `z` are values of `f(c X)` at `c⁻¹ z`. -/
theorem hasValueAt_rescale_iff {c : P} (hc : c ≠ 0) {z : σ → P} {f : MvPowerSeries σ P}
    {y : P} :
    HasValueAt w (fun i => c⁻¹ * z i) (rescale (fun _ => c) f) y ↔ HasValueAt w z f y := by
  have h : (fun u => coeff u (rescale (fun _ => c) f) * pointMonomial (fun i => c⁻¹ * z i) u) =
      fun u => coeff u f * pointMonomial z u := funext fun u => by
    have hd : c ^ u.degree ≠ 0 := pow_ne_zero _ hc
    rw [coeff_rescale_const, pointMonomial_const_mul, inv_pow, mul_comm (c ^ u.degree) (coeff u f),
      mul_assoc, ← mul_assoc (c ^ u.degree), mul_inv_cancel₀ hd, one_mul]
  rw [hasValueAt_iff_hasValuedSum, hasValueAt_iff_hasValuedSum, h]

variable [Fintype σ]

/-- **Values exist.** For `|c| > 1`, over a spherically complete field, a series bounded on the
polydisc of radius `|c|` has a value at every point of the closed unit polydisc. -/
theorem IsWideBounded.exists_hasValueAt (hsc : IsSphericallyComplete w) {c : P} (hc : 1 < w c)
    {f : MvPowerSeries σ P} (hf : IsWideBounded w c f) {z : σ → P} (hz : ∀ i, w (z i) ≤ 1) :
    ∃ y, HasValueAt w z f y := by
  obtain ⟨y, hy⟩ := Polydisc.exists_hasValueAt hsc hf (inOpenUnitPolydisc_inv_mul hc hz)
  exact ⟨y, (hasValueAt_rescale_iff (ne_zero_of_one_lt_valuation hc)).1 hy⟩

theorem IsWideBounded.hasValueAt_valueAt (hsc : IsSphericallyComplete w) {c : P} (hc : 1 < w c)
    {f : MvPowerSeries σ P} (hf : IsWideBounded w c f) {z : σ → P} (hz : ∀ i, w (z i) ≤ 1) :
    HasValueAt w z f (valueAt w z f) := by
  obtain ⟨y, hy⟩ := hf.exists_hasValueAt hsc hc hz
  rwa [hy.valueAt_eq]

/-- Values at the points of the closed unit polydisc of series bounded on a polydisc of radius
`|c| > 1` are multiplicative. -/
theorem IsWideBounded.hasValueAt_mul (hsc : IsSphericallyComplete w) {c : P} (hc : 1 < w c)
    {f g : MvPowerSeries σ P} (hf : IsWideBounded w c f) (hg : IsWideBounded w c g)
    {z : σ → P} (hz : ∀ i, w (z i) ≤ 1) {y y' : P} (hfy : HasValueAt w z f y)
    (hgy : HasValueAt w z g y') : HasValueAt w z (f * g) (y * y') := by
  have hc0 := ne_zero_of_one_lt_valuation hc
  rw [← hasValueAt_rescale_iff hc0] at hfy hgy ⊢
  rw [map_mul]
  exact HasValueAt.mul hsc hf hg (inOpenUnitPolydisc_inv_mul hc hz) hfy hgy

/-- The divided derivatives of a series bounded on the polydisc of radius `|c| ≥ 1` are bounded on
it. -/
theorem isWideBounded_hasseDeriv {c : P} (hc : 1 ≤ w c) {f : MvPowerSeries σ P}
    (hf : IsWideBounded w c f) (I : σ →₀ ℕ) : IsWideBounded w c (hasseDeriv I f) := by
  obtain ⟨M, hM⟩ := isWideBounded_iff.1 hf
  refine isWideBounded_iff.2 ⟨M, fun J => (mul_le_mul (pow_le_pow_right₀ hc ?_)
    (valuation_coeff_hasseDeriv_le w I J f) zero_le zero_le).trans (hM (J + I))⟩
  rw [map_add]
  exact Nat.le_add_right _ _

/-- The values at a point `z` of the closed unit polydisc, a ring map on the series bounded on a
polydisc of radius `|c| > 1`. -/
def wideEval (hsc : IsSphericallyComplete w) {c : P} (hc : 1 < w c) (z : σ → P)
    (hz : ∀ i, w (z i) ≤ 1) : wideBoundedSubring σ w c →+* P where
  toFun f := valueAt w z f.1
  map_one' := by
    have h := (hasValueAt_C (w := w) z (1 : P)).valueAt_eq
    rw [map_one] at h
    exact h
  map_mul' f g := ((IsWideBounded.hasValueAt_mul hsc hc (isWideBounded_val f) (isWideBounded_val g)
    hz
    ((isWideBounded_val f).hasValueAt_valueAt hsc hc hz)
    ((isWideBounded_val g).hasValueAt_valueAt hsc hc hz))).valueAt_eq
  map_zero' := by
    have h := (hasValueAt_C (w := w) z (0 : P)).valueAt_eq
    rw [map_zero] at h
    exact h
  map_add' f g := (((isWideBounded_val f).hasValueAt_valueAt hsc hc hz).add
    ((isWideBounded_val g).hasValueAt_valueAt hsc hc hz)).valueAt_eq

theorem wideEval_apply (hsc : IsSphericallyComplete w) {c : P} (hc : 1 < w c) (z : σ → P)
    (hz : ∀ i, w (z i) ≤ 1) (f : wideBoundedSubring σ w c) :
    wideEval hsc hc z hz f = valueAt w z f.1 :=
  rfl

omit [Fintype σ] in
theorem map_subring_subtype_injective {R : Type*} [CommRing R] (S : Subring R) :
    Function.Injective (MvPowerSeries.map (σ := σ) S.subtype) := by
  intro F G h
  refine MvPowerSeries.ext fun I => ?_
  exact Subtype.ext (by simpa only [coeff_map, Subring.coe_subtype] using congrArg (coeff I) h)

/-- The underlying function of `Singularity.Hull.wideHasse`. -/
def wideHasseFun {c : P} (hc : 1 ≤ w c) (f : wideBoundedSubring σ w c) :
    MvPowerSeries σ (wideBoundedSubring σ w c) :=
  fun I => ⟨hasseDeriv I f.1,
    mem_wideBoundedSubring.2 (isWideBounded_hasseDeriv hc (isWideBounded_val f) I)⟩

theorem map_subtype_wideHasseFun {c : P} (hc : 1 ≤ w c) (f : wideBoundedSubring σ w c) :
    MvPowerSeries.map (wideBoundedSubring σ w c).subtype (wideHasseFun hc f) =
      hasseRingHom f.1 := by
  ext I
  rw [coeff_map]
  rfl

/-- The ring map `f ↦ ∑_I D^(I) f Y^I` on the series bounded on the polydisc of radius `|c| ≥ 1`. -/
def wideHasse {c : P} (hc : 1 ≤ w c) :
    wideBoundedSubring σ w c →+* MvPowerSeries σ (wideBoundedSubring σ w c) where
  toFun := wideHasseFun hc
  map_one' := map_subring_subtype_injective _ <| by
    simp only [map_subtype_wideHasseFun, Subring.coe_one, map_one]
  map_mul' f g := map_subring_subtype_injective _ <| by
    simp only [map_subtype_wideHasseFun, Subring.coe_mul, map_mul]
  map_zero' := map_subring_subtype_injective _ <| by
    simp only [map_subtype_wideHasseFun, Subring.coe_zero, map_zero]
  map_add' f g := map_subring_subtype_injective _ <| by
    simp only [map_subtype_wideHasseFun, Subring.coe_add, map_add]

variable (hsc : IsSphericallyComplete w) {c : P} (hc : 1 < w c) (z u : σ → P)
  (hz : ∀ i, w (z i) ≤ 1) (hu : ∀ i, w (u i) ≤ 1)

/-- The underlying map of `Singularity.Hull.affineChange`, with values in all series. -/
def affineChangeAux : wideBoundedSubring σ w c →+* MvPowerSeries σ P :=
  (rescale u).comp ((MvPowerSeries.map (wideEval hsc hc z hz)).comp (wideHasse hc.le))

theorem coeff_affineChangeAux (f : wideBoundedSubring σ w c) (ν : σ →₀ ℕ) :
    coeff ν (affineChangeAux hsc hc z u hz f) =
      pointMonomial u ν * valueAt w z (hasseDeriv ν f.1) := by
  rw [affineChangeAux, RingHom.comp_apply, RingHom.comp_apply, coeff_rescale, coeff_map]
  rfl

include hu in
theorem isWideBounded_affineChangeAux (f : wideBoundedSubring σ w c) :
    IsWideBounded w c (affineChangeAux hsc hc z u hz f) := by
  obtain ⟨M, hM⟩ := isWideBounded_iff.1 (isWideBounded_val f)
  refine isWideBounded_iff.2 ⟨M, fun ν => ?_⟩
  rw [coeff_affineChangeAux, map_mul, mul_left_comm]
  have hu' : w (pointMonomial u ν) ≤ 1 := by simpa using valuation_pointMonomial_le hu ν
  have hD := (isWideBounded_hasseDeriv hc.le (isWideBounded_val f) ν).hasValueAt_valueAt hsc hc hz
  have h2 : w c ^ ν.degree * w (valueAt w z (hasseDeriv ν f.1)) ≤ M := by
    rw [← map_pow]
    refine valuation_mul_le_of_hasValueAt hz hD _ fun J => ?_
    rw [map_pow]
    calc w c ^ ν.degree * w (coeff J (hasseDeriv ν f.1)) ≤
          w c ^ (J + ν).degree * w (coeff (J + ν) f.1) :=
          mul_le_mul (pow_le_pow_right₀ hc.le (by rw [map_add]; exact Nat.le_add_left _ _))
            (valuation_coeff_hasseDeriv_le w ν J f.1) zero_le zero_le
      _ ≤ M := hM _
  calc w (pointMonomial u ν) * (w c ^ ν.degree * w (valueAt w z (hasseDeriv ν f.1))) ≤ 1 * M :=
        mul_le_mul hu' h2 zero_le zero_le
    _ = M := one_mul M

/-- The substitution `f ↦ f(z + u X)` on the series bounded on the polydisc of radius `|c| > 1`, for
a point `z` of the closed unit polydisc and scalars `|u_i| ≤ 1`. The coefficient of `X^ν` is
`u^ν D^(ν) f (z)`. -/
def affineChange : wideBoundedSubring σ w c →+* wideBoundedSubring σ w c :=
  (affineChangeAux hsc hc z u hz).codRestrict _ fun f =>
    mem_wideBoundedSubring.2 (isWideBounded_affineChangeAux hsc hc z u hz hu f)

theorem coeff_affineChange (f : wideBoundedSubring σ w c) (ν : σ →₀ ℕ) :
    coeff ν (affineChange hsc hc z u hz hu f).1 =
      pointMonomial u ν * valueAt w z (hasseDeriv ν f.1) :=
  coeff_affineChangeAux hsc hc z u hz f ν

theorem affineChange_C (a : P) :
    (affineChange hsc hc z u hz hu ⟨C a, mem_wideBoundedSubring.2 (isWideBounded_C c a)⟩).1 =
      C a := by
  classical
  ext ν
  rw [coeff_affineChange, coeff_C]
  split_ifs with h
  · rw [h, hasseDeriv_zero, valueAt_C, pointMonomial_zero, one_mul]
  · have h0 : hasseDeriv ν (C a : MvPowerSeries σ P) = C 0 := by
      ext J
      simp [coeff_hasseDeriv, coeff_C, h]
    rw [h0, valueAt_C, mul_zero]

theorem affineChange_X [DecidableEq σ] (i : σ) :
    (affineChange hsc hc z u hz hu ⟨X i, mem_wideBoundedSubring.2 (isWideBounded_X c i)⟩).1 =
      C (z i) + C (u i) * X i := by
  set x : wideBoundedSubring σ w c := ⟨X i, mem_wideBoundedSubring.2 (isWideBounded_X c i)⟩
  have hH : wideHasse hc.le x = C x + X i := by
    refine map_subring_subtype_injective _ ?_
    rw [map_add, map_C, map_X]
    exact (map_subtype_wideHasseFun hc.le _).trans (hasseRingHom_X i)
  change rescale u (MvPowerSeries.map (wideEval hsc hc z hz)
    (wideHasse hc.le x)) = _
  rw [hH, map_add, map_C, map_X, wideEval_apply]
  change rescale u (C (valueAt w z (X i)) + X i) = _
  rw [(hasValueAt_X z i).valueAt_eq, map_add, rescale_C_eq, rescale_X_eq]

/-- The constant term of `f(z + u X)` is the value of `f` at `z`. -/
theorem hasValueAt_constantCoeff_affineChange (f : wideBoundedSubring σ w c) :
    HasValueAt w z f.1 (constantCoeff (affineChange hsc hc z u hz hu f).1) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_affineChange, hasseDeriv_zero,
    pointMonomial_zero, one_mul]
  exact (isWideBounded_val f).hasValueAt_valueAt hsc hc hz

/-- A bound `B` on the nonconstant coefficients of `f` bounds the nonconstant coefficients of
`f(z + u X)`. -/
theorem valuation_coeff_affineChange_le (f : wideBoundedSubring σ w c) {B : ℝ≥0}
    (hB : ∀ μ, μ ≠ 0 → w (coeff μ f.1) ≤ B) (ν : σ →₀ ℕ) (hν : ν ≠ 0) :
    w (coeff ν (affineChange hsc hc z u hz hu f).1) ≤ B := by
  rw [coeff_affineChange, map_mul]
  have hD := (isWideBounded_hasseDeriv hc.le (isWideBounded_val f) ν).hasValueAt_valueAt hsc hc hz
  have h1 : w (valueAt w z (hasseDeriv ν f.1)) ≤ B := valuation_le_of_hasValueAt hz hD fun J =>
    (valuation_coeff_hasseDeriv_le w ν J f.1).trans
      (hB _ fun h => hν (Finsupp.ext fun s => by
        have := congrArg (fun q => q s) h
        simp only [Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply] at this ⊢
        omega))
  calc w (pointMonomial u ν) * w (valueAt w z (hasseDeriv ν f.1)) ≤ 1 * B :=
        mul_le_mul (by simpa using valuation_pointMonomial_le hu ν) h1 zero_le zero_le
    _ = B := one_mul B

/-- The value of `f(z + u X)` at a point `x` of the closed unit polydisc is the value of `f` at
`z + u x`. -/
theorem hasValueAt_affineChange (f : wideBoundedSubring σ w c) {x : σ → P}
    (hx : ∀ i, w (x i) ≤ 1) :
    HasValueAt w x (affineChange hsc hc z u hz hu f).1
      (valueAt w (fun i => z i + u i * x i) f.1) := by
  classical
  obtain ⟨M, hM⟩ := isWideBounded_iff.1 (isWideBounded_val f)
  set y : σ → P := fun i => u i * x i with hy
  set G : (σ →₀ ℕ) × (σ →₀ ℕ) → P := fun p =>
    coeff p.2 (hasseDeriv p.1 f.1) * pointMonomial z p.2 * pointMonomial y p.1 with hG
  have hc0 : 0 < w c := zero_lt_one.trans hc
  have hyle : ∀ i, w (y i) ≤ 1 := fun i => by
    rw [hy, map_mul]
    exact mul_le_one' (hu i) (hx i)
  have hGle : ∀ p, w (G p) ≤ w (coeff (p.2 + p.1) f.1) := fun p => by
    rw [hG, map_mul, map_mul]
    calc w (coeff p.2 (hasseDeriv p.1 f.1)) * w (pointMonomial z p.2) * w (pointMonomial y p.1) ≤
          w (coeff (p.2 + p.1) f.1) * 1 * 1 :=
          mul_le_mul (mul_le_mul (valuation_coeff_hasseDeriv_le w _ _ _)
            (by simpa using valuation_pointMonomial_le hz p.2) zero_le zero_le)
            (by simpa using valuation_pointMonomial_le hyle p.1) zero_le zero_le
      _ = w (coeff (p.2 + p.1) f.1) := by rw [mul_one, mul_one]
  have hG0 : TendsToZero w G := by
    refine tendsToZero_of_le_pow (fun p => p.1.degree + p.2.degree) (fun N => ?_)
      (inv_lt_one_of_one_lt₀ hc) (C := M) fun p => ?_
    · exact ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset
        fun p hp => ⟨(Nat.le_add_right _ _).trans hp, (Nat.le_add_left _ _).trans hp⟩
    · refine (hGle p).trans ?_
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hc0 _)]
      calc w (coeff (p.2 + p.1) f.1) * w c ^ (p.1.degree + p.2.degree) =
            w c ^ (p.2 + p.1).degree * w (coeff (p.2 + p.1) f.1) := by
            rw [map_add]
            ring
        _ ≤ M := hM _
  obtain ⟨S, hS⟩ := hG0.exists_hasValuedSum hsc
  have h1 : HasValueAt w (fun i => z i + y i) f.1 S := by
    refine hasValueAt_iff_hasValuedSum.2 (hS.fibres hG0 (fun p => p.1 + p.2) fun μ => ?_)
    have := hasValuedSum_of_support_subset (w := w)
      (g := fun p => if p.1 + p.2 = μ then G p else 0) (antidiagonal μ) fun p hp =>
        ite_eq_right (by rwa [Finset.HasAntidiagonal.mem_antidiagonal] at hp)
    convert this using 1
    rw [← sum_antidiagonal_pointMonomial z y μ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp1 : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    simp only [ite_eq_left hp1]
    have hp' : p.2 + p.1 = μ := by rw [add_comm]; exact hp1
    simp only [hG, coeff_hasseDeriv, hp']
    ring
  have h2 : HasValueAt w x (affineChange hsc hc z u hz hu f).1 S := by
    have hD : ∀ ν, HasValueAt w z (hasseDeriv ν f.1) (valueAt w z (hasseDeriv ν f.1)) := fun ν =>
      (isWideBounded_hasseDeriv hc.le (isWideBounded_val f) ν).hasValueAt_valueAt hsc hc hz
    refine hasValueAt_iff_hasValuedSum.2 ((hS.prod_fst hG0 fun ν =>
      (hasValueAt_iff_hasValuedSum.1 (hD ν)).mul_right (pointMonomial y ν)).congr fun ν => ?_)
    rw [coeff_affineChange, hy, pointMonomial_mul]
    ring
  convert h2 using 1
  exact h1.valueAt_eq

/-- **Values of an affine change.** At a point `x` of the closed unit polydisc, `f(z + u X)` has the
value `y` if and only if `f` has the value `y` at `z + u x`. -/
theorem hasValueAt_affineChange_iff (f : wideBoundedSubring σ w c) {x : σ → P}
    (hx : ∀ i, w (x i) ≤ 1) {y : P} :
    HasValueAt w x (affineChange hsc hc z u hz hu f).1 y ↔
      HasValueAt w (fun i => z i + u i * x i) f.1 y := by
  have h := hasValueAt_affineChange hsc hc z u hz hu f hx
  have hzx : ∀ i, w (z i + u i * x i) ≤ 1 := fun i =>
    (w.map_add _ _).trans (max_le (hz i) (by rw [map_mul]; exact mul_le_one' (hu i) (hx i)))
  have h' := (isWideBounded_val f).hasValueAt_valueAt hsc hc hzx
  constructor
  · intro hy
    rw [← h.unique hy]
    exact h'
  · intro hy
    rwa [hy.valueAt_eq] at h

/-- **Sup norms of an affine change.** Over a large valued field, for scalars `|u_i| = 1` the
substitution `f ↦ f(z + u X)` keeps the sup norm on the closed unit polydisc. -/
theorem unitNorm_affineChange {k : Type*} [Field k] [Algebra k P] (hP : IsLargeValuedField k w)
    (hu1 : ∀ i, w (u i) = 1) (f : wideBoundedSubring σ w c) :
    unitNorm w (affineChange hsc hc z u hz hu f).1 = unitNorm w f.1 := by
  have hf := (isWideBounded_val f).isUnitBounded hc.le
  have hA := (isWideBounded_val (affineChange hsc hc z u hz hu f)).isUnitBounded hc.le
  have hu0 : ∀ i, u i ≠ 0 := fun i h => by simpa [h] using hu1 i
  refine le_antisymm (unitNorm_le_of_forall_hasValueAt hP hA fun x hx y hy => ?_)
    (unitNorm_le_of_forall_hasValueAt hP hf fun x hx y hy => ?_)
  · have hx1 : ∀ i, w (x i) ≤ 1 := fun i => (hx i).le
    have hzx : ∀ i, w (z i + u i * x i) ≤ 1 := fun i =>
      (w.map_add _ _).trans (max_le (hz i) (by rw [map_mul]; exact mul_le_one' (hu i) (hx1 i)))
    exact HasValueAt.valuation_le_unitNorm hf hzx
      ((hasValueAt_affineChange_iff hsc hc z u hz hu f hx1).1 hy)
  · have hx' : ∀ i, w ((u i)⁻¹ * (x i - z i)) ≤ 1 := fun i => by
      rw [map_mul, map_inv₀, hu1, inv_one, one_mul]
      exact (w.map_sub _ _).trans (max_le (hx i).le (hz i))
    have hpt : (fun i => z i + u i * ((u i)⁻¹ * (x i - z i))) = x := funext fun i => by
      rw [← mul_assoc, mul_inv_cancel₀ (hu0 i), one_mul, add_sub_cancel]
    have hy' : HasValueAt w (fun i => (u i)⁻¹ * (x i - z i))
        (affineChange hsc hc z u hz hu f).1 y :=
      (hasValueAt_affineChange_iff hsc hc z u hz hu f hx').2 (by rw [hpt]; exact hy)
    exact HasValueAt.valuation_le_unitNorm hA hx' hy'

end Wide

end Hull

end Singularity

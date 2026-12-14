/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation
import Singularity.Flows.Proof.Large.Defs
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The sup norm is a sup of values

This file is part F26-9b of item F26 of the plan for Statement F (issue #1434). Over a large
valued field (`Singularity.IsLargeValuedField`), the sup norm on the closed unit polydisc of a
bounded series in finitely many variables is the supremum of the absolute values of its values at
the points of the open unit polydisc. The step `TaylorDataProjectionSurjective` of item F26 uses
this to compare the sup norms of `g` and of `g` composed with the base series.

## Main results

* `Singularity.IsLargeValuedField.infinite_residueField`: the residue field of a large valued
  field is infinite.
* `Singularity.Polydisc.exists_valuation_eq_one`: a polynomial with integral coefficients, one of
  absolute value `1`, has absolute value `1` at some point with coordinates of absolute value `1`.
* `Singularity.Polydisc.exists_lt_valuation_hasValueAt`: below the sup norm of a bounded series
  there is a value at a point of the open unit polydisc.
* `Singularity.Polydisc.unitNorm_le_of_forall_hasValueAt`: the sup norm is at most every bound of
  the values on the open unit polydisc.
* `Singularity.Polydisc.eq_zero_of_forall_hasValueAt`: a bounded series with the value `0` at every
  point of the open unit polydisc is `0`.

## Proof

The elements of the uncountable set of a large valued field have absolute value `1`, and so do
their differences, so their residues are distinct and the residue field is infinite. A nonzero
polynomial over an infinite field times the product of the variables does not vanish at some
point, and lifting this point gives the unit point for a polynomial with integral coefficients.

Below the sup norm `‖f‖` lies `|a_u|` for some exponent `u`, and then `|a_u| r^|u|` for some
radius `r < 1` of an element `π`. Only finitely many terms `|a_v| r^|v|` are at least half of
it, so their maximum `m` is the maximum of all of them, attained on a finite set `U`. A unit point
`x` for the polynomial `∑_{v ∈ U} a_v π^|v| X^v` scaled to integral coefficients gives the point
`z = π x`, where the terms over `U` sum to absolute value `m` and the other terms are smaller, so
the value of `f` at `z` has absolute value `m`.
-/

open MvPowerSeries NNReal IsLocalRing

noncomputable section

namespace Singularity

namespace IsLargeValuedField

variable {k P : Type*} [Field k] [Field P] [Algebra k P] {v : Valuation P ℝ≥0}

/-- The residue field of a large valued field is infinite. -/
theorem infinite_residueField (h : IsLargeValuedField k v) :
    Infinite (ResidueField v.valuationSubring) := by
  obtain ⟨S, hS, hG⟩ := h.exists_uncountable
  have hX : ∀ s : S, v s = 1 := fun s => by
    have := hG (MvPolynomial.X s) (MvPolynomial.X_ne_zero s)
    rwa [MvPolynomial.aeval_X] at this
  have hsub : ∀ s s' : S, s ≠ s' → v ((s : P) - s') = 1 := fun s s' hss' => by
    have := hG (MvPolynomial.X s - MvPolynomial.X s')
      (sub_ne_zero.2 fun e => hss' (MvPolynomial.X_injective e))
    rwa [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_X] at this
  let f : S → ResidueField v.valuationSubring := fun s =>
    residue v.valuationSubring ⟨s, (v.mem_valuationSubring_iff _).2 (hX s).le⟩
  have hf : Function.Injective f := fun s s' e => by
    by_contra hss'
    have h0 : residue v.valuationSubring
        (⟨s, (v.mem_valuationSubring_iff _).2 (hX s).le⟩ -
          ⟨s', (v.mem_valuationSubring_iff _).2 (hX s').le⟩) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact e
    rw [Polydisc.residue_eq_zero_iff_valuation_lt_one] at h0
    change v ((s : P) - s') < 1 at h0
    rw [hsub s s' hss'] at h0
    exact lt_irrefl _ h0
  have : Infinite S := Set.infinite_coe_iff.2 fun hfin => hS hfin.countable
  exact Infinite.of_injective f hf

end IsLargeValuedField

namespace Polydisc

variable {k P σ : Type*} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0}

/-- The monomial values at a point with coordinates of absolute value `r` have absolute value
`r^|u|`. -/
theorem valuation_pointMonomial_eq {z : σ → P} {r : ℝ≥0} (hz : ∀ i, w (z i) = r)
    (u : σ →₀ ℕ) : w (pointMonomial z u) = r ^ u.degree := by
  rw [pointMonomial, Finsupp.prod, map_prod, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, hz i]

/-- The monomial values at `π x` are `π^|u|` times those at `x`. -/
theorem pointMonomial_const_mul (π : P) (x : σ → P) (u : σ →₀ ℕ) :
    pointMonomial (fun i => π * x i) u = π ^ u.degree * pointMonomial x u := by
  rw [pointMonomial, pointMonomial, Finsupp.prod, Finsupp.prod, Finsupp.degree_apply,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => mul_pow _ _ _

/-- **Unit points.** Over a large valued field, a polynomial `∑_{u ∈ U} b_u X^u` with integral
coefficients, one of them of absolute value `1`, has absolute value `1` at some point with
coordinates of absolute value `1`. -/
theorem exists_valuation_eq_one [Fintype σ] (hP : IsLargeValuedField k w)
    (U : Finset (σ →₀ ℕ)) (b : (σ →₀ ℕ) → P) (hb : ∀ u ∈ U, w (b u) ≤ 1) {u₁ : σ →₀ ℕ}
    (hu₁ : u₁ ∈ U) (hb₁ : w (b u₁) = 1) :
    ∃ x : σ → P, (∀ i, w (x i) = 1) ∧ w (∑ u ∈ U, b u * pointMonomial x u) = 1 := by
  classical
  have := hP.infinite_residueField
  set O := w.valuationSubring
  let bO : (σ →₀ ℕ) → O := fun u =>
    if h : u ∈ U then ⟨b u, (w.mem_valuationSubring_iff _).2 (hb u h)⟩ else 0
  have hbO : ∀ u ∈ U, (bO u : P) = b u := fun u hu => by simp [bO, hu]
  let Q : MvPolynomial σ (ResidueField O) :=
    ∑ u ∈ U, MvPolynomial.monomial u (residue O (bO u))
  have hQ : Q ≠ 0 := by
    intro h0
    have := congrArg (fun p : MvPolynomial σ (ResidueField O) => p.coeff u₁) h0
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      hu₁, ↓reduceIte] at this
    change residue O (bO u₁) = 0 at this
    rw [residue_eq_zero_iff_valuation_lt_one, hbO u₁ hu₁, hb₁] at this
    exact lt_irrefl _ this
  have hR : Q * ∏ i, MvPolynomial.X i ≠ 0 :=
    mul_ne_zero hQ (Finset.prod_ne_zero_iff.2 fun i _ => MvPolynomial.X_ne_zero i)
  obtain ⟨xb, hxb⟩ : ∃ xb : σ → ResidueField O,
      MvPolynomial.eval xb (Q * ∏ i, MvPolynomial.X i) ≠ 0 := by
    by_contra hall
    refine hR (MvPolynomial.funext fun xb => ?_)
    rw [map_zero]
    by_contra hne
    exact hall ⟨xb, hne⟩
  rw [map_mul, map_prod] at hxb
  simp only [MvPolynomial.eval_X] at hxb
  have hQx : MvPolynomial.eval xb Q ≠ 0 := left_ne_zero_of_mul hxb
  have hxi : ∀ i, xb i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hxb) i
    (Finset.mem_univ i)
  choose xO hxO using fun i => residue_surjective (R := O) (xb i)
  have hunit : ∀ r : O, residue O r ≠ 0 → w r = 1 := fun r hr =>
    le_antisymm ((w.mem_valuationSubring_iff _).1 r.2)
      (not_lt.1 fun hlt => hr ((residue_eq_zero_iff_valuation_lt_one r).2 hlt))
  refine ⟨fun i => xO i, fun i => hunit _ (by rw [hxO]; exact hxi i), ?_⟩
  let sO : O := ∑ u ∈ U, bO u * u.prod fun i e => xO i ^ e
  have hs : (sO : P) = ∑ u ∈ U, b u * pointMonomial (fun i => (xO i : P)) u := by
    simp only [sO, ← O.subtype_apply, map_sum, map_mul, map_finsuppProd, map_pow]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [O.subtype_apply, hbO u hu]
    rfl
  have hres : residue O sO = MvPolynomial.eval xb Q := by
    simp only [sO, Q, map_sum, map_mul, map_finsuppProd, map_pow, MvPolynomial.eval_monomial,
      hxO]
  rw [← hs]
  exact hunit sO (by rw [hres]; exact hQx)

/-- There is a radius below `1` whose `d`-th power is above a given `q < 1`. -/
theorem exists_lt_pow_of_lt_one {q : ℝ} (hq : q < 1) (d : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ q < r ^ d := by
  have h1 : Filter.Tendsto (fun r : ℝ => r ^ d) (nhdsWithin 1 (Set.Iio 1)) (nhds 1) := by
    have := ((continuous_pow d).tendsto (1 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa only [one_pow] using this
  obtain ⟨r, hr1, hr2⟩ :=
    ((h1.eventually (lt_mem_nhds hq)).and (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact ⟨r, hr2.1, hr2.2, hr1⟩

/-- **Sup norms are sups of values.** Over a large valued field, below the sup norm of a bounded
series in finitely many variables there is the absolute value of a value of the series at a point
of the open unit polydisc. -/
theorem exists_lt_valuation_hasValueAt [Fintype σ] (hP : IsLargeValuedField k w)
    {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) {M : ℝ} (hM : M < unitNorm w f) :
    ∃ z : σ → P, InOpenUnitPolydisc w z ∧ ∃ y, HasValueAt w z f y ∧ M < w y := by
  classical
  have hsc := hP.isSphericallyComplete
  rcases lt_or_ge M 0 with hM0 | hM0
  · have hz : InOpenUnitPolydisc w (0 : σ → P) := fun i => by simp
    obtain ⟨y, hy⟩ := exists_hasValueAt hsc hf hz
    exact ⟨0, hz, y, hy, hM0.trans_le (w y).2⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, M < w (coeff u₀ f) := by
    by_contra hall
    exact absurd (unitNorm_le_of_forall_le hM0 fun u => not_lt.1 fun h => hall ⟨u, h⟩)
      (not_le.2 hM)
  set A := w (coeff u₀ f)
  have hA : (0 : ℝ) < A := hM0.trans_lt hu₀
  obtain ⟨r, hr0, hr1, hrM⟩ := exists_lt_pow_of_lt_one ((div_lt_one hA).2 hu₀) u₀.degree
  obtain ⟨π, hπ⟩ := hP.surjective ⟨r, hr0.le⟩
  have hπr : (w π : ℝ) = r := by rw [hπ]; rfl
  have hπ1 : w π < 1 := by rw [← NNReal.coe_lt_coe, hπr]; exact_mod_cast hr1
  let t : (σ →₀ ℕ) → ℝ≥0 := fun u => w (coeff u f) * w π ^ u.degree
  have hterm : ∀ x : σ → P, (∀ i, w (x i) = 1) → ∀ u,
      w (coeff u f * pointMonomial (fun i => π * x i) u) = t u := fun x hx u => by
    rw [map_mul, valuation_pointMonomial_eq (r := w π) fun i => by rw [map_mul, hx i, mul_one]]
  have hc : M < (t u₀ : ℝ) := by
    calc M = A * (M / A) := by rw [mul_div_cancel₀ _ hA.ne']
      _ < A * r ^ u₀.degree := mul_lt_mul_of_pos_left hrM hA
      _ = t u₀ := by simp only [t, NNReal.coe_mul, NNReal.coe_pow, hπr, A]
  have hc0 : 0 < t u₀ := by exact_mod_cast hM0.trans_lt hc
  have hz₀ : InOpenUnitPolydisc w (fun i : σ => π * 1) := fun i => by simpa using hπ1
  have hfin : {u | t u₀ / 2 ≤ t u}.Finite := by
    have := tendsToZero_terms hf hz₀ (t u₀ / 2) (half_pos hc0)
    simpa only [hterm (fun _ => 1) (fun _ => map_one w)] using this
  set F := hfin.toFinset
  have hF : ∀ u, u ∈ F ↔ t u₀ / 2 ≤ t u := fun u => by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hu₀F : u₀ ∈ F := (hF u₀).2 (NNReal.half_le_self _)
  obtain ⟨u₁, hu₁F, hmax⟩ := F.exists_max_image t ⟨u₀, hu₀F⟩
  set m := t u₁
  have hm : t u₀ ≤ m := hmax u₀ hu₀F
  have hm0 : 0 < m := hc0.trans_le hm
  set U := F.filter fun u => t u = m
  have hu₁U : u₁ ∈ U := Finset.mem_filter.2 ⟨hu₁F, rfl⟩
  set C := max (t u₀ / 2) ((F.filter fun u => t u < m).sup t)
  have hCm : C < m := max_lt ((half_lt_self hc0).trans_le hm)
    ((Finset.sup_lt_iff hm0).2 fun u hu => (Finset.mem_filter.1 hu).2)
  have hCt : ∀ u ∉ U, t u ≤ C := fun u hu => by
    by_cases huF : u ∈ F
    · have hlt : t u < m := lt_of_le_of_ne (hmax u huF) fun e =>
        hu (Finset.mem_filter.2 ⟨huF, e⟩)
      exact le_max_of_le_right (Finset.le_sup (f := t) (Finset.mem_filter.2 ⟨huF, hlt⟩))
    · exact le_max_of_le_left (not_le.1 fun h => huF ((hF u).2 h)).le
  set c₁ := coeff u₁ f * π ^ u₁.degree
  have hc₁ : w c₁ = m := by rw [map_mul, map_pow]
  have hc₁0 : c₁ ≠ 0 := (Valuation.ne_zero_iff w).1 (by rw [hc₁]; exact hm0.ne')
  let b : (σ →₀ ℕ) → P := fun u => coeff u f * π ^ u.degree / c₁
  have hbU : ∀ u ∈ U, w (b u) = 1 := fun u hu => by
    simp only [b, map_div₀, map_mul, map_pow, hc₁]
    rw [show w (coeff u f) * w π ^ u.degree = t u from rfl, (Finset.mem_filter.1 hu).2,
      div_self hm0.ne']
  obtain ⟨x, hx, hxU⟩ := exists_valuation_eq_one hP U b (fun u hu => (hbU u hu).le) hu₁U
    (hbU u₁ hu₁U)
  set z : σ → P := fun i => π * x i
  have hz : InOpenUnitPolydisc w z := fun i => by
    simp only [z, map_mul, hx i, mul_one]
    exact hπ1
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc hf hz
  refine ⟨z, hz, y, hy, ?_⟩
  set s := ∑ u ∈ U, coeff u f * pointMonomial z u
  have hs : s = c₁ * ∑ u ∈ U, b u * pointMonomial x u := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [z, b, pointMonomial_const_mul]
    field_simp
  have hws : w s = m := by rw [hs, map_mul, hc₁, hxU, mul_one]
  have hrest : w (y - s) < w s := by
    rw [hws]
    refine lt_of_le_of_lt ((hasValueAt_iff_hasValuedSum.1 hy).valuation_sub_sum_le U
      fun u hu => ?_) hCm
    rw [hterm x hx u]
    exact hCt u hu
  have hwy : w y = m := by
    rw [show y = s + (y - s) by ring, Valuation.map_add_eq_of_lt_left w hrest, hws]
  rw [hwy]
  exact hc.trans_le (NNReal.coe_le_coe.2 hm)

/-- **Sup norms from values.** Over a large valued field, the sup norm of a bounded series in
finitely many variables is at most every bound of the absolute values of its values at the points
of the open unit polydisc. -/
theorem unitNorm_le_of_forall_hasValueAt [Fintype σ] (hP : IsLargeValuedField k w)
    {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) {N : ℝ}
    (hN : ∀ z, InOpenUnitPolydisc w z → ∀ y, HasValueAt w z f y → (w y : ℝ) ≤ N) :
    unitNorm w f ≤ N := by
  by_contra hlt
  obtain ⟨z, hz, y, hy, hNy⟩ := exists_lt_valuation_hasValueAt hP hf (not_le.1 hlt)
  exact absurd (hN z hz y hy) (not_le.2 hNy)

/-- **Series vanishing on the open unit polydisc.** Over a large valued field, a bounded series in
finitely many variables with the value `0` at every point of the open unit polydisc is `0`. -/
theorem eq_zero_of_forall_hasValueAt [Fintype σ] (hP : IsLargeValuedField k w)
    {f : MvPowerSeries σ P} (hf : IsUnitBounded w f)
    (h0 : ∀ z, InOpenUnitPolydisc w z → HasValueAt w z f 0) : f = 0 := by
  have hN : unitNorm w f ≤ 0 := unitNorm_le_of_forall_hasValueAt hP hf fun z hz y hy => by
    rw [← (h0 z hz).unique hy, map_zero, NNReal.coe_zero]
  ext u
  rw [map_zero, ← Valuation.zero_iff w]
  exact le_antisymm (by exact_mod_cast (hf.valuation_coeff_le u).trans hN) zero_le

end Polydisc

end Singularity

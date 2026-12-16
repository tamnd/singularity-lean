/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Evaluation

/-!
# Values of null series on the closed unit polydisc

This file is part of item F20b of the plan for Statement F (issue #1434). A null series is a power
series over a valued field `P` whose coefficients tend to `0`. Over a spherically complete field
such a series has a value at every point of the closed unit polydisc, and these values are
multiplicative. The file `Level/HullPoints.lean` uses this to evaluate the expansion of a polydisc
hull at a point of a big extension.

## Main results

* `Singularity.Polydisc.exists_hasValueAt_of_tendsToZero`: a series whose coefficients tend to `0`
  has a value at every point of the closed unit polydisc of a spherically complete field.
* `Singularity.Polydisc.HasValueAt.mul_of_tendsToZero`: for such series the value of a product at
  a point of the closed unit polydisc is the product of the values.
* `Singularity.Polydisc.TendsToZero.exists_lt_forall_le`: a family tending to `0` whose terms off
  one index are below `c > 0` is bounded off that index by some `c' < c`.

## The argument

The coefficients `a_u` tend to `0` and `|z^u| ≤ 1`, so the terms `a_u z^u` tend to `0` and have a
sum in the spherically complete field. For products, the double family `(a_u z^u)(b_v z^v)` tends
to `0` as well, since both coefficient families are bounded, and summing it first over `v` and
then along the antidiagonals `u + v = const` gives the product rule.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity

namespace Polydisc

section Closed

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- The coefficients of a series that is restricted on the closed unit polydisc tend to `0`. -/
theorem IsUnitRestricted.tendsToZero_coeff {f : MvPowerSeries σ P} (hf : IsUnitRestricted w f) :
    TendsToZero w fun u => coeff u f := fun ε hε =>
  (hf ε (by exact_mod_cast hε)).subset fun u hu => by
    have hu : ε ≤ w (coeff u f) := hu
    show (ε : ℝ) ≤ gaussTerm _ 1 f u
    rw [gaussTerm_one]
    exact_mod_cast hu

/-- Coefficients tending to `0` still tend to `0` after an isometric embedding of the field. -/
theorem TendsToZero.coeff_map {Q : Type*} [Field Q] {w' : Valuation Q ℝ≥0} (φ : P →+* Q)
    (hφ : ∀ x, w' (φ x) = w x) {f : MvPowerSeries σ P} (hf : TendsToZero w fun u => coeff u f) :
    TendsToZero w' fun u => coeff u (MvPowerSeries.map φ f) := fun ε hε =>
  (hf ε hε).subset fun u hu => by
    have hu : ε ≤ w' (coeff u (MvPowerSeries.map φ f)) := hu
    rw [MvPowerSeries.coeff_map, hφ] at hu
    exact hu

/-- A family tending to `0` is bounded by a positive constant. -/
theorem TendsToZero.exists_le {ι : Type*} {g : ι → P} (hg : TendsToZero w g) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ i, w (g i) ≤ C := by
  classical
  let S := (hg 1 one_pos).toFinset
  refine ⟨max 1 (S.sup fun i => w (g i)), lt_of_lt_of_le one_pos (le_max_left _ _), fun i => ?_⟩
  by_cases hi : i ∈ S
  · exact le_max_of_le_right (Finset.le_sup (f := fun i => w (g i)) hi)
  · refine le_max_of_le_left ?_
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hi
    exact hi.le

/-- A family tending to `0` whose terms off the index `i₀` are all below `c > 0` is bounded off
`i₀` by a single `c' < c`: only finitely many terms reach `c / 2`. -/
theorem TendsToZero.exists_lt_forall_le {ι : Type*} {g : ι → P} (hg : TendsToZero w g) (i₀ : ι)
    {c : ℝ≥0} (hc : 0 < c) (h : ∀ i, i ≠ i₀ → w (g i) < c) :
    ∃ c' < c, ∀ i, i ≠ i₀ → w (g i) ≤ c' := by
  classical
  let S := (hg (c / 2) (half_pos hc)).toFinset.erase i₀
  refine ⟨max (c / 2) (S.sup fun i => w (g i)), max_lt (half_lt_self hc) ?_, fun i hi => ?_⟩
  · exact (Finset.sup_lt_iff (lt_of_le_of_lt bot_le hc)).2 fun i hiS =>
      h i (Finset.ne_of_mem_erase hiS)
  · by_cases hiS : i ∈ S
    · exact le_max_of_le_right (Finset.le_sup (f := fun i => w (g i)) hiS)
    · refine le_max_of_le_left ?_
      simp only [S, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_and,
        not_le] at hiS
      exact (hiS hi).le

/-- At a point of the closed unit polydisc the terms `a_u z^u` of a series whose coefficients
tend to `0` tend to `0`. -/
theorem TendsToZero.terms_of_le_one {f : MvPowerSeries σ P}
    (hf : TendsToZero w fun u => coeff u f) {z : σ → P} (hz : ∀ i, w (z i) ≤ 1) :
    TendsToZero w fun u => coeff u f * pointMonomial z u :=
  hf.mono fun u => by
    show w (coeff u f * pointMonomial z u) ≤ w (coeff u f)
    rw [map_mul]
    exact mul_le_of_le_one_right' ((valuation_pointMonomial_le hz u).trans_eq (one_pow _))

/-- **Values on the closed polydisc.** Over a spherically complete field a series whose
coefficients tend to `0` has a value at every point of the closed unit polydisc. -/
theorem exists_hasValueAt_of_tendsToZero (hsc : IsSphericallyComplete w) {f : MvPowerSeries σ P}
    (hf : TendsToZero w fun u => coeff u f) {z : σ → P} (hz : ∀ i, w (z i) ≤ 1) :
    ∃ y, HasValueAt w z f y := by
  obtain ⟨y, hy⟩ := (hf.terms_of_le_one hz).exists_hasValuedSum hsc
  exact ⟨y, hasValueAt_iff_hasValuedSum.2 hy⟩

/-- **Products on the closed polydisc.** For series whose coefficients tend to `0`, the value of
a product at a point of the closed unit polydisc of a spherically complete field is the product of
the values. -/
theorem HasValueAt.mul_of_tendsToZero (hsc : IsSphericallyComplete w) {f g : MvPowerSeries σ P}
    (hf : TendsToZero w fun u => coeff u f) (hg : TendsToZero w fun u => coeff u g) {z : σ → P}
    (hz : ∀ i, w (z i) ≤ 1) {y y' : P} (hfy : HasValueAt w z f y) (hgy : HasValueAt w z g y') :
    HasValueAt w z (f * g) (y * y') := by
  classical
  obtain ⟨C, hC0, hC⟩ := hf.exists_le
  obtain ⟨C', hC'0, hC'⟩ := hg.exists_le
  have hm : ∀ u, w (pointMonomial z u) ≤ 1 := fun u =>
    (valuation_pointMonomial_le hz u).trans_eq (one_pow _)
  -- The products of a term of `f` with a term of `g`.
  let t : (σ →₀ ℕ) × (σ →₀ ℕ) → P := fun x =>
    (coeff x.1 f * pointMonomial z x.1) * (coeff x.2 g * pointMonomial z x.2)
  have ht : TendsToZero w t := by
    intro ε hε
    refine ((hf (ε / C') (div_pos hε hC'0)).prod (hg (ε / C) (div_pos hε hC0))).subset
      fun x hx => ?_
    have hx : ε ≤ w (coeff x.1 f) * w (coeff x.2 g) := by
      refine (show ε ≤ w (t x) from hx).trans ?_
      simp only [t, map_mul]
      calc w (coeff x.1 f) * w (pointMonomial z x.1) * (w (coeff x.2 g) * w (pointMonomial z x.2))
          ≤ w (coeff x.1 f) * 1 * (w (coeff x.2 g) * 1) := by gcongr <;> exact hm _
        _ = w (coeff x.1 f) * w (coeff x.2 g) := by ring
    refine Set.mem_prod.2 ⟨?_, ?_⟩
    · show ε / C' ≤ w (coeff x.1 f)
      by_contra hlt
      refine not_lt.2 hx ?_
      calc w (coeff x.1 f) * w (coeff x.2 g) ≤ C' * w (coeff x.1 f) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (hC' x.2) zero_le
        _ < C' * (ε / C') := mul_lt_mul_of_pos_left (not_le.1 hlt) hC'0
        _ = ε := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hC'0.ne']
    · show ε / C ≤ w (coeff x.2 g)
      by_contra hlt
      refine not_lt.2 hx ?_
      calc w (coeff x.1 f) * w (coeff x.2 g) ≤ C * w (coeff x.2 g) :=
            mul_le_mul_of_nonneg_right (hC x.1) zero_le
        _ < C * (ε / C) := mul_lt_mul_of_pos_left (not_le.1 hlt) hC0
        _ = ε := by rw [mul_div_assoc', mul_div_cancel_left₀ _ hC0.ne']
  obtain ⟨Y, hY⟩ := ht.exists_hasValuedSum hsc
  -- Summing over the second index first gives `y * y'`.
  have hrow : HasValuedSum w (fun u => coeff u f * pointMonomial z u * y') Y :=
    hY.prod_fst ht fun u => (hasValueAt_iff_hasValuedSum.1 hgy).mul_left _
  obtain rfl : Y = y * y' := hrow.unique ((hasValueAt_iff_hasValuedSum.1 hfy).mul_right y')
  -- Summing along the antidiagonals gives the value of `f * g`.
  refine hasValueAt_iff_hasValuedSum.2 (hY.fibres ht (fun x => x.1 + x.2) fun u => ?_)
  have hsupp : ∀ x ∉ Finset.HasAntidiagonal.antidiagonal u,
      (if x.1 + x.2 = u then t x else 0) = 0 :=
    fun x hx => ite_eq_right (by rwa [Finset.HasAntidiagonal.mem_antidiagonal] at hx)
  have e : coeff u (f * g) * pointMonomial z u =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal u, (if x.1 + x.2 = u then t x else 0) := by
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [ite_eq_left hx, ← hx, pointMonomial_add]
    simp only [t]
    ring
  rw [e]
  exact hasValuedSum_of_support_subset _ hsupp

end Closed

end Polydisc

end Singularity

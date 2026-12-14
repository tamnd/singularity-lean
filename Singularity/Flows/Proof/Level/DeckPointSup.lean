/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.OpenSurjective

/-!
# Distances between values at points of the open unit polydisc

This file is step Q5a of Lemma Q of the plan for Statement F (issue #1434). A series with integral
coefficients is `1`-Lipschitz on the closed unit polydisc: its values at two points are at
distance at most the largest distance between their coordinates. An automorphism of the closed
unit polydisc keeps these distances between points of the open unit polydisc, even when it does
not fix the origin.

## Main results

* `Singularity.Polydisc.valuation_pointMonomial_sub_le`: monomial values at two points of the
  closed unit polydisc are at distance at most every bound of the distances of the coordinates.
* `Singularity.Polydisc.HasIntegralCoeffs.valuation_sub_le_of_hasValueAt` and
  `Singularity.Polydisc.HasIntegralCoeffs.valuation_valueAt_sub_le`: a series with integral
  coefficients is `1`-Lipschitz.
* `Singularity.Polydisc.IsUnitPolydiscAutomorphism.valuation_valueAt_sub_le_iff`: an automorphism
  of the closed unit polydisc is an isometry of the open unit polydisc.

## Proof

For products, `x y - x' y' = (x - x') y + x' (y - y')`, so by induction a product of factors of
absolute value at most `1` moves by at most the largest move of a factor. A value is the sum of the
terms `a_u z^u`, so the difference of two values is the sum of the terms `a_u (z^u - z'^u)`, each
of absolute value at most the bound. For an automorphism `τ`, the family `τ₀ = τ - τ(0)` is an
automorphism fixing the origin, with an integral inverse `c` fixing the origin. The values of `τ₀`
differ from those of `τ` by the constants `τ(0)`, so they have the same differences, and
`a = c(τ₀(a))`. So `c` gives the converse bound.
-/

open MvPowerSeries NNReal

noncomputable section

namespace Singularity

namespace Polydisc

section Lipschitz

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0}

/-- Finite products of elements of the closed unit disc at distance at most `d` are at distance at
most `d`. -/
theorem valuation_prod_sub_prod_le {ι : Type*} (s : Finset ι) {x x' : ι → P} {d : ℝ≥0}
    (hx : ∀ i, w (x i) ≤ 1) (hx' : ∀ i, w (x' i) ≤ 1) (hd : ∀ i, w (x i - x' i) ≤ d) :
    w (∏ i ∈ s, x i - ∏ i ∈ s, x' i) ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : x a * ∏ i ∈ s, x i - x' a * ∏ i ∈ s, x' i =
        (x a - x' a) * ∏ i ∈ s, x i + x' a * (∏ i ∈ s, x i - ∏ i ∈ s, x' i) := by ring
    rw [e]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, map_prod]
      calc w (x a - x' a) * ∏ i ∈ s, w (x i) ≤ d * 1 :=
            mul_le_mul' (hd a) (Finset.prod_le_one fun i _ => hx i)
        _ = d := mul_one d
    · rw [map_mul]
      calc w (x' a) * w (∏ i ∈ s, x i - ∏ i ∈ s, x' i) ≤ 1 * d := mul_le_mul' (hx' a) ih
        _ = d := one_mul d

/-- Monomial values at two points of the closed unit polydisc whose coordinates are at distance at
most `d` are at distance at most `d`. -/
theorem valuation_pointMonomial_sub_le {z z' : σ → P} {d : ℝ≥0} (hz : ∀ i, w (z i) ≤ 1)
    (hz' : ∀ i, w (z' i) ≤ 1) (hd : ∀ i, w (z i - z' i) ≤ d) (u : σ →₀ ℕ) :
    w (pointMonomial z u - pointMonomial z' u) ≤ d := by
  have hpow : ∀ (y : P) (n : ℕ), y ^ n = ∏ _k ∈ Finset.range n, y := fun y n => by
    rw [Finset.prod_const, Finset.card_range]
  have hle : ∀ (y : σ → P), (∀ i, w (y i) ≤ 1) → ∀ i, w ((fun i => y i ^ u i) i) ≤ 1 :=
    fun y hy i => by
      rw [map_pow]
      exact pow_le_one' (hy i) _
  rw [pointMonomial, pointMonomial, Finsupp.prod, Finsupp.prod]
  refine valuation_prod_sub_prod_le (w := w) u.support (x := fun i => z i ^ u i)
    (x' := fun i => z' i ^ u i) (hle z hz) (hle z' hz') fun i => ?_
  show w (z i ^ u i - z' i ^ u i) ≤ d
  rw [hpow (z i), hpow (z' i)]
  exact valuation_prod_sub_prod_le _ (fun _ => hz i) (fun _ => hz' i) fun _ => hd i

/-- **Lipschitz bound.** The values of a series with integral coefficients at two points of the
closed unit polydisc whose coordinates are at distance at most `d` are at distance at most `d`. -/
theorem HasIntegralCoeffs.valuation_sub_le_of_hasValueAt {g : MvPowerSeries σ P}
    (hg : HasIntegralCoeffs w g) {z z' : σ → P} {d : ℝ≥0} (hz : ∀ i, w (z i) ≤ 1)
    (hz' : ∀ i, w (z' i) ≤ 1) (hd : ∀ i, w (z i - z' i) ≤ d) {y y' : P}
    (hy : HasValueAt w z g y) (hy' : HasValueAt w z' g y') : w (y - y') ≤ d := by
  refine ((hasValueAt_iff_hasValuedSum.1 hy).sub (hasValueAt_iff_hasValuedSum.1 hy')).valuation_le
    fun u => ?_
  show w (coeff u g * pointMonomial z u - coeff u g * pointMonomial z' u) ≤ d
  rw [← mul_sub, map_mul]
  calc w (coeff u g) * w (pointMonomial z u - pointMonomial z' u) ≤ 1 * d :=
        mul_le_mul' (hg u) (valuation_pointMonomial_sub_le hz hz' hd u)
    _ = d := one_mul d

/-- A point of the open unit polydisc has a value for every series with integral coefficients. -/
theorem HasIntegralCoeffs.hasValueAt_valueAt [Fintype σ] (hsc : IsSphericallyComplete w)
    {g : MvPowerSeries σ P} (hg : HasIntegralCoeffs w g) {z : σ → P}
    (hz : InOpenUnitPolydisc w z) : HasValueAt w z g (valueAt w z g) := by
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc hg.isUnitBounded hz
  rwa [hy.valueAt_eq]

/-- **Lipschitz bound for values.** Over a spherically complete field, a series with integral
coefficients is `1`-Lipschitz on the open unit polydisc. -/
theorem HasIntegralCoeffs.valuation_valueAt_sub_le [Fintype σ] (hsc : IsSphericallyComplete w)
    {g : MvPowerSeries σ P} (hg : HasIntegralCoeffs w g) {a a' : σ → P}
    (ha : InOpenUnitPolydisc w a) (ha' : InOpenUnitPolydisc w a') :
    w (valueAt w a g - valueAt w a' g) ≤ Finset.univ.sup fun m => w (a m - a' m) :=
  hg.valuation_sub_le_of_hasValueAt (fun i => (ha i).le) (fun i => (ha' i).le)
    (fun i => Finset.le_sup (f := fun m => w (a m - a' m)) (Finset.mem_univ i))
    (hg.hasValueAt_valueAt hsc ha) (hg.hasValueAt_valueAt hsc ha')

/-- Subtracting a constant from a series subtracts it from its value. -/
theorem HasValueAt.sub_C {z : σ → P} {f : MvPowerSeries σ P} {y : P} (h : HasValueAt w z f y)
    (c : P) : HasValueAt w z (f - C c) (y - c) :=
  hasValueAt_iff_hasValuedSum.2 <| ((hasValueAt_iff_hasValuedSum.1 h).sub
    (hasValueAt_iff_hasValuedSum.1 (hasValueAt_C (w := w) z c))).congr
    fun u => by rw [← sub_mul, ← map_sub]

end Lipschitz

section Isometry

variable {P σ : Type*} [Field P] {w : Valuation P ℝ≥0} [Fintype σ] [DecidableEq σ]

/-- Removing the constant terms of an automorphism of the closed unit polydisc gives an
automorphism fixing the origin. -/
theorem IsUnitPolydiscAutomorphism.sub_constantCoeff {τ : σ → MvPowerSeries σ P}
    (hτ : IsUnitPolydiscAutomorphism w τ) :
    IsUnitPolydiscAutomorphism w fun m => τ m - C (constantCoeff (τ m)) := by
  obtain ⟨hτi, hτ0, hdet⟩ := hτ
  refine ⟨fun m u => ?_, fun m => ?_, ?_⟩
  · rw [map_sub]
    refine w.map_sub_le (hτi m u) ?_
    rw [coeff_C]
    split_ifs
    · exact (hτ0 m).le
    · rw [map_zero]
      exact zero_le_one
  · simp
  · have e : (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a - C (constantCoeff (τ a)))) =
        Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a) := by
      ext a b
      simp [coeff_C]
    show w (Matrix.det (Matrix.of fun a b =>
      coeff (Finsupp.single b 1) (τ a - C (constantCoeff (τ a))))) = 1
    rw [e]
    exact hdet

/-- **Isometry.** Over a spherically complete field, an automorphism `τ` of the closed unit
polydisc keeps distances between points of the open unit polydisc: the coordinates of `a` and `a'`
are at distance at most `c` if and only if those of `τ(a)` and `τ(a')` are. -/
theorem IsUnitPolydiscAutomorphism.valuation_valueAt_sub_le_iff (hsc : IsSphericallyComplete w)
    {τ : σ → MvPowerSeries σ P} (hτ : IsUnitPolydiscAutomorphism w τ) {a a' : σ → P}
    (ha : InOpenUnitPolydisc w a) (ha' : InOpenUnitPolydisc w a') (c : ℝ≥0) :
    (∀ m, w (a m - a' m) ≤ c) ↔ ∀ m, w (valueAt w a (τ m) - valueAt w a' (τ m)) ≤ c := by
  have hτi : ∀ m, HasIntegralCoeffs w (τ m) := hτ.1
  refine ⟨fun h m => (hτi m).valuation_sub_le_of_hasValueAt (fun i => (ha i).le)
    (fun i => (ha' i).le) h ((hτi m).hasValueAt_valueAt hsc ha)
    ((hτi m).hasValueAt_valueAt hsc ha'), fun h => ?_⟩
  -- the automorphism `τ₀ = τ - τ(0)` fixing the origin and its inverse `c₀`
  set τ₀ : σ → MvPowerSeries σ P := fun m => τ m - C (constantCoeff (τ m)) with hτ₀
  have hτ₀a : IsUnitPolydiscAutomorphism w τ₀ := hτ.sub_constantCoeff
  have hτ₀0 : ∀ m, constantCoeff (τ₀ m) = 0 := fun m => by simp [hτ₀]
  obtain ⟨c₀, hci, hc0, -, hτc⟩ := hτ₀a.exists_inverse hτ₀0
  -- the values `τ₀(a) = τ(a) - τ(0)`, a point of the open unit polydisc
  have hval : ∀ z : σ → P, InOpenUnitPolydisc w z → InOpenUnitPolydisc w
      (fun m => valueAt w z (τ m) - constantCoeff (τ m)) ∧ ∀ m,
      HasValueAt w z (τ₀ m) (valueAt w z (τ m) - constantCoeff (τ m)) := fun z hz => by
    have hb : ∀ m, HasValueAt w z (τ₀ m) (valueAt w z (τ m) - constantCoeff (τ m)) := fun m =>
      ((hτi m).hasValueAt_valueAt hsc hz).sub_C _
    obtain ⟨r, hr, hzr⟩ := hz.exists_le
    exact ⟨fun m => (HasValueAt.valuation_le_of_constantCoeff_eq_zero (hτ₀a.1 m) (hτ₀0 m) hr.le
      hzr (hb m)).trans_lt hr, hb⟩
  obtain ⟨hbo, -⟩ := hval a ha
  obtain ⟨hbo', -⟩ := hval a' ha'
  -- `a = c₀(τ₀(a))`
  have hinv : ∀ z : σ → P, InOpenUnitPolydisc w z →
      ∀ m, HasValueAt w (fun m => valueAt w z (τ m) - constantCoeff (τ m)) (c₀ m) (z m) :=
    fun z hz m => by
      obtain ⟨hzo, hzb⟩ := hval z hz
      have h1 := (hci m).hasValueAt_valueAt hsc hzo
      have h2 := HasValueAt.subst hsc hτ₀a.1 hτ₀0 (hci m).isUnitBounded hz hzb h1
      rw [hτc m] at h2
      rwa [h2.unique (hasValueAt_X z m)] at h1
  intro m
  refine (hci m).valuation_sub_le_of_hasValueAt (fun i => (hbo i).le) (fun i => (hbo' i).le)
    (fun i => ?_) (hinv a ha m) (hinv a' ha' m)
  show w ((valueAt w a (τ i) - constantCoeff (τ i)) - (valueAt w a' (τ i) - constantCoeff (τ i)))
    ≤ c
  rw [sub_sub_sub_cancel_right]
  exact h i

end Isometry

end Polydisc

end Singularity

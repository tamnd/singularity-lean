/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.Isometric.BaseDescentRel
import Singularity.Flows.Proof.Level.Isometric.TowerFibre
import Singularity.Flows.Proof.Level.Isometric.OrthonormalReduce
import Singularity.Flows.Proof.Wound.LevelInverse

/-!
# A criterion for deck transformations

This file is part of item F23 of the plan for the proof of Statement F (issue #1434). Over a large
valued field, an automorphism `δ` of the closed unit polydisc that commutes with the base map of a
power series model `S` and moves every point of the open unit polydisc to a point with the same
fibre norms is a deck transformation of `S`.

## Main results

* `Singularity.Model.restrictFibreAt_sum_extendVars_mul`: the restriction of `∑_s c_s(X) G_s` to the
  fibre over `a` is `∑_s c_s(a) G_s|_a`.
* `Singularity.Model.PowerSeriesModel.fibreNorm_valueAt_le_tensorNorm`: the fibre norm at `a` of the
  values `c_s(a)` is at most the sup norm of `∑_s c_s(X) Φ(h_s)`.
* `Singularity.Model.PowerSeriesModel.tensorNorm_le_of_forall_fibreNorm_le`: over a large valued
  field, a bound on these fibre norms at every point of the open unit polydisc bounds the sup norm
  of `∑_s c_s(X) Φ(h_s)`.
* `Singularity.Model.PowerSeriesModel.isDeckTransformation_of_hasSameFibreNorms`: the criterion.

## Proof

The coefficient at a fibre exponent `I` of `extendVars c * G` is `c` times that of `G`, so
restricting `∑_s c_s(X) G_s` to the fibre over `a` gives `∑_s c_s(a) G_s|_a`. Hence the sup norm of
`∑_s c_s(X) Φ(h_s)` bounds each of these fibre norms, and conversely, over a large valued field,
the sup norm is at most every bound of the values at the points `(a, y)` of the open unit polydisc,
each of which is a value of the restriction to the fibre over `a`. For `δ` as above, the value at
`x` of `c_s ∘ δ` is the value of `c_s` at `δ(x)`, and `x` and `δ(x)` have the same fibre norms, so
the fibre norms for `c ∘ δ` at `x` are those for `c` at `δ(x)`. This gives one inequality between
the two sup norms. The other one uses that every point of the open unit polydisc is `δ(x)` for some
`x`, by the inverse automorphism.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Fibre

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {n j : ℕ} (hj : j ≤ n)

/-- Over a spherically complete field, `valueAt` is a value of a bounded series. -/
private theorem hasValueAt_valueAt_of_bounded {σ : Type*} [Fintype σ] (hsc : IsSphericallyComplete w)
    {f : MvPowerSeries σ P} (hf : IsUnitBounded w f) {z : σ → P} (hz : InOpenUnitPolydisc w z) :
    HasValueAt w z f (valueAt w z f) := by
  obtain ⟨y, hy⟩ := exists_hasValueAt hsc hf hz
  rwa [hy.valueAt_eq]

/-- The coefficient at the fibre exponent `I` of `extendVars hj c * G` is `c` times that of `G`. -/
theorem frameCoeff_extendVars_mul (c : MvPowerSeries (Fin j) P) (G : MvPowerSeries (Fin n) P)
    (I : FibreIndex n j →₀ ℕ) :
    frameCoeff hj (extendVars hj c * G) I = c * frameCoeff hj G I := by
  classical
  rw [frameCoeff_mul, Finset.sum_eq_single_of_mem (0, I)
    (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I))]
  · rw [frameCoeff_extendVars, ite_eq_left rfl]
  · rintro ⟨x₁, x₂⟩ hx hne
    rw [frameCoeff_extendVars, ite_eq_right, zero_mul]
    rintro rfl
    exact hne (by simp only [Finset.HasAntidiagonal.mem_antidiagonal, zero_add] at hx; rw [hx])

/-- The coefficient series of a finite sum is the sum of the coefficient series. -/
theorem frameCoeff_finsetSum {r : ℕ} (G : Fin r → MvPowerSeries (Fin n) P)
    (I : FibreIndex n j →₀ ℕ) :
    frameCoeff hj (∑ s, G s) I = ∑ s, frameCoeff hj (G s) I := by
  ext J
  simp only [coeff_frameCoeff, map_sum]

/-- **Restriction of a combination to a fibre.** Over a spherically complete field, for bounded
series `c_s` in the base variables and `G_s` in all variables, the restriction of
`∑_s c_s(X) G_s` to the fibre over a point `a` of the open unit polydisc is `∑_s c_s(a) G_s|_a`. -/
theorem restrictFibreAt_sum_extendVars_mul (hsc : IsSphericallyComplete w) {r : ℕ}
    {c : Fin r → MvPowerSeries (Fin j) P} (hc : ∀ s, IsUnitBounded w (c s))
    {G : Fin r → MvPowerSeries (Fin n) P} (hG : ∀ s, IsUnitBounded w (G s)) {a : Fin j → P}
    (ha : InOpenUnitPolydisc w a) :
    restrictFibreAt w hj a (∑ s, extendVars hj (c s) * G s) =
      ∑ s, valueAt w a (c s) • restrictFibreAt w hj a (G s) := by
  ext I
  have hv := HasValueAt.sum (t := Finset.univ) fun s _ =>
    HasValueAt.mul hsc (hc s) (IsUnitBounded.frameCoeff hj (hG s) I).1 ha
      (hasValueAt_valueAt_of_bounded hsc (hc s) ha)
      (hasValueAt_valueAt_of_bounded hsc (IsUnitBounded.frameCoeff hj (hG s) I).1 ha)
  rw [show coeff I (restrictFibreAt w hj a (∑ s, extendVars hj (c s) * G s)) =
    valueAt w a (frameCoeff hj (∑ s, extendVars hj (c s) * G s) I) from rfl,
    frameCoeff_finsetSum]
  simp only [frameCoeff_extendVars_mul]
  rw [hv.valueAt_eq, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_smul]
  rfl

omit [Field P] in
/-- A point in `n` variables is the point with its base and fibre coordinates. -/
theorem fibrePoint_eta (z : Fin n → P) :
    fibrePoint hj (fun m => z (Fin.castLE hj m)) (fun i => z i.1) = z := by
  funext i
  unfold fibrePoint
  split_ifs <;> rfl

end Fibre

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- The combination `∑_s c_s(X) Φ(h_s)` of bounded coefficients is bounded. -/
theorem isUnitBounded_combination {r : ℕ} {c : Fin r → MvPowerSeries (Fin j) P}
    (hc : ∀ s, IsUnitBounded w (c s)) (h : Fin r → S.M) :
    IsUnitBounded w (∑ s, extendVars hj (c s) * S.Φ (h s)) :=
  isUnitBounded_finsetSum _ fun s =>
    ((isUnitBounded_extendVars_iff hj).2 (hc s)).mul (S.isUnitBounded_Φ _)

/-- The fibre norm at `a` of the values `c_s(a)` is the sup norm of the restriction of
`∑_s c_s(X) Φ(h_s)` to the fibre over `a`. -/
theorem fibreNorm_valueAt_eq (hsc : IsSphericallyComplete w) {r : ℕ}
    {c : Fin r → MvPowerSeries (Fin j) P} (hc : ∀ s, IsUnitBounded w (c s)) (h : Fin r → S.M)
    {a : Fin j → P} (ha : InOpenUnitPolydisc w a) :
    S.fibreNorm hj a (fun s => valueAt w a (c s)) h =
      unitNorm w (restrictFibreAt w hj a (∑ s, extendVars hj (c s) * S.Φ (h s))) := by
  rw [restrictFibreAt_sum_extendVars_mul hj hsc hc (fun s => S.isUnitBounded_Φ _) ha]
  rfl

/-- **Fibre norms are bounded by the sup norm.** -/
theorem fibreNorm_valueAt_le_tensorNorm (hsc : IsSphericallyComplete w) {r : ℕ}
    {c : Fin r → MvPowerSeries (Fin j) P} (hc : ∀ s, IsUnitBounded w (c s)) (h : Fin r → S.M)
    {a : Fin j → P} (ha : InOpenUnitPolydisc w a) :
    S.fibreNorm hj a (fun s => valueAt w a (c s)) h ≤ S.tensorNorm hj c h := by
  rw [fibreNorm_valueAt_eq hsc hc h ha]
  exact (isUnitBounded_restrictFibreAt hj hsc (isUnitBounded_combination hc h) ha).2

/-- **The sup norm from fibre norms.** Over a large valued field, if the fibre norm at every point
`a` of the open unit polydisc of the values `c_s(a)` is at most `N`, then the sup norm of
`∑_s c_s(X) Φ(h_s)` is at most `N`. -/
theorem tensorNorm_le_of_forall_fibreNorm_le (hP : IsLargeValuedField k w) {r : ℕ}
    {c : Fin r → MvPowerSeries (Fin j) P} (hc : ∀ s, IsUnitBounded w (c s)) (h : Fin r → S.M)
    {N : ℝ} (hN : ∀ a, InOpenUnitPolydisc w a →
      S.fibreNorm hj a (fun s => valueAt w a (c s)) h ≤ N) :
    S.tensorNorm hj c h ≤ N := by
  have hsc := hP.isSphericallyComplete
  have hF := isUnitBounded_combination (S := S) (hj := hj) hc h
  refine unitNorm_le_of_forall_hasValueAt hP hF fun z hz y hy => ?_
  set a : Fin j → P := fun m => z (Fin.castLE hj m)
  set y' : FibreIndex n j → P := fun i => z i.1
  have ha : InOpenUnitPolydisc w a := fun m => hz _
  have hy' : InOpenUnitPolydisc w y' := fun i => hz _
  rw [← fibrePoint_eta hj z] at hy
  have hv := HasValueAt.restrictFibreAt hj hsc hF ha hy' hy
  calc (w y : ℝ) ≤ unitNorm w (restrictFibreAt w hj a _) :=
        hv.valuation_le_unitNorm (isUnitBounded_restrictFibreAt hj hsc hF ha).1
          fun i => (hy' i).le
    _ = S.fibreNorm hj a (fun s => valueAt w a (c s)) h := (fibreNorm_valueAt_eq hsc hc h ha).symm
    _ ≤ N := hN a ha

/-- **A criterion for deck transformations.** Over a large valued field, an automorphism `δ` of the
closed unit polydisc that commutes with the base map and moves every point of the open unit
polydisc to a point with the same fibre norms is a deck transformation. -/
theorem isDeckTransformation_of_hasSameFibreNorms (hP : IsLargeValuedField k w)
    {δ : Fin j → MvPowerSeries (Fin j) P} (hδ : IsUnitPolydiscAutomorphism w δ)
    (hβ : ∀ m, comp w δ (S.baseMap hj m) = S.baseMap hj m)
    (hs : ∀ a, InOpenUnitPolydisc w a → S.HasSameFibreNorms hj a fun m => valueAt w a (δ m)) :
    S.IsDeckTransformation hj δ := by
  have hsc := hP.isSphericallyComplete
  have hint : ∀ m, HasIntegralCoeffs w (δ m) := fun m u => hδ.1 m u
  have h0 : ∀ m, w (constantCoeff (δ m)) < 1 := hδ.2.1
  obtain ⟨σ, -, hσ, -⟩ := IsUnitPolydiscAutomorphism.exists_inverseFamily hsc hδ
  refine ⟨hδ, hβ, fun r c h hc => le_antisymm ?_ ?_⟩
  · refine tensorNorm_le_of_forall_fibreNorm_le hP (fun s => (hc s).comp hint) h fun x hx => ?_
    have hδx := inOpenUnitPolydisc_valueAt hsc hint h0 hx
    have e : (fun s => valueAt w x (comp w δ (c s))) =
        fun s => valueAt w (fun m => valueAt w x (δ m)) (c s) :=
      funext fun s => valueAt_comp hsc hint h0 (hc s) hx
    rw [e, (hs x hx).2]
    exact fibreNorm_valueAt_le_tensorNorm hsc hc h hδx
  · refine tensorNorm_le_of_forall_fibreNorm_le hP hc h fun y hy => ?_
    obtain ⟨hx, hxy⟩ := hσ y hy
    set x : Fin j → P := fun m => valueAt w y (σ m)
    have hxy' : (fun m => valueAt w x (δ m)) = y := funext hxy
    have e : (fun s => valueAt w x (comp w δ (c s))) = fun s => valueAt w y (c s) := by
      funext s
      rw [valueAt_comp hsc hint h0 (hc s) hx, hxy']
    have := (hs x hx).2 r (fun s => valueAt w y (c s)) h
    rw [hxy'] at this
    rw [← this, ← e]
    exact fibreNorm_valueAt_le_tensorNorm hsc (fun s => (hc s).comp hint) h hx

end PowerSeriesModel

end Model

end Singularity

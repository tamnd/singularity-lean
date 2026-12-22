/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.FibrePermuteRecentre
import Singularity.Flows.Proof.Level.Isometric.BaseDescentFibre
import Singularity.Flows.Proof.Level.ModelTranslate

/-!
# Fibres permuted by isometries: the base direction

This file is part of item F23 of the plan for the proof of Statement F (issue #1434). Let `S` be a
power series model over a state frame whose base map has a Jacobian of constant absolute value,
and let `g` be an isometric `k`-automorphism of a large valued field `P` with `g(η(h)) = Φ(h)(a)`
for a point `a` of the open unit polydisc. The point map `b ↦ τ(g(b))` of `g` sends points with the
same base coordinates to points with the same base coordinates.

## Main results

* `Singularity.Model.comp_congr_of_mem_varsIn` and `Singularity.Model.valueAt_congr_of_mem_varsIn`:
  a series in some of the variables only sees those variables.
* `Singularity.Model.comp_pointShift_eq_extendVars`: the translate of a series in the base
  variables is a series in the base variables.
* `Singularity.Model.PowerSeriesModel.exists_pointMap_base`: the base components of `τ` involve
  only the base variables.
* `Singularity.Model.PowerSeriesModel.exists_fibrePointMap`: the point map of `g`.

## Proof

Write `τ = τ₀ + a` with `τ₀` without constant terms. For `m < j` the translate `Φ(t_m)(X + a)` is
`extendVars` of the translate `F_m` of the base map at the base part of `a`, and substituting `τ₀`
into it gives `g(Φ(t_m))`, which involves only the base variables. The linear part of `F` has
determinant of the absolute value of the Jacobian of the base map, so it is invertible, and
`Singularity.Model.extendVars_frameCoeff_of_subst` shows that the base components of `τ₀` involve
only the base variables. Their values only depend on the base coordinates.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav
Bhatt and János Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See
`NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

namespace Singularity

namespace Model

open Polydisc Hull

section Vars

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {σ : Type*}

/-- A term of a series in the variables of `S` only sees the factors at the variables of `S`. -/
theorem mul_prod_congr_of_mem_varsIn {M : Type*} [CommMonoid M] {S : Set σ}
    {f : MvPowerSeries σ P} (hf : f ∈ varsIn S) {F F' : σ → M} (h : ∀ i ∈ S, F i = F' i)
    (φ : M → P) (v : σ →₀ ℕ) :
    coeff v f * φ (v.prod fun i e => F i ^ e) = coeff v f * φ (v.prod fun i e => F' i ^ e) := by
  by_cases hv : coeff v f = 0
  · rw [hv, zero_mul, zero_mul]
  · exact congrArg (fun x => coeff v f * φ x)
      (Finsupp.prod_congr fun i hi => by rw [h i (hf v hv i (Finsupp.mem_support_iff.1 hi))])

/-- The composition with a series in the variables of `S` only sees the members at `S`. -/
theorem comp_congr_of_mem_varsIn {j : ℕ} {S : Set (Fin j)} {f : MvPowerSeries (Fin j) P}
    (hf : f ∈ varsIn S) {δ δ' : Fin j → MvPowerSeries (Fin j) P} (h : ∀ i ∈ S, δ i = δ' i) :
    comp w δ f = comp w δ' f := by
  ext u
  exact congrArg (valuedSum w) (funext fun v => mul_prod_congr_of_mem_varsIn hf h (coeff u) v)

/-- The value of a series in the variables of `S` only depends on the coordinates at `S`. -/
theorem valueAt_congr_of_mem_varsIn {S : Set σ} {f : MvPowerSeries σ P} (hf : f ∈ varsIn S)
    {z z' : σ → P} (h : ∀ i ∈ S, z i = z' i) : valueAt w z f = valueAt w z' f := by
  have e : ∀ T : Finset (σ →₀ ℕ), (∑ u ∈ T, coeff u f * u.prod fun i e => z i ^ e) =
      ∑ u ∈ T, coeff u f * u.prod fun i e => z' i ^ e := fun T =>
    Finset.sum_congr rfl fun u _ => mul_prod_congr_of_mem_varsIn hf h id u
  have e' : HasValueAt w z f = HasValueAt w z' f := funext fun y => by simp only [HasValueAt, e]
  unfold valueAt
  rw [e']

/-- **Translating a series in the base variables.** The translate by `a` of a series `f` in the
base variables is `extendVars` of the translate of its base part by the base part of `a`. -/
theorem comp_pointShift_eq_extendVars {n j : ℕ} (hj : j ≤ n) (a : Fin n → P)
    {f : MvPowerSeries (Fin n) P} (hf : f ∈ varsIn {i : Fin n | (i : ℕ) < j}) :
    comp w (pointShift a) f =
      extendVars hj (comp w (pointShift fun m => a (Fin.castLE hj m)) (frameCoeff hj f 0)) := by
  calc comp w (pointShift a) f = comp w (pointShift a) (extendVars hj (frameCoeff hj f 0)) :=
        congrArg (comp w (pointShift a)) (eq_extendVars_frameCoeff_of_mem_varsIn hj hf)
    _ = comp w (pointShift (extendPoint n fun m => a (Fin.castLE hj m)))
          (extendVars hj (frameCoeff hj f 0)) :=
        comp_congr_of_mem_varsIn (extendVars_mem_varsIn hj _) fun i hi => by
          have hi' : (i : ℕ) < j := hi
          simp only [pointShift, extendPoint, hi', ↓reduceDIte]
          rfl
    _ = _ := comp_pointShift_extendVars w hj _ _

end Vars

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {w : Valuation P ℝ≥0} {p : ℕ} [Fact p.Prime] [CharP K p] [CharP P p] {v : Valuation K ℝ≥0}
  {η : K →ₐ[k] P} {n s j : ℕ} {t : Fin n → K}

omit [Fact p.Prime] [CharP K p] [CharP P p] in
/-- The translate of `Φ(t_m)`, `m < j`, is `extendVars` of the translate of the base map. -/
theorem comp_pointShift_base (S : PowerSeriesModel p w η t j) (hj : j ≤ n) (a : Fin n → P)
    (b : Fin j) :
    comp w (pointShift a) (S.Φ ⟨t (Fin.castLE hj b), S.base_mem ⟨Fin.castLE hj b, b.2⟩⟩) =
      extendVars hj (comp w (pointShift fun m => a (Fin.castLE hj m)) (S.baseMap hj b)) :=
  comp_pointShift_eq_extendVars hj a (S.base ⟨Fin.castLE hj b, b.2⟩)

/-- **The base components of the recentring.** If moreover the Jacobian of the base map has
constant absolute value, the automorphism `τ` of `exists_pointMap_of_isometry` can be taken with
base components `τ_m`, `m < j`, in the base variables. -/
theorem exists_pointMap_base [PerfectField k] (hS : StateFrame k p v t s)
    (hP : IsLargeValuedField k w) (S : PowerSeriesModel p w η t j) (hj : j ≤ n)
    (hJ : HasConstantNorm w (jacobian (S.baseMap hj))) (g : P ≃ₐ[k] P)
    (hg : ∀ x, w (g x) = w x) {a : Fin n → P} (ha : InOpenUnitPolydisc w a)
    (hga : ∀ h : S.M, g (η h) = valueAt w a (S.Φ h)) :
    ∃ τ : Fin n → MvPowerSeries (Fin n) P, IsUnitPolydiscAutomorphism w τ ∧
      (∀ l, constantCoeff (τ l) = a l) ∧
      (∀ h, comp w τ (S.Φ h) = MvPowerSeries.map (g : P →+* P) (S.Φ h)) ∧
      ∀ m : Fin j, τ (Fin.castLE hj m) ∈ varsIn {i : Fin n | (i : ℕ) < j} := by
  obtain ⟨y, hy⟩ := exists_isUniversalFibre hS S
  obtain ⟨τ, hτ, hτa, hτΦ, -⟩ := exists_pointMap_of_isometry hS hP S g hg ha hga
  have : ExpChar P p := (expChar_prime_iff (R := P) (Fact.out : p.Prime)).mpr inferInstance
  have := hP.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  have hsc := hP.isSphericallyComplete
  have hΦb : ∀ h, IsUnitBounded w (S.Φ h) := fun h =>
    isUnitBounded_of_le (hy.isContractiveFibre.valuation_coeff_le h)
  have ha' : InOpenUnitPolydisc w fun m : Fin j => a (Fin.castLE hj m) := fun m => ha _
  have hB : ∀ m u, w (coeff u (S.baseMap hj m)) ≤ ∑ m' : Fin j,
      w ((η.comp S.M.val) ⟨t (Fin.castLE hj m'), S.base_mem ⟨Fin.castLE hj m', m'.2⟩⟩) :=
    fun m u => by
      rw [baseMap, coeff_frameCoeff]
      exact (hy.isContractiveFibre.valuation_coeff_le _ _).trans
        (Finset.single_le_sum (f := fun m' : Fin j => w ((η.comp S.M.val)
          ⟨t (Fin.castLE hj m'), S.base_mem ⟨Fin.castLE hj m', m'.2⟩⟩))
          (fun _ _ => zero_le) (Finset.mem_univ m))
  have hdet : (Matrix.of fun l b : Fin j => coeff (Finsupp.single b 1)
      (comp w (pointShift fun m => a (Fin.castLE hj m)) (S.baseMap hj l))).det ≠ 0 := fun h0 => by
    have h := valuation_det_coeff_single_comp_pointShift (p := p) hsc ha' hB hJ
    rw [h0, map_zero] at h
    exact hJ.1 ((Valuation.zero_iff w).1 h.symm)
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : Fin n → MvPowerSeries (Fin n) P, τ₀ = fun l => τ l - C (a l) :=
    ⟨_, rfl⟩
  have hτ0 : ∀ l, constantCoeff (τ₀ l) = 0 := fun l => by
    simp only [hτ₀, map_sub, hτa, constantCoeff_C, sub_self]
  have hτi : ∀ l, HasIntegralCoeffs w (τ₀ l) := fun l u => by
    simp only [hτ₀, map_sub]
    exact (w.map_sub _ _).trans (max_le (hτ.1 l u) (hasIntegralCoeffs_C (ha l).le u))
  have hcomp : ∀ f, comp w (fun l => τ₀ l + C (a l)) f = comp w τ f := fun f =>
    congrArg (fun δ => comp w δ f) (funext fun l => by simp only [hτ₀, sub_add_cancel])
  have hbase := extendVars_frameCoeff_of_subst hj
    (fun b => comp w (pointShift fun m => a (Fin.castLE hj m)) (S.baseMap hj b))
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet))
    (fun m => τ₀ (Fin.castLE hj m)) (fun m => hτ0 _) fun b =>
      ⟨frameCoeff hj (MvPowerSeries.map (g : P →+* P)
        (S.Φ ⟨t (Fin.castLE hj b), S.base_mem ⟨Fin.castLE hj b, b.2⟩⟩)) 0, by
      show subst (fun m => τ₀ (Fin.castLE hj m))
        (comp w (pointShift fun m => a (Fin.castLE hj m)) (S.baseMap hj b)) = _
      rw [← subst_extendVars hj (hasSubst_of_constantCoeff_zero hτ0), ← comp_pointShift_base,
        subst_comp_pointShift hsc ha hτi hτ0 (hΦb _), hcomp, hτΦ]
      exact eq_extendVars_frameCoeff_of_mem_varsIn hj
        (map_mem_varsIn _ (S.base ⟨Fin.castLE hj b, b.2⟩))⟩
  refine ⟨τ, hτ, hτa, hτΦ, fun m => ?_⟩
  have h1 : τ₀ (Fin.castLE hj m) ∈ varsIn {i : Fin n | (i : ℕ) < j} := by
    rw [hbase m]
    exact extendVars_mem_varsIn hj _
  have hm : τ (Fin.castLE hj m) = τ₀ (Fin.castLE hj m) + C (a (Fin.castLE hj m)) := by
    simp only [hτ₀, sub_add_cancel]
  rw [hm]
  exact add_mem h1 (C_mem_varsIn _ _)

/-- **The point map of an isometry.** Under the hypotheses of `exists_pointMap_base`, some map `θ`
keeps the open unit polydisc, moves values with `g`, and sends points with the same base
coordinates to points with the same base coordinates. -/
theorem exists_fibrePointMap [PerfectField k] (hS : StateFrame k p v t s)
    (hP : IsLargeValuedField k w) (S : PowerSeriesModel p w η t j) (hj : j ≤ n)
    (hJ : HasConstantNorm w (jacobian (S.baseMap hj))) (g : P ≃ₐ[k] P)
    (hg : ∀ x, w (g x) = w x) {a : Fin n → P} (ha : InOpenUnitPolydisc w a)
    (hga : ∀ h : S.M, g (η h) = valueAt w a (S.Φ h)) :
    ∃ θ : (Fin n → P) → (Fin n → P),
      (∀ b, InOpenUnitPolydisc w b → InOpenUnitPolydisc w (θ b)) ∧
      (∀ b, InOpenUnitPolydisc w b → ∀ h : S.M,
        g (valueAt w b (S.Φ h)) = valueAt w (θ b) (S.Φ h)) ∧
      ∀ b c : Fin n → P, (∀ m : Fin j, b (Fin.castLE hj m) = c (Fin.castLE hj m)) →
        ∀ m : Fin j, θ b (Fin.castLE hj m) = θ c (Fin.castLE hj m) := by
  obtain ⟨y, hy⟩ := exists_isUniversalFibre hS S
  obtain ⟨τ, hτ, -, hτΦ, hτb⟩ := exists_pointMap_base hS hP S hj hJ g hg ha hga
  have hsc := hP.isSphericallyComplete
  refine ⟨fun b l => valueAt w (fun i => g (b i)) (τ l),
    fun b hb => inOpenUnitPolydisc_pointMap hsc hτ g hg hb, fun b hb h =>
      valueAt_pointMap hsc hτ g hg
        (isUnitBounded_of_le (hy.isContractiveFibre.valuation_coeff_le h)) (hτΦ h) hb,
      fun b c hbc m => ?_⟩
  exact valueAt_congr_of_mem_varsIn (hτb m) fun i hi => congrArg (⇑g) (hbc ⟨i, hi⟩)

end PowerSeriesModel

end Model

end Singularity

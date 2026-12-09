/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.TightTranslation

/-!
# A Hasse-Schmidt map that moves the ground field

This file proves the second part of Example 18.2.7 of Volume 10. Let `k = F(s)` and `K = k(x)`. The translation `θ = θ_{s,1}` along `s` with step `1` is the Hasse-Schmidt map of `K` with `θ(s) = s + t` and `θ(x) = x`. It acts on the coefficients of a polynomial in `x`, `θ(∑_j c_j(s) x^j) = ∑_j c_j(s + t) x^j`, and is built here that way (`Singularity.GroundShift.groundTranslation`): the translation of `k = F(s)` (`Singularity.RatFuncTranslation.translate`) is applied to each coefficient, and the resulting ring map `k[x] → K[[t]]` extends to `K` because it sends a nonzero `Q` to a series with constant term `Q`.

The map `θ` is iterative and not `k`-linear, since `θ_1 s = 1`. Give `K` the valuation `v = ord_x` with `|x| = e^{-1}` (`Singularity.TightTranslation.xValuation`). For a polynomial `P` of `x`-adic order `n`, every `θ_m P = ∑_j (τ_m c_j) x^j` has order at least `n`, so `|θ_m P| ≤ |P|`; quotients follow from `Singularity.RatFuncTranslation.IsDominated.of_mul`. So `|θ_m g| ≤ |g|` for all `g` and `m`, and since `|θ_1 s| = 1 = |s|` the radius of `θ` is `1` and it is attained. Hence `θ` is not an approximate flow of any radius.

In characteristic `p`, for `g = s^p x + x^{p+1}` the file computes `θ(g) = g + x t^p`, so `θ_1 g = ∂_s g = 0` while `θ_p g = x`; by the substitution formula of Definition 18.2.5 these are the Hasse derivatives `D_B^{(1,0)} g` and `D_B^{(p,0)} g` of the book. The full Taylor expansion `T_B(g)` along the `p`-basis `B = {s, x}` in the first part of the example is not formalized here. The book takes `F = 𝔽_p`; the construction and the radius computation work over any field `F`.

## Main definitions

* `Singularity.GroundShift.sShift`: the ring map `K → K[[t]]`, `g(s, x) ↦ g(s + t, x)`.
* `Singularity.GroundShift.groundTranslation`: the translation `θ_{s,1}` as a Hasse-Schmidt map of `K`.

## Main results

* `Singularity.GroundShift.sShift_s`, `Singularity.GroundShift.sShift_x`: `θ(s) = s + t` and `θ(x) = x`.
* `Singularity.GroundShift.groundTranslation_isIterative`: `θ` is iterative.
* `Singularity.GroundShift.groundTranslation_coeff_one_s`: `θ_1 s = 1`, so `θ` is not `k`-linear.
* `Singularity.GroundShift.groundTranslation_coeff_one_g`, `Singularity.GroundShift.groundTranslation_coeff_p_g`: in characteristic `p`, `θ_1 (s^p x + x^{p+1}) = 0` and `θ_p (s^p x + x^{p+1}) = x`.
* `Singularity.GroundShift.isIsometricAt_one`: `|θ_m g| ≤ |g|` for all `g` and `m`.
* `Singularity.GroundShift.radius_groundTranslation`: Example 18.2.7, the radius of `θ` is `1`.
* `Singularity.GroundShift.not_isApproximateFlow`: Example 18.2.7, the radius is attained at `g = s`, `m = 1`, so `θ` is not an approximate flow of any radius.
-/

open Polynomial HahnSeries NNReal

noncomputable section

namespace Singularity

namespace GroundShift

open Charts CorankOne RatFuncTranslation TightTranslation

variable {F : Type*} [Field F]

/-- The ring map `k → K[[t]]`, `c(s) ↦ c(s + t)`, for `k = F(s)` and `K = k(x)`. -/
def constShift : RatFunc F →+* PowerSeries (RatFunc (RatFunc F)) :=
  (PowerSeries.map (algebraMap (RatFunc F) (RatFunc (RatFunc F)))).comp translate

/-- The ring map `k[x] → K[[t]]`, `∑_j c_j(s) x^j ↦ ∑_j c_j(s + t) x^j`. -/
def polyShift : (RatFunc F)[X] →+* PowerSeries (RatFunc (RatFunc F)) :=
  eval₂RingHom constShift (PowerSeries.C (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) X))

theorem algebraMap_C_eq (a : RatFunc F) :
    algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) (C a) =
      algebraMap (RatFunc F) (RatFunc (RatFunc F)) a := by
  rw [IsScalarTower.algebraMap_apply (RatFunc F) (RatFunc F)[X] (RatFunc (RatFunc F)),
    Polynomial.algebraMap_eq]

theorem constantCoeff_constShift (a : RatFunc F) :
    PowerSeries.constantCoeff (constShift a) = algebraMap (RatFunc F) (RatFunc (RatFunc F)) a := by
  rw [constShift, RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_translate]

theorem constantCoeff_comp_polyShift :
    PowerSeries.constantCoeff.comp (polyShift (F := F)) =
      algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) := by
  refine Polynomial.ringHom_ext (fun a => ?_) ?_
  · rw [RingHom.comp_apply, polyShift, coe_eval₂RingHom, eval₂_C, constantCoeff_constShift,
      algebraMap_C_eq]
  · rw [RingHom.comp_apply, polyShift, coe_eval₂RingHom, eval₂_X, PowerSeries.constantCoeff_C]

theorem isUnit_polyShift (Q : nonZeroDivisors (RatFunc F)[X]) :
    IsUnit (polyShift (Q : (RatFunc F)[X])) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,
    show PowerSeries.constantCoeff (polyShift (Q : (RatFunc F)[X])) =
      (PowerSeries.constantCoeff.comp polyShift) (Q : (RatFunc F)[X]) from rfl,
    constantCoeff_comp_polyShift, isUnit_iff_ne_zero]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors Q.2

/-- The ring map `K → K[[t]]`, `g(s, x) ↦ g(s + t, x)`. -/
def sShift : RatFunc (RatFunc F) →+* PowerSeries (RatFunc (RatFunc F)) :=
  IsLocalization.lift (M := nonZeroDivisors (RatFunc F)[X]) isUnit_polyShift

theorem sShift_algebraMap (P : (RatFunc F)[X]) :
    sShift (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) P) = polyShift P :=
  IsLocalization.lift_eq _ _

theorem constantCoeff_sShift (g : RatFunc (RatFunc F)) : PowerSeries.constantCoeff (sShift g) = g := by
  have h : PowerSeries.constantCoeff.comp sShift = RingHom.id (RatFunc (RatFunc F)) :=
    IsLocalization.ringHom_ext (nonZeroDivisors (RatFunc F)[X]) <| RingHom.ext fun P => by
      rw [RingHom.comp_apply, RingHom.comp_apply, sShift_algebraMap,
        ← RingHom.comp_apply PowerSeries.constantCoeff, constantCoeff_comp_polyShift,
        RingHom.comp_apply, RingHom.id_apply]
  exact RingHom.congr_fun h g

/-- Example 18.2.7: the translation `θ_{s,1}` along `s` with step `1`, a Hasse-Schmidt map of `K = F(s)(x)`. -/
def groundTranslation : HasseSchmidtMap (RatFunc (RatFunc F)) :=
  { sShift with constantCoeff_apply' := constantCoeff_sShift }

theorem groundTranslation_toRingHom : (groundTranslation (F := F)).toRingHom = sShift := rfl

/-- The element `s` of `K = F(s)(x)`. -/
def sVar : RatFunc (RatFunc F) :=
  algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) (C (algebraMap F[X] (RatFunc F) X))

/-- The element `x` of `K = F(s)(x)`. -/
def xVar : RatFunc (RatFunc F) :=
  algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) X

/-- `θ` is the identity on `F`. -/
theorem sShift_const_C (a : F) :
    sShift (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) (C (algebraMap F[X] (RatFunc F) (C a)))) =
      PowerSeries.C
        (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) (C (algebraMap F[X] (RatFunc F) (C a)))) := by
  rw [sShift_algebraMap, polyShift, coe_eval₂RingHom, eval₂_C, constShift, RingHom.comp_apply,
    translate_algebraMap_C, PowerSeries.map_C, algebraMap_C_eq]

/-- Example 18.2.7: `θ(s) = s + t`. -/
theorem sShift_s : sShift (sVar (F := F)) = PowerSeries.C sVar + PowerSeries.X := by
  rw [sVar, sShift_algebraMap, polyShift, coe_eval₂RingHom, eval₂_C, constShift, RingHom.comp_apply,
    translate_algebraMap_X, map_add, PowerSeries.map_C, PowerSeries.map_X, algebraMap_C_eq]

/-- Example 18.2.7: `θ(x) = x`. -/
theorem sShift_x : sShift (xVar (F := F)) = PowerSeries.C xVar := by
  rw [xVar, sShift_algebraMap, polyShift, coe_eval₂RingHom, eval₂_X]

/-- Example 18.2.7: `θ = θ_{s,1}` is iterative. Both `θ^{(t)} ∘ θ^{(s)}` and `θ^{(s + t)}` are ring maps that fix `F` and `x` and send `s` to `s + s' + t`. -/
theorem groundTranslation_isIterative : (groundTranslation (F := F)).IsIterative := by
  have ha : MvPowerSeries.HasSubst (fun _ : Unit => (MvPowerSeries.X (Sum.inl ()) +
      MvPowerSeries.X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) (RatFunc (RatFunc F)))) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => by simp
  have h : (extendCoeffwise sShift).comp sShift =
      (MvPowerSeries.substAlgHom ha).toRingHom.comp (sShift (F := F)) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (RatFunc F)[X]) (Polynomial.ringHom_ext'
      (IsLocalization.ringHom_ext (nonZeroDivisors F[X]) (Polynomial.ringHom_ext
        (fun a => ?_) ?_)) ?_)
    · simp only [RingHom.comp_apply, sShift_const_C, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPowerSeries.coe_substAlgHom, PowerSeries.C_apply, extendCoeffwise,
        MvPowerSeries.map_C, sumFlatten_C_C, MvPowerSeries.subst_C]
    · have hs := sShift_s (F := F)
      rw [sVar] at hs
      simp only [RingHom.comp_apply, hs, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPowerSeries.coe_substAlgHom, PowerSeries.C_apply,
        PowerSeries.X_apply, extendCoeffwise, map_add, MvPowerSeries.map_C,
        MvPowerSeries.map_X, sumFlatten_C_C, sumFlatten_C_X, sumFlatten_X,
        MvPowerSeries.subst_C, MvPowerSeries.subst_X ha]
      ring
    · have hx := sShift_x (F := F)
      rw [xVar] at hx
      simp only [RingHom.comp_apply, hx, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, MvPowerSeries.coe_substAlgHom, PowerSeries.C_apply, extendCoeffwise,
        MvPowerSeries.map_C, sumFlatten_C_C, MvPowerSeries.subst_C]
  rw [HasseSchmidtMap.isIterative_iff]
  intro g
  rw [groundTranslation_toRingHom]
  simpa using RingHom.congr_fun h g

/-- Example 18.2.7: `θ_1 s = 1`. So `θ` is not `k`-linear: `θ(s · 1) = s + t ≠ s θ(1)`. -/
theorem groundTranslation_coeff_one_s : groundTranslation.coeff 1 (sVar (F := F)) = 1 := by
  rw [HasseSchmidtMap.coeff_apply, groundTranslation_toRingHom, sShift_s, map_add,
    PowerSeries.coeff_C, PowerSeries.coeff_one_X, ite_eq_right one_ne_zero, zero_add]

section CharP

variable (p : ℕ) [hp : Fact p.Prime] [CharP F p]

/-- In characteristic `p`, `θ(s^p x + x^{p+1}) = (s^p x + x^{p+1}) + x t^p`. -/
theorem sShift_g : sShift (sVar ^ p * xVar + xVar ^ (p + 1) : RatFunc (RatFunc F)) =
    PowerSeries.C (sVar ^ p * xVar + xVar ^ (p + 1)) + PowerSeries.C xVar * PowerSeries.X ^ p := by
  have : CharP (RatFunc (RatFunc F)) p := charP_of_injective_ringHom
    ((algebraMap (RatFunc F) (RatFunc (RatFunc F))).comp (algebraMap F (RatFunc F))).injective p
  have : CharP (PowerSeries (RatFunc (RatFunc F))) p :=
    charP_of_injective_ringHom PowerSeries.C_injective p
  rw [map_add, map_mul, map_pow, map_pow, sShift_s, sShift_x, add_pow_char]
  simp only [map_add, map_mul, map_pow]
  ring

/-- Example 18.2.7: `θ_1 = ∂_s` kills `g = s^p x + x^{p+1}`, since `g` involves `s` only through `s^p`. -/
theorem groundTranslation_coeff_one_g :
    groundTranslation.coeff 1 (sVar ^ p * xVar + xVar ^ (p + 1) : RatFunc (RatFunc F)) = 0 := by
  rw [HasseSchmidtMap.coeff_apply, groundTranslation_toRingHom, sShift_g, map_add,
    PowerSeries.coeff_C, PowerSeries.coeff_C_mul_X_pow, ite_eq_right one_ne_zero,
    ite_eq_right hp.out.one_lt.ne, add_zero]

/-- Example 18.2.7: the coefficient `θ_p`, the Hasse derivative `D_B^{(p,0)}`, does not kill `g = s^p x + x^{p+1}`: `θ_p g = x`. -/
theorem groundTranslation_coeff_p_g :
    groundTranslation.coeff p (sVar ^ p * xVar + xVar ^ (p + 1) : RatFunc (RatFunc F)) = xVar := by
  rw [HasseSchmidtMap.coeff_apply, groundTranslation_toRingHom, sShift_g, map_add,
    PowerSeries.coeff_C, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hp.out.ne_zero, ite_eq_left rfl,
    zero_add]

end CharP

section Valuation

/-- The constants have absolute value `1`. -/
theorem xValuation_const_of_ne_zero {a : RatFunc F} (ha : a ≠ 0) :
    xValuation (RatFunc F) (algebraMap (RatFunc F) (RatFunc (RatFunc F)) a) = 1 := by
  rw [xValuation_apply, embed_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
    ← HahnSeries.C_apply]
  exact absVal_C ha

theorem xValuation_const_le_one (a : RatFunc F) :
    xValuation (RatFunc F) (algebraMap (RatFunc F) (RatFunc (RatFunc F)) a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [map_zero, map_zero]
    exact zero_le
  · exact (xValuation_const_of_ne_zero ha).le

theorem xValuation_xVar : xValuation (RatFunc F) (xVar (F := F)) = absVal (single 1 (1 : RatFunc F)) :=
  xValuation_x (RatFunc F)

theorem xValuation_xVar_lt_one : xValuation (RatFunc F) (xVar (F := F)) < 1 := by
  rw [xValuation_xVar]
  exact absVal_x_lt_one (RatFunc F)

/-- Every polynomial in `x` over `k` has absolute value at most `1`. -/
theorem xValuation_poly_le_one (Q : (RatFunc F)[X]) :
    xValuation (RatFunc F) (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) Q) ≤ 1 := by
  rw [Q.as_sum_support_C_mul_X_pow, map_sum]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, algebraMap_C_eq]
  exact mul_le_one' (xValuation_const_le_one _) (pow_le_one' xValuation_xVar_lt_one.le j)

/-- A nonzero polynomial of `x`-adic order `n` has absolute value `|x|^n`. -/
theorem xValuation_poly {Q : (RatFunc F)[X]} (hQ : Q ≠ 0) :
    xValuation (RatFunc F) (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) Q) =
      xValuation (RatFunc F) (xVar (F := F)) ^ Q.natTrailingDegree := by
  have key : Q.coeff Q.natTrailingDegree ≠ 0 := trailingCoeff_nonzero_iff_nonzero.2 hQ
  have hlow : ∀ d < Q.natTrailingDegree, Q.coeff d = 0 := fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree hd
  generalize Q.natTrailingDegree = n at key hlow ⊢
  obtain ⟨R, rfl⟩ := X_pow_dvd_iff.2 hlow
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self] at key
  have hlt : xValuation (RatFunc F) (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) (X * divX R)) <
      xValuation (RatFunc F) (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) (C (R.coeff 0))) := by
    rw [algebraMap_C_eq, xValuation_const_of_ne_zero key, map_mul, map_mul]
    exact (mul_le_of_le_one_right' (xValuation_poly_le_one _)).trans_lt xValuation_xVar_lt_one
  have hR : xValuation (RatFunc F) (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) R) = 1 := by
    rw [← X_mul_divX_add R, map_add, Valuation.map_add_eq_of_lt_right _ hlt, algebraMap_C_eq,
      xValuation_const_of_ne_zero key]
  rw [map_mul, map_mul, hR, mul_one, map_pow, map_pow, xVar]

/-- A sum `∑_{j ∈ supp P} a_j x^j` with `a_j ∈ k` has absolute value at most `|x|^n`, where `n` is the `x`-adic order of `P`. -/
theorem xValuation_sum_le (P : (RatFunc F)[X]) (f : ℕ → RatFunc F) :
    xValuation (RatFunc F) (∑ j ∈ P.support,
        algebraMap (RatFunc F) (RatFunc (RatFunc F)) (f j) * xVar ^ j) ≤
      xValuation (RatFunc F) (xVar (F := F)) ^ P.natTrailingDegree :=
  Valuation.map_sum_le _ fun j hj => by
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (xValuation_const_le_one _)).trans
      (pow_le_pow_right_of_le_one' xValuation_xVar_lt_one.le
        (natTrailingDegree_le_of_ne_zero (mem_support_iff.1 hj)))

/-- `θ_m (∑_j c_j x^j) = ∑_j (τ_m c_j) x^j`. -/
theorem coeff_polyShift (P : (RatFunc F)[X]) (m : ℕ) :
    PowerSeries.coeff m (polyShift P) = ∑ j ∈ P.support,
      algebraMap (RatFunc F) (RatFunc (RatFunc F)) (translation.coeff m (P.coeff j)) * xVar ^ j := by
  rw [polyShift, coe_eval₂RingHom, eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_pow, PowerSeries.coeff_mul_C, constShift, RingHom.comp_apply, PowerSeries.coeff_map]
  rfl

theorem isDominated_polyShift (P : (RatFunc F)[X]) :
    IsDominated (xValuation (RatFunc F)) 1 (polyShift P) := fun m => by
  have h0 : PowerSeries.constantCoeff (polyShift P) =
      algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) P :=
    RingHom.congr_fun constantCoeff_comp_polyShift P
  rw [one_pow, mul_one, h0]
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · rw [xValuation_poly hP, coeff_polyShift]
    exact xValuation_sum_le P _

theorem isDominated_sShift (g : RatFunc (RatFunc F)) :
    IsDominated (xValuation (RatFunc F)) 1 (sShift g) := by
  obtain ⟨P, Q, hQ, rfl⟩ := IsFractionRing.div_surjective (A := (RatFunc F)[X]) g
  have hQ0 : algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) Q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ
  refine IsDominated.of_mul (T := sShift (algebraMap (RatFunc F)[X] (RatFunc (RatFunc F)) Q)) ?_ ?_ ?_
  · rw [← map_mul, div_mul_cancel₀ _ hQ0, sShift_algebraMap]
    exact isDominated_polyShift P
  · rw [sShift_algebraMap]
    exact isDominated_polyShift Q
  · rw [constantCoeff_sShift]
    exact hQ0

/-- Example 18.2.7: `|θ_m g| ≤ |g|` for all `g` and `m`. -/
theorem isIsometricAt_one :
    (groundTranslation (F := F)).IsIsometricAt (xValuation (RatFunc F)) 1 := fun g m => by
  have h := isDominated_sShift g m
  rw [constantCoeff_sShift] at h
  exact h

theorem xValuation_sVar : xValuation (RatFunc F) (sVar (F := F)) = 1 := by
  rw [sVar, algebraMap_C_eq]
  exact xValuation_const_of_ne_zero
    ((_root_.map_ne_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))).2 X_ne_zero)

/-- Example 18.2.7: the radius of `θ = θ_{s,1}` for `v = ord_x` is `1`. -/
theorem radius_groundTranslation :
    (groundTranslation (F := F)).radius (xValuation (RatFunc F)) = 1 := by
  refine le_antisymm (HasseSchmidtMap.radius_le fun Λ _ h => ?_)
    (by simpa using HasseSchmidtMap.le_radius isIsometricAt_one)
  have h1 := h sVar 1
  rw [groundTranslation_coeff_one_s, map_one, one_mul, pow_one, xValuation_sVar] at h1
  exact ENNReal.coe_le_one_iff.2 h1

/-- Example 18.2.7: `θ = θ_{s,1}` is not an approximate flow of any radius, since its radius `1` is attained at `g = s`, `m = 1`: `|θ_1 s| = 1 = |s|`. -/
theorem not_isApproximateFlow (Λ : ℝ≥0) :
    ¬ IsApproximateFlow (xValuation (RatFunc F)) (groundTranslation (F := F)).toRingHom Λ :=
  fun h => by
    have hr : (groundTranslation (F := F)).radius (xValuation (RatFunc F)) = Λ := h.radius_eq
    rw [radius_groundTranslation, eq_comm, ENNReal.coe_eq_one] at hr
    have h1 := h.lt sVar (fun h0 => by simpa [h0] using xValuation_sVar (F := F)) 1 one_pos
    rw [← HasseSchmidtMap.coeff_apply, groundTranslation_coeff_one_s, map_one, one_mul, pow_one,
      xValuation_sVar, hr] at h1
    exact lt_irrefl _ h1

end Valuation

end GroundShift

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.TaylorCoeffDegree

/-!
# Flows that commute with a ball up to a change of variables

This file is part of item PC.9 of the route for Statement P on issue #1432, step (RD). Let `B : R → R⟦X_0, ..., X_{r-1}⟧` and `Θ : R → R⟦T⟧` be ring maps, and let `D_n = Tc^{≤n}_B(J)` be the coefficient ideals of degree at most `n` of an ideal `J` along `B`. Applying `Θ` to the coefficients of `B(f)` and applying `B` to the coefficients of `Θ(f)` give two ring maps `R → R⟦T⟧⟦X⟧`. Suppose the second is the first followed by a substitution `X_j ↦ s_j` over `R⟦T⟧`, where each `s_j` has no constant term in `X` and `s_j ≡ X_j` modulo `T`. If `Θ` maps `J` into `J⟦T⟧`, then `Θ` maps every `D_n` into `D_n⟦T⟧` (`Singularity.coeff_flow_mem_taylorCoeffIdealLE`).

The proof is an induction on the degree `m` in `T`. The coefficient of `X^e T^m` of the second map is `B_e(Θ_m f)`, which lies in `D_n` for `|e| ≤ n` and `f ∈ J`. After the substitution, this coefficient is `Θ_m(B_e f)` plus terms `Θ_i(B_d f) c` with `i < m` and `|d| ≤ |e|`. The monomials `s^d` with `|d| > |e|` do not reach `X^e`, since the `s_j` have no constant term, and the terms with `i = m` other than `Θ_m(B_e f)` vanish, since `s^d ≡ X^d` modulo `T`.

## Main definitions

* `Singularity.swapMap`: a ring map `B : R → R⟦X⟧` applied to the coefficients of a series in `T`, as a series in `X` over `R⟦T⟧`.

## Main results

* `Singularity.map_swapMap`: `swapMap` commutes with base change.
* `Singularity.coeff_flow_coeff_mem`: `Θ_m(B_e f) ∈ D_n` for `f ∈ J` and `|e| ≤ n`.
* `Singularity.coeff_flow_mem_taylorCoeffIdealLE`: `Θ` maps `D_n` into `D_n⟦T⟧`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity

section Swap

variable {R σ : Type*} [CommRing R] (B : R →+* MvPowerSeries σ R)

/-- The series in `X` over `R⟦T⟧` whose coefficient of `X^e T^m` is the coefficient of `X^e` in `B(F_m)`. -/
noncomputable def swapFun (F : PowerSeries R) : MvPowerSeries σ (PowerSeries R) :=
  fun e => PowerSeries.mk fun m => coeff e (B (PowerSeries.coeff m F))

theorem coeff_swapFun (F : PowerSeries R) (e : σ →₀ ℕ) :
    coeff e (swapFun B F) = PowerSeries.mk fun m => coeff e (B (PowerSeries.coeff m F)) :=
  rfl

/-- **A ball applied to the coefficients of a series in `T`.** The ring map `R⟦T⟧ → R⟦T⟧⟦X⟧` with `∑_m F_m T^m ↦ ∑_m B(F_m) T^m`, the coefficients regrouped by the monomials in `X`. -/
noncomputable def swapMap : PowerSeries R →+* MvPowerSeries σ (PowerSeries R) where
  toFun := swapFun B
  map_one' := by
    classical
    ext e m
    rw [coeff_swapFun, PowerSeries.coeff_mk, PowerSeries.coeff_one, MvPowerSeries.coeff_one]
    by_cases hm : m = 0 <;> by_cases he : e = 0 <;> simp [hm, he, MvPowerSeries.coeff_one]
  map_mul' F G := by
    classical
    ext e m
    simp only [coeff_swapFun, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul,
      MvPowerSeries.coeff_mul]
    exact Finset.sum_comm
  map_zero' := by
    ext e m
    simp [coeff_swapFun]
  map_add' F G := by
    ext e m
    simp [coeff_swapFun]

theorem coeff_coeff_swapMap (F : PowerSeries R) (e : σ →₀ ℕ) (m : ℕ) :
    PowerSeries.coeff m (coeff e (swapMap B F)) = coeff e (B (PowerSeries.coeff m F)) := by
  rw [swapMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, coeff_swapFun,
    PowerSeries.coeff_mk]

/-- `swapMap` commutes with base change: if `B' ∘ φ = φ ∘ B` on coefficients, then `swapMap B'` after `φ` is `φ` after `swapMap B`. -/
theorem map_swapMap {R' : Type*} [CommRing R'] {B' : R' →+* MvPowerSeries σ R'} {φ : R →+* R'}
    (hφ : ∀ f, B' (φ f) = MvPowerSeries.map φ (B f)) (F : PowerSeries R) :
    MvPowerSeries.map (PowerSeries.map φ) (swapMap B F) = swapMap B' (PowerSeries.map φ F) := by
  ext e m
  rw [coeff_map, PowerSeries.coeff_map, coeff_coeff_swapMap, coeff_coeff_swapMap,
    PowerSeries.coeff_map, hφ, coeff_map]

end Swap

section Commute

variable {R σ : Type*} [CommRing R] [Finite σ] {B : R →+* MvPowerSeries σ R}
  {Θ : R →+* PowerSeries R} {s : σ → MvPowerSeries σ (PowerSeries R)}

omit [Finite σ] in
/-- A term of the substitution: if `d` has degree at most `n`, `Θ_i(B_d f) ∈ D_n` for `i < m`, and `δ` has no constant term, then the coefficient of `T^m` in `Θ(B_d f) δ` lies in `D_n`. -/
theorem coeff_mul_mem_of_lt {J : Ideal R} {n m : ℕ} {f : R} {d : σ →₀ ℕ}
    (ih : ∀ i < m, PowerSeries.coeff i (Θ (coeff d (B f))) ∈ taylorCoeffIdealLE B J n)
    {δ : PowerSeries R} (hδ : PowerSeries.constantCoeff δ = 0) :
    PowerSeries.coeff m (Θ (coeff d (B f)) * δ) ∈ taylorCoeffIdealLE B J n := by
  rw [PowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun q hq => ?_
  rw [Finset.mem_antidiagonal] at hq
  by_cases hq2 : q.2 = 0
  · rw [hq2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hδ, mul_zero]
    exact Ideal.zero_mem _
  · exact Ideal.mul_mem_right _ _ (ih _ (by omega))

/-- **The flow on the coefficients of the ball.** Let `Θ` map `J` into `J⟦T⟧`, and let `B` applied to the coefficients of `Θ(f)` be `Θ` applied to the coefficients of `B(f)` followed by the substitution of `s`, where the `s_j` have no constant term and `s_j ≡ X_j` modulo `T`. Then `Θ_m(B_e f) ∈ Tc^{≤n}_B(J)` for `f ∈ J` and `|e| ≤ n`. -/
theorem coeff_flow_coeff_mem (hs0 : ∀ j, constantCoeff (s j) = 0)
    (hs1 : ∀ j, MvPowerSeries.map PowerSeries.constantCoeff (s j) = X j)
    (hcomm : ∀ f, swapMap B (Θ f) = subst s (MvPowerSeries.map Θ (B f))) {J : Ideal R}
    (hJ : ∀ f ∈ J, ∀ m, PowerSeries.coeff m (Θ f) ∈ J) {n : ℕ} {f : R} (hf : f ∈ J) (m : ℕ) :
    ∀ {e : σ →₀ ℕ}, e.degree ≤ n →
      PowerSeries.coeff m (Θ (coeff e (B f))) ∈ taylorCoeffIdealLE B J n := by
  have ha : HasSubst s := hasSubst_of_constantCoeff_zero hs0
  set G := MvPowerSeries.map Θ (B f) with hG
  have hGd : ∀ d, coeff d G = Θ (coeff d (B f)) := fun d => coeff_map _ _ _
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro e he
  have hL : PowerSeries.coeff m (coeff e (subst s G)) ∈ taylorCoeffIdealLE B J n := by
    rw [hG, ← hcomm, coeff_coeff_swapMap]
    exact coeff_mem_taylorCoeffIdealLE (hJ f hf m) he
  have hX : coeff e G = coeff e (subst X G) := by rw [subst_self, id]
  have hdiff : coeff e (subst s G) - coeff e G =
      ∑ᶠ d, coeff d G * (coeff e (d.prod fun j k => s j ^ k) -
        coeff e (d.prod fun j k => (X j : MvPowerSeries σ (PowerSeries R)) ^ k)) := by
    rw [hX, coeff_subst ha, coeff_subst HasSubst.X,
      ← finsum_sub_distrib (coeff_subst_finite ha G e) (coeff_subst_finite HasSubst.X G e)]
    simp only [smul_eq_mul, mul_sub]
  have hD : PowerSeries.coeff m (coeff e (subst s G) - coeff e G) ∈ taylorCoeffIdealLE B J n := by
    rw [hdiff]
    refine finsum_induction (fun F => PowerSeries.coeff m F ∈ taylorCoeffIdealLE B J n)
      (by simp) (fun F F' hF hF' => by simpa only [map_add] using Ideal.add_mem _ hF hF') fun d => ?_
    by_cases hde : e.degree < d.degree
    · rw [coeff_prod_pow_eq_zero_of_degree_lt hs0 hde,
        coeff_prod_pow_eq_zero_of_degree_lt (fun j => constantCoeff_X j) hde, sub_zero, mul_zero,
        map_zero]
      exact Ideal.zero_mem _
    · rw [hGd]
      refine coeff_mul_mem_of_lt (fun i hi => ih i hi ((not_lt.mp hde).trans he)) ?_
      rw [map_sub, ← coeff_map, ← coeff_map,
        map_finsuppProd (MvPowerSeries.map (σ := σ) PowerSeries.constantCoeff),
        map_finsuppProd (MvPowerSeries.map (σ := σ) PowerSeries.constantCoeff)]
      simp only [map_pow, hs1, map_X, sub_self]
  have h := Ideal.sub_mem _ hL hD
  rwa [map_sub, sub_sub_cancel, hGd] at h

/-- **Flows that commute with a ball preserve its coefficient ideals.** Under the hypotheses of `coeff_flow_coeff_mem`, `Θ` maps `Tc^{≤n}_B(J)` into series with coefficients in `Tc^{≤n}_B(J)`: the ideal is generated by the `B_e f` with `f ∈ J` and `|e| ≤ n`, and `Θ` is a ring map. -/
theorem coeff_flow_mem_taylorCoeffIdealLE (hs0 : ∀ j, constantCoeff (s j) = 0)
    (hs1 : ∀ j, MvPowerSeries.map PowerSeries.constantCoeff (s j) = X j)
    (hcomm : ∀ f, swapMap B (Θ f) = subst s (MvPowerSeries.map Θ (B f))) {J : Ideal R}
    (hJ : ∀ f ∈ J, ∀ m, PowerSeries.coeff m (Θ f) ∈ J) (n : ℕ) {y : R}
    (hy : y ∈ taylorCoeffIdealLE B J n) (m : ℕ) :
    PowerSeries.coeff m (Θ y) ∈ taylorCoeffIdealLE B J n := by
  induction hy using Submodule.span_induction generalizing m with
  | mem x hx =>
    obtain ⟨f, hf, d, hd, rfl⟩ := hx
    exact coeff_flow_coeff_mem hs0 hs1 hcomm hJ hf m hd
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add]; exact Ideal.add_mem _ (hx m) (hy m)
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul, PowerSeries.coeff_mul]
    exact Ideal.sum_mem _ fun q _ => Ideal.mul_mem_left _ _ (hx q.2)

end Commute

end Singularity

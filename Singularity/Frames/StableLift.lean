/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.StableIntegralClosure
import Singularity.Control.NormalizedBlowupStalk
import Singularity.Algebra.MvPowerSeriesRegular
import Singularity.Algebra.RegularIntegrallyClosed

/-!
# Lifting integral flows to a normalized blowup

This file is item PC.4s.1c of the route change for Statement P on issue #1432: the lift of the flows of a link frame to the normalized blowup `X_s` along a stable ideal `s`, under the fallback of the decision on that issue. There each flow `θ` has a natural number `N` with radius `e^(-N)`, and the rescaled series `θ'(f) = ∑ a^(N m) θ_m(f) T^m`, for a generator `a` of `π` at `x`, has coefficients in `𝒪_{X,x}` for every `f ∈ 𝒪_{X,x}`. The statements are at stalks and take this integrality as a hypothesis on a ring map `θ : K → K⟦T⟧`.

## Main results

* `flow_mem_range_map_of_isIntegral`: the integral closure lemma. Let `S` be a normal Noetherian local domain with fraction field `K` and let `A → S` be a ring map such that `S` lies in the fraction field of the image. If `θ(a) ∈ S⟦T⟧` for every `a ∈ A`, then `θ(e) ∈ S⟦T⟧` for every `e ∈ S` integral over `A`.
* `flow_mem_range_map_of_unit`: if `s u = e` with `u` a unit of `S` and `θ` has constant term the identity, then `θ(e), θ(u) ∈ S⟦T⟧` give `θ(s) ∈ S⟦T⟧`.
* `flow_mem_range_map_of_adjoin`: the lift at a chart. Let `R → S` be injective, `z_i` generators of an ideal of `R`, `z_j w_i = z_i` in `S`, and let every element of `S` be `e / u` with `e`, `u` integral over `R[w_i]` and `u` a unit. If `θ(R) ⊆ S⟦T⟧` and the coefficients of `θ(z_i)` of positive degree are integral over `(z_i)`, then `θ(S) ⊆ S⟦T⟧`.
* `IsNormalizedBlowup.flow_mem_range_map`: the same for the stalks of a normalized blowup, through `IsNormalizedBlowup.exists_stalk_data`.
* `LinkPoint.normLE_of_isIntegralOverIdeal_mul_pow` and `LinkPoint.normLE_coeff_of_mem_range_map`: the norm forms at the points of a link. If `g^(N m) θ_m(f)` is integral over `J`, where `(g)` is the boundary at the centre, then `|θ_m(f)|_w e^(-N m) ≤ |J|_w`. With `J = 1` this is (C2) for the lifted flow, with `J = (g)` it is (C3) (`LinkPoint.normLE_coeff_boundary`), and in general it is the norm form of stability.

## The proof of the integral closure lemma

By the dominating valuative criterion (`exists_isIntegralOverIdeal_of_forall_valuation` with the unit ideal) it suffices to show `v(θ_m(e)) ≤ 1` for every discrete valuation `v` of `K` with `v ≤ 1` on `S`. Let `V` be its valuation ring. If `v` is trivial there is nothing to show. Otherwise `V` is a discrete valuation ring, so `V⟦T⟧` is a regular local ring (`Singularity.Algebra.isRegularLocalRing_mvPowerSeries_of_isRegularLocalRing`) and hence integrally closed (`Singularity.Algebra.isIntegrallyClosed_of_isRegularLocalRing`). The series `θ(e)` is integral over `V⟦T⟧`, since `θ` maps an integral equation of `e` over `A` to one over `V⟦T⟧`. It lies in the fraction field of `V⟦T⟧`: if `b e = a` with `a, b ∈ A` and `b ≠ 0`, then `θ(b) θ(e) = θ(a)` with `θ(a), θ(b) ∈ V⟦T⟧` and `θ(b) ≠ 0` (`mem_range_of_isIntegralElem_of_mul_eq`). So `θ(e) ∈ V⟦T⟧`.

The fraction field condition is needed: the coefficients of `θ(e)` may have unbounded denominators, so `θ(e)` need not lie in the fraction field of `V⟦T⟧` a priori.

## The proof of the lift

On the chart, the coefficients of `θ(z_i)` of positive degree are integral over `(z_i) S = (z_j)`, so they lie in `z_j S` because `S` is normal (`Algebra.integralClosurePow_span_singleton`). So `θ(z_i) = z_j Y_i` with `Y_i ∈ S⟦T⟧` and `Y_i(0) = w_i`. In particular `Y_j(0) = 1`, so `Y_j` is a unit, and `θ(w_i) = Y_i / Y_j ∈ S⟦T⟧`. So `θ(R[w_i]) ⊆ S⟦T⟧`, and the integral closure lemma and the unit step give `θ(S) ⊆ S⟦T⟧`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing PowerSeries
open scoped WithZero

universe u

namespace Singularity

section Algebra

/-- A power series lies in the image of `B⟦T⟧ → K⟦T⟧` exactly when all its coefficients lie in the image of `B → K`. -/
theorem mem_range_map_iff {B K : Type*} [CommRing B] [CommRing K] (f : B →+* K)
    (F : PowerSeries K) : F ∈ (map f).range ↔ ∀ m, coeff m F ∈ f.range := by
  constructor
  · rintro ⟨G, rfl⟩ m
    exact ⟨coeff m G, by rw [coeff_map]⟩
  · intro h
    choose g hg using h
    exact ⟨mk g, ext fun m => by rw [coeff_map, coeff_mk, hg]⟩

/-- Let `D` be a normal domain and `f : D → E` an injective map to a domain. If `x ∈ E` is integral over `D` and `f(Q) x = f(P)` with `Q ≠ 0`, then `x` lies in the image of `f`. The quotient `P / Q` in the fraction field of `D` is a root of the same monic polynomial, through `scaleRoots`, so it lies in `D`. -/
theorem mem_range_of_isIntegralElem_of_mul_eq {D E : Type*} [CommRing D] [IsDomain D]
    [IsIntegrallyClosed D] [CommRing E] [IsDomain E] (f : D →+* E) (hf : Function.Injective f)
    {x : E} (hx : f.IsIntegralElem x) {P Q : D} (hQ : Q ≠ 0) (h : f Q * x = f P) :
    x ∈ f.range := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hQ' : Q ∈ nonZeroDivisors D := mem_nonZeroDivisors_of_ne_zero hQ
  set x' : FractionRing D := IsLocalization.mk' (FractionRing D) P ⟨Q, hQ'⟩
  have hspec : algebraMap D (FractionRing D) Q * x' = algebraMap D (FractionRing D) P := by
    rw [mul_comm]
    exact IsLocalization.mk'_spec (FractionRing D) P ⟨Q, hQ'⟩
  have hroot : (p.scaleRoots Q).eval P = 0 := by
    apply hf
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← h, Polynomial.scaleRoots_eval₂_mul, hpx,
      mul_zero]
  have hint : IsIntegral D x' := by
    refine ⟨p, hp, ?_⟩
    have hQF : algebraMap D (FractionRing D) Q ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ'
    have h0 := congrArg (algebraMap D (FractionRing D)) hroot
    rw [map_zero, ← Polynomial.eval₂_at_apply, ← hspec, Polynomial.scaleRoots_eval₂_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hQF)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hyQ : y * Q = P :=
    IsFractionRing.injective D (FractionRing D) (by rw [map_mul, hy, mul_comm, hspec])
  refine ⟨y, mul_left_cancel₀ ((map_ne_zero_iff f hf).2 hQ) ?_⟩
  rw [h, ← hyQ, map_mul, mul_comm]

/-- The valuative step of the integral closure lemma. Let `v` be a discrete valuation of `K` with `v ≤ 1` on `S`, let `θ(A) ⊆ S⟦T⟧`, let `e ∈ S` be integral over `A` with `b e = a` for `a, b ∈ A` and `b ≠ 0`. Then every coefficient of `θ(e)` has `v ≤ 1`. -/
theorem valuation_coeff_le_one_of_isIntegral {S K : Type*} [CommRing S] [Field K] [Algebra S K]
    (θ : K →+* PowerSeries K) {A : Type*} [CommRing A] [Algebra A S]
    (hA : ∀ a : A, θ (algebraMap S K (algebraMap A S a)) ∈ (map (algebraMap S K)).range)
    {e : S} (he : IsIntegral A e) {a b : A} (hb : algebraMap S K (algebraMap A S b) ≠ 0)
    (hab : algebraMap A S b * e = algebraMap A S a) (v : Valuation K ℤᵐ⁰)
    (hv : ∀ s, v (algebraMap S K s) ≤ 1) (m : ℕ) :
    v (coeff m (θ (algebraMap S K e))) ≤ 1 := by
  by_cases hnt : Nontrivial v.valueGroup
  · have := hnt
    have := Valuation.valuationSubring_isPrincipalIdealRing v
    have : IsRegularLocalRing (MvPowerSeries Unit v.valuationSubring) :=
      Algebra.isRegularLocalRing_mvPowerSeries_of_isRegularLocalRing _ Unit
    have : IsIntegrallyClosed (PowerSeries v.valuationSubring) :=
      Algebra.isIntegrallyClosed_of_isRegularLocalRing (MvPowerSeries Unit v.valuationSubring)
    set g := algebraMap v.valuationSubring K
    have hg : Function.Injective g := IsFractionRing.injective v.valuationSubring K
    have hA' : ∀ a : A, θ (algebraMap S K (algebraMap A S a)) ∈ (map g).range := fun a =>
      (mem_range_map_iff g _).2 fun m => by
        obtain ⟨s, hs⟩ := (mem_range_map_iff _ _).1 (hA a) m
        exact ⟨⟨_, (v.mem_valuationSubring_iff _).2 (hv s)⟩, hs⟩
    obtain ⟨p, hp, hpe⟩ := he
    set φ := (θ.comp (algebraMap S K)).comp (algebraMap A S)
    have hqe : (p.map φ).eval (θ (algebraMap S K e)) = 0 := by
      have h := Polynomial.hom_eval₂ p (algebraMap A S) (θ.comp (algebraMap S K)) e
      rw [hpe, map_zero] at h
      rw [Polynomial.eval_map]
      exact h.symm
    have hlift : p.map φ ∈ Polynomial.lifts (map g) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
        rw [Polynomial.coeff_map]
        exact hA' _
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hp.map φ)
    have hint : (map g).IsIntegralElem (θ (algebraMap S K e)) :=
      ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hqe]⟩
    obtain ⟨P, hP⟩ := hA' a
    obtain ⟨Q, hQ⟩ := hA' b
    have hQ0 : Q ≠ 0 := by
      rintro rfl
      apply hb
      apply θ.injective
      rw [map_zero, ← hQ, map_zero]
    have hmul : map g Q * θ (algebraMap S K e) = map g P := by
      rw [hP, hQ, ← map_mul, ← map_mul, hab]
    obtain ⟨G, hG⟩ := mem_range_of_isIntegralElem_of_mul_eq (map g) (PowerSeries.map_injective g hg) hint hQ0
      hmul
    rw [← hG, coeff_map]
    exact (v.mem_valuationSubring_iff _).1 (coeff m G).2
  · rw [not_nontrivial_iff_subsingleton] at hnt
    set x := coeff m (θ (algebraMap S K e))
    by_cases hx : v x = 0
    · rw [hx]
      exact zero_le
    · have hmem : Units.mk0 (v x) hx ∈ v.valueGroup := by
        apply MonoidWithZeroHom.mem_valueGroup
        exact ⟨x, rfl⟩
      have h1 := congrArg (fun u : v.valueGroup => ((u : ℤᵐ⁰ˣ) : ℤᵐ⁰))
        (Subsingleton.elim (⟨_, hmem⟩ : v.valueGroup) 1)
      simp only [OneMemClass.coe_one, Units.val_one, Units.val_mk0] at h1
      exact h1.le

variable {S K : Type u} [CommRing S] [IsDomain S] [IsLocalRing S] [IsNoetherianRing S]
  [IsIntegrallyClosed S] [Field K] [Algebra S K] [IsFractionRing S K]

/-- **The integral closure lemma for flows** (item PC.4s.1c). Let `S` be a normal Noetherian local domain with fraction field `K`, let `θ : K → K⟦T⟧` be a ring map, and let `A → S` be a ring map with `θ(A) ⊆ S⟦T⟧`. If `e ∈ S` is integral over `A` and `b e = a` for some `a, b ∈ A` with `b ≠ 0` in `S`, then `θ(e) ∈ S⟦T⟧`. -/
theorem flow_mem_range_map_of_isIntegral (θ : K →+* PowerSeries K) {A : Type*} [CommRing A]
    [Algebra A S]
    (hA : ∀ a : A, θ (algebraMap S K (algebraMap A S a)) ∈ (map (algebraMap S K)).range)
    {e : S} (he : IsIntegral A e)
    (hfrac : ∃ a b : A, algebraMap A S b ≠ 0 ∧ algebraMap A S b * e = algebraMap A S a) :
    θ (algebraMap S K e) ∈ (map (algebraMap S K)).range := by
  obtain ⟨a, b, hb, hab⟩ := hfrac
  have hbK : algebraMap S K (algebraMap A S b) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective S K)).2 hb
  refine (mem_range_map_iff _ _).2 fun m => ?_
  obtain ⟨y, hy, -⟩ := exists_isIntegralOverIdeal_of_forall_valuation (R := S) (K := K)
    (I := ⊤) top_ne_bot (coeff m (θ (algebraMap S K e))) fun v hv _ =>
      ⟨1, Submodule.mem_top, by
        rw [map_one, map_one]
        exact valuation_coeff_le_one_of_isIntegral θ hA he hbK hab v hv m⟩
  exact ⟨y, hy⟩

omit [IsDomain S] [IsLocalRing S] [IsNoetherianRing S] [IsIntegrallyClosed S] in
/-- Localizing at a unit. If `s u = e` with `u` a unit of `S`, `θ` has constant term the identity and `θ(e), θ(u) ∈ S⟦T⟧`, then `θ(s) ∈ S⟦T⟧`: the constant term of `θ(u)` is the unit `u`, so `θ(u)` is a unit of `S⟦T⟧`. -/
theorem flow_mem_range_map_of_unit (θ : K →+* PowerSeries K)
    (hθ : ∀ g, constantCoeff (θ g) = g) {s u e : S} (hu : IsUnit u) (hsu : s * u = e)
    (he : θ (algebraMap S K e) ∈ (map (algebraMap S K)).range)
    (hu' : θ (algebraMap S K u) ∈ (map (algebraMap S K)).range) :
    θ (algebraMap S K s) ∈ (map (algebraMap S K)).range := by
  obtain ⟨E, hE⟩ := he
  obtain ⟨U, hU⟩ := hu'
  have hU0 : constantCoeff U = u := IsFractionRing.injective S K (by
    rw [← hθ (algebraMap S K u), ← hU, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_map])
  obtain ⟨U', hU'⟩ := isUnit_iff_constantCoeff.2 (hU0 ▸ hu)
  refine ⟨E * ↑U'⁻¹, ?_⟩
  rw [map_mul, hE, ← hsu, map_mul, map_mul, ← hU, ← hU', mul_assoc, ← map_mul, Units.mul_inv,
    map_one, mul_one]

/-- **The lift of a flow to a chart of a normalized blowup** (item PC.4s.1c). Let `R → S` be a ring map to a normal Noetherian local domain with fraction field `K`, let `z_i` be elements of `R` with `z_j ≠ 0` in `S`, and `z_j w_i = z_i` in `S`. Assume that every element of `S` is `e / u` with `e`, `u` integral over `R[w_i]` and `u` a unit, and that `b s = a` for some `a, b ∈ R` with `b ≠ 0`. Let `θ : K → K⟦T⟧` have constant term the identity, with `θ(R) ⊆ S⟦T⟧`, and let the coefficients of `θ(z_i)` of positive degree come from elements of `R` integral over `(z_i)`. Then `θ(S) ⊆ S⟦T⟧`. -/
theorem flow_mem_range_map_of_adjoin {R : Type u} [CommRing R] [Algebra R S]
    (θ : K →+* PowerSeries K) (hθ : ∀ g, constantCoeff (θ g) = g) {ι : Type*} (z : ι → R)
    (j : ι) (hzj : algebraMap R S (z j) ≠ 0) (w : ι → S)
    (hw : ∀ i, algebraMap R S (z j) * w i = algebraMap R S (z i))
    (hR : ∀ f : R, θ (algebraMap S K (algebraMap R S f)) ∈ (map (algebraMap S K)).range)
    (hz : ∀ i m, 0 < m → ∃ g : R, algebraMap S K (algebraMap R S g) =
      coeff m (θ (algebraMap S K (algebraMap R S (z i)))) ∧
        IsIntegralOverIdeal (Ideal.span (Set.range z)) g)
    (hfrac : ∀ s : S, ∃ a b : R, algebraMap R S b ≠ 0 ∧ algebraMap R S b * s = algebraMap R S a)
    (hS : ∀ s : S, ∃ e u : S, IsUnit u ∧ s * u = e ∧
      IsIntegral (Algebra.adjoin R (Set.range w)) e ∧ IsIntegral (Algebra.adjoin R (Set.range w)) u)
    (s : S) : θ (algebraMap S K s) ∈ (map (algebraMap S K)).range := by
  have hinj := IsFractionRing.injective S K
  have hspan : (Ideal.span (Set.range z)).map (algebraMap R S) =
      Ideal.span {algebraMap R S (z j)} := by
    rw [Ideal.map_span, ← Set.range_comp]
    refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
    · rintro _ ⟨i, rfl⟩
      exact Ideal.mem_span_singleton'.2 ⟨w i, by rw [mul_comm, Function.comp_apply, hw]⟩
    · intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      exact Ideal.subset_span ⟨j, rfl⟩
  have hdiv : ∀ c : R, IsIntegralOverIdeal (Ideal.span (Set.range z)) c →
      ∃ y : S, algebraMap R S (z j) * y = algebraMap R S c := by
    intro c hc
    have h := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 (hc.map (algebraMap R S))
    rw [hspan, Algebra.integralClosurePow_span_singleton hzj, pow_one] at h
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨y, by rw [mul_comm, hy]⟩
  have hY : ∀ i, ∃ Y : PowerSeries S, constantCoeff Y = w i ∧
      C (algebraMap S K (algebraMap R S (z j))) * map (algebraMap S K) Y =
        θ (algebraMap S K (algebraMap R S (z i))) := by
    intro i
    have hc : ∀ m, ∃ y : S, algebraMap S K (algebraMap R S (z j)) * algebraMap S K y =
        coeff m (θ (algebraMap S K (algebraMap R S (z i)))) ∧ (m = 0 → y = w i) := by
      intro m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨w i, by rw [← map_mul, hw, coeff_zero_eq_constantCoeff_apply, hθ], fun _ => rfl⟩
      · obtain ⟨g, hg, hgi⟩ := hz i m hm
        obtain ⟨y, hy⟩ := hdiv g hgi
        exact ⟨y, by rw [← map_mul, hy, hg], fun h => absurd h hm.ne'⟩
    choose y hy hy0 using hc
    refine ⟨mk y, by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hy0 0 rfl],
      ext fun m => ?_⟩
    rw [coeff_C_mul, coeff_map, coeff_mk, hy]
  choose Y hY0 hY using hY
  have hwj : w j = 1 := mul_left_cancel₀ hzj (by rw [hw, mul_one])
  have hYj : IsUnit (Y j) := isUnit_iff_constantCoeff.2 (by rw [hY0, hwj]; exact isUnit_one)
  have hC : C (algebraMap S K (algebraMap R S (z j))) ≠ 0 := fun h => by
    have h0 := congrArg (coeff 0) h
    rw [coeff_zero_C, map_zero] at h0
    exact (map_ne_zero_iff _ hinj).2 hzj h0
  have hw' : ∀ i, θ (algebraMap S K (w i)) ∈ (map (algebraMap S K)).range := by
    intro i
    obtain ⟨U, hU⟩ := hYj
    have hmul : θ (algebraMap S K (w i)) * θ (algebraMap S K (algebraMap R S (z j))) =
        θ (algebraMap S K (algebraMap R S (z i))) := by
      rw [← map_mul, ← map_mul, mul_comm, hw]
    have key : θ (algebraMap S K (w i)) * map (algebraMap S K) (Y j) =
        map (algebraMap S K) (Y i) := by
      apply mul_left_cancel₀ hC
      linear_combination θ (algebraMap S K (w i)) * hY j + hmul - hY i
    refine ⟨Y i * ↑U⁻¹, ?_⟩
    rw [map_mul, ← key, ← hU, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  have hadj : ∀ a ∈ Algebra.adjoin R (Set.range w),
      θ (algebraMap S K a) ∈ (map (algebraMap S K)).range := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hw' i
    | algebraMap r => exact hR r
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [map_mul, map_mul]
      exact mul_mem hx hy
  have hint : ∀ e : S, IsIntegral (Algebra.adjoin R (Set.range w)) e →
      θ (algebraMap S K e) ∈ (map (algebraMap S K)).range := fun e he => by
    obtain ⟨a, b, hb, hab⟩ := hfrac e
    exact flow_mem_range_map_of_isIntegral θ (A := Algebra.adjoin R (Set.range w)) (fun a => hadj a a.2) he
      ⟨⟨_, Subalgebra.algebraMap_mem _ a⟩, ⟨_, Subalgebra.algebraMap_mem _ b⟩, hb, hab⟩
  obtain ⟨e, u, hu, hsu, he, hu'⟩ := hS s
  exact flow_mem_range_map_of_unit θ hθ hu hsu (hint e he) (hint u hu')

end Algebra

section Scheme

variable {W W' : Scheme.{u}}

/-- **The lift of a flow to the stalks of a normalized blowup** (item PC.4s.1c). Let `ρ : W' ⟶ W` be the normalized blowup along `𝔞`, let `x' ∈ W'` with image `x`, and let `θ : K → K⟦T⟧` be a ring map with constant term the identity on a fraction field `K` of `𝒪_{W',x'}`. If `θ` maps `𝒪_{W,x}` into `𝒪_{W',x'}⟦T⟧`, and the coefficients of positive degree of `θ(f)` for `f ∈ 𝔞_x` come from elements of `𝒪_{W,x}` integral over `𝔞_x`, then `θ` maps `𝒪_{W',x'}` into `𝒪_{W',x'}⟦T⟧`. For a stable ideal `𝔞 = s` and the rescaled flow `θ'` of the fallback this is the lift of `θ'` to `X_s`: the hypothesis on `𝔞_x` is stability, by `LinkFrame.isStable_iff_isIntegralOverIdeal`. -/
theorem IsNormalizedBlowup.flow_mem_range_map [IsIntegral W] [IsNoetherian W]
    (hN : LocallyUniversallyFiniteNormalization W)
    (hW : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x)) {𝔞 : W.IdealSheafData}
    (h𝔞 : IsNowhereDense (𝔞.support : Set W)) {ρ : W' ⟶ W} (hρ : IsNormalizedBlowup ρ 𝔞)
    (x' : W') {K : Type u} [Field K] [Algebra (W'.presheaf.stalk x') K]
    [IsFractionRing (W'.presheaf.stalk x') K] (θ : K →+* PowerSeries K)
    (hθ : ∀ g, constantCoeff (θ g) = g)
    (hR : ∀ f, θ (algebraMap _ K ((ρ.stalkMap x').hom f)) ∈ (map (algebraMap (W'.presheaf.stalk x') K)).range)
    (h𝔞θ : ∀ f ∈ stalkIdeal 𝔞 (ρ x'), ∀ m : ℕ, 0 < m → ∃ g, algebraMap _ K ((ρ.stalkMap x').hom g) =
      coeff m (θ (algebraMap _ K ((ρ.stalkMap x').hom f))) ∧
        IsIntegralOverIdeal (stalkIdeal 𝔞 (ρ x')) g)
    (s : W'.presheaf.stalk x') : θ (algebraMap _ K s) ∈ (map (algebraMap (W'.presheaf.stalk x') K)).range := by
  have := hρ.isLocallyNoetherian
  obtain ⟨hdom, hint⟩ := hρ.isDomain_isIntegrallyClosed x'
  let _ := (ρ.stalkMap x').hom.toAlgebra
  obtain ⟨t, ht⟩ := (IsNoetherian.noetherian (stalkIdeal 𝔞 (ρ x')) :)
  have hz : stalkIdeal 𝔞 (ρ x') = Ideal.span (Set.range ((↑) : t → W.presheaf.stalk (ρ x'))) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem]
    exact ht.symm
  obtain ⟨j, hj0, hinj, w, hw, hfrac, hS⟩ :=
    hρ.exists_stalk_data hN hW h𝔞 x' ((↑) : t → W.presheaf.stalk (ρ x')) hz
  refine flow_mem_range_map_of_adjoin θ hθ _ j ((map_ne_zero_iff _ hinj).2 hj0) w hw hR
    (fun i m hm => ?_) (fun s => ?_) hS s
  · rw [← hz]
    exact h𝔞θ _ (hz ▸ Ideal.subset_span ⟨i, rfl⟩) m hm
  · obtain ⟨a, b, hb, hab⟩ := hfrac s
    exact ⟨a, b, (map_ne_zero_iff _ hinj).2 hb, hab⟩

end Scheme

namespace LinkPoint

variable {X : Scheme.{u}} [IsIntegral X] {π : X.IdealSheafData}

/-- **Stability in norm form from integral closure** (item PC.4s.1c). Let `w` be a point of the link `L(X, π)` with `π = (g)` at its centre, `J` an ideal sheaf and `q` a rational function. If `g^(N m) q` lies in the local ring at the centre and is integral over `J`, then `|q|_w e^(-N m) ≤ |J|_w`, since `|g|_w = e⁻¹`. -/
theorem normLE_of_isIntegralOverIdeal_mul_pow (w : LinkPoint X π) {g : X.presheaf.stalk w.centre}
    (hg : stalkIdeal π w.centre = Ideal.span {g}) (J : X.IdealSheafData) {q : X.functionField}
    {N m : ℕ} {y : X.presheaf.stalk w.centre}
    (hy : algebraMap _ X.functionField y = algebraMap _ _ g ^ (N * m) * q)
    (hyJ : IsIntegralOverIdeal (stalkIdeal J w.centre) y) :
    w.NormLE q (w.idealNorm J / Real.exp (-N) ^ m) := by
  have hb : w.seminorm (g ^ (N * m)) = Real.exp (-N) ^ m := by
    rw [map_pow, w.seminorm_eq_exp_of_stalkIdeal_eq hg, pow_mul, ← Real.exp_nat_mul, mul_neg_one]
  have hpos : 0 < Real.exp (-N) ^ m := pow_pos (Real.exp_pos _) m
  refine ⟨y, g ^ (N * m), hb ▸ hpos, by rw [hy, map_pow, mul_comm], ?_⟩
  rw [hb, div_mul_cancel₀ _ hpos.ne']
  exact w.seminorm_le_of_isIntegralOverIdeal hyJ

/-- **(C2) for an integral flow** (item PC.4s.1c). Let `w` be a point of the link `L(X, π)` with `π = (g)` at its centre and let `θ : K → K⟦T⟧` be a ring map. If the rescaled series `θ'(f) = ∑ g^(N m) θ_m(f) T^m` has coefficients in the local ring at the centre, then `|θ_m(f)|_w e^(-N m) ≤ 1`. With `IsNormalizedBlowup.flow_mem_range_map` this is (C2) for the lifted flow on `X_s` at the radius `e^(-N)`. -/
theorem normLE_coeff_of_mem_range_map (w : LinkPoint X π) {g : X.presheaf.stalk w.centre}
    (hg : stalkIdeal π w.centre = Ideal.span {g}) (θ : X.functionField →+* PowerSeries X.functionField)
    {N : ℕ} {f : X.functionField}
    (h : rescale (algebraMap _ X.functionField g ^ N) (θ f) ∈ (map (algebraMap (X.presheaf.stalk w.centre) X.functionField)).range)
    (m : ℕ) : w.NormLE (coeff m (θ f)) (1 / Real.exp (-N) ^ m) := by
  obtain ⟨y, hy⟩ := (mem_range_map_iff _ _).1 h m
  rw [coeff_rescale, ← pow_mul] at hy
  have := w.normLE_of_isIntegralOverIdeal_mul_pow hg ⊤ hy
    (isIntegralOverIdeal_of_mem (by rw [stalkIdeal_top]; exact Submodule.mem_top))
  rwa [BethPoint.idealNorm_top] at this

/-- **(C3) for an integral flow** (item PC.4s.1c). Let `w` be a point of the link `L(X, π)` with `π = (g)` at its centre. If `g^(N m) θ_m(g)` lies in `(g)`, then `|θ_m(g)|_w e^(-N m) ≤ |π|_w`. -/
theorem normLE_coeff_boundary (w : LinkPoint X π) {g : X.presheaf.stalk w.centre}
    (hg : stalkIdeal π w.centre = Ideal.span {g}) (θ : X.functionField →+* PowerSeries X.functionField)
    {N m : ℕ} (h : ∃ y ∈ Ideal.span {g}, algebraMap _ X.functionField y =
      algebraMap _ _ g ^ (N * m) * coeff m (θ (algebraMap _ _ g))) :
    w.NormLE (coeff m (θ (algebraMap _ _ g))) (w.idealNorm π / Real.exp (-N) ^ m) := by
  obtain ⟨y, hy, hyeq⟩ := h
  exact w.normLE_of_isIntegralOverIdeal_mul_pow hg π hyeq (isIntegralOverIdeal_of_mem (hg ▸ hy))

end LinkPoint

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.HasseSchmidt
import Singularity.Flows.Proof.Wound.LineFlowExists

/-!
# The flow map of a line flow

This file is part of item A3 of the plan for the proof of Statement F (issue #1434), the kernel coordinates of a line flow. A line flow `L` of flat level data at level `j + 1` carries series `φ_i` in the base variables `X` and a time variable `T`. Substituting `φ` into a series `f` in the base variables and reading the result as a power series in `T` gives the flow map

`θ(f) = f(φ) = ∑_m θ_m(f) T^m`,

a Hasse-Schmidt map (Definition 18.2.1) of the ring of series in the base variables. Its constant term is `f`, since `φ` is the identity at time zero. The coefficient of `X^u` in `θ_m(f)` is the coefficient of `T^m X^u` in `f(φ)`, so `θ` keeps every bound on coefficients that `φ` keeps, and it fixes the constants.

## Main definitions

* `Singularity.Model.LineFlow.flowMap`: the flow map `θ` of a line flow, a Hasse-Schmidt map.

## Main results

* `Singularity.HasseSchmidtMap.extendCoeffwise_apply_eq_subst_iff`: Definition 18.2.2 at a single element.
* `Singularity.Model.LineFlow.coeff_flowMap_coeff`: the coefficient of `X^u` in `θ_m(f)` is the coefficient of `T^m X^u` in `f(φ)`.
* `Singularity.Model.LineFlow.flowMap_coeff_C`: `θ` fixes the constants.
* `Singularity.Model.LineFlow.valuation_coeff_flowMap_coeff_le`: the coefficients of `θ_m(f)` are at most any bound on the coefficients of `f`.
* `Singularity.Model.LineFlow.coeff_flowMap_coeff_eq_zero`: `θ_m` lowers the order by at most `m`.
* `Singularity.Model.LineFlow.flowMap_coeff_tay'`: intertwining, `θ_m(tay'(x)) = tay'(ψ_m(x))`.
* `Singularity.Model.LineFlow.isIterative_flowMap`: the flow map is iterative.

## Proof

Two ring maps out of `K'` with the same constant terms that agree on the `p`-basis `u` are equal. The maps `x ↦ θ(tay'(x))` and `x ↦ tay'(ψ(x))` have constant terms `x`, and on `u_i` both are `u_i + φ_i` by the choice of `φ`, so they agree: this is the intertwining. Iterativity then holds on `tay'(x)` by the iterativity of `ψ`, and on the constants, hence on all polynomials since `X_i = tay'(u_i) - u_i`. A series agrees with its truncation in low degrees, and `θ_m` lowers the order by at most `m`, so iterativity holds on all series.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace LineFlows

variable {P σ : Type*} [Field P]

/-- The exponent `T^m X^u`, with the time indexed by `none` and the space variables by `some`. -/
theorem optionElim_eq_single_add_mapDomain (m : ℕ) (u : σ →₀ ℕ) :
    u.optionElim m = Finsupp.single none m + Finsupp.mapDomain some u := by
  classical
  ext o
  cases o with
  | none =>
    rw [Finsupp.optionElim_apply_none, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
  | some a =>
    rw [Finsupp.optionElim_apply_some, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp),
      Finsupp.mapDomain_apply_of_injective (Option.some_injective _), zero_add]

end LineFlows

namespace HasseSchmidtMap

variable {K : Type*} [CommRing K] (θ : HasseSchmidtMap K)

/-- The equivalent form of Definition 18.2.2 at a single element: `θ^{(t)}(θ^{(s)}(g)) = θ^{(s + t)}(g)` if and only if `θ_m(θ_l(g)) = C(m + l, l) θ_{m + l}(g)` for all `m` and `l`. -/
theorem extendCoeffwise_apply_eq_subst_iff (g : K) :
    extendCoeffwise θ.toRingHom (θ.toRingHom g) =
        subst (fun _ => (X (Sum.inl ()) + X (Sum.inr ()) : MvPowerSeries (Unit ⊕ Unit) K))
          (θ.toRingHom g) ↔
      ∀ m l, θ.coeff m (θ.coeff l g) = ((m + l).choose l : K) * θ.coeff (m + l) g := by
  refine ⟨fun h m l => ?_, fun h => MvPowerSeries.ext fun n => ?_⟩
  · have := congrArg (MvPowerSeries.coeff
      ((sumSplit Unit Unit).symm (Finsupp.single () l, Finsupp.single () m))) h
    rw [θ.coeff_extendCoeffwise_apply, coeff_subst_inl_add_inr] at this
    rw [this, add_comm l m, Nat.choose_symm_add]
    rfl
  · rw [eq_sumSplit_symm n, θ.coeff_extendCoeffwise_apply, coeff_subst_inl_add_inr, h,
      add_comm (n (Sum.inl ())), Nat.choose_symm_add]
    rfl

end HasseSchmidtMap

namespace Model

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P]
  {p : ℕ} [ExpChar P p] {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j + 1 ≤ n}

namespace LineFlow

variable {Y : LevelData p w η t (j + 1) hj .flat}

variable (L : LineFlow Y)

/-- The flow map of a line flow: `θ(f) = f(φ)` read as a power series in the time, a
Hasse-Schmidt map of the series in the base variables. Its constant term is `f` since `φ` is the
identity at time zero. -/
def flowMap : HasseSchmidtMap (MvPowerSeries (Fin (j + 1)) P) where
  toRingHom := (optionEquivLeft (Fin (j + 1)) P).toRingHom.comp
    (substAlgHom L.isLineFlow.hasSubst).toRingHom
  constantCoeff_apply' f := by
    change PowerSeries.constantCoeff (optionEquivLeft (Fin (j + 1)) P
      (substAlgHom L.isLineFlow.hasSubst f)) = f
    rw [coe_substAlgHom, ← LineFlows.subst_zeroTime_eq, L.isLineFlow.subst_zeroTime_subst]

theorem flowMap_apply (f : MvPowerSeries (Fin (j + 1)) P) :
    L.flowMap.toRingHom f = optionEquivLeft (Fin (j + 1)) P (subst L.φ f) := by
  change optionEquivLeft (Fin (j + 1)) P (substAlgHom L.isLineFlow.hasSubst f) = _
  rw [coe_substAlgHom]

/-- The coefficient of `X^u` in `θ_m(f)` is the coefficient of `T^m X^u` in `f(φ)`. -/
theorem coeff_flowMap_coeff (m : ℕ) (f : MvPowerSeries (Fin (j + 1)) P)
    (u : Fin (j + 1) →₀ ℕ) :
    coeff u (L.flowMap.coeff m f) =
      coeff (Finsupp.single none m + Finsupp.mapDomain some u) (subst L.φ f) := by
  rw [HasseSchmidtMap.coeff_apply, flowMap_apply, coeff_coeff_optionEquivLeft,
    LineFlows.optionElim_eq_single_add_mapDomain]

/-- The flow map fixes the constants. -/
theorem flowMap_coeff_C (m : ℕ) (a : P) :
    L.flowMap.coeff m (C a) = if m = 0 then C a else 0 := by
  rw [HasseSchmidtMap.coeff_apply, flowMap_apply, subst_C, optionEquivLeft_C, PowerSeries.coeff_C]

/-- The coefficients of `θ_m(f)` are at most any bound on the coefficients of `f`, since the
`φ_i` are integral without constant terms. -/
theorem valuation_coeff_flowMap_coeff_le (m : ℕ) {f : MvPowerSeries (Fin (j + 1)) P} {c : ℝ≥0}
    (hf : ∀ u, w (coeff u f) ≤ c) (u : Fin (j + 1) →₀ ℕ) :
    w (coeff u (L.flowMap.coeff m f)) ≤ c := by
  rw [coeff_flowMap_coeff]
  exact L.isLineFlow.valuation_coeff_subst_le hf _

/-- The coefficients of `θ_m(f)` of degree below `N - m` vanish if the coefficients of `f` of
degree below `N` vanish, since the `φ_i` have no constant terms. -/
theorem coeff_flowMap_coeff_eq_zero (m : ℕ) {f : MvPowerSeries (Fin (j + 1)) P} {N : ℕ}
    (hf : ∀ v : Fin (j + 1) →₀ ℕ, v.degree < N → coeff v f = 0) {u : Fin (j + 1) →₀ ℕ}
    (hu : m + u.degree < N) : coeff u (L.flowMap.coeff m f) = 0 := by
  rw [coeff_flowMap_coeff]
  refine coeff_of_lt_order (lt_of_lt_of_le ?_ (le_order_subst L.isLineFlow.hasSubst f))
  have h1 : (1 : ℕ∞) ≤ ⨅ i, (L.φ i).order :=
    le_iInf fun i => one_le_order_iff_constCoeff_eq_zero.2 (L.isLineFlow.constantCoeff_eq i)
  have h2 : (N : ℕ∞) ≤ f.order := le_order fun d hd => hf d (by exact_mod_cast hd)
  calc ((Finsupp.single none m + Finsupp.mapDomain some u).degree : ℕ∞) = (m + u.degree : ℕ) := by
        simp only [map_add, Finsupp.degree_single, Finsupp.degree_mapDomain]
    _ < N := by exact_mod_cast hu
    _ = 1 * N := (one_mul _).symm
    _ ≤ _ := mul_le_mul' h1 h2

/-- **Intertwining.** The flow map on `tay'(x)` is `tay'` of the coefficients of `ψ(x)`, by the
uniqueness of maps out of `K'` that agree on the `p`-basis `u`. -/
theorem flowMap_coeff_tay' [Fact p.Prime] (m : ℕ) (x : Y.T.K') :
    L.flowMap.coeff m (Y.tay' x) = Y.tay' (PowerSeries.coeff m (L.ψ x)) := by
  have : CharP P p := (expChar_prime_iff (R := P) Fact.out).1 inferInstance
  have : CharP Y.T.K' p := RingHom.charP Y.T.K'.subtype Subtype.val_injective p
  have hφ := L.isLineFlow.hasSubst
  have hc (F : PowerSeries (MvPowerSeries (Fin (j + 1)) P)) :
      constantCoeff ((optionEquivLeft (Fin (j + 1)) P).symm F) =
        constantCoeff (PowerSeries.constantCoeff F) := by
    conv_rhs => rw [← (optionEquivLeft (Fin (j + 1)) P).apply_symm_apply F]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      ← coeff_zero_eq_constantCoeff_apply, coeff_coeff_optionEquivLeft,
      LineFlows.optionElim_eq_single_add_mapDomain]
    simp
  have h := Y.T.isOrthonormalPBasis_u.1.1.isRingPBasis.ringHom_mvPowerSeries_ext
    (α := (optionEquivLeft (Fin (j + 1)) P).symm.toRingEquiv.toRingHom.comp
      (L.flowMap.toRingHom.comp Y.tay'))
    (β := (optionEquivLeft (Fin (j + 1)) P).symm.toRingEquiv.toRingHom.comp
      ((PowerSeries.map Y.tay').comp L.ψ)) (fun g => ?_) (fun i => ?_)
  · have := congrArg (optionEquivLeft (Fin (j + 1)) P) (RingHom.congr_fun h x)
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_toRingEquiv, AlgEquiv.apply_symm_apply] at this
    rw [HasseSchmidtMap.coeff_apply, this, PowerSeries.coeff_map]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_toRingEquiv]
    rw [hc, hc, L.flowMap.constantCoeff_apply', ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, L.constantCoeff_ψ]
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_toRingEquiv]
    refine congrArg _ (PowerSeries.ext fun m => MvPowerSeries.ext fun v => ?_)
    rw [← HasseSchmidtMap.coeff_apply, PowerSeries.coeff_map]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [HasseSchmidtMap.coeff_zero_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        L.constantCoeff_ψ]
    · have hne : Finsupp.single none m + Finsupp.mapDomain some v ≠ 0 := fun h0 => by
        have := DFunLike.congr_fun h0 none
        rw [← LineFlows.optionElim_eq_single_add_mapDomain, Finsupp.optionElim_apply_none,
          Finsupp.coe_zero, Pi.zero_apply] at this
        omega
      rw [coeff_flowMap_coeff, Y.tay'_u, subst_add hφ, subst_C, subst_X hφ, map_add, coeff_C,
        ite_eq_right hne, zero_add, L.coeff_φ i m v hm]

/-- The flow map is iterative. On polynomials this follows from the intertwining, since
`X_i = tay'(u_i) - u_i`, and every series agrees with a polynomial in low degrees. -/
theorem isIterative_flowMap [Fact p.Prime] : L.flowMap.IsIterative := by
  have ha : HasSubst (fun _ : Unit => (X (Sum.inl ()) + X (Sum.inr ()) :
      MvPowerSeries (Unit ⊕ Unit) (MvPowerSeries (Fin (j + 1)) P))) :=
    hasSubst_of_constantCoeff_zero fun _ => by simp
  have hiff := L.flowMap.extendCoeffwise_apply_eq_subst_iff
  have hC (a : P) : ∀ m l, L.flowMap.coeff m (L.flowMap.coeff l (C a)) =
      ((m + l).choose l : MvPowerSeries (Fin (j + 1)) P) * L.flowMap.coeff (m + l) (C a) := by
    intro m l
    rcases eq_or_ne l 0 with rfl | hl
    · rw [L.flowMap_coeff_C 0, ite_eq_left rfl, add_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul]
    · rw [L.flowMap_coeff_C l, ite_eq_right hl, map_zero, L.flowMap_coeff_C,
        ite_eq_right (by omega), mul_zero]
  have htay (x : Y.T.K') : ∀ m l, L.flowMap.coeff m (L.flowMap.coeff l (Y.tay' x)) =
      ((m + l).choose l : MvPowerSeries (Fin (j + 1)) P) *
        L.flowMap.coeff (m + l) (Y.tay' x) := by
    intro m l
    rw [L.flowMap_coeff_tay', L.flowMap_coeff_tay', L.flowMap_coeff_tay', L.iterate, map_mul,
      map_natCast, Nat.choose_symm_add]
  let ι := MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin (j + 1)) (R := P)
  have hpoly : ((extendCoeffwise (σ := Unit) L.flowMap.toRingHom).comp L.flowMap.toRingHom).comp ι =
      (((substAlgHom ha).toRingHom).comp L.flowMap.toRingHom).comp ι := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [ι, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      exact (hiff _).2 (hC a)
    · have hX : (X i : MvPowerSeries (Fin (j + 1)) P) = Y.tay' (Y.T.u i) - C (Y.T.u i : P) := by
        rw [Y.tay'_u, add_sub_cancel_left]
      simp only [ι, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hX, map_sub, map_sub, map_sub, coe_substAlgHom, (hiff _).2 (htay _),
        (hiff _).2 (hC _)]
  intro m l f
  ext u
  obtain ⟨q, r, rfl, hr⟩ : ∃ (q : MvPolynomial (Fin (j + 1)) P) (r : MvPowerSeries _ P),
      f = (q : MvPowerSeries _ P) + r ∧
        ∀ v : Fin (j + 1) →₀ ℕ, v.degree < m + l + u.degree + 1 → coeff v r = 0 :=
    ⟨truncTotal (m + l + u.degree + 1) f,
      f - (truncTotal (m + l + u.degree + 1) f : MvPowerSeries _ P),
      (add_sub_cancel _ _).symm, fun v hv => by
        rw [map_sub, MvPolynomial.coeff_coe, coeff_truncTotal _ hv, sub_self]⟩
  have hq := (hiff q).1 (by
    simpa only [ι, RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom] using
      RingHom.congr_fun hpoly q) m l
  have h1 : coeff u (L.flowMap.coeff m (L.flowMap.coeff l r)) = 0 :=
    L.coeff_flowMap_coeff_eq_zero m (N := m + u.degree + 1)
      (fun v hv => L.coeff_flowMap_coeff_eq_zero l hr (by omega)) (by omega)
  have h2 : coeff u (L.flowMap.coeff (m + l) r) = 0 :=
    L.coeff_flowMap_coeff_eq_zero (m + l) hr (by omega)
  rw [map_add, map_add, map_add, map_add, h1, add_zero, hq, mul_add,
    ← map_natCast (C (σ := Fin (j + 1)) (R := P)), coeff_C_mul, map_add, coeff_C_mul,
    coeff_C_mul, h2, mul_zero, add_zero]

end LineFlow

end Model

end Singularity

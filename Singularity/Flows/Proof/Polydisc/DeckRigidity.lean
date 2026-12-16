/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.CompMul
import Singularity.Flows.Proof.Level.TowerQuotient
import Singularity.Flows.Proof.Polydisc.RescaleUnique

/-!
# Rigidity of polydisc automorphisms commuting with an etale map

Part of item F23 of the plan for Statement F (issue #1434), the uniqueness half of the deck
properties of a level.

Let `β` be a family of `j` series in `j` variables with integral coefficients whose Jacobian has
constant absolute value `|J|`. Two automorphisms `δ`, `δ'` of the closed unit polydisc with
`β ∘ δ = β = β ∘ δ'` that agree at one point `a` of the open unit polydisc are equal.

The proof has two steps.

* Local injectivity. Near `a` both `δ` and `δ'` move points by at most their distance to `a`,
  since their coefficients are integral. So for `|y - a| < |J|` the points `δ(y)` and `δ'(y)` are
  at distance less than `|J|`, and `β` takes the same value at both. Two points at distance less
  than `|J|` with the same image under `β` are equal, by the local uniqueness of zeros applied to
  `β - β(δ(y))`.
* Identity principle. A series with integral coefficients over a large field that vanishes on the
  points within `|c|` of `a` is `0`: translating by `a` and rescaling by `c` gives a series that
  vanishes on the whole open unit polydisc.

This lemma replaces `Singularity.Model.PowerSeriesModel.DeckProperties.eq_of_valueAt_map_eq`,
which uses the base change field of the deck properties itself, in the assembly of item F23. The
form for the deck transformations of a model needs a Jacobian of constant absolute value for the
base map, which is a separate input of item F23.

## Main results

* `Singularity.Polydisc.eq_of_valueAt_eq_of_lt`: local injectivity of `β` at scale `|J|`.
* `Singularity.Polydisc.eq_zero_of_valueAt_eq_zero_near`: the identity principle on a ball.
* `Singularity.Polydisc.eq_of_valueAt_eq_of_comp_eq`: the rigidity lemma.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

namespace Singularity.Polydisc

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- **Local injectivity.** Over a spherically complete field, an integral family `β` with a
Jacobian of constant absolute value `|J|` takes different values at two distinct points of the open
unit polydisc whose coordinates are at distance less than `|J|`. -/
theorem eq_of_valueAt_eq_of_lt (hsc : IsSphericallyComplete w)
    {β : Fin j → MvPowerSeries (Fin j) P} (hβ : ∀ m, HasIntegralCoeffs w (β m))
    (hJ : HasConstantNorm w (jacobian β)) {z z' : Fin j → P} (hz : InOpenUnitPolydisc w z)
    (hz' : InOpenUnitPolydisc w z') (h : ∀ m, valueAt w z (β m) = valueAt w z' (β m))
    (hlt : ∀ i, w (z i - z' i) < w (constantCoeff (jacobian β))) : z = z' := by
  set f : Fin j → MvPowerSeries (Fin j) P := fun m => β m - C (valueAt w z (β m)) with hfdef
  have hjac : jacobian f = jacobian β := by
    simp only [hfdef, jacobian, map_sub, pderiv_C, sub_zero]
  have hf : ∀ m, HasIntegralCoeffs w (f m) := fun m u => by
    rw [hfdef, map_sub]
    refine (w.map_sub _ _).trans (max_le (hβ m u) ?_)
    rw [coeff_C]
    split_ifs
    · exact (hasValueAt_valueAt hsc (hβ m) hz).valuation_le_of_coeff_le (hβ m) fun i => (hz i).le
    · simp
  refine eq_of_valueAt_eq_zero_of_lt hsc hf (by rw [hjac]; exact hJ) hz hz' (fun m => ?_)
    (fun m => ?_) (by rw [hjac]; exact hlt)
  · exact ((hasValueAt_valueAt hsc (hβ m) hz).sub_C _).valueAt_eq.trans (sub_self _)
  · change valueAt w z' (β m - C (valueAt w z (β m))) = 0
    rw [h m]
    exact ((hasValueAt_valueAt hsc (hβ m) hz').sub_C _).valueAt_eq.trans (sub_self _)

/-- **Identity principle on a ball.** Over a large valued field, a series with integral
coefficients whose value is `0` at every point of the open unit polydisc within distance `|c|` of
a point `a` of the open unit polydisc, for some `c ≠ 0` with `|c| ≤ 1`, is `0`. -/
theorem eq_zero_of_valueAt_eq_zero_near {k : Type*} [Field k] [Algebra k P]
    (hP : IsLargeValuedField k w) {f : MvPowerSeries (Fin j) P} (hf : HasIntegralCoeffs w f)
    {a : Fin j → P} (ha : InOpenUnitPolydisc w a) {c : P} (hc : c ≠ 0) (hc1 : w c ≤ 1)
    (h0 : ∀ y, InOpenUnitPolydisc w y → (∀ i, w (y i - a i) < w c) → valueAt w y f = 0) :
    f = 0 := by
  have hsc := hP.isSphericallyComplete
  have hcpos : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hc)
  set τ : Fin j → MvPowerSeries (Fin j) P := fun m => X m + C (a m) with hτdef
  have hτ : ∀ m, HasIntegralCoeffs w (τ m) := fun m u => by
    classical
    rw [hτdef, map_add]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [coeff_X]
      split_ifs <;> simp
    · rw [coeff_C]
      split_ifs
      · exact (ha m).le
      · simp
  have hτ0 : ∀ m, w (constantCoeff (τ m)) < 1 := fun m => by
    simpa [hτdef] using ha m
  -- the values of `τ` at `z` are `z + a`
  have hval : ∀ z : Fin j → P, (fun m => valueAt w z (τ m)) = z + a := fun z => by
    classical
    funext m
    exact ((hasValueAt_X z m).add (hasValueAt_C z (a m))).valueAt_eq
  have hcomp : ∀ z, InOpenUnitPolydisc w z → valueAt w z (comp w τ f) = valueAt w (z + a) f :=
    fun z hz => by rw [valueAt_comp hsc hτ hτ0 hf.isUnitBounded hz, hval]
  set g := comp w τ f
  have hg : HasIntegralCoeffs w g := HasIntegralCoeffs.comp hτ hf
  have hgc : IsUnitBounded w (rescale (fun _ => c) g) := by
    refine isUnitBounded_of_le (C := 1) fun u => ?_
    rw [coeff_rescale, map_mul, map_finsuppProd]
    refine mul_le_one' (Finset.prod_le_one fun i _ => ?_) (hg u)
    exact (map_pow w c _).trans_le (pow_le_one' hc1 _)
  have hr : rescale (fun _ => c) g = 0 := by
    refine eq_zero_of_forall_hasValueAt hP hgc fun z hz => hasValueAt_rescale_iff.2 ?_
    have hcz : InOpenUnitPolydisc w (c • z) := fun i => by
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left zero_le hc1).trans_lt (hz i)
    have hy := hasValueAt_valueAt hsc hg hcz
    rwa [hcomp _ hcz, h0 (c • z + a) (fun i => (w.map_add _ _).trans_lt (max_lt (hcz i) (ha i)))
      fun i => ?_] at hy
    rw [Pi.add_apply, add_sub_cancel_right, Pi.smul_apply, smul_eq_mul, map_mul]
    exact mul_lt_of_lt_one_right hcpos (hz i)
  have hg0 : g = 0 := by
    ext u
    have hu := congrArg (coeff u) hr
    rw [coeff_rescale, map_zero] at hu
    refine (mul_eq_zero.1 hu).resolve_left ?_
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hc
  refine eq_zero_of_forall_hasValueAt hP hf.isUnitBounded fun x hx => ?_
  have hxa : InOpenUnitPolydisc w (x - a) := fun i =>
    (w.map_sub _ _).trans_lt (max_lt (hx i) (ha i))
  have hx0 := hcomp _ hxa
  rw [sub_add_cancel, hg0, ← map_zero (C (σ := Fin j) (R := P)), valueAt_C] at hx0
  simpa [← hx0] using hasValueAt_valueAt hsc hf hx

/-- **Rigidity.** Over a large valued field, let `β` be an integral family whose Jacobian has
constant absolute value. Two automorphisms `δ`, `δ'` of the closed unit polydisc with
`β ∘ δ = β = β ∘ δ'` that agree at one point of the open unit polydisc are equal. -/
theorem eq_of_valueAt_eq_of_comp_eq {k : Type*} [Field k] [Algebra k P]
    (hP : IsLargeValuedField k w) {β δ δ' : Fin j → MvPowerSeries (Fin j) P}
    (hβ : ∀ m, HasIntegralCoeffs w (β m)) (hJ : HasConstantNorm w (jacobian β))
    (hδ : IsUnitPolydiscAutomorphism w δ) (hδ' : IsUnitPolydiscAutomorphism w δ')
    (hδβ : ∀ m, comp w δ (β m) = β m) (hδ'β : ∀ m, comp w δ' (β m) = β m)
    {a : Fin j → P} (ha : InOpenUnitPolydisc w a)
    (h : ∀ m, valueAt w a (δ m) = valueAt w a (δ' m)) : δ = δ' := by
  have hsc := hP.isSphericallyComplete
  set c := constantCoeff (jacobian β) with hcdef
  have hcpos : 0 < w c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hJ.1)
  have hc1 : w c ≤ 1 := by
    rw [hcdef, constantCoeff_jacobian, Matrix.det_apply']
    refine w.map_sum_le fun e _ => ?_
    have hs : w ((Equiv.Perm.sign e : ℤ) : P) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hs | hs <;> simp [hs]
    rw [map_mul, hs, one_mul, map_prod]
    exact Finset.prod_le_one fun i _ => hβ _ _
  funext m
  have hsub : HasIntegralCoeffs w (δ m - δ' m) := fun u => by
    rw [map_sub]
    exact (w.map_sub _ _).trans (max_le (hδ.1 m u) (hδ'.1 m u))
  refine sub_eq_zero.1 (eq_zero_of_valueAt_eq_zero_near hP hsub ha hJ.1 hc1 fun y hy hya => ?_)
  -- the values of `δ` and `δ'` at `y` are close to their common value at `a`
  set η : ℝ≥0 := Finset.univ.sup fun i => w (y i - a i)
  have hη : η < w c := (Finset.sup_lt_iff hcpos).2 fun i _ => hya i
  have hL : ∀ d : Fin j → MvPowerSeries (Fin j) P, (∀ i, HasIntegralCoeffs w (d i)) →
      ∀ i, w (valueAt w y (d i) - valueAt w a (d i)) ≤ η := fun d hd i => by
    have hy' : InOpenUnitPolydisc w (a + (y - a)) := by rwa [add_sub_cancel]
    have := valuation_valueAt_add_sub_le hsc (hd i) ha hy'
      (fun l => Finset.le_sup (f := fun i => w (y i - a i)) (Finset.mem_univ l)) (hη.le.trans hc1)
    rwa [add_sub_cancel, one_mul] at this
  have key : (fun l => valueAt w y (δ l)) = fun l => valueAt w y (δ' l) := by
    refine eq_of_valueAt_eq_of_lt hsc hβ hJ (inOpenUnitPolydisc_valueAt hsc hδ.1 hδ.2.1 hy)
      (inOpenUnitPolydisc_valueAt hsc hδ'.1 hδ'.2.1 hy) (fun l => ?_) (fun i => ?_)
    · rw [← valueAt_comp hsc hδ.1 hδ.2.1 (hβ l).isUnitBounded hy,
        ← valueAt_comp hsc hδ'.1 hδ'.2.1 (hβ l).isUnitBounded hy, hδβ, hδ'β]
    · have e : valueAt w y (δ i) - valueAt w y (δ' i) =
          (valueAt w y (δ i) - valueAt w a (δ i)) - (valueAt w y (δ' i) - valueAt w a (δ' i)) := by
        rw [h i]
        ring
      rw [e]
      exact ((w.map_sub _ _).trans (max_le (hL δ hδ.1 i) (hL δ' hδ'.1 i))).trans_lt hη
  have h1 := hasValueAt_iff_hasValuedSum.1 (hasValueAt_valueAt hsc (hδ.1 m) hy)
  have h2 := hasValueAt_iff_hasValuedSum.1 (hasValueAt_valueAt hsc (hδ'.1 m) hy)
  have h3 : HasValueAt w y (δ m - δ' m) (valueAt w y (δ m) - valueAt w y (δ' m)) :=
    hasValueAt_iff_hasValuedSum.2 ((h1.sub h2).congr fun u => by rw [← sub_mul, ← map_sub])
  rw [h3.valueAt_eq, congrFun key m, sub_self]

end Singularity.Polydisc

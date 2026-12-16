/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Level.TowerStep
import Singularity.Flows.Proof.Level.DeckDisplacementMax
import Singularity.Flows.Proof.Level.DeckOrderP
import Singularity.Flows.Proof.Level.OrderPCoordsAt

/-!
# The next member of a tower of invariants

This file is part of item F24 of the plan for Statement F (issue #1434). A finite `p`-group `Γ` acts
freely and homogeneously on the open unit polydisc through families `ρ a`. Given a stage `(H, W)` of
the quotient by `Γ` with `H` a proper normal subgroup, there is a next element `c`: central modulo
`H`, of order `p` modulo `H`, whose descent `c̄` to the coordinates `W` has Artin-Schreier
coordinates `V` with `c̄* V a₀ = V a₀ + π` and `c̄* V b = V b` for `b ≠ a₀`, where `0 < |π| < 1`.
The deck group of a model with the deck properties is such an action.

## Main definitions

* `Singularity.Polydisc.IsFreeHomogeneousAction`: a free homogeneous action of a finite `p`-group.

## Main results

* `Singularity.Polydisc.IsFreeHomogeneousAction.exists_next`: the next element and its coordinates.
* `Singularity.Model.PowerSeriesModel.DeckProperties.isFreeHomogeneousAction`: the deck group of a
  model with the deck properties acts freely and homogeneously.

## Proof

Take `c` central of order `p` modulo `H`. Its descent `c̄` has `c̄^p = X`, since `c^p ∈ H` fixes `W`
and substitution into `W` is injective. At a point `b` where `c` moves `W` the most, the point
`y = W(b)` and a coordinate `a₀` where `c̄` moves `y` the most give `π = c̄(y)_(a₀) - y_(a₀)`, and
the displacement of `c̄` is at most `|π|`, because substitution into `W` keeps sup norms. If `π = 0`
then `c` keeps the values of `W` at `b`, so by the fibre clause `c(b) = h(b)` for some `h ∈ H`, and
by freeness `c = h ∈ H`. So `π ≠ 0`, and the coordinates centred at `y` give `V`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

universe u

noncomputable section

namespace Singularity

namespace Polydisc

open Hull Model.PowerSeriesModel

variable {k P : Type u} [Field k] [Field P] [Algebra k P] {w : Valuation P ℝ≥0} {j p : ℕ}

variable (k w p) in
/-- **A free homogeneous action of a finite `p`-group** `Γ` on the open unit polydisc, through
automorphisms `ρ a` of the closed unit polydisc. The product `ρ (a * b)` is the substitution of
`ρ a` into `ρ b`: at a point `x` it sends `x` to `ρ a (ρ b (x))`, since
`valueAt x (ρ (a * b) m) = valueAt (ρ b (x)) (ρ a m)`. The action is free on the points of the
open unit polydisc, and the base family `β` with the set of the `ρ a` is homogeneous everywhere. -/
structure IsFreeHomogeneousAction (β : Fin j → MvPowerSeries (Fin j) P) {Γ : Type*} [Group Γ]
    (ρ : Γ → Fin j → MvPowerSeries (Fin j) P) : Prop where
  pGroup : IsPGroup p Γ
  one : ρ 1 = fun m => X m
  mul : ∀ a b, ρ (a * b) = compFamily w (ρ b) (ρ a)
  aut : ∀ a, IsUnitPolydiscAutomorphism w (ρ a)
  free : ∀ x, InOpenUnitPolydisc w x → ∀ a, (fun m => valueAt w x (ρ a m)) = x → a = 1
  homogeneous : IsHomogeneousEverywhere k w β (Set.range ρ)

/-- The trivial group acting through the identity family, with the base family `0`, is a free
homogeneous action: over a big extension, the translation `X + a` moves `0` to `a`. -/
example :
    IsFreeHomogeneousAction k w p 0 fun _ : Unit => fun m : Fin j => (X m : MvPowerSeries (Fin j) P)
    where
  pGroup _ := ⟨0, rfl⟩
  one := rfl
  mul _ _ := (compFamily_X_left _).symm
  aut _ := isUnitPolydiscAutomorphism_X w
  free _ _ _ _ := rfl
  homogeneous E a ha := by
    have hτ := isUnitPolydiscAutomorphism_pointShift ha
    refine ⟨RingEquiv.refl E.Q, pointShift a, fun m => by simp [pointShift], fun _ => rfl, hτ,
      fun m => by simpa using comp_C E.isLarge.isSphericallyComplete hτ.1 hτ.2.1 0, ?_, ?_⟩
    all_goals
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨u, rfl⟩, rfl⟩, fun m => ?_⟩
      simp only [map_X]
      rw [comp_X_apply, comp_X]

variable {Γ : Type*} [Group Γ] {ρ : Γ → Fin j → MvPowerSeries (Fin j) P}
  {β : Fin j → MvPowerSeries (Fin j) P}

/-- The powers of `a` act through the iterates of composition with `ρ a`. -/
theorem IsFreeHomogeneousAction.pow_eq (hρ : IsFreeHomogeneousAction k w p β ρ) (a : Γ) (n : ℕ) :
    ρ (a ^ n) = (compFamily w (ρ a))^[n] fun m => X m := by
  induction n with
  | zero => rw [pow_zero, hρ.one]; rfl
  | succ n ih => rw [pow_succ, hρ.mul, Function.iterate_succ_apply', ih]

/-- At a point of the open unit polydisc, `ρ (a * b)` acts as `ρ a` after `ρ b`. -/
theorem IsFreeHomogeneousAction.valueAt_mul (hρ : IsFreeHomogeneousAction k w p β ρ)
    (hsc : IsSphericallyComplete w) {x : Fin j → P} (hx : InOpenUnitPolydisc w x) (a b : Γ) :
    (fun m => valueAt w x (ρ (a * b) m)) =
      fun m => valueAt w (fun i => valueAt w x (ρ b i)) (ρ a m) := by
  rw [hρ.mul]
  exact funext fun m =>
    valueAt_comp hsc (hρ.aut b).1 (hρ.aut b).2.1
      (HasIntegralCoeffs.isUnitBounded ((hρ.aut a).1 m)) hx

variable [Fact p.Prime] [CharP P p]

/-- **The next element of a tower** (item F24). Let `Γ` act freely and homogeneously over a large
valued field of characteristic `p`, and let `(H, W)` be a stage of the quotient by `Γ` with `H`
a proper normal subgroup. There is `c ∉ H`, central of order `p` modulo `H`, with a descent `c̄` to
the coordinates `W` and coordinates `V` of the closed unit polydisc vanishing at the origin, with
`c̄* V a₀ = V a₀ + π` and `c̄* V b = V b` for `b ≠ a₀`, where `0 < |π| < 1`. -/
theorem IsFreeHomogeneousAction.exists_next [Finite Γ] (hρ : IsFreeHomogeneousAction k w p β ρ)
    (hP : IsLargeValuedField k w) {H : Subgroup Γ} [H.Normal] (hH : H ≠ ⊤) {r : ℕ}
    {W : Fin j → MvPowerSeries (Fin j) P}
    (hW : IsQuotientStage k w p (Set.range ρ) (ρ '' H) r W) :
    ∃ c : Γ, c ∉ H ∧ c ^ p ∈ H ∧ (∀ g, c * g * c⁻¹ * g⁻¹ ∈ H) ∧
      ∃ (cb V : Fin j → MvPowerSeries (Fin j) P) (a₀ : Fin j) (π : P), π ≠ 0 ∧ w π < 1 ∧
        IsUnitPolydiscAutomorphism w cb ∧ (∀ m, comp w (ρ c) (W m) = subst W (cb m)) ∧
        IsUnitPolydiscAutomorphism w V ∧ (∀ m, constantCoeff (V m) = 0) ∧
        comp w cb (V a₀) = V a₀ + C π ∧ ∀ b, b ≠ a₀ → comp w cb (V b) = V b := by
  have hsc := hP.isSphericallyComplete
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hWi : ∀ m, HasIntegralCoeffs w (W m) := hW.tower.hasIntegralCoeffs hp
  have hW0 : ∀ m, constantCoeff (W m) = 0 := hW.tower.constantCoeff_eq_zero hp
  have hW0' : ∀ m, w (constantCoeff (W m)) < 1 := fun m => by simp [hW0 m]
  have hWs : HasSubst W := hasSubst_of_constantCoeff_zero hW0
  obtain ⟨c, hcH, hcp, hcomm⟩ := exists_central_orderP hρ.pGroup H hH
  obtain ⟨cb, hcb, hdc⟩ := hW.descend (ρ c) ⟨c, rfl⟩
  -- `c̄^p = X`
  have hcbp : (compFamily w cb)^[p] (fun m => X m) = fun m => X m := funext fun m => by
    refine hW.tower.subst_injective
      (HasIntegralCoeffs.isUnitBounded ((comp_iterate hsc hcb p).1.1 m))
      (hasIntegralCoeffs_X (w := w) m).isUnitBounded ?_
    rw [← hW.tower.descend_iterate hsc (hρ.aut c) hcb hdc p m, ← hρ.pow_eq, subst_X hWs]
    exact hW.comp_eq ⟨c ^ p, hcp, rfl⟩ m
  -- a point `b` where `c` moves `W` the most, and the point `y = W(b)`
  obtain ⟨b, hb, hmax⟩ := exists_point_displacement_max hP (Set.finite_range ρ)
    (fun _ ⟨a, ha⟩ => ha ▸ hρ.aut a) hρ.homogeneous (Set.image_subset_range ρ H) ⟨r, hW.tower⟩
    hW.invariant ⟨c, rfl⟩
  set y : Fin j → P := fun m => valueAt w b (W m)
  have hy : InOpenUnitPolydisc w y := inOpenUnitPolydisc_valueAt hsc hWi hW0' hb
  have hval : ∀ m, valueAt w b (comp w (ρ c) (W m)) = valueAt w y (cb m) := fun m => by
    rw [hdc m, ← comp_eq_subst hW0, valueAt_comp hsc hWi hW0'
      (HasIntegralCoeffs.isUnitBounded (hcb.1 m)) hb]
  have : Nonempty (Fin j) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    refine hcH ?_
    rw [hρ.free 0 inOpenUnitPolydisc_zero c (funext fun m => (IsEmpty.false m).elim)]
    exact H.one_mem
  -- a coordinate `a₀` where `c̄` moves `y` the most
  obtain ⟨a₀, -, ha₀⟩ := Finset.exists_max_image Finset.univ
    (fun m => w (valueAt w y (cb m) - y m)) Finset.univ_nonempty
  set π := valueAt w y (cb a₀) - y a₀ with hπ
  have ha₀' : ∀ m, w (valueAt w y (cb m) - y m) ≤ w π := fun m => ha₀ m (Finset.mem_univ _)
  have hm : ∀ m, unitNorm w (cb m - X m) ≤ w π := fun m => by
    have hd : HasIntegralCoeffs w (cb m - X m) := fun u => by
      rw [map_sub]
      exact w.map_sub_le (hcb.1 m u) (hasIntegralCoeffs_X (w := w) m u)
    rw [← hW.tower.unitNorm_subst hd.isUnitBounded, subst_sub hWs, subst_X hWs, ← hdc m]
    refine (hmax m).trans ?_
    simp only [hval]
    exact NNReal.coe_le_coe.2 (Finset.sup_le fun m' _ => ha₀' m')
  have hπ0 : π ≠ 0 := by
    intro h0
    have he : ∀ m, valueAt w b (W m) = valueAt w (fun i => valueAt w b (ρ c i)) (W m) := fun m => by
      rw [← valueAt_comp hsc (hρ.aut c).1 (hρ.aut c).2.1 (hWi m).isUnitBounded hb, hval m]
      have h1 := ha₀' m
      rw [h0, map_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at h1
      exact h1.symm
    have hcbx := inOpenUnitPolydisc_valueAt hsc (hρ.aut c).1 (hρ.aut c).2.1 hb
    obtain ⟨_, ⟨h, hh, rfl⟩, hδ⟩ := (hW.fibre (BigIsometricExtension.self hP) b _ hb hcbx).1 he
    have hδ' : (fun m => valueAt w b (ρ c m)) = fun m => valueAt w b (ρ h m) := hδ
    refine hcH ((inv_mul_eq_one.1 (hρ.free b hb (h⁻¹ * c) ?_)) ▸ hh)
    rw [hρ.valueAt_mul hsc hb, hδ', ← hρ.valueAt_mul hsc hb, inv_mul_cancel, hρ.one]
    exact funext fun m => valueAt_X w b m
  have hπ1 : w π < 1 := lt_of_le_of_lt (w.map_sub _ _)
    (max_lt (inOpenUnitPolydisc_valueAt hsc hcb.1 hcb.2.1 hy a₀) (hy a₀))
  obtain ⟨V, hV, hV0, hVa, hVb⟩ := exists_coords_of_orderP_at hsc hcb hπ0
    (Real.iSup_le hm (NNReal.coe_nonneg _)) hcbp hy hπ.symm
  exact ⟨c, hcH, hcp, hcomm, cb, V, a₀, π, hπ0, hπ1, hcb, hdc, hV, hV0, hVa, hVb⟩

end Polydisc

namespace Model

open Polydisc

namespace PowerSeriesModel

variable {k K P : Type u} [Field k] [Field K] [Field P] [Algebra k K] [Algebra k P] {p : ℕ}
  {w : Valuation P ℝ≥0} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K}
  {S : PowerSeriesModel p w η t j} {hj : j ≤ n}

/-- **The deck group acts freely and homogeneously.** Over a spherically complete field of
characteristic `p`, the deck transformations of a model with the deck properties, with the deck
group and the base map, form a free homogeneous action. Here the product `a * b` of the deck group
is the substitution of `a` into `b`, so `ρ` is the inclusion. -/
theorem DeckProperties.isFreeHomogeneousAction [Fact p.Prime] [CharP P p]
    (hD : S.DeckProperties hj) (hsc : IsSphericallyComplete w) :
    letI := hD.group hsc
    IsFreeHomogeneousAction k w p (S.baseMap hj) fun a : S.DeckTransformations hj => a.1 := by
  let := hD.group hsc
  have hset : Set.range (fun a : S.DeckTransformations hj => a.1) =
      {δ | S.IsDeckTransformation hj δ ∧ displacementNorm w δ ≤ 1} :=
    Set.ext fun δ => ⟨fun ⟨a, ha⟩ => ha ▸ ⟨a.2, (hD.displacementNorm_lt _ a.2).le⟩,
      fun h => ⟨⟨δ, h.1⟩, rfl⟩⟩
  refine ⟨hD.isPGroup hsc, hD.group_one_val hsc, fun a b => hD.group_mul_val hsc a b,
    fun a => a.2.1, fun x hx a ha => ?_, hset ▸ hD.isHomogeneousEverywhere 1⟩
  exact Subtype.ext (hD.free x hx _ _ a.2 (S.isDeckTransformation_X hj)
    (ha.trans (funext fun m => (valueAt_X w x m).symm)))

end PowerSeriesModel

end Model

end Singularity

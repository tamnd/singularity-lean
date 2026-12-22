/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Wound.TaylorExpansion
import Singularity.Flows.Proof.Level.CompMul
import Singularity.Flows.Proof.Level.OrderPOperator
import Singularity.Flows.Proof.Level.OrderPCoordsAt
import Singularity.Flows.Proof.Level.Isometric.BaseChange

/-!
# Coefficient bounds for Taylor maps in base coordinates

This file proves the coefficient bound of item F36 (Vis) of the plan for Statement F
(issue #1434):
over a large field, if the base map `β` is homogeneous and a bound on the constant terms of one
coefficient of a Taylor map in the coordinates `β` holds for all integral series killed at a set of
indices, the same bound holds for all coefficients.

## Main definitions

* `Singularity.Polydisc.compUnitBounded`: composition with an integral family whose constant terms
  lie in the open unit polydisc, as a ring endomorphism of the bounded series.
* `Singularity.Polydisc.mapUnitBounded`: an isometric automorphism of `P` applied to coefficients,
  as a ring endomorphism of the bounded series.

## Main results

* `Singularity.Model.IsTaylorInBaseCoords.coeff_apply_of_fixes_base`: over a perfect field, a
  ring endomorphism `S` of the bounded series fixing `β` commutes with every coefficient of a
  Taylor map `T` in the coordinates `β`: the coefficient at `K` of `T(S f)` is `S` of the
  coefficient at `K` of `T(f)`.
* `Singularity.Model.IsTaylorInBaseCoords.valuation_coeff_le_of_killed`: the coefficient bound.

## Proof

Commuting: on the bounded series `B` the map `T` has coefficients in `B`, so it gives a ring map
`T_B : B → B[[Y]]`. The two ring maps `T_B ∘ S` and `S ∘ T_B` (with `S` on coefficients) have the
constant terms `S`, and they agree on `β`, where both give `β + Y`. Over a perfect field the
variables generate `B` over `B^p`, the divided derivatives give a ring map `B → B[[Y]]` sending
`X_m` to `X_m + Y_m`, and the linear part of `β` under it has the Jacobian as determinant, a unit
in `B`. So `Singularity.Model.ringHom_mvPowerSeries_ext_of_coords` gives `T_B ∘ S = S ∘ T_B`.

Bound: let `h` be the coefficient at `K` of `T(f)` and let `a` be a point of the open unit
polydisc. Homogeneity over the field itself gives an isometric automorphism `g` and an
automorphism `τ` of the unit polydisc centred at `a` with `β ∘ τ = g(β)`. Then
`S = g⁻¹ ∘ (· ∘ τ)` fixes `β`, keeps integral series integral and keeps the coefficients at the
indices of the set equal to `0`, by the commuting result. So the hypothesis bounds the constant
term of `S(h)`, which is `g⁻¹` of the value of `h` at `a`. Bounds on all values bound all
coefficients over a large field (`Singularity.Polydisc.valuation_coeff_le_of_forall_valueAt`),
and a large field is algebraically closed, hence perfect.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries NNReal

noncomputable section

universe u

namespace Singularity

namespace Polydisc

section Endomorphisms

variable {P : Type*} [Field P] {w : Valuation P ℝ≥0} {j : ℕ}

/-- Composition `f ↦ f ∘ τ` with an integral family `τ` whose constant terms lie in the open unit
polydisc, as a ring endomorphism of the series bounded on the closed unit polydisc. -/
def compUnitBounded (hsc : IsSphericallyComplete w) {τ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : ∀ m, HasIntegralCoeffs w (τ m)) (hτ0 : ∀ m, w (constantCoeff (τ m)) < 1) :
    unitBoundedSubring (Fin j) w →+* unitBoundedSubring (Fin j) w where
  toFun f := ⟨comp w τ f, IsUnitBounded.comp hτ f.2⟩
  map_one' := Subtype.ext (comp_one τ)
  map_mul' f g := Subtype.ext (comp_mul hsc hτ hτ0 f.2 g.2)
  map_zero' := Subtype.ext (by simpa using comp_C hsc hτ hτ0 0)
  map_add' f g := Subtype.ext (comp_add hsc hτ hτ0 f.2 g.2)

theorem coe_compUnitBounded (hsc : IsSphericallyComplete w) {τ : Fin j → MvPowerSeries (Fin j) P}
    (hτ : ∀ m, HasIntegralCoeffs w (τ m)) (hτ0 : ∀ m, w (constantCoeff (τ m)) < 1)
    (f : unitBoundedSubring (Fin j) w) :
    (compUnitBounded hsc hτ hτ0 f : MvPowerSeries (Fin j) P) = comp w τ f :=
  rfl

/-- An automorphism `g` of `P` preserving absolute values, applied to the coefficients, as a ring
endomorphism of the series bounded on the closed unit polydisc. -/
def mapUnitBounded (g : P ≃+* P) (hg : ∀ x, w (g x) = w x) :
    unitBoundedSubring (Fin j) w →+* unitBoundedSubring (Fin j) w :=
  ((MvPowerSeries.map (g : P →+* P)).comp (unitBoundedSubring (Fin j) w).subtype).codRestrict _
    fun f => IsUnitBounded.map (g : P →+* P) hg f.2

theorem coe_mapUnitBounded (g : P ≃+* P) (hg : ∀ x, w (g x) = w x)
    (f : unitBoundedSubring (Fin j) w) :
    (mapUnitBounded g hg f : MvPowerSeries (Fin j) P) = MvPowerSeries.map (g : P →+* P) f :=
  rfl

end Endomorphisms

end Polydisc

namespace Model

open Polydisc Hull PowerSeriesModel

variable {P : Type u} [Field P] {w : Valuation P ℝ≥0} {j : ℕ} {β : Fin j → MvPowerSeries (Fin j) P}

/-- **Ring maps fixing the base commute with Taylor maps.** Over a perfect field, let `β` be bounded
on the closed unit polydisc with a Jacobian of constant absolute value, and let `T` be a Taylor map
in the coordinates `β`. A ring endomorphism `S` of the bounded series fixing every `β_m` satisfies
`T(S f)_K = S(T(f)_K)` for every bounded `f`. -/
theorem IsTaylorInBaseCoords.coeff_apply_of_fixes_base {p : ℕ} [Fact p.Prime] [CharP P p]
    [PerfectRing P p]
    {T : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P)}
    (hβ : ∀ m, IsUnitBounded w (β m)) (hJ : HasConstantNorm w (jacobian β))
    (hT : IsTaylorInBaseCoords β T)
    (S : unitBoundedSubring (Fin j) w →+* unitBoundedSubring (Fin j) w)
    (hS : ∀ m, S ⟨β m, hβ m⟩ = ⟨β m, hβ m⟩) (f : unitBoundedSubring (Fin j) w)
    (K : Fin j →₀ ℕ) :
    coeff K (T (S f)) = S ⟨coeff K (T f), hT.isUnitBounded_coeff_apply (p := p) hβ hJ f.2 K⟩ := by
  have : CharP (unitBoundedSubring (Fin j) w) p := charP_unitBoundedSubring
  let F : unitBoundedSubring (Fin j) w → MvPowerSeries (Fin j) (unitBoundedSubring (Fin j) w) :=
    fun f I => ⟨coeff I (T f), hT.isUnitBounded_coeff_apply (p := p) hβ hJ f.2 I⟩
  have hF : ∀ f, MvPowerSeries.map (unitBoundedSubring (Fin j) w).subtype (F f) = T f :=
    fun f => by
      ext I
      rw [coeff_map]
      rfl
  have hF0 : ∀ f, constantCoeff (F f) = f := fun f => Subtype.ext <| by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (coeff_zero_eq_constantCoeff_apply _).trans (hT.1 f)
  have hFβ : ∀ m, F ⟨β m, hβ m⟩ = C ⟨β m, hβ m⟩ + X m := fun m => map_subtype_injective <| by
    rw [hF, map_add, map_C, map_X]
    exact hT.2 m
  let TB : unitBoundedSubring (Fin j) w →+* MvPowerSeries (Fin j) (unitBoundedSubring (Fin j) w) :=
    { toFun := F
      map_one' := map_subtype_injective <| by simp only [hF, Subring.coe_one, map_one]
      map_mul' := fun f g => map_subtype_injective <| by
        simp only [hF, Subring.coe_mul, map_mul]
      map_zero' := map_subtype_injective <| by simp only [hF, Subring.coe_zero, map_zero]
      map_add' := fun f g => map_subtype_injective <| by
        simp only [hF, Subring.coe_add, map_add] }
  have hsub : ((seriesLinearPart fun a =>
      hasseUnitBounded (⟨β a, hβ a⟩ : unitBoundedSubring (Fin j) w)).det :
        MvPowerSeries (Fin j) P) = jacobian β := by
    change (unitBoundedSubring (Fin j) w).subtype _ = _
    rw [RingHom.map_det, jacobian]
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, seriesLinearPart, Matrix.of_apply,
      coeff_hasseUnitBounded, Subring.coe_subtype, hasseDeriv_single_one_eq_pderiv]
  have hdet : IsUnit (seriesLinearPart fun a =>
      hasseUnitBounded (⟨β a, hβ a⟩ : unitBoundedSubring (Fin j) w)).det :=
    IsUnit.of_mul_eq_one ⟨_, isUnitBounded_of_le hJ.valuation_coeff_inv_le⟩ <| Subtype.ext <| by
      rw [Subring.coe_mul, hsub, Subring.coe_one]
      exact MvPowerSeries.mul_inv_cancel _ hJ.1
  have h := ringHom_mvPowerSeries_ext_of_coords mem_frobeniusAdjoin_unitBoundedSubring
    constantCoeff_hasseUnitBounded hasseUnitBounded_X hdet (Φ := TB.comp S)
    (Φ' := (MvPowerSeries.map S).comp TB)
    (fun g => by
      change constantCoeff (F (S g)) = constantCoeff (MvPowerSeries.map S (F g))
      rw [hF0, constantCoeff_map, hF0])
    fun m => by
      change F (S ⟨β m, hβ m⟩) = MvPowerSeries.map S (F ⟨β m, hβ m⟩)
      rw [hS, hFβ, map_add, map_C, map_X, hS]
  have h2 := congrArg (fun G => ((coeff K G : unitBoundedSubring (Fin j) w) :
    MvPowerSeries (Fin j) P)) (RingHom.congr_fun h f)
  simp only [RingHom.comp_apply, coeff_map] at h2
  exact h2

/-- **Coefficient bound from killed coefficients.** Over a large field `P` of characteristic `p`,
let `β` be bounded on the closed unit polydisc, homogeneous everywhere, with a Jacobian of constant
absolute value, and let `T` be a Taylor map in the coordinates `β`. If `c` bounds the constant term
of the coefficient at `K` of `T(f)` for every integral `f` whose coefficients at the indices in
`𝒦` vanish, then `c` bounds every coefficient of it. -/
theorem IsTaylorInBaseCoords.valuation_coeff_le_of_killed {k : Type u} [Field k] [Algebra k P]
    {p : ℕ} [Fact p.Prime] [CharP P p] (hP : IsLargeValuedField k w)
    {T : MvPowerSeries (Fin j) P →ₐ[P] MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P)}
    (hβ : ∀ m, IsUnitBounded w (β m)) (hJ : HasConstantNorm w (jacobian β))
    (hhom : IsHomogeneousEverywhere k w β ∅) (hT : IsTaylorInBaseCoords β T)
    (𝒦 : Set (Fin j →₀ ℕ)) (K : Fin j →₀ ℕ) (c : ℝ≥0)
    (hc : ∀ f, HasIntegralCoeffs w f → (∀ K' ∈ 𝒦, coeff K' (T f) = 0) →
      w (constantCoeff (coeff K (T f))) ≤ c)
    {f : MvPowerSeries (Fin j) P} (hf : HasIntegralCoeffs w f)
    (hker : ∀ K' ∈ 𝒦, coeff K' (T f) = 0) (I : Fin j →₀ ℕ) :
    w (coeff I (coeff K (T f))) ≤ c := by
  have : ExpChar P p := (expChar_prime_iff (R := P) ‹Fact p.Prime›.out).mpr inferInstance
  have := hP.isAlgClosed
  have : PerfectRing P p := PerfectField.toPerfectRing p
  have hsc := hP.isSphericallyComplete
  have hh := hT.isUnitBounded_coeff_apply (p := p) hβ hJ hf.isUnitBounded K
  refine valuation_coeff_le_of_forall_valueAt hP hh (fun z hz => ?_) I
  obtain ⟨g, τ, hτz, hg, hτ, hgβ, -⟩ := hhom (BigIsometricExtension.self hP) z hz
  -- Over the field itself the extension is `P`, but only up to unfolding.
  let g₀ : P ≃+* P := g
  let τ₀ : Fin j → MvPowerSeries (Fin j) P := τ
  have hτz' : ∀ m, constantCoeff (τ₀ m) = z m := hτz
  have hτi : ∀ m, HasIntegralCoeffs w (τ₀ m) := hτ.1
  have hτ0 : ∀ m, w (constantCoeff (τ₀ m)) < 1 := hτ.2.1
  have hg' : ∀ x, w ((g₀.symm : P →+* P) x) = w x := fun x => by
    have h1 : w (g₀ (g₀.symm x)) = w (g₀.symm x) := hg (g.symm x)
    rw [g₀.apply_symm_apply] at h1
    exact h1.symm
  let S := (mapUnitBounded g₀.symm hg').comp (compUnitBounded hsc hτi hτ0)
  have hSeq : ∀ x : unitBoundedSubring (Fin j) w, (S x : MvPowerSeries (Fin j) P) =
      MvPowerSeries.map (g₀.symm : P →+* P) (comp w τ₀ x) := fun x => rfl
  have hS : ∀ m, S ⟨β m, hβ m⟩ = ⟨β m, hβ m⟩ := fun m => Subtype.ext <| by
    have h1 : comp w τ₀ (MvPowerSeries.map (RingHom.id P) (β m)) =
        MvPowerSeries.map (g₀ : P →+* P) (MvPowerSeries.map (RingHom.id P) (β m)) := hgβ m
    rw [MvPowerSeries.map_id, RingHom.id_apply] at h1
    rw [hSeq]
    change MvPowerSeries.map (g₀.symm : P →+* P) (comp w τ₀ (β m)) = β m
    rw [h1]
    ext u
    simp
  have hS0 : ∀ x : unitBoundedSubring (Fin j) w, (x : MvPowerSeries (Fin j) P) = 0 →
      (S x : MvPowerSeries (Fin j) P) = 0 := fun x hx => by
    rw [show x = 0 from Subtype.ext hx, map_zero, ZeroMemClass.coe_zero]
  have hSf : HasIntegralCoeffs w (S ⟨f, hf.isUnitBounded⟩ : MvPowerSeries (Fin j) P) := by
    rw [hSeq]
    exact HasIntegralCoeffs.map (g₀.symm : P →+* P) hg' (HasIntegralCoeffs.comp hτi hf)
  have hc' := hc _ hSf fun K' hK' =>
    (hT.coeff_apply_of_fixes_base (p := p) hβ hJ S hS _ K').trans (hS0 _ (hker K' hK'))
  rw [hT.coeff_apply_of_fixes_base (p := p) hβ hJ S hS, hSeq] at hc'
  change w (constantCoeff (MvPowerSeries.map (g₀.symm : P →+* P) (comp w τ₀ (coeff K (T f))))) ≤ c
    at hc'
  rw [constantCoeff_map, hg', constantCoeff_comp hsc hτi hτ0 hh] at hc'
  simpa only [hτz'] using hc'

end Model

end Singularity

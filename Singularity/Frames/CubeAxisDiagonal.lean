/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CubeCells
import Singularity.Frames.TorusCoefficients

/-!
# The torus axes on the coordinates of a homogeneous cell

This file is part of item PC.9 of Statement P on issue #1432, for Step 4 of the proof of Theorem 7.12 (the cell decomposition) of Volume 10. Let `C` be a cube frame, `τ` a torus expansion of the link frame of `C` and `θ_m = torusAxis m ∘ τ` its axis `m`. Carry `θ_m` along a ring map `ι` from the function field of `C` to a ring `L`, as a map `θ : L → L⟦T⟧` with `θ (ι q) = ι (θ_m q)`.

For `q` in the weight space `K_l` the axis acts diagonally: `θ (ι q) = ι q · (1 + T)^(l_m)`, where `(1 + T)^(l_m)` is the power of the unit `1 + T` of `ℤ⟦T⟧`, also for `l_m < 0` (`CubeFrame.axis_lift_eq_of_mem_weight`). This is the formula `IsTorusExpansion.axis` with the denominator cleared.

At a cell of cell data whose ring is homogeneous (`CubeFrame.IsHomogeneousRing`), every coordinate lies in a weight space (`CellData.coord_mem_weight`), so every coordinate `ξ_i` has `θ (ι ξ_i) = ι ξ_i · u_i` with `u_i ∈ ℤ⟦T⟧` of constant coefficient `1` (`CubeFrame.CellData.axis_lift_coord`). This is condition (J) for the torus axes in diagonal form. Homogeneity of the ring is a hypothesis; it is not proved here.

## Main results

* `Singularity.LinkFrame.CubeFrame.axis_lift_eq_of_mem_weight`: the carried axis on an element of a weight space.
* `Singularity.LinkFrame.CubeFrame.CellData.axis_lift_coord`: the carried axis on the coordinates of a homogeneous cell.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame.CubeFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {S : Finset Patching.Var}

/-- The unit `1 + T` of `ℤ⟦T⟧`. -/
noncomputable def onePlusX : (PowerSeries ℤ)ˣ :=
  ((isUnit_iff_constantCoeff (φ := (1 + PowerSeries.X : PowerSeries ℤ))).2 (by simp)).unit

theorem val_onePlusX : (onePlusX : PowerSeries ℤ) = 1 + PowerSeries.X :=
  IsUnit.unit_spec _

/-- `(1 + T)^a (1 + T)^((-a)⁺) = (1 + T)^(a⁺)` in `ℤ⟦T⟧`. -/
theorem val_onePlusX_zpow_mul (a : ℤ) :
    ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) * (1 + PowerSeries.X) ^ (-a).toNat =
      (1 + PowerSeries.X) ^ a.toNat := by
  have h : onePlusX ^ a * onePlusX ^ (-a).toNat = onePlusX ^ a.toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 1
    omega
  have h' := congrArg Units.val h
  rwa [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_onePlusX] at h'

variable (C : A.CubeFrame S) {τ : C.frame.X.functionField →+* MvPowerSeries (Fin C.frame.rank) C.frame.X.functionField}
  {L : Type*} [CommRing L] (ι : C.frame.X.functionField →+* L) (θ : L →+* PowerSeries L)

/-- **The axis on a weight space.** For `q ∈ K_l` the axis `θ_m` carried along `ι` multiplies `ι q` by the image of `(1 + T)^(l_m)`, a power series with integer coefficients and constant coefficient `1`. -/
theorem axis_lift_eq_of_mem_weight (hτ : C.frame.IsTorusExpansion τ) (m : Fin C.frame.rank)
    (hθ : ∀ q, θ (ι q) = PowerSeries.map ι ((torusAxis m).comp τ q))
    {l : Fin C.frame.rank → ℤ} {q : C.frame.X.functionField} (hq : q ∈ C.frame.weight l) :
    θ (ι q) = PowerSeries.C (ι q) *
      PowerSeries.map (Int.castRingHom L) ((onePlusX ^ l m : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  have hax := congrArg (PowerSeries.map ι) (hτ.axis m l q hq)
  simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X, PowerSeries.map_C] at hax
  rw [← hθ] at hax
  have hu := congrArg (PowerSeries.map (Int.castRingHom L)) (val_onePlusX_zpow_mul (l m))
  simp only [map_mul, map_pow, map_add, map_one, PowerSeries.map_X] at hu
  have hunit : IsUnit ((1 + PowerSeries.X : PowerSeries L) ^ (-l m).toNat) :=
    (isUnit_iff_constantCoeff.2 (by simp)).pow _
  refine hunit.mul_left_injective ?_
  dsimp only
  rw [hax, mul_assoc, hu]

/-- The power series `(1 + T)^a` has constant coefficient `1`. -/
theorem constantCoeff_onePlusX_zpow (a : ℤ) :
    constantCoeff ((onePlusX ^ a : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 := by
  have h := congrArg constantCoeff (val_onePlusX_zpow_mul a)
  simpa using h

variable {C} {w : A.Link} {Q : Set (Patching.Var → ℝ)} {Ξ : C.frame.X.IdealSheafData}

/-- **(J) for the torus axes at a homogeneous cell.** If the ring of the cell `γ` is homogeneous, then the axis `θ_m` carried along `ι` acts diagonally on the coordinates: `θ (ι ξ_i) = ι ξ_i · u_i` with `u_i ∈ ℤ⟦T⟧` of constant coefficient `1`. -/
theorem CellData.axis_lift_coord (CD : C.CellData w Q Ξ) (hτ : C.frame.IsTorusExpansion τ)
    (m : Fin C.frame.rank) (hθ : ∀ q, θ (ι q) = PowerSeries.map ι ((torusAxis m).comp τ q))
    (γ : CD.Cell) (hR : C.IsHomogeneousRing (CD.chart γ).ring) (i : Fin (CD.chart γ).d) :
    ∃ u : PowerSeries ℤ, constantCoeff u = 1 ∧ θ (ι ((CD.chart γ).coord i)) =
      PowerSeries.C (ι ((CD.chart γ).coord i)) * PowerSeries.map (Int.castRingHom L) u := by
  obtain ⟨l, hl⟩ := CD.coord_mem_weight γ hR i
  exact ⟨_, constantCoeff_onePlusX_zpow (l m), axis_lift_eq_of_mem_weight C ι θ hτ m hθ hl⟩

end LinkFrame.CubeFrame

end Singularity

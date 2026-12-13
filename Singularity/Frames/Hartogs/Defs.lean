/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Flows that preserve a subring

This file holds the definitions of step (G19) of item PC.7f of the plan for Statement P (issue #1432). Let `k ⊆ K` be fields and let `τ : K → K[[σ]]` be a `k`-algebra map, a flow.

* `Singularity.Hartogs.PreservesSubring τ A`: every coefficient of `τ f` lies in `A` for `f ∈ A`.
* `Singularity.Hartogs.MapsToUnitMultiple τ A b`: `τ b = b U` for a series `U` over `A` with constant term `1`.
* `Singularity.Hartogs.IsBoundarySection z p b`: `b ∈ z` divides a power of `p` in `z`.
* `Singularity.Hartogs.invPowSubring z p`: the subring `z[1/p]` of `K`, the `f` with `p^n f ∈ z` for some `n`.

A series has all its coefficients in a subring `A` exactly when it is the image of a series over `A` (`Singularity.Hartogs.mem_range_map_subtype_iff`), and such a series whose constant term is a unit of `A` has an inverse over `A` (`Singularity.Hartogs.exists_mul_eq_one_of_mem_range`).
-/

open MvPowerSeries

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

/-- The flow `τ` preserves the subring `A`: every coefficient of `τ f`, `f ∈ A`, lies in `A`. -/
def PreservesSubring (τ : K →ₐ[k] MvPowerSeries σ K) (A : Subring K) : Prop :=
  ∀ f ∈ A, ∀ d, coeff d (τ f) ∈ A

/-- `τ b = b U` with `U` a series over `A` with constant term `1`, a unit of `A[[σ]]`. -/
def MapsToUnitMultiple (τ : K →ₐ[k] MvPowerSeries σ K) (A : Subring K) (b : K) : Prop :=
  ∃ U : MvPowerSeries σ K, (∀ d, coeff d U ∈ A) ∧ constantCoeff U = 1 ∧ τ b = C b * U

/-- `b` is a boundary section of `z` for `p`: `b ∈ z` divides a power of `p` in `z`. -/
def IsBoundarySection (z : Subring K) (p b : K) : Prop :=
  b ∈ z ∧ ∃ n : ℕ, ∃ c ∈ z, p ^ n = b * c

/-- The subring `z[1/p]` of `K`: the `f` with `p^n f ∈ z` for some `n`. -/
def invPowSubring (z : Subring K) {p : K} (hp : p ∈ z) : Subring K where
  carrier := {f | ∃ n : ℕ, p ^ n * f ∈ z}
  mul_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [show p ^ (m + n) * (f * g) = p ^ m * f * (p ^ n * g) by ring]
    exact z.mul_mem hm hn
  one_mem' := ⟨0, by rw [pow_zero, mul_one]; exact z.one_mem⟩
  add_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [show p ^ (m + n) * (f + g) = p ^ n * (p ^ m * f) + p ^ m * (p ^ n * g) by ring]
    exact z.add_mem (z.mul_mem (z.pow_mem hp n) hm) (z.mul_mem (z.pow_mem hp m) hn)
  zero_mem' := ⟨0, by rw [mul_zero]; exact z.zero_mem⟩
  neg_mem' := by
    rintro f ⟨n, hn⟩
    exact ⟨n, by rw [mul_neg]; exact z.neg_mem hn⟩

theorem mem_invPowSubring {z : Subring K} {p : K} (hp : p ∈ z) (f : K) :
    f ∈ invPowSubring z hp ↔ ∃ n : ℕ, p ^ n * f ∈ z :=
  Iff.rfl

theorem le_invPowSubring {z : Subring K} {p : K} (hp : p ∈ z) : z ≤ invPowSubring z hp :=
  fun f hf => (mem_invPowSubring hp f).2 ⟨0, by rwa [pow_zero, one_mul]⟩

/-- A series has its coefficients in `A` exactly when it is the image of a series over `A`. -/
theorem mem_range_map_subtype_iff (A : Subring K) (F : MvPowerSeries σ K) :
    F ∈ (MvPowerSeries.map A.subtype).range ↔ ∀ d, coeff d F ∈ A := by
  constructor
  · rintro ⟨G, rfl⟩ d
    rw [coeff_map]
    exact (coeff d G).2
  · intro h
    exact ⟨(fun d => ⟨coeff d F, h d⟩ : MvPowerSeries σ A), by ext d; rfl⟩

/-- A series over `A` whose constant term is a unit of `A` has an inverse over `A`. -/
theorem exists_mul_eq_one_of_mem_range {A : Subring K} {F : MvPowerSeries σ K}
    (hF : F ∈ (MvPowerSeries.map A.subtype).range) (h0 : constantCoeff F ≠ 0)
    (hinv : (constantCoeff F)⁻¹ ∈ A) :
    ∃ H ∈ (MvPowerSeries.map A.subtype).range, F * H = 1 := by
  obtain ⟨G, rfl⟩ := hF
  have hc : IsUnit (constantCoeff G) := isUnit_iff_exists_inv.mpr
    ⟨⟨_, hinv⟩, Subtype.ext (by exact mul_inv_cancel₀ h0)⟩
  obtain ⟨H, hGH⟩ := isUnit_iff_exists_inv.mp (isUnit_iff_constantCoeff.mpr hc)
  exact ⟨MvPowerSeries.map A.subtype H, ⟨H, rfl⟩, by rw [← map_mul, hGH, map_one]⟩

end Singularity.Hartogs

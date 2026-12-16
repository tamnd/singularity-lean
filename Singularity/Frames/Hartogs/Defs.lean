/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Flows that preserve a subring

This file holds the definitions of step (G19) of item PC.7f of the plan for Statement P (issue #1432). Let `k ⊆ K` be fields and let `τ : K → K[[σ]]` be a `k`-algebra map, a flow.

* `Singularity.Hartogs.PreservesSubring τ A`: every coefficient of `τ f` lies in `A` for `f ∈ A`.
* `Singularity.Hartogs.MapsToUnitMultiple τ A b`: `τ b = b U` for a series `U` over `A` with constant term `1`.
* `Singularity.Hartogs.IsBoundarySection z p b`: `b ∈ z` divides a power of `p` in `z`.
* `Singularity.Hartogs.invPowSubring z p`: the subring `z[1/p]` of `K`, the `f` with `p^n f ∈ z` for some `n`.
* `Singularity.Hartogs.maxSet z`: the maximal ideal of a local subring `z` of `K`, as a set of `K`.
* `Singularity.Hartogs.rescaleFlow c τ`: the flow `f ↦ τ f (c X)`, whose coefficient of `X^d` is `c^|d|` times that of `τ f` (`Singularity.Hartogs.coeff_rescaleFlow`).

A series has all its coefficients in a subring `A` exactly when it is the image of a series over `A` (`Singularity.Hartogs.mem_range_map_subtype_iff`), and such a series whose constant term is a unit of `A` has an inverse over `A` (`Singularity.Hartogs.exists_mul_eq_one_of_mem_range`).

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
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

/-- The maximal ideal of a local subring `z` of `K`, as a set of `K`. -/
def maxSet (z : LocalSubring K) : Set K :=
  Subtype.val '' (IsLocalRing.maximalIdeal z.toSubring : Set z.toSubring)

theorem mem_of_mem_maxSet {z : LocalSubring K} {a : K} (ha : a ∈ maxSet z) : a ∈ z.toSubring := by
  obtain ⟨b, -, rfl⟩ := ha
  exact b.2

theorem zero_mem_maxSet (z : LocalSubring K) : (0 : K) ∈ maxSet z :=
  ⟨0, Ideal.zero_mem _, rfl⟩

theorem add_mem_maxSet {z : LocalSubring K} {a b : K} (ha : a ∈ maxSet z) (hb : b ∈ maxSet z) :
    a + b ∈ maxSet z := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨a + b, Ideal.add_mem _ ha hb, rfl⟩

theorem sub_mem_maxSet {z : LocalSubring K} {a b : K} (ha : a ∈ maxSet z) (hb : b ∈ maxSet z) :
    a - b ∈ maxSet z := by
  obtain ⟨a, ha, rfl⟩ := ha
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨a - b, Ideal.sub_mem _ ha hb, rfl⟩

theorem mul_mem_maxSet {z : LocalSubring K} {a b : K} (ha : a ∈ z.toSubring) (hb : b ∈ maxSet z) :
    a * b ∈ maxSet z := by
  obtain ⟨b, hb, rfl⟩ := hb
  exact ⟨⟨a, ha⟩ * b, Ideal.mul_mem_left _ _ hb, rfl⟩

/-- An element of a local subring `z` outside its maximal ideal is nonzero with inverse in `z`. -/
theorem ne_zero_and_inv_mem_of_not_mem_maxSet {z : LocalSubring K} {b : K} (hb : b ∈ z.toSubring)
    (hbm : b ∉ maxSet z) : b ≠ 0 ∧ b⁻¹ ∈ z.toSubring := by
  have hu : IsUnit (⟨b, hb⟩ : z.toSubring) :=
    IsLocalRing.notMem_maximalIdeal.1 fun h => hbm ⟨_, h, rfl⟩
  obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.1 hu
  have hc' : b * c = 1 := congrArg Subtype.val hc
  refine ⟨left_ne_zero_of_mul_eq_one hc', ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hc']
  exact c.2

/-- A series over `z` times a series over the maximal ideal of `z` is a series over that ideal. -/
theorem coeff_mul_mem_maxSet {z : LocalSubring K} {F G : MvPowerSeries σ K}
    (hF : ∀ d, coeff d F ∈ z.toSubring) (hG : ∀ d, coeff d G ∈ maxSet z) (d : σ →₀ ℕ) :
    coeff d (F * G) ∈ maxSet z := by
  classical
  rw [coeff_mul]
  exact Finset.sum_induction _ (· ∈ maxSet z) (fun _ _ => add_mem_maxSet) (zero_mem_maxSet z)
    fun p _ => mul_mem_maxSet (hF p.1) (hG p.2)

/-- A product of power series over a subring `A` is a series over `A`. -/
theorem powerSeries_coeff_mul_mem {A : Subring K} {F G : PowerSeries K}
    (hF : ∀ n, PowerSeries.coeff n F ∈ A) (hG : ∀ n, PowerSeries.coeff n G ∈ A) (n : ℕ) :
    PowerSeries.coeff n (F * G) ∈ A := by
  rw [PowerSeries.coeff_mul]
  exact A.sum_mem fun x _ => A.mul_mem (hF x.1) (hG x.2)

/-- A finite product of power series over a subring `A` is a series over `A`. -/
theorem powerSeries_coeff_prod_mem {A : Subring K} {ι : Type*} (s : Finset ι)
    {F : ι → PowerSeries K} (hF : ∀ i ∈ s, ∀ n, PowerSeries.coeff n (F i) ∈ A) (n : ℕ) :
    PowerSeries.coeff n (∏ i ∈ s, F i) ∈ A := by
  classical
  refine Finset.prod_induction F (fun G => ∀ n, PowerSeries.coeff n G ∈ A)
    (fun G H hG hH => powerSeries_coeff_mul_mem hG hH) (fun n => ?_) hF n
  rw [PowerSeries.coeff_one]
  split_ifs
  exacts [A.one_mem, A.zero_mem]

/-- The flow `τ` rescaled by `c`: `f ↦ τ f (c X)`. -/
noncomputable def rescaleFlow (c : K) (τ : K →ₐ[k] MvPowerSeries σ K) : K →ₐ[k] MvPowerSeries σ K :=
  ((rescaleAlgHom fun _ => c).restrictScalars k).comp τ

theorem coeff_rescaleFlow (c : K) (τ : K →ₐ[k] MvPowerSeries σ K) (f : K) (d : σ →₀ ℕ) :
    coeff d (rescaleFlow c τ f) = c ^ d.degree * coeff d (τ f) := by
  rw [rescaleFlow, AlgHom.comp_apply, AlgHom.restrictScalars_apply, rescaleAlgHom_apply,
    coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

theorem constantCoeff_rescaleFlow (c : K) {τ : K →ₐ[k] MvPowerSeries σ K}
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (f : K) : constantCoeff (rescaleFlow c τ f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaleFlow, map_zero, pow_zero, one_mul,
    coeff_zero_eq_constantCoeff_apply, hτ0]

theorem rescaleFlow_eq_C (c : K) {τ : K →ₐ[k] MvPowerSeries σ K} {f : K} (hf : τ f = C f) :
    rescaleFlow c τ f = C f := by
  classical
  ext d
  rw [coeff_rescaleFlow, hf, coeff_C]
  split_ifs with hd
  · rw [hd, map_zero, pow_zero, one_mul]
  · rw [mul_zero]

end Singularity.Hartogs

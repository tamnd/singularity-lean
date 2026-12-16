/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChartDescentCentre

/-!
# Unit multiples of a flow and the flow on a blowup chart

This file is part of item PC.7 of Statement P on issue #1432 (step B0b of the glue of the push,
Proposition 14.19, Step 3). Let `k ⊆ K` be fields, `τ : K → K[[σ]]` a flow whose constant term
is the identity and `A` a subring of `K`. If `τ x = x U` for a series `U` over `A` with constant
term `1`, call `x` a unit multiple. Unit multiples form a submonoid of `K`, and `τ (x / y)` has
its coefficients in `A` when `x` and `y` are unit multiples and `x / y ∈ A`. A clearing of the
coefficients of `τ x` by `π^c`, with `π^N / x ∈ A`, makes `x` a unit multiple for `τ` rescaled by
`π^c'`, `c + N ≤ c'`. Finally `τ` maps the ring `R0[F/j]` of a blowup chart into series over
`A` as soon as it maps `R0` and the ratios `f / j` into series over `A`.

## Main results

* `Singularity.Hartogs.unitMultiples`: the submonoid of unit multiples, and
  `Singularity.Hartogs.mapsToUnitMultiple_of_eq_C`: an element fixed by the flow is one.
* `Singularity.Hartogs.mapsToUnitMultiple_rescaleFlow_of_clearing`: a cleared element is a unit
  multiple of the rescaled flow.
* `Singularity.Hartogs.coeff_div_mem_of_mapsToUnitMultiple`: a quotient of unit multiples.
* `Singularity.Hartogs.coeff_mem_of_mem_blowupChartRing`: the flow on `R0[F/j]`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

section UnitMultiple

variable {τ : K →ₐ[k] MvPowerSeries σ K} {A : Subring K}

/-- An element fixed by the flow is a unit multiple, with `U = 1`. -/
theorem mapsToUnitMultiple_of_eq_C {x : K} (hx : τ x = C x) : MapsToUnitMultiple τ A x := by
  classical
  exact ⟨1, fun d => by
    rw [coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem], map_one _, by rw [hx, mul_one]⟩

variable (τ A) in
/-- The unit multiples of `τ` over `A`: the `x ∈ K` with `τ x = x U` for a series `U` over `A`
with constant term `1`. They form a submonoid of `K`. -/
def unitMultiples : Submonoid K where
  carrier := {x | MapsToUnitMultiple τ A x}
  mul_mem' := by
    rintro x y ⟨U, hU, hU0, hUx⟩ ⟨V, hV, hV0, hVy⟩
    refine ⟨U * V, (mem_range_map_subtype_iff A _).1 (Subring.mul_mem _
      ((mem_range_map_subtype_iff A U).2 hU) ((mem_range_map_subtype_iff A V).2 hV)), ?_, ?_⟩
    · rw [map_mul, hU0, hV0, one_mul]
    · rw [map_mul, hUx, hVy, map_mul]
      ring
  one_mem' := mapsToUnitMultiple_of_eq_C (by rw [map_one, map_one])

/-- A clearing of the coefficients of `τ x` by `π^c`, with `π^N / x ∈ A`, makes `x` a unit
multiple of `τ` rescaled by `π^c'` for `c + N ≤ c'`: the coefficient of `X^d`, `d ≠ 0`, of
`τ' x / x` is `(π^N / x) π^(c'|d| - c|d| - N) (π^(c|d|) coeff_d (τ x))`. -/
theorem mapsToUnitMultiple_rescaleFlow_of_clearing (hτ0 : ∀ f, constantCoeff (τ f) = f)
    {π x : K} (hπ : π ∈ A) (hx : x ≠ 0) {c N c' : ℕ} (hc' : c + N ≤ c') (hxA : π ^ N / x ∈ A)
    (hcl : ∀ d, π ^ (c * d.degree) * coeff d (τ x) ∈ A) :
    MapsToUnitMultiple (rescaleFlow (π ^ c') τ) A x := by
  classical
  refine ⟨C x⁻¹ * rescaleFlow (π ^ c') τ x, fun d => ?_, ?_, ?_⟩
  · rw [coeff_C_mul, coeff_rescaleFlow]
    by_cases hd : d = 0
    · subst hd
      rw [coeff_zero_eq_constantCoeff_apply, hτ0, map_zero, pow_zero, one_mul,
        inv_mul_cancel₀ hx]
      exact A.one_mem
    · have h1 : 1 ≤ d.degree := Nat.one_le_iff_ne_zero.2 fun h => hd
        ((Finsupp.degree_eq_zero_iff d).1 h)
      have hle : c * d.degree + N ≤ c' * d.degree := by nlinarith
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
      have : x⁻¹ * ((π ^ c') ^ d.degree * coeff d (τ x)) =
          π ^ N / x * π ^ m * (π ^ (c * d.degree) * coeff d (τ x)) := by
        rw [← pow_mul, hm]
        field_simp
        ring
      rw [this]
      exact A.mul_mem (A.mul_mem hxA (A.pow_mem hπ m)) (hcl d)
  · rw [map_mul, constantCoeff_C, constantCoeff_rescaleFlow _ hτ0, inv_mul_cancel₀ hx]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hx, map_one, one_mul]

/-- If `x` and `y ≠ 0` are unit multiples and `x / y ∈ A`, then `τ (x / y)` has its
coefficients in `A`: it is `x / y` times `U V⁻¹`. -/
theorem coeff_div_mem_of_mapsToUnitMultiple {x y : K} (hx : MapsToUnitMultiple τ A x)
    (hy : MapsToUnitMultiple τ A y) (hy0 : y ≠ 0) (hxy : x / y ∈ A) (d : σ →₀ ℕ) :
    coeff d (τ (x / y)) ∈ A := by
  obtain ⟨U, hU, -, hUx⟩ := hx
  obtain ⟨V, hV, hV0, hVy⟩ := hy
  obtain ⟨W, hW, hVW⟩ := exists_mul_eq_one_of_mem_range ((mem_range_map_subtype_iff A V).2 hV)
    (by rw [hV0]; exact one_ne_zero) (by rw [hV0, inv_one]; exact A.one_mem)
  have hinv : τ y⁻¹ = C y⁻¹ * W := by
    have h1 : τ y * τ y⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
    have h2 : τ y * (C y⁻¹ * W) = 1 := by
      rw [hVy, show C y * V * (C y⁻¹ * W) = C (y * y⁻¹) * (V * W) by rw [map_mul]; ring,
        mul_inv_cancel₀ hy0, map_one, one_mul, hVW]
    calc τ y⁻¹ = τ y⁻¹ * (τ y * (C y⁻¹ * W)) := by rw [h2, mul_one]
      _ = C y⁻¹ * W := by rw [← mul_assoc, mul_comm (τ y⁻¹), h1, one_mul]
  rw [div_eq_mul_inv, map_mul, hUx, hinv,
    show C x * U * (C y⁻¹ * W) = C (x * y⁻¹) * (U * W) by rw [map_mul]; ring, coeff_C_mul]
  exact A.mul_mem (by rwa [div_eq_mul_inv] at hxy) ((mem_range_map_subtype_iff A _).1 (Subring.mul_mem _
    ((mem_range_map_subtype_iff A U).2 hU) hW) d)

end UnitMultiple

/-- The flow maps `R0[F/j]` into series over `A` as soon as it maps `R0` and the ratios `f / j`,
`f ∈ F`, into series over `A`. -/
theorem coeff_mem_of_mem_blowupChartRing {τ : K →ₐ[k] MvPowerSeries σ K} {A : Subring K}
    {R0 : Subring K} {F : Finset R0} {j : R0} (hR0 : ∀ x ∈ R0, ∀ d, coeff d (τ x) ∈ A)
    (hF : ∀ f ∈ F, ∀ d, coeff d (τ ((f : K) / j)) ∈ A) {x : K}
    (hx : x ∈ blowupChartRing R0 F j) (d : σ →₀ ℕ) : coeff d (τ x) ∈ A := by
  have hle : blowupChartRing R0 F j ≤
      ((MvPowerSeries.map A.subtype).range.comap τ.toRingHom) := by
    refine Subring.closure_le.2 (Set.union_subset (fun y hy => ?_) ?_)
    · exact (mem_range_map_subtype_iff A _).2 (hR0 y hy)
    · rintro _ ⟨f, hf, rfl⟩
      exact (mem_range_map_subtype_iff A _).2 (hF f hf)
  exact (mem_range_map_subtype_iff A _).1 (hle hx) d

end Singularity.Hartogs

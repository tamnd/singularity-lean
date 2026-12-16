/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Charts.MonomialChart
import Singularity.Monomialization.Chart.Monomial

/-!
# Extending a near map from the ring of an affine model to its field

Row 4 of route R1 for Statement C (issue #1435). Let `A` be an affine model of `L`, so `L` is the
fraction field of the local ring `R_A`, and let `P : L → Ω` be a `k`-embedding. A `k`-algebra map
`φ : R_A → Ω` that is near `P`, `|φ b - P b| ≤ θ |P b|` on `R_A` with `θ < 1`, extends to a
`k`-embedding `ϑ : L → Ω` that is near `P` with the same `θ`.

## Main results

* `Charts.exists_algHom_extend_of_near`: the extension.

## The proof

Nearness gives `|φ b| = |P b|`, so `φ` is injective and extends to the fraction field `L`. For
`f = a / b` with `a, b ∈ A`, put `α = φ a`, `β = φ b`, `u = P a`, `v = P b`. Then
`α / β - u / v = ((α - u) v + u (v - β)) / (β v)`. The numerator has absolute value at most
`θ |u| |v|` by the ultrametric inequality, and the denominator has absolute value `|v|²`, so the
difference is at most `θ |u / v|`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open NNReal

universe u

namespace Singularity.Charts

open Monomialization

variable {k : Type u} [Field k] {κ : Type u} [Field κ] [Algebra k κ]

/-- **Extension of a near map.** Let `A` be an affine model of `L` and `P : L → Ω` a `k`-algebra
map. A `k`-algebra map `φ : R_A → Ω` with `|φ b - P b| ≤ θ |P b|` on `R_A`, for some `θ < 1`,
extends to a `k`-algebra map `ϑ : L → Ω` with `|ϑ f - P f| ≤ θ |P f|` on `L`. -/
theorem exists_algHom_extend_of_near {L : IntermediateField k (HahnSeries ℝ κ)}
    {A : Subalgebra k (HahnSeries ℝ κ)} (hA : IsAffineModelIn L A)
    (φ : localRing A →ₐ[k] HahnSeries ℝ κ) (P : L →ₐ[k] HahnSeries ℝ κ) {θ : ℝ≥0} (hθ : θ < 1)
    (hφ : ∀ (b : HahnSeries ℝ κ) (hb : b ∈ localRing A),
      absVal (φ ⟨b, hb⟩ - P ⟨b, hA.localRing_subset hb⟩) ≤
        θ * absVal (P ⟨b, hA.localRing_subset hb⟩)) :
    ∃ ϑ : L →ₐ[k] HahnSeries ℝ κ,
      (∀ (b : HahnSeries ℝ κ) (hb : b ∈ localRing A),
        ϑ ⟨b, hA.localRing_subset hb⟩ = φ ⟨b, hb⟩) ∧
      ∀ f : L, absVal (ϑ f - P f) ≤ θ * absVal (P f) := by
  classical
  -- `L` is the fraction field of `R = R_A`.
  let R := localRing A
  let i : R →+* L :=
    { toFun := fun f => ⟨f, hA.localRing_subset f.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let : Algebra R L := i.toAlgebra
  have hi : Function.Injective (algebraMap R L) := fun a b h =>
    Subtype.ext (congrArg (fun z : L => (z : HahnSeries ℝ κ)) h)
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective _ _).2 hi
  have : IsFractionRing R L := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hA.2.2.1 z z.2
    exact ⟨⟨a, mem_localRing_of_mem ha⟩, ⟨b, mem_localRing_of_mem hb⟩,
      Subtype.ext (by rw [hz]; rfl)⟩
  have hnear : ∀ r : R, absVal (φ r - P (algebraMap R L r)) ≤ θ * absVal (P (algebraMap R L r)) :=
    fun r => hφ r r.2
  -- Nearness keeps the absolute value, so `φ` is injective.
  have hval : ∀ r : R, absVal (φ r) = absVal (P (algebraMap R L r)) := fun r => by
    by_cases h0 : absVal (P (algebraMap R L r)) = 0
    · have h := hnear r
      rw [h0, mul_zero, nonpos_iff_eq_zero, Valuation.zero_iff, sub_eq_zero] at h
      rw [h]
    · exact Valuation.map_eq_of_sub_lt _
        ((hnear r).trans_lt (mul_lt_of_lt_one_left (pos_iff_ne_zero.2 h0) hθ))
  have hφi : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun r hr => hi ?_
    have h := hval r
    rw [hr, map_zero, eq_comm, Valuation.zero_iff] at h
    rw [map_zero]
    exact (map_eq_zero_iff P P.toRingHom.injective).1 h
  -- The extension.
  let ϑ₀ : L →+* HahnSeries ℝ κ := IsFractionRing.lift (g := (φ : R →+* HahnSeries ℝ κ)) hφi
  have hext : ∀ r : R, ϑ₀ (algebraMap R L r) = φ r := fun r => IsFractionRing.lift_algebraMap _ r
  let ϑ : L →ₐ[k] HahnSeries ℝ κ :=
    { ϑ₀ with
      commutes' := fun c => by
        change ϑ₀ (algebraMap R L (algebraMap k R c)) = _
        rw [hext, φ.commutes] }
  refine ⟨ϑ, fun b hb => hext ⟨b, hb⟩, fun f => ?_⟩
  -- The estimate at `f = a / b`.
  obtain ⟨a, ha, b, hb, hb0, hf⟩ := hA.2.2.1 f f.2
  let a' : R := ⟨a, mem_localRing_of_mem ha⟩
  let b' : R := ⟨b, mem_localRing_of_mem hb⟩
  have hf' : f = algebraMap R L a' / algebraMap R L b' := Subtype.ext (by rw [hf]; rfl)
  have hb' : algebraMap R L b' ≠ 0 := fun h => hb0 (congrArg (fun z : L => (z : HahnSeries ℝ κ)) h)
  have hv0 : P (algebraMap R L b') ≠ 0 := (map_ne_zero_iff P P.toRingHom.injective).2 hb'
  have hv : absVal (P (algebraMap R L b')) ≠ 0 := (Valuation.ne_zero_iff _).2 hv0
  have hβ0 : φ b' ≠ 0 := (Valuation.ne_zero_iff absVal).1 (by rw [hval]; exact hv)
  change absVal (ϑ₀ f - P f) ≤ θ * absVal (P f)
  rw [hf', map_div₀, map_div₀, hext, hext, div_sub_div _ _ hβ0 hv0, map_div₀, map_div₀, map_mul,
    hval b']
  set α := φ a'
  set β := φ b'
  set x := P (algebraMap R L a')
  set y := P (algebraMap R L b')
  have hnum : absVal (α * y - β * x) ≤ θ * absVal x * absVal y := by
    have e : α * y - β * x = (α - x) * y + x * (y - β) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_of_nonneg_right (hnear a') (by positivity)
    · rw [map_mul, Valuation.map_sub_swap]
      calc absVal x * absVal (β - y) ≤ absVal x * (θ * absVal y) :=
            mul_le_mul_of_nonneg_left (hnear b') (by positivity)
        _ = θ * absVal x * absVal y := by ring
  calc absVal (α * y - β * x) / (absVal y * absVal y)
      ≤ θ * absVal x * absVal y / (absVal y * absVal y) := by gcongr
    _ = θ * (absVal x / absVal y) := by rw [mul_div_mul_right _ _ hv, mul_div_assoc]

end Singularity.Charts

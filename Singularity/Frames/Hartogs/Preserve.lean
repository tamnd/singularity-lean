/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.Hartogs.Defs

/-!
# Hartogs preservation

This file proves step (G19a) of item PC.7f of the plan for Statement P (issue #1432), the Hartogs step of the descent of a flow. Let `z ⊆ ξ` be subrings of a field `K`, let `p ∈ z` be nonzero, and let `τ : K → K[[σ]]` be a flow with constant term the identity. Suppose that

* (i) `ξ ∩ z[1/p] ⊆ z`;
* (ii) every `f ∈ z` has a boundary section `b ∈ S` with `f b ∈ S`, for a subring `S`;
* (iii) the coefficients of `τ f`, `f ∈ S`, lie in `z[1/p]`;
* (iv) `τ` preserves `ξ`, and maps every boundary section `b` to `b U` with `U` over `ξ` and constant term `1`.

Then `τ` preserves `z`, and maps every boundary section `b` to `b U` with `U` over `z` and constant term `1` (`Singularity.Hartogs.preserves_of_hartogs`).

The proof. Let `f ∈ z` and take `b` as in (ii). Since `b` divides a power of `p`, `b⁻¹ ∈ z[1/p]`, so `τ b`, a series over `z[1/p]` by (iii) with constant term `b`, has an inverse `H` over `z[1/p]`. Then `τ f = τ (f b) H` is a series over `z[1/p]`, and over `ξ` by (iv), so over `z` by (i). For a boundary section `b`, `U = b⁻¹ τ b` is then a series over `z[1/p]` and over `ξ`, so over `z`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open MvPowerSeries

namespace Singularity.Hartogs

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {σ : Type*}

/-- A boundary section `b` of `z` for a nonzero `p` is nonzero and `b⁻¹ ∈ z[1/p]`. -/
theorem IsBoundarySection.inv_mem {z : Subring K} {p b : K} (hp : p ∈ z) (hp0 : p ≠ 0)
    (hb : IsBoundarySection z p b) : b ≠ 0 ∧ b⁻¹ ∈ invPowSubring z hp := by
  obtain ⟨-, n, c, hc, hpn⟩ := hb
  have hb0 : b ≠ 0 := fun h => pow_ne_zero n hp0 (by rw [hpn, h, zero_mul])
  refine ⟨hb0, (mem_invPowSubring hp _).2 ⟨n, ?_⟩⟩
  rwa [hpn, mul_comm b c, mul_assoc, mul_inv_cancel₀ hb0, mul_one]

/-- **Step (G19a), Hartogs preservation.** If `ξ ∩ z[1/p] ⊆ z`, every `f ∈ z` has a boundary section `b ∈ S` with `f b ∈ S`, the coefficients of `τ f` lie in `z[1/p]` for `f ∈ S`, and `τ` preserves `ξ` and maps boundary sections to unit multiples over `ξ`, then `τ` preserves `z` and maps boundary sections to unit multiples over `z`. -/
theorem preserves_of_hartogs {z ξ : Subring K} (hzξ : z ≤ ξ) {p : K} (hp : p ∈ z) (hp0 : p ≠ 0)
    {S : Subring K} (τ : K →ₐ[k] MvPowerSeries σ K) (hτ0 : ∀ f, constantCoeff (τ f) = f)
    (hi : ∀ f ∈ ξ, ∀ n : ℕ, p ^ n * f ∈ z → f ∈ z)
    (hii : ∀ f ∈ z, ∃ b ∈ S, f * b ∈ S ∧ IsBoundarySection z p b)
    (hiii : ∀ f ∈ S, ∀ d, ∃ n : ℕ, p ^ n * coeff d (τ f) ∈ z) (hiv : PreservesSubring τ ξ)
    (hiv' : ∀ b, IsBoundarySection z p b → MapsToUnitMultiple τ ξ b) :
    PreservesSubring τ z ∧ ∀ b, IsBoundarySection z p b → MapsToUnitMultiple τ z b := by
  set Z := invPowSubring z hp
  have hZ : ∀ f ∈ ξ, f ∈ Z → f ∈ z := fun f hf hfZ => by
    obtain ⟨n, hn⟩ := (mem_invPowSubring hp f).1 hfZ
    exact hi f hf n hn
  have h1 : PreservesSubring τ z := by
    intro f hf d
    obtain ⟨b, hbS, hfb, hb⟩ := hii f hf
    obtain ⟨hb0, hbZ⟩ := hb.inv_mem hp hp0
    have hT : τ b ∈ (MvPowerSeries.map Z.subtype).range :=
      (mem_range_map_subtype_iff Z _).2 (hiii b hbS)
    obtain ⟨H, hH, hTH⟩ := exists_mul_eq_one_of_mem_range hT (by rwa [hτ0])
      (by rwa [hτ0])
    have hf' : τ f = τ (f * b) * H := by rw [map_mul, mul_assoc, hTH, mul_one]
    have hmem : τ f ∈ (MvPowerSeries.map Z.subtype).range := by
      rw [hf']
      exact mul_mem ((mem_range_map_subtype_iff Z _).2 (hiii _ hfb)) hH
    exact hZ _ (hiv f (hzξ hf) d) ((mem_range_map_subtype_iff Z _).1 hmem d)
  refine ⟨h1, fun b hb => ?_⟩
  obtain ⟨U, hUξ, hU1, hτb⟩ := hiv' b hb
  obtain ⟨hb0, hbZ⟩ := hb.inv_mem hp hp0
  refine ⟨U, fun d => hZ _ (hUξ d) ?_, hU1, hτb⟩
  have hU : U = C b⁻¹ * τ b := by
    rw [hτb, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hb0, map_one, one_mul]
  rw [hU, coeff_C_mul]
  exact Z.mul_mem hbZ (le_invPowSubring hp (h1 b hb.1 d))

end Singularity.Hartogs

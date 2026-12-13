/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.CodimWitness
import Singularity.Frames.FlowDivisibility
import Singularity.Frames.StableIntegralClosure

/-!
# Integrality of the scaled flows

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `A` satisfy the chain conditions, and let `a` generate the boundary `π` at a point `z`. The flow `θ_i`, scaled by `a` to the power of its level `N_i`, maps `a` to a series with coefficients in `a 𝒪_{X,z}` (`Singularity.LinkFrame.ChainConditions.coeffsIn_span_scaledFlow`).

## The proof

The constant term is `a`. Fix `m ≥ 1`.

* If `z` is off the boundary, `a` is a unit, and `a^(N m) θ_{i,m}(a)` lies in `𝒪_{X,z}` by integrality of level `N` (`LinkFrame.IsIntegralFlow`).
* If `z` is on the boundary and `a ≠ 0`, condition (C3) of the frame gives `|θ_{i,m}(a)|_w ≤ |π|_w / Λ_i^m = e^(N m - 1)` at every point `w` of the link centred at `z`, since `Λ_i = e^(-N)`. With `|a|_w = e^(-1)`, the quotient `θ_{i,m}(a) / a` has `|θ_{i,m}(a) / a|_w ≤ e^(N m)`. Since `𝒪_{X,z}` is normal, `a^(N m) θ_{i,m}(a) / a` lies in `𝒪_{X,z}` (`Singularity.BethPoint.exists_algebraMap_eq_mul_pow_of_normLE`).
-/

open AlgebraicGeometry

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **The scaled flows preserve the boundary.** Under the chain conditions, for a generator `a` of the boundary `π` at `z`, the series `θ_i(a)(a^(N_i) T)`, where `N_i` is the level of `θ_i`, has coefficients in `a 𝒪_{X,z}`. -/
theorem ChainConditions.coeffsIn_span_scaledFlow (hA : A.ChainConditions) {z : A.X}
    {a : A.X.presheaf.stalk z} (ha : stalkIdeal A.boundary z = Ideal.span {a})
    (i : Fin A.chainLength) :
    CoeffsIn (Ideal.span {a})
      (PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)
        (A.flow i (algebraMap _ A.X.functionField a))) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have : IsLocallyNoetherian A.X := LocallyOfFiniteType.isLocallyNoetherian A.toBase
  obtain ⟨N, hN⟩ := hA.integral i
  rw [level_eq_of_isIntegralFlow hN]
  intro m
  rw [PowerSeries.coeff_rescale, ← pow_mul]
  by_cases hz : z ∈ A.boundary.support
  swap
  · have hu : Ideal.span {a} = ⊤ := ha ▸ stalkIdeal_eq_top_of_notMem hz
    obtain ⟨r, hr⟩ := hN.2 z a ha a m
    exact ⟨r, hu ▸ Submodule.mem_top, hr⟩
  by_cases ha0 : a = 0
  · subst ha0
    exact ⟨0, Ideal.zero_mem _, by simp⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨a, Ideal.mem_span_singleton_self a, ?_⟩
    rw [mul_zero, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      A.constantCoeff_flow]
  have hK : algebraMap _ A.X.functionField a ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ha0
  have hbound : ∀ w : LinkPoint A.X A.boundary, w.centre = z →
      w.NormLE (PowerSeries.coeff m (A.flow i (algebraMap _ A.X.functionField a)) *
        (algebraMap _ A.X.functionField a)⁻¹) (Real.exp (N * m)) := by
    intro w hw
    subst hw
    have h1 := A.flow_boundary i w a (ha ▸ Ideal.mem_span_singleton_self a) m hm
    have hs := w.seminorm_eq_exp_of_stalkIdeal_eq ha
    have h2 : w.NormLE (algebraMap _ A.X.functionField a)⁻¹ (Real.exp 1) :=
      ⟨1, a, by rw [hs]; exact Real.exp_pos _, by rw [map_one, inv_mul_cancel₀ hK],
        by rw [hs, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; exact w.le_one 1⟩
    refine (h1.mul h2).mono (le_of_eq ?_)
    rw [w.idealNorm_boundary, hN.1, ← Real.exp_nat_mul, ← Real.exp_sub, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨y, hy⟩ := BethPoint.exists_algebraMap_eq_mul_pow_of_normLE (A.isIntegrallyClosed z) hz
    ha ha0 (Real.exp_pos _) hbound (a := N * m) (by rw [Real.log_exp]; push_cast; rfl)
  refine ⟨a * y, Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self a), ?_⟩
  rw [map_mul, hy]
  field_simp

/-- A check of the statement: for a frame with the chain conditions, the scaled flow of a generator of the boundary has its constant term in `a 𝒪_{X,z}`. -/
example (hA : A.ChainConditions) {z : A.X} {a : A.X.presheaf.stalk z}
    (ha : stalkIdeal A.boundary z = Ideal.span {a}) (i : Fin A.chainLength) :
    ∃ y ∈ Ideal.span {a}, algebraMap _ A.X.functionField y =
      PowerSeries.coeff 0 (PowerSeries.rescale (algebraMap _ A.X.functionField a ^ A.level i)
        (A.flow i (algebraMap _ A.X.functionField a))) :=
  hA.coeffsIn_span_scaledFlow ha i 0

end LinkFrame

end Singularity

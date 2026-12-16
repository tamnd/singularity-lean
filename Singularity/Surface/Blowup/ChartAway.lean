/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Surface.Embedded.ContactChart
import Singularity.Surface.Blowup.IdealChart
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A chart of the blowup is an isomorphism away from the center

Handbook: Volume 4, Sections 1.1 (Blowups) and 3.1 (Embedded resolution and history).

This file proves the algebraic part of the claim "the blowup is an isomorphism away from the center" on one chart. This claim is used in Step 1 and Step 3 of the proof of Volume 4, Theorem 3.1.8 of the handbook ("the blowup is an isomorphism away from `P`", "the pairs that do not pass through `Q` do not change"), and it is part 2 of Volume 4, Theorem 1.1.2 on one chart.

Let `R` be a commutative ring and let `u, v ∈ R`. The chart of the blowup of `(u, v)` in the model of `Singularity/Surface/Embedded/ContactChart.lean` is `B = R[T]/(u T - v)`, with `t` the root. The open set `D(u)` of `Spec R` does not meet the center `V(u, v)`. Its inverse image in the chart is `D(u) ⊆ Spec B`. We prove that `B[1/u] ≅ R[1/u]` as `R`-algebras, with `t ↦ v/u`. We do not need any hypothesis on `u` and `v`.

The same statement for the chart `R[I/f]` of `Singularity/Surface/Blowup/IdealChart.lean` is proved there (`Singularity.idealChart_isLocalization_away`).

## Main results

* `Singularity.blowupChartToAway`: the map `B → R_u` that sends `t` to `v/u`.
* `Singularity.blowupChart_exists_pow_mul_eq_of`: for each `x ∈ B` there are `N` and `q ∈ R` with `u^N x = q` in `B`.
* `Singularity.blowupChart_isLocalization_away`: the map `B → R_u` makes `R_u` a localization of `B` at `u`.
* `Singularity.blowupChartAwayEquiv`: the isomorphism `B[1/u] ≅ R[1/u]` of `R`-algebras.
* `Singularity.blowupChartAwayEquiv_algebraMap` and `Singularity.blowupChartAwayEquiv_root`: it extends the map `B → R_u`, so it sends `t` to `v/u`.

## The proof

In `B` we have `u t = v`. Let `x = p(t)` with `p = Σ a_i T^i` of degree at most `N`. Then `u^N x = Σ a_i u^(N - i) v^i` is in the image of `R`. If `x` goes to `0` in `R_u`, then this element `q` of `R` goes to `0` in `R_u`. So `u^k q = 0` for some `k`, and `u^(k + N) x = 0` in `B`. Each element of `R_u` is `a/u^n` with `a ∈ R`, and `u` goes to a unit. These are the three conditions of a localization.

## What is not proved

We do not construct the blowup as a scheme. So we do not prove that the inverse image of `D(u)` in the blowup is `D(u)`: we prove it only on the chart `B`. We also do not prove that the inverse image of `D(v)` is `D(v)`. That needs the other chart `R[S]/(v S - u)` and the gluing of the two charts. The agreement of two charts `R[I/f]` and `R[I/g]` on their overlap is in `Singularity/Surface/Blowup/ReesAwayOverlap.lean`.

## References

* [Har77] R. Hartshorne, Algebraic Geometry, Graduate Texts in Mathematics 52, Springer, 1977, II.7.13 and V.3.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

namespace Singularity

open Polynomial

section AdjoinRootChart

variable {R : Type*} [CommRing R]

/-- The map from the chart `B = R[T]/(u T - v)` to `R_u` that sends `t` to `v/u` (Volume 4, Theorem 3.1.8, Step 1 of the proof, in the handbook). -/
noncomputable def blowupChartToAway (u v : R) :
    AdjoinRoot (C u * X - C v) →+* Localization.Away u :=
  AdjoinRoot.lift (algebraMap R (Localization.Away u))
    (algebraMap R (Localization.Away u) v * IsLocalization.Away.invSelf u) (by
      rw [eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X]
      linear_combination (algebraMap R (Localization.Away u) v) *
        IsLocalization.Away.mul_invSelf (S := Localization.Away u) u)

theorem blowupChartToAway_of (u v a : R) :
    blowupChartToAway u v (AdjoinRoot.of (C u * X - C v) a) =
      algebraMap R (Localization.Away u) a :=
  AdjoinRoot.lift_of _

theorem blowupChartToAway_root (u v : R) :
    blowupChartToAway u v (AdjoinRoot.root (C u * X - C v)) =
      algebraMap R (Localization.Away u) v * IsLocalization.Away.invSelf u :=
  AdjoinRoot.lift_root _

/-- Each element of the chart `B = R[T]/(u T - v)` becomes an element of `R` after multiplication by a power of `u`. For `x = Σ a_i t^i` we have `u^N x = Σ a_i u^(N - i) v^i`, because `u t = v`. -/
theorem blowupChart_exists_pow_mul_eq_of (u v : R) (x : AdjoinRoot (C u * X - C v)) :
    ∃ (N : ℕ) (q : R), AdjoinRoot.of (C u * X - C v) u ^ N * x =
      AdjoinRoot.of (C u * X - C v) q := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      obtain ⟨N, a, ha⟩ := h₁
      obtain ⟨M, b, hb⟩ := h₂
      refine ⟨N + M, u ^ M * a + u ^ N * b, ?_⟩
      simp only [map_add, map_mul, map_pow]
      rw [← ha, ← hb]
      ring
    | monomial n a =>
      refine ⟨n, a * v ^ n, ?_⟩
      rw [← C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      rw [← blowupChart_root_mul u v]
      ring

/-- **The chart is an isomorphism over `D(u)`** (Volume 4, Theorem 3.1.8, Step 1 of the proof, in the handbook). The map `B → R_u`, `t ↦ v/u`, makes `R_u` a localization of the chart `B = R[T]/(u T - v)` at `u`. -/
theorem blowupChart_isLocalization_away (u v : R) :
    letI := (blowupChartToAway u v).toAlgebra
    IsLocalization.Away (AdjoinRoot.of (C u * X - C v) u) (Localization.Away u) := by
  let := (blowupChartToAway u v).toAlgebra
  refine IsLocalization.Away.mk _ ?_ (fun z => ?_) (fun a b h => ?_)
  · rw [RingHom.algebraMap_toAlgebra, blowupChartToAway_of]
    exact IsLocalization.Away.algebraMap_isUnit u
  · obtain ⟨n, a, h⟩ := IsLocalization.Away.surj u z
    refine ⟨n, AdjoinRoot.of (C u * X - C v) a, ?_⟩
    rw [RingHom.algebraMap_toAlgebra, blowupChartToAway_of, blowupChartToAway_of]
    exact h
  · rw [RingHom.algebraMap_toAlgebra] at h
    obtain ⟨N, q, hq⟩ := blowupChart_exists_pow_mul_eq_of u v (a - b)
    have h0 : algebraMap R (Localization.Away u) q = 0 := by
      rw [← blowupChartToAway_of u v q, ← hq, map_mul, map_sub, h, sub_self, mul_zero]
    obtain ⟨k, hk⟩ := IsLocalization.Away.exists_of_eq u (h0.trans (map_zero (algebraMap R (Localization.Away u))).symm)
    have hk' := congrArg (AdjoinRoot.of (C u * X - C v)) hk
    rw [mul_zero, map_zero, map_mul, map_pow] at hk'
    refine ⟨k + N, ?_⟩
    rw [← sub_eq_zero, ← mul_sub, pow_add, mul_assoc, hq, hk']

/-- **The chart is an isomorphism over `D(u)`** (Volume 4, Theorem 3.1.8, Step 1 of the proof, in the handbook). Inverting `u` in the chart `B = R[T]/(u T - v)` gives `R[1/u]`: the isomorphism `B[1/u] ≅ R[1/u]` of `R`-algebras. It sends `t` to `v/u`. -/
noncomputable def blowupChartAwayEquiv (u v : R) :
    Localization.Away (AdjoinRoot.of (C u * X - C v) u) ≃ₐ[R] Localization.Away u :=
  letI := (blowupChartToAway u v).toAlgebra
  haveI := blowupChart_isLocalization_away u v
  AlgEquiv.ofRingEquiv (f := (Localization.algEquiv
      (Submonoid.powers (AdjoinRoot.of (C u * X - C v) u)) (Localization.Away u)).toRingEquiv)
    fun a => by
      rw [IsScalarTower.algebraMap_apply R (AdjoinRoot (C u * X - C v))
        (Localization.Away (AdjoinRoot.of (C u * X - C v) u)) a, AdjoinRoot.algebraMap_eq,
        ← blowupChartToAway_of u v a]
      exact (Localization.algEquiv (Submonoid.powers (AdjoinRoot.of (C u * X - C v) u))
        (Localization.Away u)).commutes (AdjoinRoot.of (C u * X - C v) a)

/-- The isomorphism `B[1/u] ≅ R[1/u]` extends the map `B → R_u`. -/
theorem blowupChartAwayEquiv_algebraMap (u v : R) (x : AdjoinRoot (C u * X - C v)) :
    blowupChartAwayEquiv u v
        (algebraMap (AdjoinRoot (C u * X - C v))
          (Localization.Away (AdjoinRoot.of (C u * X - C v) u)) x) =
      blowupChartToAway u v x := by
  let := (blowupChartToAway u v).toAlgebra
  have := blowupChart_isLocalization_away u v
  exact (Localization.algEquiv (Submonoid.powers (AdjoinRoot.of (C u * X - C v) u))
    (Localization.Away u)).commutes x

/-- The isomorphism `B[1/u] ≅ R[1/u]` sends `t` to `v/u`. -/
theorem blowupChartAwayEquiv_root (u v : R) :
    blowupChartAwayEquiv u v
        (algebraMap (AdjoinRoot (C u * X - C v))
          (Localization.Away (AdjoinRoot.of (C u * X - C v) u)) (AdjoinRoot.root _)) =
      algebraMap R (Localization.Away u) v * IsLocalization.Away.invSelf u := by
  rw [blowupChartAwayEquiv_algebraMap, blowupChartToAway_root]

end AdjoinRootChart

end Singularity

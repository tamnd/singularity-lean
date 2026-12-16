/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallCoeffSheaf
import Singularity.Frames.BallTube
import Singularity.Frames.TriangularResidue
import Singularity.Flows.Proof.Level.Isometric.TaylorMap

/-!
# The ball of a ball tube on the base

This file is part of item PC.9 of the route for Statement P on issue #1432, step (RD). Let `x` be a finite `p`-basis of a field `K`, with some members marked as log coordinates, and let `θ_j` be the ball of amount one along `x_j`: `x_j ↦ x_j + X` or `x_j ↦ x_j (1 + X)` (`LinkFrame.pBasisBall`). The iterated coefficients of the `θ_j` form one ring map `iterBall θ : K → K⟦X_0, ..., X_{r-1}⟧` (`Singularity.iterBall`). It sends `x_i` to `x_i + X_i`, or to `x_i + x_i X_i` in a log direction (`iterBall_pBasisBall_coord`). So it is the Taylor map of `x` followed by the substitution `X_i ↦ X_i`, or `X_i ↦ x_i X_i` in a log direction (`iterBall_pBasisBall_eq`).

For a ball tube `C` over a frame `A`, the ball of amount one of `A` is integral at the image in `A` of every point of `C` (`LinkFrame.BallTube.isBallIntegralAt_baseBall`), since the local ring there has a monomial basis over its `p`-th powers in germs of the `p`-basis.

## Main results

* `Singularity.iterBall_pBasisBall_eq`: the ball of amount one is a substitution of the Taylor map.
* `Singularity.LinkFrame.BallTube.isBallIntegralAt_baseBall`: the ball of amount one of the base is integral at the base points.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry MvPowerSeries

universe u

namespace Singularity

open LinkFrame

section Coord

variable {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] {r : ℕ} {x : Fin r → K}

/-- The variables of the ball of amount one in the Taylor variables: `X_j`, or `x_j X_j` in a log direction. -/
noncomputable def unitBallVars (x : Fin r → K) (b : Fin r → Bool) (j : Fin r) :
    MvPowerSeries (Fin r) K :=
  if b j then C (x j) * X j else X j

theorem hasSubst_unitBallVars (x : Fin r → K) (b : Fin r → Bool) : HasSubst (unitBallVars x b) :=
  hasSubst_of_constantCoeff_zero fun j => by
    unfold unitBallVars
    split_ifs <;> simp

variable (hx : IsRingPBasis p x) (b : Fin r → Bool)

/-- **The ball of amount one on the `p`-basis**: it sends `x_i` to `x_i + X_i`, or to `x_i + x_i X_i` in a log direction. -/
theorem iterBall_pBasisBall_coord (i : Fin r) :
    iterBall (fun j => pBasisBall hx 1 (b j) j) (x i) = C (x i) + unitBallVars x b i := by
  ext e
  rw [coeff_iterBall]
  have hS := iterCoeff_mem_of_fixed (S := {x i, 1, 0}) (by simp) (fun j => pBasisBall hx 1 (b j) j) i
    (fun j hj v hv => by
      rcases hv with rfl | rfl | rfl
      · exact pBasisBall_coord_of_ne hx _ _ (Ne.symm hj)
      · rw [map_one, map_one]
      · rw [map_zero, map_zero])
    (x := x i) (by simp) (fun m => by
      show PowerSeries.coeff m (pBasisBall hx 1 (b i) i (x i)) ∈ _
      rw [pBasisBall_coord_self]
      rcases m with _ | _ | m <;> cases b i <;> simp [PowerSeries.coeff_X])
  by_cases he : ∃ j, j ≠ i ∧ e j ≠ 0
  · obtain ⟨j, hji, hej⟩ := he
    rw [(hS e).2 ⟨j, hji, hej⟩]
    have h0 : e ≠ 0 := fun h => hej (by simp [h])
    have h1 : e ≠ Finsupp.single i 1 := fun h => hej (by simp [h, hji.symm])
    unfold unitBallVars
    split_ifs <;> simp [coeff_X, coeff_C, h0, h1]
  · simp only [not_exists, not_and, not_not] at he
    have hei : e = Finsupp.single i (e i) := by
      ext j
      by_cases hj : j = i
      · subst hj
        simp
      · rw [he j hj, Finsupp.single_apply, ite_eq_right (Ne.symm hj)]
    rw [hei]
    generalize e i = n
    rw [Finsupp.single_eq_pi_single,
      iterCoeff_pi_single _ (fun j f => constantCoeff_pBasisBall hx _ _ _ f), pBasisBall_coord_self]
    unfold unitBallVars
    rcases n with _ | _ | n <;> cases b i <;>
      simp [coeff_X, coeff_C, PowerSeries.coeff_X]

/-- **The ball of amount one is a substitution of the Taylor map**: `iterBall θ = σ ∘ T_x` with `σ(X_i) = X_i`, or `σ(X_i) = x_i X_i` in a log direction. -/
theorem iterBall_pBasisBall_eq :
    iterBall (fun j => pBasisBall hx 1 (b j) j) =
      (substAlgHom (hasSubst_unitBallVars x b)).toRingHom.comp hx.taylor := by
  refine hx.ringHom_mvPowerSeries_ext (fun g => ?_) fun i => ?_
  · rw [constantCoeff_iterBall _ (fun j f => constantCoeff_pBasisBall hx _ _ _ f), RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom,
      constantCoeff_subst_of_constantCoeff_zero (hasSubst_unitBallVars x b)
        (fun j => by unfold unitBallVars; split_ifs <;> simp), hx.taylor_constantCoeff]
  · rw [iterBall_pBasisBall_coord, RingHom.comp_apply, hx.taylor_coord, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_add, coe_substAlgHom, subst_C, subst_X (hasSubst_unitBallVars x b)]

end Coord

namespace LinkFrame.BallTube

variable {k : Type u} [Field k] {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime]
  [CharP A.X.functionField p] [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- **The ball of the base is integral at the base points**: at the image of a point of `C`, the iterated coefficients of germs along the ball of amount one of `A` are germs. The local ring there has a monomial basis over its `p`-th powers in germs `y` of the `p`-basis (`locA`), and the ball maps each `y_i` to a series of germs. -/
theorem isBallIntegralAt_baseBall (z : C.X) : IsBallIntegralAt Tb.baseBall (Tb.base z) := by
  obtain ⟨y, hy, hloc⟩ := Tb.locA z
  refine isBallIntegralAt_of_frobenius Tb.baseBall
    (fun j f => constantCoeff_pBasisBall _ _ _ _ f) y hloc fun j i => ?_
  rw [hy i]
  by_cases hij : i = j
  · subst hij
    rw [baseBall, pBasisBall_coord_self, ← hy i]
    cases Tb.isLog i
    · exact ⟨PowerSeries.C (y i) + PowerSeries.C 1 * PowerSeries.X, by simp⟩
    · exact ⟨PowerSeries.C (y i) * (1 + PowerSeries.C 1 * PowerSeries.X), by simp⟩
  · rw [baseBall, pBasisBall_coord_of_ne _ _ _ hij, ← hy i]
    exact ⟨PowerSeries.C (y i), by simp⟩

/-- The ball of amount one of the base is the Taylor map of `x_A` followed by the substitution `X_i ↦ X_i`, or `X_i ↦ x_i X_i` in a log direction. -/
theorem iterBall_baseBall :
    iterBall Tb.baseBall =
      (substAlgHom (hasSubst_unitBallVars Tb.xA Tb.isLog)).toRingHom.comp Tb.hxA.taylor :=
  iterBall_pBasisBall_eq Tb.hxA Tb.isLog

end LinkFrame.BallTube

end Singularity

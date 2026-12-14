/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallBoundary
import Singularity.Frames.BallCoeffSheaf
import Singularity.Frames.BallTube
import Singularity.Frames.TriangularResidue
import Singularity.Flows.Proof.Level.Isometric.TaylorMap

/-!
# The ball of a ball tube on the base

This file is part of item PC.9 of the route for Statement P on issue #1432, step (RD). Let `x` be a finite `p`-basis of a field `K`, with some members marked as log coordinates, and let `θ_j` be the ball of amount one along `x_j`: `x_j ↦ x_j + X` or `x_j ↦ x_j (1 + X)` (`LinkFrame.pBasisBall`). The iterated coefficients of the `θ_j` form one ring map `iterBall θ : K → K⟦X_0, ..., X_{r-1}⟧` (`Singularity.iterBall`). It sends `x_i` to `x_i + X_i`, or to `x_i + x_i X_i` in a log direction (`iterBall_pBasisBall_coord`). So it is the Taylor map of `x` followed by the substitution `X_i ↦ X_i`, or `X_i ↦ x_i X_i` in a log direction (`iterBall_pBasisBall_eq`).

For a ball tube `C` over a frame `A`, the ball of amount one of `A` is integral at the image in `A` of every point of `C` (`LinkFrame.BallTube.isBallIntegralAt_baseBall`), since every germ there is a sum of `p`-th powers times monomials in germs of the `p`-basis and Laurent monomials in the log coordinates.

## Main results

* `Singularity.iterBall_pBasisBall_eq`: the ball of amount one is a substitution of the Taylor map.
* `Singularity.LinkFrame.BallTube.isBallIntegralAt_baseBall`: the ball of amount one of the base is integral at the base points.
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

/-- If `θ(a) = a W` for a unit `W` with integer coefficients, then `θ(a^n) = a^n W^n` for every `n ∈ ℤ`. -/
private theorem map_zpow_of_eq_C_mul {θ : K →+* PowerSeries K} {a : K} (ha : a ≠ 0)
    {W : PowerSeries ℤ} (hW : IsUnit W)
    (h : θ a = PowerSeries.C a * PowerSeries.map (Int.castRingHom K) W) (n : ℤ) :
    θ (a ^ n) = PowerSeries.C (a ^ n) * PowerSeries.map (Int.castRingHom K) ↑(hW.unit ^ n) := by
  have hu : Units.map θ.toMonoidHom (Units.mk0 a ha) =
      Units.map (PowerSeries.C : K →+* PowerSeries K).toMonoidHom (Units.mk0 a ha) *
        Units.map (PowerSeries.map (Int.castRingHom K)).toMonoidHom hW.unit :=
    Units.ext (by simpa using h)
  have e := congrArg (fun u : (PowerSeries K)ˣ => ((u ^ n : (PowerSeries K)ˣ) : PowerSeries K)) hu
  dsimp only at e
  rw [mul_zpow, ← map_zpow (Units.map θ.toMonoidHom),
    ← map_zpow (Units.map (PowerSeries.C : K →+* PowerSeries K).toMonoidHom),
    ← map_zpow (Units.map (PowerSeries.map (Int.castRingHom K)).toMonoidHom), Units.val_mul,
    Units.coe_map, Units.coe_map, Units.coe_map, Units.val_zpow_eq_zpow_val (Units.mk0 a ha) n,
    Units.val_mk0] at e
  exact e

/-- **The ball on a Laurent monomial in the log coordinates.** If `n_j = 0` unless `x_j` is a log coordinate, then the ball of amount one along `x_j` maps `∏ x_i^(n_i)` to `∏ x_i^(n_i)` times a series with integer coefficients (namely `(1 + X)^(n_j)`). -/
theorem exists_pBasisBall_prod_zpow (hx : IsRingPBasis p x) (b : Bool) (j : Fin r)
    (n : Fin r → ℤ) (hn : b = false → n j = 0) :
    ∃ V : PowerSeries ℤ, pBasisBall hx 1 b j (∏ i, x i ^ n i) =
      PowerSeries.C (∏ i, x i ^ n i) * PowerSeries.map (Int.castRingHom K) V := by
  have h1 : ∀ i, ∃ V : PowerSeries ℤ, pBasisBall hx 1 b j (x i ^ n i) =
      PowerSeries.C (x i ^ n i) * PowerSeries.map (Int.castRingHom K) V := fun i => by
    by_cases hij : i = j
    · subst hij
      cases b
      · exact ⟨1, by rw [hn rfl, zpow_zero, map_one, map_one, map_one, mul_one]⟩
      · have hW : IsUnit (1 + PowerSeries.X : PowerSeries ℤ) :=
          PowerSeries.isUnit_iff_constantCoeff.2 (by simp)
        exact ⟨_, map_zpow_of_eq_C_mul (hx.ne_zero i) hW (by rw [pBasisBall_coord_self]; simp) _⟩
    · exact ⟨_, map_zpow_of_eq_C_mul (hx.ne_zero i) isUnit_one
        (by rw [pBasisBall_coord_of_ne hx _ _ hij]; simp) _⟩
  choose V hV using h1
  refine ⟨∏ i, V i, ?_⟩
  simp only [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => hV i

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

/-- The ball of amount one of the base maps germs `y_i` of the `p`-basis to series of germs. -/
private theorem baseBall_y_mem_range (z : C.X) {y : Fin Tb.r → A.X.presheaf.stalk (Tb.base z)}
    (hy : ∀ j, algebraMap _ A.X.functionField (y j) = Tb.xA j) (j i : Fin Tb.r) :
    Tb.baseBall j (algebraMap _ A.X.functionField (y i)) ∈
      (PowerSeries.map (algebraMap (A.X.presheaf.stalk (Tb.base z)) A.X.functionField)).range := by
  rw [hy i]
  by_cases hij : i = j
  · subst hij
    rw [baseBall, pBasisBall_coord_self, ← hy i]
    cases Tb.isLog i
    · exact ⟨PowerSeries.C (y i) + PowerSeries.C 1 * PowerSeries.X, by simp⟩
    · exact ⟨PowerSeries.C (y i) * (1 + PowerSeries.C 1 * PowerSeries.X), by simp⟩
  · rw [baseBall, pBasisBall_coord_of_ne _ _ _ hij, ← hy i]
    exact ⟨PowerSeries.C (y i), by simp⟩

/-- **The coefficients of the ball of the base are germs** at the base points. Every germ is a sum `∑_e g_e^p y^(e.1) μ_e` with Laurent monomials `μ_e` in the log coordinates (`locA`), the ball maps each `y_i` to a series of germs, and it maps `μ_e` to `μ_e` times a series with integer coefficients. -/
theorem coeff_baseBall_mem_range (z : C.X) (j : Fin Tb.r) (f : A.X.presheaf.stalk (Tb.base z))
    (m : ℕ) : PowerSeries.coeff m (Tb.baseBall j (algebraMap _ A.X.functionField f)) ∈
      (algebraMap (A.X.presheaf.stalk (Tb.base z)) A.X.functionField).range := by
  obtain ⟨y, hy, hloc⟩ := Tb.locA z
  refine coeff_mem_range_of_frobenius_span (ι := (Fin Tb.r → Fin p) × (Fin Tb.r → ℤ)) _
    (constantCoeff_pBasisBall _ _ _ _) (fun f => ?_) f m
  obtain ⟨s, g, μ, hμ, rfl⟩ := hloc f
  refine ⟨s, g, fun e => taylorMonomial y (fun l => (e.1 l : ℕ)) * μ e, fun e he => ?_,
    by simp only [mul_assoc]⟩
  simp only [map_mul]
  refine Subring.mul_mem _ ?_ ?_
  · simp only [taylorMonomial, map_prod, map_pow]
    exact Subring.prod_mem _ fun l _ => Subring.pow_mem _ (Tb.baseBall_y_mem_range z hy j l) _
  · obtain ⟨V, hV⟩ := exists_pBasisBall_prod_zpow Tb.hxA (Tb.isLog j) j e.2 ((hμ e he).1 j)
    refine ⟨PowerSeries.C (μ e) * PowerSeries.map (Int.castRingHom _) V, ?_⟩
    have hc : (algebraMap _ A.X.functionField).comp
        (Int.castRingHom (A.X.presheaf.stalk (Tb.base z))) = Int.castRingHom _ :=
      RingHom.ext_int _ _
    rw [map_mul, PowerSeries.map_C, (hμ e he).2, baseBall, hV, ← RingHom.comp_apply
      (PowerSeries.map (algebraMap _ A.X.functionField)), ← PowerSeries.map_comp, hc]

/-- **The ball of the base is integral at the base points**: at the image of a point of `C`, the iterated coefficients of germs along the ball of amount one of `A` are germs, by `coeff_baseBall_mem_range`. -/
theorem isBallIntegralAt_baseBall (z : C.X) : IsBallIntegralAt Tb.baseBall (Tb.base z) := by
  exact isBallIntegralAt_of_coeff_mem_range (Tb.coeff_baseBall_mem_range z)

/-- The ball of amount one of the base is the Taylor map of `x_A` followed by the substitution `X_i ↦ X_i`, or `X_i ↦ x_i X_i` in a log direction. -/
theorem iterBall_baseBall :
    iterBall Tb.baseBall =
      (substAlgHom (hasSubst_unitBallVars Tb.xA Tb.isLog)).toRingHom.comp Tb.hxA.taylor :=
  iterBall_pBasisBall_eq Tb.hxA Tb.isLog

end LinkFrame.BallTube

end Singularity

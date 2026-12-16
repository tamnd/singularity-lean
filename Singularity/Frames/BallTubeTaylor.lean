/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Flows.Proof.Action.Rename
import Singularity.Frames.BallCoeffBase
import Singularity.Frames.BallTubeUnit
import Singularity.Frames.CriticalRadius

/-!
# The log Taylor map of the base as the base ball

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432 (PR H2 of the attained supremum). Let `C` be a ball tube over `A` with `p`-basis `x_0, ..., x_{r-1}` of the function field `K` of `A`, and base balls `θ_j`: `x_j ↦ x_j + X` or `x_j ↦ x_j (1 + X)`. Let `τ : R → R⟦σ⟧` be a map on the local ring `R` of `A` at a point `y`, with constant coefficient the identity, such as a log Taylor map, and `e : σ ≃ Fin r` a matching of its variables with the ball: each `x_j` has a lift `x ∈ R` with `τ(x) = x + X_(e⁻¹ j)` or `τ(x) = x (1 + X_(e⁻¹ j))`, as `θ_j` is a translation or a log translation. Then:

* after renaming along `e`, `τ` is the iterated expansion `iterBall θ` of the base ball on `R` (`Singularity.LinkFrame.BallTube.map_rename_logTaylor`);
* so the coefficient of `τ(f)` at `d` is the iterated coefficient `θ_{0, d_0}(⋯ θ_{r-1, d_{r-1}}(f))` (`Singularity.LinkFrame.BallTube.coeff_logTaylor_eq_iterCoeff`);
* and `Bs_τ(J, r) ≤ c` at a point `u` centred at `y` says that `|θ_α(f)|_u ≤ c / r^|α|` for every `f ∈ J` and every `α` (`Singularity.LinkFrame.BallTube.ballSupLE_iff`), the form read by `Singularity.BethPoint.exists_iterCoeff_attain` and `Singularity.LinkFrame.BallTube.ballVisible_of_attain`.

## The proof

Both sides of the first identity are ring maps from `R`. The left one extends to `K`, since the image of `f ≠ 0` has the unit constant coefficient `f`. Two ring maps `K → K⟦X⟧` with the same constant coefficients that agree on a `p`-basis are equal. On `x_j`, the base ball is `x_j + X_j` or `x_j + x_j X_j` (`Singularity.LinkFrame.iterBall_pBasisBall_coord`).

## An example

Over `k = 𝔽_p`, let `A` be the plane with coordinates `x, y` and boundary `(x)`, and let the ball be logarithmic along `x` and a translation along `y`. At the origin, the log chart with monomial `x` and parameter `y` has the log Taylor map `τ(x) = x (1 + X)`, `τ(y) = y + Y`, and `e` matches `X` with `x` and `Y` with `y`. For `f = x y`, `τ(f) = x y + x y X + x Y + x X Y`, and the iterated coefficients of `x y` along the ball are `x y`, `x y`, `x` and `x` at `0`, `e_x`, `e_y` and `e_x + e_y`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry MvPowerSeries

universe u

namespace Singularity

namespace LinkFrame

namespace BallTube

variable {k : Type u} [Field k] {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime]
  [CharP A.X.functionField p] [CharP C.X.functionField p] (Tb : A.BallTube C p)

variable {y : A.X} {σ : Type*} [Fintype σ]
  {τ : A.X.presheaf.stalk y →+* MvPowerSeries σ (A.X.presheaf.stalk y)}
  (hτ : ∀ f, constantCoeff (τ f) = f) (e : σ ≃ Fin Tb.r)

/-- The map `τ` renamed along `e`, with coefficients in the function field. -/
private noncomputable def renameAux :
    A.X.presheaf.stalk y →+* MvPowerSeries (Fin Tb.r) A.X.functionField :=
  (MvPowerSeries.map (algebraMap _ A.X.functionField)).comp
    ((MvPowerSeries.rename (R := A.X.presheaf.stalk y) e).toRingHom.comp τ)

omit [Fintype σ] in
include hτ in
private theorem constantCoeff_renameAux (f : A.X.presheaf.stalk y) :
    constantCoeff (renameAux Tb e (τ := τ) f) = algebraMap _ A.X.functionField f := by
  simp only [renameAux, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    constantCoeff_map, constantCoeff_rename, hτ]

omit [Fintype σ] in
include hτ in
/-- **The log Taylor map is the base ball.** If every `x_j` lifts to `x` with `τ(x) = x (1 + X_(e⁻¹ j))` for a logarithmic ball and `τ(x) = x + X_(e⁻¹ j)` otherwise, then `τ` renamed along `e` is the iterated expansion of the base ball on the local ring. -/
theorem map_rename_logTaylor
    (hcoord : ∀ j, ∃ x : A.X.presheaf.stalk y, algebraMap _ A.X.functionField x = Tb.xA j ∧
      τ x = if Tb.isLog j then MvPowerSeries.C x * (1 + MvPowerSeries.X (e.symm j))
        else MvPowerSeries.C x + MvPowerSeries.X (e.symm j)) :
    (MvPowerSeries.map (algebraMap _ A.X.functionField)).comp
        ((MvPowerSeries.rename (R := A.X.presheaf.stalk y) e).toRingHom.comp τ) =
      (iterBall Tb.baseBall).comp (algebraMap _ A.X.functionField) := by
  have hu : ∀ f : nonZeroDivisors (A.X.presheaf.stalk y), IsUnit (renameAux Tb e (τ := τ) f) :=
    fun f => by
      rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_renameAux Tb hτ]
      exact (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors f.2).isUnit
  let L : A.X.functionField →+* MvPowerSeries (Fin Tb.r) A.X.functionField :=
    IsLocalization.lift (M := nonZeroDivisors (A.X.presheaf.stalk y)) (S := A.X.functionField)
      (g := renameAux Tb e (τ := τ)) hu
  have hL : ∀ f, L (algebraMap _ _ f) = renameAux Tb e (τ := τ) f := IsLocalization.lift_eq _
  have hLb : L = iterBall Tb.baseBall := by
    refine Tb.hxA.ringHom_mvPowerSeries_ext (fun q => ?_) fun j => ?_
    · rw [constantCoeff_iterBall Tb.baseBall (fun i f => constantCoeff_pBasisBall _ _ _ _ f)]
      have : constantCoeff.comp L = RingHom.id _ :=
        IsLocalization.ringHom_ext (nonZeroDivisors (A.X.presheaf.stalk y)) (RingHom.ext fun f => by
          rw [RingHom.comp_apply, RingHom.comp_apply, hL, constantCoeff_renameAux Tb hτ,
            RingHom.comp_apply, RingHom.id_apply])
      exact RingHom.congr_fun this q
    · obtain ⟨x, hx, hτx⟩ := hcoord j
      have hb : iterBall Tb.baseBall (Tb.xA j) = _ := iterBall_pBasisBall_coord Tb.hxA Tb.isLog j
      rw [← hx, hL, hx, hb]
      simp only [renameAux, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hτx,
        unitBallVars]
      split_ifs <;> simp [rename_C, rename_X, map_C, map_X, hx, mul_add]
  ext1 f
  rw [← hLb, RingHom.comp_apply L, hL]
  rfl

omit [Fintype σ] in
include hτ in
/-- **The Taylor coefficients are the iterated coefficients of the base ball.** Under the hypotheses of `map_rename_logTaylor`, the coefficient of `τ(f)` at `d` is the iterated coefficient of `f` at `d ∘ e⁻¹`. -/
theorem coeff_logTaylor_eq_iterCoeff
    (hcoord : ∀ j, ∃ x : A.X.presheaf.stalk y, algebraMap _ A.X.functionField x = Tb.xA j ∧
      τ x = if Tb.isLog j then MvPowerSeries.C x * (1 + MvPowerSeries.X (e.symm j))
        else MvPowerSeries.C x + MvPowerSeries.X (e.symm j))
    (f : A.X.presheaf.stalk y) (d : σ →₀ ℕ) :
    algebraMap _ A.X.functionField (coeff d (τ f)) =
      iterCoeff Tb.baseBall (fun j => d (e.symm j)) (algebraMap _ _ f) := by
  have hd : (⇑(d.embDomain e.toEmbedding) : Fin Tb.r → ℕ) = fun j => d (e.symm j) :=
    funext fun j => by
      conv_lhs => rw [← e.apply_symm_apply j]
      exact Finsupp.embDomain_apply_self e.toEmbedding d (e.symm j)
  have h := congrArg (coeff (d.embDomain e.toEmbedding))
    (RingHom.congr_fun (Tb.map_rename_logTaylor hτ e hcoord) f)
  calc algebraMap _ _ (coeff d (τ f))
      = algebraMap _ _ (coeff (d.embDomain e.toEmbedding) (rename e.toEmbedding (τ f))) := by
        rw [coeff_embDomain_rename]
    _ = coeff (d.embDomain e.toEmbedding) (iterBall Tb.baseBall (algebraMap _ _ f)) := by
        simpa only [RingHom.comp_apply, coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Equiv.coe_toEmbedding] using h
    _ = _ := by rw [coeff_iterBall, hd]

include hτ in
/-- **The ball supremum in iterated form.** Under the hypotheses of `map_rename_logTaylor`, `Bs_τ(J, r) ≤ c` at a point `u` centred at `y` holds iff `|θ_α(f)|_u ≤ c / r^|α|` for every `f ∈ J` and every index `α` of the base ball. -/
theorem ballSupLE_iff
    (hcoord : ∀ j, ∃ x : A.X.presheaf.stalk y, algebraMap _ A.X.functionField x = Tb.xA j ∧
      τ x = if Tb.isLog j then MvPowerSeries.C x * (1 + MvPowerSeries.X (e.symm j))
        else MvPowerSeries.C x + MvPowerSeries.X (e.symm j))
    {u : BethPoint A.X} (hu : u.centre = y) (J : Ideal (A.X.presheaf.stalk y)) {r c : ℝ}
    (hr : 0 < r) :
    BallSupLE τ J u hu r c ↔ ∀ f ∈ J, ∀ α : Fin Tb.r → ℕ,
      u.NormLE (iterCoeff Tb.baseBall α (algebraMap _ _ f)) (c / r ^ ∑ j, α j) := by
  subst hu
  simp only [BallSupLE, TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl,
    CommRingCat.id_apply]
  have hdeg : ∀ d : σ →₀ ℕ, d.degree = ∑ j, d (e.symm j) := fun d => by
    rw [Finsupp.degree_eq_sum, ← e.symm.sum_comp]
  have hgerm : ∀ (g : A.X.presheaf.stalk u.centre) (b : ℝ),
      u.NormLE (algebraMap _ _ g) b ↔ u.seminorm g ≤ b := fun g b =>
    ⟨fun h => by simpa using h.seminorm_le (a := g) (b := 1) (by rw [map_one, mul_one]),
      fun h => (BethPoint.normLE_algebraMap u g).mono h⟩
  constructor
  · intro h f hf α
    let d : σ →₀ ℕ := (Finsupp.equivFunOnFinite.symm α).equivMapDomain e.symm
    have hdα : (fun j => d (e.symm j)) = α := funext fun j => by simp [d]
    rw [← hdα, ← Tb.coeff_logTaylor_eq_iterCoeff hτ e hcoord, hgerm,
      le_div_iff₀ (pow_pos hr _), ← hdeg]
    exact h f hf d
  · intro h f hf d
    have := h f hf fun j => d (e.symm j)
    rw [← Tb.coeff_logTaylor_eq_iterCoeff hτ e hcoord, hgerm, le_div_iff₀ (pow_pos hr _),
      ← hdeg] at this
    exact this

end BallTube

end LinkFrame

end Singularity

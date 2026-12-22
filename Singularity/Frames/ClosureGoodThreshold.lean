/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.GaussLink
import Singularity.Frames.BlowupFrame
import Singularity.Frames.StableLogLocus
import Singularity.Frames.StrictTransformPow
import Singularity.Link.Blowup
import Singularity.Link.Restrict
import Singularity.Scheme.NormalizedBlowupExists
import Singularity.Scheme.Reduction

/-!
# Goodness near the closure of a point, in threshold form

This file is row T3 of item L11 of the plan for Statement P (issue #1432). It turns the lift of
Theorem 11.12 of Volume 10, stated on the strict transform, into the threshold form of the
goodness hypothesis of Lemma L13c.

Let `B` be a frame, `y` a point off the boundary `π`, and `σ` a stable ideal such that, on a
normalized blowup `g : Y ⟶ B.X` along `σ`, every point of the closure of a point `ξY` over `y` is an
snc point of `π 𝒪_Y`. Write `I_y` for the ideal of the closure of `y`. Then for some `L`, the
ideal `σ` is good at every point `u` of the link with `|I_y + π^(L+1)|_u < e^(-L)`.

The proof: a power `(σ 𝒪_Y · T)^N` lies in `I_y 𝒪_Y`, with `T` the ideal of the closure of `ξY`
(`IsNormalizedBlowup.exists_pow_le_comap_componentIdeal`), and `π^K ≤ σ` since the support of `σ`
lies in that of `π`. Put `L = K N`. The point `u` lifts to a point `w'` of the link of `Y`, and
`(|σ|_u |T|_{w'})^N ≤ |I_y|_u < e^(-K N) ≤ |σ|_u^N`. So `|T|_{w'} < 1`, the centre of `w'` lies in
the closure of `ξY`, it is an snc point, hence log regular, and Proposition 9.2.5(4)
(`isGoodAt_iff_isLogRegular`) gives goodness.

## Main results

* `Singularity.LinkFrame.exists_threshold_isGoodAt`: the threshold `L` for a given `σ`.
* `Singularity.LinkFrame.exists_isStable_threshold_isGoodAt`: the same from the conclusion of the
  lift of Theorem 11.12, in the form that Lemma L13c with a threshold takes as input.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- **The threshold for goodness near the closure of `y`.** Let `y` be off the boundary of the
frame `B`, and `σ` a stable ideal such that on each normalized blowup `g` along `σ`, every point of
the closure of a point over `y` is an snc point of `π 𝒪_Y`. Then for some `L`, the ideal `σ` is
good at every point `u` of the link with `|I_y + π^(L+1)|_u < e^(-L)`. -/
theorem exists_threshold_isGoodAt {p : ℕ} [Fact p.Prime] [CharP k p] (hk : IsFFiniteField k p)
    {B : LinkFrame.{u} k} {y : B.X} (hy : y ∉ B.boundary.support) {σ : B.X.IdealSheafData}
    (hσ : B.IsStable σ)
    (hsnc : ∀ (Y : Scheme.{u}) (g : Y ⟶ B.X), IsNormalizedBlowup g σ →
      ∀ ξY z : Y, g ξY = y → z ∈ closure {ξY} → IsSncPointOf (B.boundary.comap g) z) :
    ∃ L : ℕ, ∀ u : B.Link,
      u.idealNorm (componentIdeal {y} ⊔ B.boundary ^ (L + 1)) < Real.exp (-(L : ℝ)) →
        IsGoodAt p B.boundary σ u.toBethPoint := by
  have : LocallyOfFiniteType B.toBase := IsVariety.finiteType
  have : QuasiCompact B.toBase := IsVariety.quasiCompact
  have : IsNoetherian B.X := Reduction.isNoetherian_of_isVariety B.toBase
  obtain ⟨Y, g, hg⟩ := exists_isNormalizedBlowup B.X B.toBase σ
    (isNowhereDense_support_of_isStable hσ)
  have := hg.isProper
  have := hg.isLocallyNoetherian
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace g
  obtain ⟨ξY, hξ, N, hN⟩ :=
    hg.exists_pow_le_comap_componentIdeal B.isIntegrallyClosed fun h => hy (hσ.2.1 h)
  obtain ⟨K, hK⟩ := exists_pow_le_of_support_subset hσ.2.1
  refine ⟨K * N, fun u hu => ?_⟩
  obtain ⟨w', hw'⟩ := (hg.isHomeomorph_comap B.isIntegrallyClosed hσ.2.1).surjective u
  have hlies : w'.toBethPoint.LiesOver g u.toBethPoint := by
    rw [← hw', LinkPoint.comap_toBethPoint]
    exact BethPoint.liesOver_comap g w'.toBethPoint
  -- `|I_y|_u < e^(-K N)` and `e^(-K) ≤ |σ|_u`.
  have hIy : u.idealNorm (componentIdeal {y}) < Real.exp (-((K * N : ℕ) : ℝ)) :=
    (u.toBethPoint.idealNorm_mono le_sup_left).trans_lt hu
  have hσu : Real.exp (-(K : ℝ)) ≤ u.idealNorm σ := by
    calc Real.exp (-(K : ℝ)) = u.idealNorm B.boundary ^ K := by
          rw [u.idealNorm_boundary, ← Real.exp_nat_mul, mul_neg_one]
      _ = u.idealNorm (B.boundary ^ K) := (u.toBethPoint.idealNorm_pow _ _).symm
      _ ≤ u.idealNorm σ := u.toBethPoint.idealNorm_mono hK
  -- `(|σ|_u |T|_{w'})^N ≤ |I_y|_u`.
  have h1 := w'.toBethPoint.idealNorm_mono hN
  rw [BethPoint.idealNorm_pow, BethPoint.idealNorm_mul, hlies.idealNorm_comap,
    hlies.idealNorm_comap] at h1
  -- So `|T|_{w'} < 1`, and the centre of `w'` lies in the closure of `ξY`.
  have hT : w'.idealNorm (componentIdeal {ξY}) < 1 := by
    by_contra h
    have h2 : w'.idealNorm (componentIdeal {ξY}) = 1 :=
      le_antisymm (w'.toBethPoint.idealNorm_le_one _) (not_lt.mp h)
    rw [h2, mul_one] at h1
    have h3 : Real.exp (-(K : ℝ)) ^ N ≤ u.idealNorm σ ^ N :=
      pow_le_pow_left₀ (Real.exp_pos _).le hσu N
    have h4 : Real.exp (-(K : ℝ)) ^ N = Real.exp (-((K * N : ℕ) : ℝ)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    linarith
  have hc : w'.centre ∈ closure {ξY} := by
    rw [← coe_support_componentIdeal_singleton]
    exact (w'.toBethPoint.idealNorm_lt_one_iff).1 hT
  -- The centre is an snc point, hence log regular, so `σ` is good at `u`.
  have hlog := (hsnc Y g hg ξY w'.centre hξ hc).isLogRegularAt
  rw [IsLogRegularAt, stalkIdeal_comap] at hlog
  exact (isGoodAt_iff_isLogRegular k hk B.toBase).2 ⟨Y, g, hg, w'.toBethPoint, hlies, hlog⟩

/-- **Threshold goodness from the lift of Theorem 11.12.** The conclusion of the lift (restated on
the strict transform), for the boundary as `φ` and `y` as the point of the stratum, gives a stable
`σ` and a threshold `L` as in `exists_threshold_isGoodAt`. With `B` the frame `A_V` of the clause
(d) setting, this is the input that Lemma L13c with a threshold takes. -/
theorem exists_isStable_threshold_isGoodAt {p : ℕ} [Fact p.Prime] [CharP k p]
    (hk : IsFFiniteField k p) {B : LinkFrame.{u} k} {y : B.X} (hy : y ∉ B.boundary.support)
    (hW : ∃ W : B.X.IdealSheafData, B.IsStable W ∧
      (∀ x, x ∉ B.boundary.support → x ∉ W.support) ∧
      ∀ (Y : Scheme.{u}) (g : Y ⟶ B.X), IsNormalizedBlowup g W →
        ∀ ξY z : Y, g ξY = y → z ∈ closure {ξY} → IsSncPointOf (B.boundary.comap g) z) :
    ∃ σ : B.X.IdealSheafData, B.IsStable σ ∧ ∃ L : ℕ, ∀ u : B.Link,
      u.idealNorm (componentIdeal {y} ⊔ B.boundary ^ (L + 1)) < Real.exp (-(L : ℝ)) →
        IsGoodAt p B.boundary σ u.toBethPoint := by
  obtain ⟨W, hW, -, hsnc⟩ := hW
  exact ⟨W, hW, exists_threshold_isGoodAt hk hy hW hsnc⟩

end LinkFrame

end Singularity

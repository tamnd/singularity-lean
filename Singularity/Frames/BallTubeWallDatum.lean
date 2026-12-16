/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.Step
import Singularity.Frames.BallTubeWall
import Singularity.Frames.FramePatching
import Singularity.Link.SkeletonFace

/-!
# A radius datum and the wall make the ball visible

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `C` be a ball tube over `A` with amount `T`. Let `H ≤ c` be stable ideal sheaves on `A`, and `(a, b, M)` a radius datum of `H` and `c`, with `b` stable: at the restriction `u` of every point of the link of `C`, `r^M |b|_u ≤ |a|_u` if and only if the supremum `Bs(H, r)` over the base ball of radius `r` is at most `|c|_u`. Suppose that at every point `z` of `C` where `T` vanishes:

* the wall holds: `a 𝒪_{C,z} = (a₀)`, `b 𝒪_{C,z} = (b₀)` and `a₀ = T^M b₀ s` with `s` a unit;
* `H 𝒪_{C,z} = c 𝒪_{C,z}`;
* `c 𝒪_{C,z}` is principal, with a nonzero generator.

Then the ball is visible at every point of the link where `T` vanishes (`Singularity.LinkFrame.BallTube.ballVisible_of_radiusDatum`). This is the hypothesis `hvis` of `Singularity.LinkFrame.BallTube.codimLE`.

* In norm form the wall reads `|a|_w = |T|_w^M |b|_w` (`Singularity.LinkFrame.BallTube.idealNorm_comap_eq_of_wall`).
* The radius datum at `r = |T|_w` and the wall bound the rescaled ball coefficients of `H` by `|H|_w` at every point `w` over `z` (`Singularity.LinkFrame.BallTube.normLE_iterCoeff_of_radiusDatum`).

## An example

Over `k = 𝔽_p`, let `A` be the plane with coordinates `x, y` and boundary `(x)`, with ball logarithmic along `x` and a translation along `y`. Let `C` have coordinates `T, x', y'` with `x = T x'` and `y = T y'`, and `z` the point `T = x' = 0`, `y' = 1`. Take `H = c = a = (x, y)`, `b = (1)` and `M = 1`. Then `Bs((x, y), r) = max(|x|_u, |y|_u, r)`, so `(a, b, M)` is a radius datum. At `z`, `(x, y) 𝒪_{C,z} = (T)` since `y'` is a unit, so the wall holds with `a₀ = T` and `b₀ = s = 1`. The ball is visible at `z`: the coefficient of `y'` at the index of `y` is `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing MvPowerSeries

universe u

namespace Singularity

namespace LinkFrame

namespace BallTube

variable {k : Type u} [Field k] {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime]
  [CharP A.X.functionField p] [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- **The wall in norm form.** If `a 𝒪_z = (a₀)`, `b 𝒪_z = (b₀)` and `a₀ = T^M b₀ s` with `s` a unit, then `|a|_w = |T|_w^M |b|_w` at every point `w` of the link centred at `z`. -/
theorem idealNorm_comap_eq_of_wall (w : C.Link) {a b : A.X.IdealSheafData} {M : ℕ}
    {a₀ b₀ s : C.X.presheaf.stalk w.centre}
    (ha : stalkIdeal (a.comap Tb.base) w.centre = Ideal.span {a₀})
    (hb : stalkIdeal (b.comap Tb.base) w.centre = Ideal.span {b₀})
    (hs : IsUnit s) (hab : a₀ = Tb.TGerm w.centre ^ M * b₀ * s) :
    w.idealNorm (a.comap Tb.base) =
      w.seminorm (Tb.TGerm w.centre) ^ M * w.idealNorm (b.comap Tb.base) := by
  rw [BethPoint.idealNorm, BethPoint.idealNorm, BethPoint.norm, BethPoint.norm, ha, hb,
    seminormIdeal_span_singleton w.le_one, seminormIdeal_span_singleton w.le_one, hab, map_mul,
    map_mul, map_pow, w.seminorm_eq_one_of_isUnit hs, mul_one]

/-- **The rescaled ball bound from a radius datum.** Let `(a, b, M)` be a radius datum of `H` and `c` at the restriction of every point of the link of `C`, with `H` stable. If the wall `|a|_w = |T|_w^M |b|_w` holds at every point `w` centred at `z`, and `H 𝒪_z = c 𝒪_z`, then `|T^|e| ι(θ_e f)|_w ≤ |H|_w` for `f ∈ H`, every `e` and every such `w`. -/
theorem normLE_iterCoeff_of_radiusDatum {z : C.X} {H c a b : A.X.IdealSheafData} {M : ℕ}
    (hHst : A.IsStable H)
    (hRD : ∀ w : C.Link, ∀ hu : IsBallIntegralAt Tb.baseBall (Tb.baseLink w).centre,
      0 < (Tb.baseLink w).idealNorm H → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        (r ^ M * (Tb.baseLink w).idealNorm b ≤ (Tb.baseLink w).idealNorm a ↔
          BallSupLE (ballAt hu) (stalkIdeal H (Tb.baseLink w).centre)
            (Tb.baseLink w).toBethPoint rfl r ((Tb.baseLink w).idealNorm c)))
    (hW : ∀ w : C.Link, w.centre = z → w.idealNorm (a.comap Tb.base) =
      w.seminorm (Tb.TGerm w.centre) ^ M * w.idealNorm (b.comap Tb.base))
    (hVM : stalkIdeal (H.comap Tb.base) z = stalkIdeal (c.comap Tb.base) z) :
    ∀ f ∈ stalkIdeal H (Tb.base z), ∀ e : Fin Tb.r → ℕ, ∀ w : C.Link, w.centre = z →
      w.NormLE (Tb.t Tb.iT ^ (∑ j, e j) * Tb.ι (iterCoeff Tb.baseBall e (algebraMap _ _ f)))
        (w.idealNorm (H.comap Tb.base)) := by
  intro f hf e w hw
  subst hw
  obtain ⟨d, rfl⟩ : ∃ d : Fin Tb.r →₀ ℕ, ⇑d = e :=
    ⟨Finsupp.equivFunOnFinite.symm e, Finsupp.coe_equivFunOnFinite_symm e⟩
  have hn : ∀ L, (Tb.baseLink w).idealNorm L = w.idealNorm (L.comap Tb.base) := fun L =>
    BethPoint.idealNorm_comap _ _ _
  have hTg : algebraMap _ C.X.functionField (Tb.TGerm w.centre) = Tb.t Tb.iT :=
    Tb.algebraMap_tGerm _ _
  have hΛ : 0 < w.seminorm (Tb.TGerm w.centre) :=
    seminorm_pos_of_isBoundaryMonomialAt w (Tb.t_monomial _ _ _ hTg)
  have hu := Tb.isBallIntegralAt_baseBall w.centre
  have hd := (hRD w hu (idealNorm_pos hHst _) _ ⟨hΛ, w.le_one _⟩).1
    (le_of_eq (by rw [hn, hn, hW w rfl])) f hf d
  simp only [TopCat.Presheaf.stalkCongr_hom] at hd
  erw [TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.id_apply] at hd
  set g := coeff d (ballAt hu f)
  have hc : iterCoeff Tb.baseBall d (algebraMap _ _ f) = algebraMap _ A.X.functionField g := by
    rw [← coeff_map, map_ballAt, coeff_iterBall]
  have hι := RingHom.congr_fun (Tb.hι w.centre) g
  rw [RingHom.comp_apply, RingHom.comp_apply] at hι
  rw [hc, hι, show Tb.t Tb.iT ^ (∑ j, d j) * algebraMap _ _ ((Tb.base.stalkMap w.centre).hom g) =
      algebraMap _ C.X.functionField
        (Tb.TGerm w.centre ^ (∑ j, d j) * (Tb.base.stalkMap w.centre).hom g) by
    rw [map_mul, map_pow, hTg]]
  refine (BethPoint.normLE_algebraMap w.toBethPoint _).mono ?_
  calc w.seminorm (Tb.TGerm w.centre ^ (∑ j, d j) * (Tb.base.stalkMap w.centre).hom g)
      = (Tb.baseLink w).seminorm g * w.seminorm (Tb.TGerm w.centre) ^ d.degree := by
        rw [map_mul, map_pow, Finsupp.degree_eq_sum, mul_comm]
        rfl
    _ ≤ (Tb.baseLink w).idealNorm c := hd
    _ = w.idealNorm (H.comap Tb.base) := (hn c).trans (congrArg w.toBethPoint.norm hVM.symm)

/-- **A radius datum and the wall make the ball visible.** Let `(a, b, M)` with `M > 0` be a radius datum of `H ≤ c` at the restriction of every point of the link of `C`, with `H` and `b` stable. If at every point `z` where `T` vanishes the wall `a 𝒪_z = T^M b 𝒪_z` holds, `H 𝒪_z = c 𝒪_z`, and `c 𝒪_z` is principal with a nonzero generator, then the ball is visible at every point of the link where `T` vanishes. This is `not_ballSupLE_of_wall` with `K = H`, and the equality `H 𝒪_z = c 𝒪_z` gives the bound by `|c|` the form `|K|`; for `H = c` it is the case `K = c`. -/
theorem ballVisible_of_radiusDatum (hC : C.ChainConditions) {H c a b : A.X.IdealSheafData}
    {M : ℕ} (hM : 0 < M) (hHc : H ≤ c) (hHst : A.IsStable H) (hbst : A.IsStable b)
    (hRD : ∀ w : C.Link, ∀ hu : IsBallIntegralAt Tb.baseBall (Tb.baseLink w).centre,
      0 < (Tb.baseLink w).idealNorm H → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
        (r ^ M * (Tb.baseLink w).idealNorm b ≤ (Tb.baseLink w).idealNorm a ↔
          BallSupLE (ballAt hu) (stalkIdeal H (Tb.baseLink w).centre)
            (Tb.baseLink w).toBethPoint rfl r ((Tb.baseLink w).idealNorm c)))
    (hW : ∀ z, Tb.TGerm z ∈ maximalIdeal (C.X.presheaf.stalk z) →
      ∃ a₀ b₀ s : C.X.presheaf.stalk z, IsUnit s ∧
        stalkIdeal (a.comap Tb.base) z = Ideal.span {a₀} ∧
        stalkIdeal (b.comap Tb.base) z = Ideal.span {b₀} ∧ a₀ = Tb.TGerm z ^ M * b₀ * s)
    (hVM : ∀ z, Tb.TGerm z ∈ maximalIdeal (C.X.presheaf.stalk z) →
      stalkIdeal (H.comap Tb.base) z = stalkIdeal (c.comap Tb.base) z)
    (hprin : ∀ z, Tb.TGerm z ∈ maximalIdeal (C.X.presheaf.stalk z) →
      ∃ g, g ≠ 0 ∧ stalkIdeal (c.comap Tb.base) z = Ideal.span {g}) :
    ∀ w : C.Link, Tb.TGerm w.centre ∈ maximalIdeal (C.X.presheaf.stalk w.centre) →
      Tb.BallVisible w.centre := by
  intro w hT
  have hn : ∀ L, (Tb.baseLink w).idealNorm L = w.idealNorm (L.comap Tb.base) := fun L =>
    BethPoint.idealNorm_comap _ _ _
  have hW' : ∀ w' : C.Link, w'.centre = w.centre → w'.idealNorm (a.comap Tb.base) =
      w'.seminorm (Tb.TGerm w'.centre) ^ M * w'.idealNorm (b.comap Tb.base) := by
    intro w' hw'
    obtain ⟨a₀, b₀, s, hs, ha, hb, hab⟩ := hW w'.centre (by rw [hw']; exact hT)
    exact Tb.idealNorm_comap_eq_of_wall w' ha hb hs hab
  obtain ⟨g, hg0, hg⟩ := hprin w.centre hT
  have hH : 0 < w.idealNorm (H.comap Tb.base) := by
    rw [← hn]
    exact idealNorm_pos hHst _
  exact Tb.ballVisible_of_wall hC w hT ((hVM w.centre hT).trans hg) hg0
    (by rw [stalkIdeal_comap, pullbackIdealAt])
    (Tb.normLE_iterCoeff_of_radiusDatum hHst hRD hW' (hVM w.centre hT)) hH
    (Tb.not_ballSupLE_of_wall w hM le_rfl hHc (hRD w) hH (hW' w rfl)
      (by rw [← hn]; exact idealNorm_pos hbst _))

end BallTube

end LinkFrame

end Singularity

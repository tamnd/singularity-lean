/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallTubeRatio
import Singularity.Frames.BallTubeVisible
import Singularity.Link.Separation

/-!
# An attained ball coefficient makes the ball visible

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `C` be a ball tube over `A` with amount `T` and map `φ : 𝒪_{A,y} → 𝒪_{C,z}` of local rings, where `z` is the centre of a point `w` of the link of `C` and `y` is the image of `z`. Let `I` be an ideal of `𝒪_{A,y}` and `J` an ideal sheaf on `C` with `J_z = I 𝒪_{C,z} = (g)`, `g ≠ 0` and `|J|_w > 0`. If the rescaled ball coefficients `T^|e| ι(θ_e c)` of the elements `c` of `I` are bounded by `|J|` on the link over `z`, and one of them, for some `h ∈ I` and `e ≠ 0`, is not bounded by any `d < |J|_w` at `w`, then the ball is visible at `z` (`Singularity.LinkFrame.BallTube.ballVisible_of_attain`), provided `T` vanishes at `z`.

## The proof

* `Singularity.LinkFrame.BallTube.exists_mul_eq_iterCoeff` with `f = g` gives `θ_e(g) = g s_e` for every `e`, since `g ∈ I 𝒪_{C,z}`. With `f = φ(h)` it gives `θ_e(φ(h)) = g s`, and `φ(h)` lies in `(g)`.
* If `s` were not a unit, then `|s|_w < 1`, and `|θ_e(φ(h))|_w = |g|_w |s|_w ≤ |J|_w |s|_w < |J|_w`. Since `θ_e(φ(h)) = T^|e| ι(θ_e h)`, this contradicts the choice of `h` and `e`. So `s` is a unit and `Singularity.LinkFrame.BallTube.ballVisible_of_ratio` applies.

## An example

Over `k = 𝔽_p`, let `A` be the plane with coordinates `x, y` and boundary `(x)`, and `C` the space with coordinates `T, x', y'`, mapped by `x = T x'` and `y = T y'`. The ball of `C` along `y` is `y' ↦ y' + X`, so its base ball is `y ↦ y + X`. Let `z` be the point `T = x' = 0`, `y' = 1`, and let `w` be the monomial point with `|T| = |x'| = e^(-1/2)` and `|y'| = 1`. Take `I = (y)` and `J = (T y')`, so that `J_z = (T)`. By the Leibniz rule each `T^|e| ι(θ_e(y u))` has norm at most `|T| = |J|` over `z`. For `h = y` and `e` the index of `y`, the coefficient is `T`, which has norm `|J|_w`, and the ball is visible at `z`: the coefficient of `y'` at that index is `1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry IsLocalRing

universe u

namespace Singularity

namespace LinkFrame

namespace BallTube

variable {k : Type u} [Field k] {A C : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime]
  [CharP A.X.functionField p] [CharP C.X.functionField p] (Tb : A.BallTube C p)

/-- **An attained ball coefficient makes the ball visible.** Let `w` be a point of the link of `C` at whose centre `z` the amount `T` vanishes, `I` an ideal of the local ring of `A` at the image of `z`, and `J` an ideal sheaf on `C` with `J_z = I 𝒪_{C,z} = (g)`, `g ≠ 0` and `|J|_w > 0`. If `|T^|e| ι(θ_e c)| ≤ |J|` for every `c ∈ I` and every `e` on the link over `z`, and for some `h ∈ I` and `e ≠ 0` the coefficient `T^|e| ι(θ_e h)` is not bounded by any `d < |J|_w` at `w`, then the ball is visible at `z`. -/
theorem ballVisible_of_attain (hC : C.ChainConditions) (w : C.Link)
    (hT : Tb.TGerm w.centre ∈ maximalIdeal (C.X.presheaf.stalk w.centre))
    {J : C.X.IdealSheafData} {g : C.X.presheaf.stalk w.centre}
    (hg : stalkIdeal J w.centre = Ideal.span {g}) (hg0 : g ≠ 0)
    {I : Ideal (A.X.presheaf.stalk (Tb.base w.centre))}
    (hJ : stalkIdeal J w.centre = I.map (Tb.base.stalkMap w.centre).hom)
    (hI : ∀ c ∈ I, ∀ e : Fin Tb.r → ℕ, ∀ w' : C.Link, w'.centre = w.centre →
      w'.NormLE (Tb.t Tb.iT ^ (∑ j, e j) * Tb.ι (iterCoeff Tb.baseBall e (algebraMap _ _ c)))
        (w'.idealNorm J))
    (hH : 0 < w.idealNorm J) {h : A.X.presheaf.stalk (Tb.base w.centre)} (hh : h ∈ I)
    {e : Fin Tb.r → ℕ} (he : e ≠ 0)
    (hatt : ∀ d < w.idealNorm J, ¬ w.NormLE
      (Tb.t Tb.iT ^ (∑ j, e j) * Tb.ι (iterCoeff Tb.baseBall e (algebraMap _ _ h))) d) :
    Tb.BallVisible w.centre := by
  have hz : stalkIdeal C.boundary w.centre ≤ maximalIdeal (C.X.presheaf.stalk w.centre) :=
    le_maximalIdeal (stalkIdeal_ne_top_iff.2
      ((w.toBethPoint.idealNorm_lt_one_iff).1 w.idealNorm_boundary_lt_one))
  have hgJ : g ∈ stalkIdeal J w.centre := hg ▸ Ideal.mem_span_singleton_self g
  have hfI : (Tb.base.stalkMap w.centre).hom h ∈ I.map (Tb.base.stalkMap w.centre).hom :=
    Ideal.mem_map_of_mem _ hh
  refine Tb.ballVisible_of_ratio hC hT hg0
    (fun e => Tb.exists_mul_eq_iterCoeff hz hg hg0 hI (hJ ▸ hgJ) e) (hg ▸ hJ ▸ hfI) ?_
  obtain ⟨s, hs⟩ := Tb.exists_mul_eq_iterCoeff hz hg hg0 hI hfI e
  refine ⟨e, he, s, ?_, hs⟩
  by_contra hsu
  have hsm : s ∈ maximalIdeal (C.X.presheaf.stalk w.centre) := (mem_maximalIdeal s).2 hsu
  have hfe : iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e
      (algebraMap _ C.X.functionField ((Tb.base.stalkMap w.centre).hom h)) =
        Tb.t Tb.iT ^ (∑ j, e j) * Tb.ι (iterCoeff Tb.baseBall e (algebraMap _ _ h)) := by
    rw [← RingHom.comp_apply, ← Tb.hι w.centre, RingHom.comp_apply, iterCoeff_ball_ι]
  refine hatt (w.idealNorm J * w.seminorm s) (mul_lt_of_lt_one_right hH (w.lt_one s hsm)) ?_
  rw [← hfe, ← hs]
  refine (w.toBethPoint.normLE_algebraMap (g * s)).mono ?_
  rw [map_mul]
  exact mul_le_mul_of_nonneg_right (BethPoint.seminorm_le_idealNorm _ hgJ) (apply_nonneg _ _)

end BallTube

end LinkFrame

end Singularity

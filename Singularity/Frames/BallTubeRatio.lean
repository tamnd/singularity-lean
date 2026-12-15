/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BallRatio
import Singularity.Frames.BallSupAttain
import Singularity.Frames.BallTubeChain

/-!
# The ball of a ball tube keeps a principal ideal

This file is part of item PC.9, step 3, of the route for Statement P on issue #1432. Let `C` be a ball tube over `A` with amount `T` and map `φ : 𝒪_{A,y} → 𝒪_{C,z}` of local rings, `y` the image of `z`. On the function field of `A` the ball of `C` is the ball of amount `1` of `A`, rescaled by `T`, so its iterated coefficient of `ι(F)` at `e` is `T^|e| ι(θ_e F)` (`Singularity.LinkFrame.BallTube.iterCoeff_ball_ι`). Let `J` be an ideal sheaf on `C` with `J_z = (g)`, `g ≠ 0`, at a point `z` of the boundary, and `I` an ideal of `𝒪_{A,y}`. If `|T^|e| ι(θ_e c)|_w ≤ |J|_w` for every `c ∈ I`, every `e` and every point `w` of the link of `C` centred at `z`, then every iterated coefficient of the ball of `C` of an element of `I 𝒪_{C,z}` lies in `(g)` (`Singularity.LinkFrame.BallTube.iterCoeff_mem_of_normLE`).

## The proof

* The elements `f` of `𝒪_{C,z}` whose ball coefficients satisfy `|θ_e f|_w ≤ |J|_w` at every such `w` form an ideal: the iterated coefficients are additive, and by the Leibniz rule `θ_e(a f)` is a sum of `θ_β(a) θ_γ(f)`, where `θ_β(a)` is a germ since the ball has radius `1` (the unit ideal is stable). This ideal contains `φ(I)`, so it contains `I 𝒪_{C,z}`.
* A bound `|q|_w ≤ |J|_w` at every point of the link centred at `z` makes `q` a germ integral over `J_z = (g)` (`Singularity.BethPoint.isIntegralOverIdeal_of_normLE`). As `𝒪_{C,z}` is normal and `g ≠ 0`, it lies in `(g)`.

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

/-- **The ball of a ball tube on the old field**: the iterated coefficient of `ι(F)` along the ball of `C` at `e` is `T^|e| ι(θ_e F)`, with `θ` the ball of amount `1` of `A`. -/
theorem iterCoeff_ball_ι (e : Fin Tb.r → ℕ) (F : A.X.functionField) :
    iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (Tb.ι F) =
      Tb.t Tb.iT ^ (∑ j, e j) * Tb.ι (iterCoeff Tb.baseBall e F) := by
  have h := iterCoeff_mul_map Tb.ι 1 Tb.baseBall (fun j => C.flow (ballIdx Tb.hlen j))
    (fun _ => Tb.t Tb.iT) (fun j g => RingHom.congr_fun (Tb.ball_comp j) g)
    (fun j => map_one _) (fun j _ => ?_) e F
  · rwa [one_mul, one_mul, Finset.prod_pow_eq_pow_sum] at h
  rw [Tb.ball]
  exact pBasisBall_coord_of_ne Tb.hxC _ _ (i := Sum.inl Tb.iT) (j := Sum.inr j) Sum.inl_ne_inr

/-- **The ball of a ball tube keeps a principal ideal.** Let `z` lie on the boundary of `C`, let `J_z = (g)` with `g ≠ 0`, and let `I` be an ideal of the local ring of `A` at the image of `z`. If `|T^|e| ι(θ_e c)|_w ≤ |J|_w` for every `c ∈ I`, every `e` and every point `w` of the link of `C` centred at `z`, then every iterated coefficient of the ball of `C` of an element of `I 𝒪_{C,z}` is a germ of `J_z`. -/
theorem iterCoeff_mem_of_normLE {z : C.X}
    (hz : stalkIdeal C.boundary z ≤ maximalIdeal (C.X.presheaf.stalk z))
    {J : C.X.IdealSheafData} {g : C.X.presheaf.stalk z} (hg : stalkIdeal J z = Ideal.span {g})
    (hg0 : g ≠ 0) {I : Ideal (A.X.presheaf.stalk (Tb.base z))}
    (hI : ∀ c ∈ I, ∀ e : Fin Tb.r → ℕ, ∀ w : C.Link, w.centre = z →
      w.NormLE (Tb.t Tb.iT ^ (∑ j, e j) * Tb.ι (iterCoeff Tb.baseBall e (algebraMap _ _ c)))
        (w.idealNorm J))
    {f : C.X.presheaf.stalk z} (hf : f ∈ I.map (Tb.base.stalkMap z).hom) (e : Fin Tb.r → ℕ) :
    ∃ y ∈ stalkIdeal J z, algebraMap _ C.X.functionField y =
      iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ f) := by
  classical
  have := C.isIntegrallyClosed z
  have hxs : z ∈ C.boundary.support :=
    stalkIdeal_ne_top_iff.1 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hz)
  have hgerm : ∀ (a : C.X.presheaf.stalk z) (β : Fin Tb.r → ℕ), ∃ y : C.X.presheaf.stalk z,
      algebraMap _ C.X.functionField y =
        iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) β (algebraMap _ _ a) := fun a β => by
    obtain ⟨y, -, hy⟩ := (isStable_top C).iterCoeff_mem_of_radius_eq_one (ballIdx Tb.hlen)
      Tb.radius_ball hz (fun j => mem_dom_iff.2 (Tb.ball_dom j z)) (g := 1)
      (by rw [stalkIdeal_top, Ideal.span_singleton_one])
      (f := a) (by rw [stalkIdeal_top]; exact Submodule.mem_top) β
    exact ⟨y, hy⟩
  let Q : Ideal (C.X.presheaf.stalk z) :=
    { carrier := {f | ∀ (e : Fin Tb.r → ℕ) (w : C.Link), w.centre = z →
        w.NormLE (iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ f))
          (w.idealNorm J)}
      add_mem' := fun {a b} ha hb e w hw => by
        rw [map_add, iterCoeff_add]
        exact (ha e w hw).add (hb e w hw)
      zero_mem' := fun e w _ => by
        rw [map_zero, iterCoeff_zero]
        exact BethPoint.normLE_zero (w.toBethPoint.idealNorm_nonneg J)
      smul_mem' := fun a b hb e w hw => by
        rw [smul_eq_mul, map_mul, iterCoeff_mul]
        refine BethPoint.NormLE.sum (w.toBethPoint.idealNorm_nonneg J) fun q _ => ?_
        subst hw
        obtain ⟨y, hy⟩ := hgerm a fun i => (q i).1
        rw [← hy, ← one_mul (w.idealNorm J)]
        exact ((w.toBethPoint.normLE_algebraMap y).mono (w.le_one y)).mul (hb _ w rfl) }
  have hfQ : f ∈ Q := by
    refine (Ideal.map_le_iff_le_comap.2 fun c hc => ?_) hf
    intro e w hw
    rw [← RingHom.comp_apply, ← Tb.hι z, RingHom.comp_apply, iterCoeff_ball_ι]
    exact hI c hc e w hw
  obtain ⟨π, hπ, hπx⟩ := C.boundary_invertible z
  have hJ : stalkIdeal J z ≠ ⊥ := by
    rw [hg, Ne, Ideal.span_singleton_eq_bot]
    exact hg0
  obtain ⟨y, hy, hint⟩ := BethPoint.isIntegralOverIdeal_of_normLE (C.isIntegrallyClosed z) hxs
    hπx (nonZeroDivisors.ne_zero hπ) hJ (γ := 0) (fun w hw => by
      rw [Real.exp_zero, one_mul]
      exact hfQ e w hw) (a := 0) (b := 1) (c := 0) (by simp)
  rw [pow_one, pow_zero, mul_one] at hy
  rw [pow_one, pow_zero, Ideal.span_singleton_one, Ideal.mul_top, hg] at hint
  have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hint
  rw [Algebra.integralClosurePow_span_singleton hg0, pow_one, ← hg] at hmem
  exact ⟨y, hmem, hy⟩

/-- The ball coefficients as multiples of `g`: under the hypotheses of `iterCoeff_mem_of_normLE`, every iterated coefficient of the ball of `C` of an element `f` of `I 𝒪_{C,z}` is `g s` for a germ `s`. -/
theorem exists_mul_eq_iterCoeff {z : C.X}
    (hz : stalkIdeal C.boundary z ≤ maximalIdeal (C.X.presheaf.stalk z))
    {J : C.X.IdealSheafData} {g : C.X.presheaf.stalk z} (hg : stalkIdeal J z = Ideal.span {g})
    (hg0 : g ≠ 0) {I : Ideal (A.X.presheaf.stalk (Tb.base z))}
    (hI : ∀ c ∈ I, ∀ e : Fin Tb.r → ℕ, ∀ w : C.Link, w.centre = z →
      w.NormLE (Tb.t Tb.iT ^ (∑ j, e j) * Tb.ι (iterCoeff Tb.baseBall e (algebraMap _ _ c)))
        (w.idealNorm J))
    {f : C.X.presheaf.stalk z} (hf : f ∈ I.map (Tb.base.stalkMap z).hom) (e : Fin Tb.r → ℕ) :
    ∃ s, algebraMap _ C.X.functionField (g * s) =
      iterCoeff (fun j => C.flow (ballIdx Tb.hlen j)) e (algebraMap _ _ f) := by
  obtain ⟨y, hy, hye⟩ := Tb.iterCoeff_mem_of_normLE hz hg hg0 hI hf e
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.1 (hg ▸ hy)
  exact ⟨s, by rw [mul_comm]; exact hye⟩

end BallTube

end LinkFrame

end Singularity

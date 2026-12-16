/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Control.CommonRefinement
import Singularity.Frames.BallTube
import Singularity.Frames.ClassPartStable
import Singularity.Frames.CubeRegionFrame

/-!
# The ball on the cube: germs and the region ideal

This file is part of item PC.9 step 3 of Statement P on issue #1432. The ball of the round base is
carried by the ball `θ^A` of amount `1` along a member `x_j` of the `p`-basis of `K_A`, rescaled by
`T`. This file proves its two properties on the cube frame `A_S`: it maps germs to series of germs,
and it keeps the stalks of the region ideal `∏_v ((t_v) + π^(N_v))`. They are the hypotheses of the
lift of the ball to the normalized blowup along the region ideal.

## Main results

* `LinkFrame.pBasisBall_mem_range_map_of_frobenius`: if `x` lifts to germs `y` at `z` that form a
  local `p`-basis, the ball of amount `1` along `x_j` maps every germ at `z` to a series of germs.
* `LinkFrame.CubeFrame.ball_mem_range_map`: let `θ` on `K_S` fix the coordinates `t_v` and restrict
  on `K_A` to `θ^A` rescaled by `T`, with `T` regular at `z`. If `θ^A` maps the germs at the image
  of `z` to series of germs, then `θ` maps every germ at `z` to a series of germs.
* `LinkFrame.CubeFrame.coeffsIn_stalkIdeal_regionIdeal`: if moreover `θ^A(a)` has its coefficients
  in `(a)` for a generator `a` of the boundary, then `θ` keeps the stalk of the region ideal at `z`.

## The proof

The germs at `z` whose image has coefficients in `𝒪_z` form a subring that contains its inverses,
since `θ` has constant term the identity. It contains the germs of `A`, by the rescaling, and the
coordinates, which `θ` fixes. So it is everything (`CubeFrame.subring_eq_top`). For the region
ideal, `θ` keeps `(t_v)` since it fixes `t_v`, and it keeps `π = (a)` by the rescaling. Sums,
powers and products of ideals that `θ` keeps are kept.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k]

/-- **The ball of amount one on a local `p`-basis.** Let `x` lift at `z` to germs `y` such that
every germ at `z` is a sum `∑_c g_c^p y^c`. Then the ball of amount `1` along `x_j` maps every germ
at `z` to a series of germs, since it maps each `y_i` to `y_i`, `y_i + X` or `y_i (1 + X)`. -/
theorem pBasisBall_mem_range_map_of_frobenius {A : LinkFrame.{u} k} {p : ℕ} [Fact p.Prime]
    [CharP A.X.functionField p] {r : ℕ} {xA : Fin r → A.X.functionField}
    (hxA : IsRingPBasis p xA) (b : Bool) (j : Fin r) {z : A.X} {y : Fin r → A.X.presheaf.stalk z}
    (hy : ∀ i, algebraMap _ A.X.functionField (y i) = xA i)
    (hfrob : ∀ f, ∃ g : (Fin r → Fin p) → A.X.presheaf.stalk z,
      f = ∑ c, g c ^ p * taylorMonomial y fun l => (c l : ℕ)) (f : A.X.presheaf.stalk z) :
    pBasisBall hxA 1 b j (algebraMap _ A.X.functionField f) ∈
      (PowerSeries.map (algebraMap (A.X.presheaf.stalk z) A.X.functionField)).range := by
  refine (mem_range_map_iff _ _).2 fun m => coeff_mem_range_of_frobenius (algebraMap _ _) y hfrob
    (constantCoeff_pBasisBall hxA 1 b j) (fun i => ?_) f m
  rw [hy i]
  by_cases hij : i = j
  · subst hij
    rw [pBasisBall_coord_self, ← hy i]
    cases b
    · exact ⟨PowerSeries.C (y i) + PowerSeries.C 1 * PowerSeries.X, by simp⟩
    · exact ⟨PowerSeries.C (y i) * (1 + PowerSeries.C 1 * PowerSeries.X), by simp⟩
  · rw [pBasisBall_coord_of_ne _ _ _ hij, ← hy i]
    exact ⟨PowerSeries.C (y i), by simp⟩

namespace CubeFrame

variable {A : LinkFrame.{u} k} {S : Finset Patching.Var} (C : A.CubeFrame S)
  (θ : C.frame.X.functionField →+* PowerSeries C.frame.X.functionField)
  (hcoord : ∀ v, θ (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v)) =
    PowerSeries.C (C.frame.X.presheaf.germ ⊤ (genericPoint C.frame.X) trivial (C.coord v) :
      C.frame.X.functionField))
  (θA : A.X.functionField →+* PowerSeries A.X.functionField) (T : C.frame.X.functionField)
  (hold : ∀ g, θ (C.ι g) = PowerSeries.rescale T (PowerSeries.map C.ι (θA g)))
  {z : C.frame.X} (hT : C.frame.IsRegularRatAt z T)

include hcoord hold hT in
/-- **The ball on the cube maps germs to series of germs.** Let `θ` on `K_S` have constant term the
identity, fix the coordinates `t_v`, and restrict on `K_A` to `θ^A` rescaled by `T`, with `T`
regular at `z`. If `θ^A` maps the germs at the image of `z` to series of germs, so does `θ` at
`z`. -/
theorem ball_mem_range_map (hθ0 : ∀ g, PowerSeries.constantCoeff (θ g) = g)
    (hA : ∀ r : A.X.presheaf.stalk (C.proj z), θA (algebraMap _ A.X.functionField r) ∈
      (PowerSeries.map (algebraMap (A.X.presheaf.stalk (C.proj z)) A.X.functionField)).range)
    (F : C.frame.X.presheaf.stalk z) :
    θ (algebraMap _ C.frame.X.functionField F) ∈
      (PowerSeries.map (algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField)).range := by
  have hιr : ∀ r, C.ι (algebraMap _ _ r) = algebraMap _ _ ((C.proj.stalkMap z).hom r) :=
    fun r => RingHom.congr_fun (C.ι_comp_algebraMap z) r
  obtain ⟨t, ht⟩ := hT
  have hR : C.frame.scaledSubring θ z 1 0 = ⊤ := by
    refine C.subring_eq_top z _ (fun r => mem_scaledSubring_of_map ?_)
      (fun v => mem_scaledSubring_of_map ?_) (inv_mem_scaledSubring hθ0)
    · refine (mem_range_map_iff _ _).2 fun m => ?_
      obtain ⟨s, hs⟩ := (mem_range_map_iff _ _).1 (hA r) m
      refine ⟨t ^ m * (C.proj.stalkMap z).hom s, ?_⟩
      rw [← hιr, hold, PowerSeries.coeff_rescale, PowerSeries.coeff_map, ← hs, hιr, map_mul,
        map_pow, ht]
    · refine ⟨PowerSeries.C (C.frame.X.presheaf.germ ⊤ z trivial (C.coord v)), ?_⟩
      rw [PowerSeries.map_C, C.frame.algebraMap_germ_top z, hcoord]
  have hF : F ∈ C.frame.scaledSubring θ z 1 0 := by
    rw [hR]
    exact Subring.mem_top F
  refine (mem_range_map_iff _ _).2 fun m => ?_
  obtain ⟨c, hc⟩ := mem_scaledSubring.1 hF m
  exact ⟨c, by rw [hc, zero_mul, pow_zero, one_mul]⟩

include hcoord hold hT in
/-- **The ball on the cube keeps the region ideal.** In the setting of `ball_mem_range_map`, let
`θ` map the germs at `z` to series of germs, and let `θ^A(a)` have its coefficients in `(a)` for a
generator `a` of the boundary at the image of `z`. Then `θ(F)` has its coefficients in the stalk of
the region ideal at `z` for every `F` in it. -/
theorem coeffsIn_stalkIdeal_regionIdeal
    (hR : ∀ F : C.frame.X.presheaf.stalk z, θ (algebraMap _ C.frame.X.functionField F) ∈
      (PowerSeries.map (algebraMap (C.frame.X.presheaf.stalk z) C.frame.X.functionField)).range)
    (hbd : ∀ a : A.X.presheaf.stalk (C.proj z), stalkIdeal A.boundary (C.proj z) = Ideal.span {a} →
      CoeffsIn (Ideal.span {a}) (θA (algebraMap _ A.X.functionField a)))
    {F : C.frame.X.presheaf.stalk z} (hF : F ∈ stalkIdeal C.regionIdeal z) :
    CoeffsIn (stalkIdeal C.regionIdeal z) (θ (algebraMap _ C.frame.X.functionField F)) := by
  have hιr : ∀ r, C.ι (algebraMap _ _ r) = algebraMap _ _ ((C.proj.stalkMap z).hom r) :=
    fun r => RingHom.congr_fun (C.ι_comp_algebraMap z) r
  have hR' : ∀ r, CoeffsIn (⊤ : Ideal (C.frame.X.presheaf.stalk z))
      (θ (algebraMap _ C.frame.X.functionField r)) := fun r => coeffsIn_top_iff.2 (hR r)
  obtain ⟨t, ht⟩ := hT
  obtain ⟨b, -, hb⟩ := A.boundary_invertible (C.proj z)
  have hbz : stalkIdeal C.frame.boundary z = Ideal.span {(C.proj.stalkMap z).hom b} := by
    rw [C.stalkIdeal_boundary, pullbackIdealAt, hb, Ideal.map_span, Set.image_singleton]
  have hB : ∀ a ∈ stalkIdeal C.frame.boundary z,
      CoeffsIn (stalkIdeal C.frame.boundary z) (θ (algebraMap _ C.frame.X.functionField a)) := by
    intro a ha
    rw [hbz] at ha ⊢
    refine coeffsIn_span_of_forall θ hR' (fun μ hμ n => ?_) ha
    obtain rfl := Set.mem_singleton_iff.1 hμ
    obtain ⟨y, hy, e⟩ := hbd b hb n
    refine ⟨t ^ n * (C.proj.stalkMap z).hom y, Ideal.mul_mem_left _ _ ?_, ?_⟩
    · rw [Ideal.mem_span_singleton] at hy ⊢
      exact map_dvd _ hy
    · rw [← hιr, hold, PowerSeries.coeff_rescale, PowerSeries.coeff_map, ← e, hιr, map_mul,
        map_pow, ht]
  have hv : ∀ v : S, ∀ a ∈ stalkIdeal (C.coordIdeal v) z,
      CoeffsIn (stalkIdeal (C.coordIdeal v) z) (θ (algebraMap _ C.frame.X.functionField a)) := by
    intro v a ha
    rw [coordIdeal, stalkIdeal_sup, stalkIdeal_ofIdealTop_span_singleton, stalkIdeal_pow] at ha ⊢
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Submodule.mem_sup.1 ha
    rw [map_add, map_add]
    refine CoeffsIn.add (CoeffsIn.mono le_sup_left ?_)
      (CoeffsIn.mono le_sup_right (coeffsIn_pow_of_forall θ hR' hB _ h₂))
    refine coeffsIn_span_of_forall θ hR' (fun μ hμ => ?_) h₁
    obtain rfl := Set.mem_singleton_iff.1 hμ
    rw [C.frame.algebraMap_germ_top z, hcoord, ← C.frame.algebraMap_germ_top z (C.coord v)]
    exact coeffsIn_C_of_mem (Ideal.mem_span_singleton_self _)
  rw [regionIdeal, stalkIdeal_prod] at hF ⊢
  exact Finset.prod_induction _
    (fun I => ∀ a ∈ I, CoeffsIn I (θ (algebraMap _ C.frame.X.functionField a)))
    (fun I J hI hJ a ha => coeffsIn_mul_of_forall θ hI hJ ha)
    (fun a _ => by rw [Ideal.one_eq_top]; exact hR' a) (fun v _ => hv v) F hF

end CubeFrame

end LinkFrame

end Singularity

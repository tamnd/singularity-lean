/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrameChain
import Singularity.Frames.TorusLift

/-!
# Flows at the local rings of stable centres

This file is part of item PC.9 of Statement P on issue #1432 (Volume 10, Definition 14.4 and Proposition 7.11). Let `A` be a link frame, `J` a stable ideal, `f : Y ⟶ X` the normalized blowup along `J`, `e : K(X) ≅ K(Y)` the isomorphism of function fields and `y ∈ Y`. The local ring `𝒪_{Y,y}`, carried back to `K(X)` along `e`, is a local ring of a stable centre. The cube charts of Definition 14.4 are kept at such local rings, and this file proves the four facts about the flows and the torus that the kept clause uses.

Let `g` generate the boundary `π` at `f y` and let `θ_i` be a flow of `A`, integral of level `N`.

**The rescaled flow is integral** (`IsIntegralFlow.blowupFieldEquiv_coeff_rescale_flow_mem`). For a germ `F` at `y` and every `m`, the function `g^(N m) θ_{i,m}(e⁻¹ F)` is carried by `e` into `𝒪_{Y,y}`. This is `IsIntegralFlow.flow_lift` for the flow carried along `e`. For `N = 0` the flow itself keeps `𝒪_{Y,y}`.

**Monomial parts are kept up to a unit** (`IsIntegralFlow.exists_map_rescale_flow_eq_mul`). Let `x` be a germ at `y` with the image `G` of `g` in `√(x)`. Then the rescaled flow `∑ g^(N m) θ_{i,m}(e⁻¹ x) T^m`, carried by `e`, is `x V` with `V` a series over `𝒪_{Y,y}` of constant coefficient `1`. The rescaled flow keeps the ideal `(x)` (`IsIntegralFlow.coeffsIn_span_lift`): it keeps `(G)` and `𝒪_{Y,y}`, hence the minimal primes over `(G)`, and these are the minimal primes over `(x)` since `𝒪_{Y,y}` is a normal Noetherian domain. So every coefficient is `x` times a germ, and the constant one is `x`.

**The torus keeps the local ring** (`IsTorusExpansion.blowupFieldEquiv_coeff_axis_mem`). For a torus expansion `τ`, every axis of `τ` sends `e⁻¹ F` to a series whose coefficients are carried by `e` into `𝒪_{Y,y}`. This is `IsTorusExpansion.lift_mem_range_map`.

**The torus keeps monomial parts up to a unit** (`IsTorusExpansion.exists_map_axis_eq_mul`). Let `x` be a germ at `y` with `π 𝒪_{Y,y} ⊆ √(x)`. Then every axis of `τ` at `e⁻¹ x`, carried by `e`, is `x V` with `V` a series over `𝒪_{Y,y}` of constant coefficient `1`. The proof is that of the flows, with `IsTorusExpansion.coeffsIn_span_lift` in place of `IsIntegralFlow.coeffsIn_span_lift` and no rescaling.

## Main results

* `Singularity.LinkFrame.IsIntegralFlow.blowupFieldEquiv_coeff_rescale_flow_mem`: the rescaled flow keeps `𝒪_{Y,y}`.
* `Singularity.LinkFrame.IsIntegralFlow.exists_map_rescale_flow_eq_mul`: the rescaled flow of a germ `x` with `G ∈ √(x)` is `x V` with `V(0) = 1`.
* `Singularity.LinkFrame.IsTorusExpansion.blowupFieldEquiv_coeff_axis_mem`: the axes of the torus keep `𝒪_{Y,y}`.
* `Singularity.LinkFrame.IsTorusExpansion.exists_map_axis_eq_mul`: an axis of the torus sends a germ `x` with `π 𝒪_{Y,y} ⊆ √(x)` to `x V` with `V(0) = 1`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {J : A.X.IdealSheafData} {Y : Scheme.{u}}
  {f : Y ⟶ A.X} [IsIntegral Y]

/-- The flow carried along `e` sends `e q` to `e` applied to the flow of `q`. -/
private theorem liftSeries_blowupFieldEquiv_apply (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (θ : A.X.functionField →+* PowerSeries A.X.functionField) (q : Y.functionField) :
    liftSeries (blowupFieldEquiv hJ hf) θ q =
      PowerSeries.map (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
        (θ ((blowupFieldEquiv hJ hf).symm q)) := by
  conv_lhs => rw [← (blowupFieldEquiv hJ hf).apply_symm_apply q]
  exact liftSeries_apply _ θ _

variable {i : Fin A.chainLength} {N : ℕ}

/-- **The rescaled flow keeps the local ring of a stable centre** (item PC.9, Definition 14.4). Let `f : Y ⟶ X` be the normalized blowup along a stable ideal `J`, `e : K(X) ≅ K(Y)`, `y ∈ Y` and `g` a generator of the boundary at `f y`, and let the flow `θ_i` be integral of level `N`. For every germ `F` at `y` and every `m`, the function `g^(N m) θ_{i,m}(e⁻¹ F)` is carried by `e` into `𝒪_{Y,y}`. This is `IsIntegralFlow.flow_lift` for the flow carried along `e`. -/
theorem IsIntegralFlow.blowupFieldEquiv_coeff_rescale_flow_mem (hN : A.IsIntegralFlow i N)
    (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (y : Y) (hy : f y ∈ A.Dom i)
    {g : A.X.presheaf.stalk (f y)} (hg : stalkIdeal A.boundary (f y) = Ideal.span {g})
    (F : Y.presheaf.stalk y) (m : ℕ) :
    blowupFieldEquiv hJ hf (algebraMap _ A.X.functionField g ^ (N * m) *
        coeff m (A.flow i ((blowupFieldEquiv hJ hf).symm (algebraMap _ Y.functionField F)))) ∈
      (algebraMap (Y.presheaf.stalk y) Y.functionField).range := by
  set e := blowupFieldEquiv hJ hf
  have he : ∀ a, e (algebraMap _ A.X.functionField a) =
      algebraMap _ Y.functionField ((f.stalkMap y).hom a) := blowupFieldEquiv_algebraMap hJ hf y
  have hl : ∀ q, liftSeries e (A.flow i) q =
      PowerSeries.map (e : A.X.functionField →+* Y.functionField) (A.flow i (e.symm q)) :=
    liftSeries_blowupFieldEquiv_apply hJ hf _
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  obtain ⟨t, ht⟩ := (mem_range_map_iff _ _).1 (hN.flow_lift (.of_field A.toBase) hJ hf y hy hg
    (e : A.X.functionField →+* Y.functionField) (blowupFieldEquiv_algebraMap hJ hf y)
    (liftSeries e (A.flow i)) (fun q => liftSeries_apply e _ q)
    (constantCoeff_liftSeries e (A.constantCoeff_flow i)) F) m
  refine ⟨t, ?_⟩
  rw [ht]
  simp only [coeff_rescale, hl, coeff_map, RingHom.coe_coe, map_mul, map_pow, he, ← pow_mul]

/-- **The rescaled flow of a monomial part is the monomial part times a one-unit** (item PC.9, Definition 14.4). In the setting of `IsIntegralFlow.blowupFieldEquiv_coeff_rescale_flow_mem`, let `x` be a germ at `y` such that the image `G` of `g` lies in `√(x)`. Then the rescaled flow `∑ g^(N m) θ_{i,m}(e⁻¹ x) T^m`, carried by `e`, is `x V` with `V` a series over `𝒪_{Y,y}` of constant coefficient `1`. The rescaled flow keeps `(x)` by `IsIntegralFlow.coeffsIn_span_lift`, since `π 𝒪_{Y,y} = (G) ⊆ √(x)`; so its coefficients are `x c_m`, and `c_0 = 1` as the constant coefficient is `x`. -/
theorem IsIntegralFlow.exists_map_rescale_flow_eq_mul (hN : A.IsIntegralFlow i N)
    (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (y : Y) (hy : f y ∈ A.Dom i)
    {g : A.X.presheaf.stalk (f y)} (hg : stalkIdeal A.boundary (f y) = Ideal.span {g})
    {x : Y.presheaf.stalk y}
    (hx : (f.stalkMap y).hom g ∈ (Ideal.span {x}).radical) :
    ∃ V : PowerSeries (Y.presheaf.stalk y), constantCoeff V = 1 ∧
      PowerSeries.map (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
        (rescale (algebraMap _ A.X.functionField g ^ N)
          (A.flow i ((blowupFieldEquiv hJ hf).symm (algebraMap _ Y.functionField x)))) =
        PowerSeries.C (algebraMap _ Y.functionField x) *
          PowerSeries.map (algebraMap (Y.presheaf.stalk y) Y.functionField) V := by
  set e := blowupFieldEquiv hJ hf
  have he : ∀ a, e (algebraMap _ A.X.functionField a) =
      algebraMap _ Y.functionField ((f.stalkMap y).hom a) := blowupFieldEquiv_algebraMap hJ hf y
  have hl : ∀ q, liftSeries e (A.flow i) q =
      PowerSeries.map (e : A.X.functionField →+* Y.functionField) (A.flow i (e.symm q)) :=
    liftSeries_blowupFieldEquiv_apply hJ hf _
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have hθ0 := constantCoeff_liftSeries e (A.constantCoeff_flow i)
  -- the carried rescaled flow is the rescaled carried flow
  have hΘ : ∀ q, PowerSeries.map (e : A.X.functionField →+* Y.functionField)
      (rescale (algebraMap _ A.X.functionField g ^ N) (A.flow i (e.symm q))) =
        rescale (algebraMap _ Y.functionField ((f.stalkMap y).hom g) ^ N)
          (liftSeries e (A.flow i) q) := fun q => by
    ext m
    simp only [coeff_map, coeff_rescale, hl, RingHom.coe_coe, map_mul, map_pow, he]
  have hrad : pullbackIdealAt f A.boundary y ≤ (Ideal.span {x}).radical := by
    rw [pullbackIdealAt, hg, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    exact hx
  have hM := hN.coeffsIn_span_lift (.of_field A.toBase) hJ hf y hy hg
    (e : A.X.functionField →+* Y.functionField) (blowupFieldEquiv_algebraMap hJ hf y)
    (liftSeries e (A.flow i)) (fun q => liftSeries_apply e _ q) hθ0 (M := {x})
    (fun μ hμ => hμ ▸ hrad) (Ideal.mem_span_singleton_self x)
  rw [hΘ]
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨1, map_one _, by simp⟩
  choose y' hy' hc using hM
  choose c hc' using fun m => Ideal.mem_span_singleton'.1 (hy' m)
  have hinj := IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  have hcoeff : ∀ m, coeff m (rescale (algebraMap _ Y.functionField ((f.stalkMap y).hom g) ^ N)
      (liftSeries e (A.flow i) (algebraMap _ Y.functionField x))) =
        algebraMap _ Y.functionField x * algebraMap _ Y.functionField (c m) := fun m => by
    rw [← hc, ← hc', map_mul, mul_comm]
  have hc0 : c 0 = 1 := by
    have h0 := constantCoeff_rescale_comp (algebraMap _ Y.functionField ((f.stalkMap y).hom g) ^ N)
      _ hθ0 (algebraMap _ Y.functionField x)
    have h := hcoeff 0
    rw [RingHom.comp_apply] at h0
    rw [coeff_zero_eq_constantCoeff_apply, h0] at h
    refine hinj ?_
    rw [map_one]
    exact (mul_eq_left₀ ((map_ne_zero_iff _ hinj).2 hx0)).1 h.symm
  refine ⟨PowerSeries.mk c, by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hc0], ?_⟩
  ext m
  rw [hcoeff, coeff_C_mul, coeff_map, coeff_mk]

variable {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}

/-- **The axes of the torus keep the local ring of a stable centre** (item PC.9, Definition 14.4). Let `f : Y ⟶ X` be the normalized blowup along a stable ideal `J`, `e : K(X) ≅ K(Y)`, `y ∈ Y`, and `τ` a torus expansion. For every germ `F` at `y` and every axis `i`, the coefficients of the axis `θ_i` of `τ` at `e⁻¹ F` are carried by `e` into `𝒪_{Y,y}`. This is `IsTorusExpansion.lift_mem_range_map` for the axis carried along `e`. -/
theorem IsTorusExpansion.blowupFieldEquiv_coeff_axis_mem (hτ : A.IsTorusExpansion τ)
    (j : Fin A.rank) (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (y : Y)
    (F : Y.presheaf.stalk y) (m : ℕ) :
    blowupFieldEquiv hJ hf (coeff m ((torusAxis j).comp τ
        ((blowupFieldEquiv hJ hf).symm (algebraMap _ Y.functionField F)))) ∈
      (algebraMap (Y.presheaf.stalk y) Y.functionField).range := by
  set e := blowupFieldEquiv hJ hf
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have h := (mem_range_map_iff _ _).1 (hτ.lift_mem_range_map j (.of_field A.toBase) hJ hf y
    (e : A.X.functionField →+* Y.functionField) (blowupFieldEquiv_algebraMap hJ hf y)
    (liftSeries e ((torusAxis j).comp τ)) (fun q => liftSeries_apply e _ q)
    (constantCoeff_liftSeries e (hτ.constantCoeff_axis j)) F) m
  rwa [liftSeries_blowupFieldEquiv_apply, coeff_map] at h

/-- **The torus axes send a monomial part to the monomial part times a one-unit** (item PC.9, Definition 14.4, lemma (d) of the sub-ball form of 7.15(b)). In the setting of `IsTorusExpansion.blowupFieldEquiv_coeff_axis_mem`, let `x` be a germ at `y` such that the boundary `π 𝒪_{Y,y}` lies in `√(x)`. Then the axis `θ_j` of `τ` at `e⁻¹ x`, carried by `e`, is `x V` with `V` a series over `𝒪_{Y,y}` of constant coefficient `1`. The carried axis keeps `(x)` by `IsTorusExpansion.coeffsIn_span_lift`, so its coefficients are `x c_m`, and `c_0 = 1` as the constant coefficient is `x`. -/
theorem IsTorusExpansion.exists_map_axis_eq_mul (hτ : A.IsTorusExpansion τ) (j : Fin A.rank)
    (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (y : Y) {x : Y.presheaf.stalk y}
    (hx : pullbackIdealAt f A.boundary y ≤ (Ideal.span {x}).radical) :
    ∃ V : PowerSeries (Y.presheaf.stalk y), constantCoeff V = 1 ∧
      PowerSeries.map (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
        ((torusAxis j).comp τ ((blowupFieldEquiv hJ hf).symm (algebraMap _ Y.functionField x))) =
        PowerSeries.C (algebraMap _ Y.functionField x) *
          PowerSeries.map (algebraMap (Y.presheaf.stalk y) Y.functionField) V := by
  rw [← liftSeries_blowupFieldEquiv_apply hJ hf]
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  have hθ0 := constantCoeff_liftSeries (blowupFieldEquiv hJ hf) (hτ.constantCoeff_axis j)
  have hM := hτ.coeffsIn_span_lift j (.of_field A.toBase) hJ hf y
    (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
    (blowupFieldEquiv_algebraMap hJ hf y)
    (liftSeries (blowupFieldEquiv hJ hf) ((torusAxis j).comp τ))
    (fun q => liftSeries_apply _ _ q) hθ0 (M := {x}) (fun μ hμ => hμ ▸ hx)
    (Ideal.mem_span_singleton_self x)
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨1, map_one _, by simp⟩
  choose y' hy' hc using hM
  choose c hc' using fun m => Ideal.mem_span_singleton'.1 (hy' m)
  have hinj := IsFractionRing.injective (Y.presheaf.stalk y) Y.functionField
  have hcoeff : ∀ m, coeff m (liftSeries (blowupFieldEquiv hJ hf) ((torusAxis j).comp τ)
      (algebraMap _ Y.functionField x)) =
        algebraMap _ Y.functionField x * algebraMap _ Y.functionField (c m) := fun m => by
    rw [← hc, ← hc', map_mul, mul_comm]
  have hc0 : c 0 = 1 := by
    have h := hcoeff 0
    rw [coeff_zero_eq_constantCoeff_apply, hθ0] at h
    refine hinj ?_
    rw [map_one]
    exact (mul_eq_left₀ ((map_ne_zero_iff _ hinj).2 hx0)).1 h.symm
  refine ⟨PowerSeries.mk c, by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, hc0], ?_⟩
  ext m
  rw [hcoeff, coeff_C_mul, coeff_map, coeff_mk]

end LinkFrame

end Singularity

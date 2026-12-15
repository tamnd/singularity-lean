/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.ChainConditions
import Singularity.Frames.LogRegularModel
import Singularity.Frames.StableLift

/-!
# The lift of integral flows to normalized blowups along stable ideals

This file is item PC.4s.1d of the route change for Statement P on issue #1432. Item PC.4s.1c (`Frames/StableLift.lean`) lifts a flow to the stalks of a normalized blowup along an ideal `s`, under the hypothesis that the coefficients of positive degree of the rescaled flow at the germs of `s` are integral over `s`. Here that hypothesis is discharged for the flows of a link frame that are integral of level `N` (`LinkFrame.IsIntegralFlow`, item PC.1f) and a stable ideal `s`.

Let `θ = θ_i` be a flow of `A` with radius `e^(-N)` and integral after scaling by `π^N`, let `x` be a point with `π_x = (g)` and let `f ∈ s_x`. For `m ≥ 1` the function `g^(N m) θ_m(f)` lies in `𝒪_{X,x}` and is integral over `s_x`. At points of the support of `π` this is stability in the form of `LinkFrame.isStable_iff_isIntegralOverIdeal` with `a = N m`, `b = 1` and `c = 0`, which applies since `-m log Λ_i = N m`. Off the support of `π` the stalk of `s` is the unit ideal, and regularity is the integrality of the flow.

## Main results

* `LinkFrame.IsIntegralFlow.exists_isIntegralOverIdeal_coeff`: the hypothesis of `IsNormalizedBlowup.flow_mem_range_map` for a stable ideal.
* `LinkFrame.IsIntegralFlow.flow_lift`: let `ρ : Z ⟶ X` be a normalized blowup along a stable ideal `s` and `z ∈ Z` over `x` with `π_x = (g)`. A ring map `θ^Z : K(Z) → K(Z)⟦T⟧` that extends `θ` along a map `K(X) → K(Z)` compatible with the stalks, with constant term the identity, sends every germ `F` at `z` to a series whose rescaling `∑ g^(N m) θ^Z_m(F) T^m` has coefficients in `𝒪_{Z,z}`.
* `LinkFrame.ChainConditions.flow_lift`: the same for each flow of a frame with the chain conditions, with the level `N` of the integrality field.
* `LinkFrame.IsIntegralFlow.normLE_coeff_lift` (C2), `LinkFrame.IsIntegralFlow.normLE_coeff_lift_boundary` (C3) and `LinkFrame.IsIntegralFlow.normLE_coeff_lift_of_isIntegralOverIdeal` (stability): the norm forms on the link of `Z` for the boundary `π 𝒪_Z`, at the radius `e^(-N)`.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry PowerSeries

universe u

namespace Singularity

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- **Stable ideals and integral flows at the boundary** (item PC.4s.1d). Let `s` be a stable ideal and let the flow `θ_i` have radius `e^(-N)`. Let `x` lie in the support of `π` and be a point at which `θ_i` is read (`LinkFrame.Dom`), with `π_x = (g)`, and let `f ∈ s_x`. For `m ≥ 1` the function `g^(N m) θ_{i,m}(f)` lies in `𝒪_{X,x}` and is integral over `s_x`: this is `isStable_iff_isIntegralOverIdeal` with `a = N m`, `b = 1` and `c = 0`. -/
theorem IsStable.exists_isIntegralOverIdeal_coeff {s : A.X.IdealSheafData} (hs : A.IsStable s)
    {i : Fin A.chainLength} {N : ℕ} (hrad : A.radius i = Real.exp (-(N : ℝ))) {x : A.X}
    (hx : x ∈ A.boundary.support) (hx' : x ∈ A.Dom i) {g : A.X.presheaf.stalk x}
    (hg : stalkIdeal A.boundary x = Ideal.span {g}) {f : A.X.presheaf.stalk x}
    (hf : f ∈ stalkIdeal s x) {m : ℕ} (hm : 0 < m) :
    ∃ y, algebraMap _ A.X.functionField y =
        algebraMap _ _ g ^ (N * m) * coeff m (A.flow i (algebraMap _ _ f)) ∧
      IsIntegralOverIdeal (stalkIdeal s x) y := by
  obtain ⟨-, -, H⟩ := (A.isStable_iff_isIntegralOverIdeal s).1 hs
  obtain ⟨y, hy, hyi⟩ := H i x hx hx' g hg f hf m hm (N * m) 1 0 one_pos
    (le_of_eq (by rw [hrad, Real.log_exp]; push_cast; ring))
  refine ⟨y, by rw [hy, pow_one, mul_comm], ?_⟩
  rwa [pow_one, pow_zero, Ideal.span_singleton_one, Ideal.mul_top] at hyi

/-- **The hypothesis of the lift for a stable ideal** (item PC.4s.1d). Let `s` be a stable ideal and let the flow `θ_i` be integral of level `N`. Let `x` be a point at which `θ_i` is read (`LinkFrame.Dom`), with `π_x = (g)`, and let `f ∈ s_x`. For `m ≥ 1` the function `g^(N m) θ_{i,m}(f)` lies in `𝒪_{X,x}` and is integral over `s_x`. On the support of `π` this is `IsStable.exists_isIntegralOverIdeal_coeff`. Off it the stalk of `s` is the unit ideal, since the support of `s` lies in that of `π`, and the function is regular since the flow is integral. -/
theorem IsIntegralFlow.exists_isIntegralOverIdeal_coeff {i : Fin A.chainLength} {N : ℕ}
    (hN : A.IsIntegralFlow i N) {s : A.X.IdealSheafData} (hs : A.IsStable s) {x : A.X}
    (hx : x ∈ A.Dom i) {g : A.X.presheaf.stalk x} (hg : stalkIdeal A.boundary x = Ideal.span {g})
    {f : A.X.presheaf.stalk x} (hf : f ∈ stalkIdeal s x) {m : ℕ} (hm : 0 < m) :
    ∃ y, algebraMap _ A.X.functionField y =
        algebraMap _ _ g ^ (N * m) * coeff m (A.flow i (algebraMap _ _ f)) ∧
      IsIntegralOverIdeal (stalkIdeal s x) y := by
  by_cases hb : x ∈ A.boundary.support
  · exact hs.exists_isIntegralOverIdeal_coeff hN.1 hb hx hg hf hm
  · have hsx : stalkIdeal s x = ⊤ := stalkIdeal_eq_top_of_notMem fun h => hb (hs.2.1 h)
    obtain ⟨y, hy⟩ := hN.2 x (mem_dom_iff.1 hx) g hg f m
    exact ⟨y, hy, isIntegralOverIdeal_of_mem (by rw [hsx]; exact Submodule.mem_top)⟩

variable {Z : Scheme.{u}} [IsIntegral Z]

/-- The coefficients of the rescaled extension. Let `ι : K(X) → K(Z)` be compatible with the stalk map of `ρ` at `z`, and let `θ^Z` extend the flow `θ_i` along `ι`. If `g^(N m) θ_{i,m}(f) = y` in `K(X)` for germs `f`, `y` at `ρ z`, then the coefficient of degree `m` of the rescaling of `θ^Z(ρ f)` by the image `G` of `g` is the image of `y`. -/
theorem coeff_rescale_lift {ρ : Z ⟶ A.X} {z : Z} (ι : A.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap _ _ f) = algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    {i : Fin A.chainLength} (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ q, θ (ι q) = PowerSeries.map ι (A.flow i q)) {N m : ℕ}
    {g f y : A.X.presheaf.stalk (ρ z)}
    (hy : algebraMap _ A.X.functionField y =
      algebraMap _ _ g ^ (N * m) * coeff m (A.flow i (algebraMap _ _ f))) :
    algebraMap _ Z.functionField ((ρ.stalkMap z).hom y) =
      coeff m (rescale (algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ N)
        (θ (algebraMap _ Z.functionField ((ρ.stalkMap z).hom f)))) := by
  rw [← hι f, hθ, coeff_rescale, coeff_map, ← hι y, hy, map_mul, map_pow, hι g, pow_mul]

/-- **The lift of an integral flow to a normalized blowup along a stable ideal** (item PC.4s.1d). Let the flow `θ_i` of `A` be integral of level `N`, let `s` be a stable ideal and `ρ : Z ⟶ X` the normalized blowup along `s`, and let `z ∈ Z` lie over a point `x` at which `θ_i` is read (`LinkFrame.Dom`), with `π_x = (g)`. Let `ι : K(X) → K(Z)` be compatible with the stalk map of `ρ` at `z`, and let `θ^Z : K(Z) → K(Z)⟦T⟧` extend `θ_i` along `ι`, with constant term the identity. Then for every germ `F` at `z` the series `∑ g^(N m) θ^Z_m(F) T^m` has coefficients in `𝒪_{Z,z}`. This is `IsNormalizedBlowup.flow_mem_range_map` (item PC.4s.1c), whose hypotheses are the integrality of the flow and `IsIntegralFlow.exists_isIntegralOverIdeal_coeff`. -/
theorem IsIntegralFlow.flow_lift {i : Fin A.chainLength} {N : ℕ} (hN : A.IsIntegralFlow i N)
    (hnorm : LocallyUniversallyFiniteNormalization A.X) {s : A.X.IdealSheafData}
    (hs : A.IsStable s) {ρ : Z ⟶ A.X} (hρ : IsNormalizedBlowup ρ s) (z : Z) (hz : ρ z ∈ A.Dom i)
    {g : A.X.presheaf.stalk (ρ z)} (hg : stalkIdeal A.boundary (ρ z) = Ideal.span {g})
    (ι : A.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap _ _ f) = algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ q, θ (ι q) = PowerSeries.map ι (A.flow i q)) (hθ0 : ∀ q, constantCoeff (θ q) = q)
    (F : Z.presheaf.stalk z) :
    rescale (algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ N)
        (θ (algebraMap _ Z.functionField F)) ∈
      (PowerSeries.map (algebraMap (Z.presheaf.stalk z) Z.functionField)).range := by
  have := A.isVariety
  have : IsNoetherian A.X := Reduction.isNoetherian_of_isVariety A.toBase
  refine hρ.flow_mem_range_map hnorm A.isIntegrallyClosed
    ((isNowhereDense_support_of_invertible A.boundary_invertible).mono hs.2.1) z
    ((rescale (algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ N)).comp θ)
    (fun q => ?_) (fun f => ?_) (fun f hf m hm => ?_) F
  · rw [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, hθ0]
  · refine (mem_range_map_iff _ _).2 fun m => ?_
    obtain ⟨y, hy⟩ := hN.2 _ (mem_dom_iff.1 hz) g hg f m
    exact ⟨(ρ.stalkMap z).hom y, coeff_rescale_lift ι hι θ hθ hy⟩
  · obtain ⟨y, hy, hyi⟩ := hN.exists_isIntegralOverIdeal_coeff hs hz hg hf hm
    exact ⟨y, coeff_rescale_lift ι hι θ hθ hy, hyi⟩

/-- **The lift of the flows of a frame with the chain conditions** (item PC.4s.1d). Every flow `θ_i` of a frame with the chain conditions has a level `N` with radius `e^(-N)`, for which the conclusion of `IsIntegralFlow.flow_lift` holds on every normalized blowup along a stable ideal, at every point over a point at which `θ_i` is read (`LinkFrame.Dom`). -/
theorem ChainConditions.flow_lift (hA : A.ChainConditions)
    (hnorm : LocallyUniversallyFiniteNormalization A.X) (i : Fin A.chainLength) :
    ∃ N : ℕ, A.IsIntegralFlow i N ∧ ∀ {s : A.X.IdealSheafData}, A.IsStable s →
      ∀ {Z : Scheme.{u}} [IsIntegral Z] {ρ : Z ⟶ A.X}, IsNormalizedBlowup ρ s → ∀ (z : Z),
        ρ z ∈ A.Dom i →
        ∀ {g : A.X.presheaf.stalk (ρ z)}, stalkIdeal A.boundary (ρ z) = Ideal.span {g} →
        ∀ (ι : A.X.functionField →+* Z.functionField),
          (∀ f, ι (algebraMap _ _ f) = algebraMap _ Z.functionField ((ρ.stalkMap z).hom f)) →
        ∀ (θ : Z.functionField →+* PowerSeries Z.functionField),
          (∀ q, θ (ι q) = PowerSeries.map ι (A.flow i q)) → (∀ q, constantCoeff (θ q) = q) →
        ∀ F : Z.presheaf.stalk z,
          rescale (algebraMap _ Z.functionField ((ρ.stalkMap z).hom g) ^ N)
              (θ (algebraMap _ Z.functionField F)) ∈
            (PowerSeries.map (algebraMap (Z.presheaf.stalk z) Z.functionField)).range := by
  obtain ⟨N, hN⟩ := hA.integral i
  exact ⟨N, hN, fun {_} hs {_} _ {_} hρ z hz {_} hg ι hι θ hθ hθ0 F =>
    hN.flow_lift hnorm hs hρ z hz hg ι hι θ hθ hθ0 F⟩

/-- **(C2) for the lifted flow** (item PC.4s.1d). In the setting of `IsIntegralFlow.flow_lift`, let `w` be a point of the link of `Z` for a boundary `π_Z` with `π_Z = (g)` at the centre `z` of `w`. Then `|θ^Z_m(F)|_w e^(-N m) ≤ 1` for every germ `F` at `z` and every `m`. -/
theorem IsIntegralFlow.normLE_coeff_lift {i : Fin A.chainLength} {N : ℕ}
    (hN : A.IsIntegralFlow i N) (hnorm : LocallyUniversallyFiniteNormalization A.X)
    {s : A.X.IdealSheafData} (hs : A.IsStable s) {ρ : Z ⟶ A.X} (hρ : IsNormalizedBlowup ρ s)
    {πZ : Z.IdealSheafData} (w : LinkPoint Z πZ) (hz : ρ w.centre ∈ A.Dom i)
    {g : A.X.presheaf.stalk (ρ w.centre)}
    (hg : stalkIdeal A.boundary (ρ w.centre) = Ideal.span {g})
    (hgZ : stalkIdeal πZ w.centre = Ideal.span {(ρ.stalkMap w.centre).hom g})
    (ι : A.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap _ _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap w.centre).hom f))
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ q, θ (ι q) = PowerSeries.map ι (A.flow i q)) (hθ0 : ∀ q, constantCoeff (θ q) = q)
    (F : Z.presheaf.stalk w.centre) (m : ℕ) :
    w.NormLE (coeff m (θ (algebraMap _ _ F))) (1 / Real.exp (-N) ^ m) :=
  w.normLE_coeff_of_mem_range_map hgZ θ (hN.flow_lift hnorm hs hρ w.centre hz hg ι hι θ hθ hθ0 F) m

/-- **(C3) for the lifted flow** (item PC.4s.1d). Let `ι : K(X) → K(Z)` be compatible with the stalk map of `ρ : Z ⟶ X` at the centre `z` of a point `w` of the link of `Z` for a boundary `π_Z`, and let `θ^Z` extend the flow `θ_i`, integral of level `N`, with constant term the identity. If `π_x = (g)` at `x = ρ z` and `π_Z = (g)` at `z`, then `|θ^Z_m(g)|_w e^(-N m) ≤ |π_Z|_w` for every `m`. The boundary `π` is stable, so `g^(N m) θ_{i,m}(g)` is integral over `(g)` for `m ≥ 1`, hence lies in `(g)` since `𝒪_{X,x}` is normal. -/
theorem IsIntegralFlow.normLE_coeff_lift_boundary {i : Fin A.chainLength} {N : ℕ}
    (hN : A.IsIntegralFlow i N) {ρ : Z ⟶ A.X} {πZ : Z.IdealSheafData} (w : LinkPoint Z πZ)
    (hz : ρ w.centre ∈ A.Dom i) {g : A.X.presheaf.stalk (ρ w.centre)}
    (hg : stalkIdeal A.boundary (ρ w.centre) = Ideal.span {g})
    (hgZ : stalkIdeal πZ w.centre = Ideal.span {(ρ.stalkMap w.centre).hom g})
    (ι : A.X.functionField →+* Z.functionField)
    (hι : ∀ f, ι (algebraMap _ _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap w.centre).hom f))
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ q, θ (ι q) = PowerSeries.map ι (A.flow i q)) (hθ0 : ∀ q, constantCoeff (θ q) = q)
    (m : ℕ) :
    w.NormLE (coeff m (θ (algebraMap _ _ ((ρ.stalkMap w.centre).hom g))))
      (w.idealNorm πZ / Real.exp (-N) ^ m) := by
  refine w.normLE_coeff_boundary hgZ θ ?_
  rcases m.eq_zero_or_pos with rfl | hm
  · exact ⟨_, Ideal.mem_span_singleton_self _, by
      rw [Nat.mul_zero, pow_zero, one_mul, coeff_zero_eq_constantCoeff_apply, hθ0]⟩
  have := A.isIntegrallyClosed (ρ w.centre)
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨a, ha, hag⟩ := A.boundary_invertible (ρ w.centre)
    rw [hg, Ideal.span_singleton_eq_bot.2 rfl] at hag
    exact nonZeroDivisors.ne_zero ha (Ideal.span_singleton_eq_bot.1 hag.symm)
  obtain ⟨y, hy, hyi⟩ := hN.exists_isIntegralOverIdeal_coeff A.isStable_boundary hz hg
    (hg ▸ Ideal.mem_span_singleton_self g) hm
  have hmem := Algebra.isIntegralOverIdeal_iff_mem_integralClosurePow.1 hyi
  rw [hg, Algebra.integralClosurePow_span_singleton hg0, pow_one] at hmem
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨(ρ.stalkMap w.centre).hom (a * g), Ideal.mem_span_singleton'.2
    ⟨(ρ.stalkMap w.centre).hom a, by rw [map_mul]⟩, ?_⟩
  rw [coeff_rescale_lift ι hι θ hθ hy, coeff_rescale, pow_mul]

/-- **Stability in norm form for the lifted flow** (item PC.4s.1d). In the setting of `IsIntegralFlow.normLE_coeff_lift_boundary`, let `M` be an ideal sheaf of `Z` such that for every germ `F` of `M` at `z` and every `m ≥ 1` the function `g^(N m) θ^Z_m(F)` lies in `𝒪_{Z,z}` and is integral over `M_z`. Then `|θ^Z_m(F)|_w e^(-N m) ≤ |M|_w` for all such `F` and `m`: this is `LinkPoint.normLE_of_isIntegralOverIdeal_mul_pow` at the generator `g` of `π_Z`. -/
theorem IsIntegralFlow.normLE_coeff_lift_of_isIntegralOverIdeal {ρ : Z ⟶ A.X}
    {πZ : Z.IdealSheafData} (w : LinkPoint Z πZ) {g : A.X.presheaf.stalk (ρ w.centre)}
    (hgZ : stalkIdeal πZ w.centre = Ideal.span {(ρ.stalkMap w.centre).hom g})
    (θ : Z.functionField →+* PowerSeries Z.functionField) {N : ℕ} (M : Z.IdealSheafData)
    (hM : ∀ F ∈ stalkIdeal M w.centre, ∀ m : ℕ, 0 < m → ∃ y, algebraMap _ Z.functionField y =
      algebraMap _ _ ((ρ.stalkMap w.centre).hom g) ^ (N * m) * coeff m (θ (algebraMap _ _ F)) ∧
        IsIntegralOverIdeal (stalkIdeal M w.centre) y)
    {F : Z.presheaf.stalk w.centre} (hF : F ∈ stalkIdeal M w.centre) {m : ℕ} (hm : 0 < m) :
    w.NormLE (coeff m (θ (algebraMap _ _ F))) (w.idealNorm M / Real.exp (-N) ^ m) := by
  obtain ⟨y, hy, hyi⟩ := hM F hF m hm
  exact w.normLE_of_isIntegralOverIdeal_mul_pow hgZ M hy hyi

end LinkFrame

end Singularity

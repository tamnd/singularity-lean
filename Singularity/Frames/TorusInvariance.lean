/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.FrameSliceStable
import Singularity.Frames.TorusLift
import Singularity.Scheme.BlowupComposite

/-!
# Torus invariance of push-forwards from a normalized blowup

This file is part 3 of item PC.4s.3b of the route change for Statement P on issue #1432. Let `τ` be a torus expansion of a link frame `A`, with axes `θ_i = torusAxis i ∘ τ`, let `ρ : Z ⟶ X` be a normalized blowup along a stable ideal `s` and let `θ^Z_i` be lifts of the `θ_i` to the function field of `Z`. Part 2 (`Frames/TorusLift.lean`) shows that the `θ^Z_i` preserve the inverse image of `s` and the saturated ideals at every point of `Z`. Here this is pushed down to `X`.

Let `I` be an ideal sheaf on `Z` whose stalks are preserved by every `θ^Z_i`. Then the push-forward `I.map ρ` is invariant. By part 1 (`LinkFrame.isInvariant_iff_forall_coeff`) it is enough that the sections of `I.map ρ` on a torus stable affine open set `U_x` are closed under the coefficients of `θ_i`. Let `h` be such a section and `h'` the section on `U_x` with `h' = θ_{i,n}(h)` in `K`, which exists since the sections on `U_x` are graded. A section lies in `I.map ρ` as soon as its pull-back to every point `z` of `ρ⁻¹ U_x` lies in the stalk of `I` (`mem_ideal_map_of_forall_stalkMap`). The pull-back of `h` lies there, and the pull-back of `h'` is the coefficient of degree `n` of `θ^Z_i` applied to it, since `θ^Z_i` extends `θ_i`.

For `I = (s 𝒪_Z)^d J` the push-forward is the ideal `compositeIdeal ρ s J d` of Proposition 6.1.7, and the step `s' = s · compositeIdeal ρ s J d` of the construction is invariant when `J` is preserved by the `θ^Z_i`.

## Main results

* `Singularity.mem_ideal_map_of_forall_stalkMap`: membership in the push-forward along a quasi-compact morphism is tested at the stalks.
* `Singularity.LinkFrame.IsTorusExpansion.isInvariant_map`: the push-forward of an ideal sheaf preserved by the lifts of the axes is invariant.
* `Singularity.LinkFrame.IsTorusExpansion.isInvariant_compositeIdeal`, `Singularity.LinkFrame.IsTorusExpansion.isInvariant_mul_compositeIdeal`: the ideals `compositeIdeal ρ s J d` and `s · compositeIdeal ρ s J d` are invariant.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

section Saturation

variable {Z : Scheme.{u}}

/-- **Membership in a push-forward at the stalks.** Let `p : Y ⟶ Z` be quasi-compact and `I` an ideal sheaf on `Y`. A section `h` of `𝒪_Z` on an affine open `V` lies in the push-forward `I.map p` if, at every point `y` of `p⁻¹ V`, the image of the germ of `h` at `p y` in the stalk of `Y` at `y` lies in the stalk of `I`. The push-forward is the kernel of `𝒪_Z → (p ∘ i)_* 𝒪`, for the closed subscheme `i` of `I`, and the germs of the image of `h` vanish, since the kernel of the map of stalks of `i` is the stalk of `I`. -/
theorem mem_ideal_map_of_forall_stalkMap {Y : Scheme.{u}} (p : Y ⟶ Z) [QuasiCompact p]
    (I : Y.IdealSheafData) (V : Z.affineOpens) (h : Γ(Z, V.1))
    (H : ∀ (y : Y) (hy : p y ∈ V.1),
      (p.stalkMap y).hom ((Z.presheaf.germ V.1 (p y) hy).hom h) ∈ stalkIdeal I y) :
    h ∈ (I.map p).ideal V := by
  rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply, RingHom.mem_ker]
  refine TopCat.Presheaf.section_ext I.subscheme.sheaf _ _ _ fun y hy => ?_
  have hmem : (p.stalkMap (I.subschemeι y)).hom
      ((Z.presheaf.germ V.1 (p (I.subschemeι y)) hy).hom h) ∈
        RingHom.ker (I.subschemeι.stalkMap y).hom := by
    rw [ker_stalkMap_subschemeι]
    exact H _ hy
  rw [RingHom.mem_ker, ← CommRingCat.comp_apply, ← Scheme.Hom.stalkMap_comp] at hmem
  exact ((Scheme.Hom.germ_stalkMap_apply (I.subschemeι ≫ p) V.1 y hy h).symm.trans hmem).trans
    (map_zero _).symm

end Saturation

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}
  {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
  {Z : Scheme.{u}} [IsIntegral Z]

/-- **Push-forwards of preserved ideals are invariant** (item PC.4s.3b). Let `ρ : Z ⟶ X` be quasi-compact, let `ι : K(X) → K(Z)` be compatible with the maps of stalks of `ρ`, and let `θ^Z_i` extend the axes `θ_i` of a torus expansion along `ι`. Let `I` be an ideal sheaf on `Z` such that at every point `z`, `θ^Z_i(F)` has coefficients in the stalk of `I` for every `F` in it. Then `I.map ρ` is invariant. -/
theorem IsTorusExpansion.isInvariant_map (hτ : A.IsTorusExpansion τ) {ρ : Z ⟶ A.X}
    [QuasiCompact ρ] (ι : A.X.functionField →+* Z.functionField)
    (hι : ∀ z f, ι (algebraMap (A.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    (θ : Fin A.rank → Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ i q, θ i (ι q) = PowerSeries.map ι ((torusAxis i).comp τ q))
    (I : Z.IdealSheafData)
    (hI : ∀ i z, ∀ F ∈ stalkIdeal I z,
      CoeffsIn (stalkIdeal I z) (θ i (algebraMap _ Z.functionField F))) :
    A.IsInvariant (I.map ρ) := by
  rw [isInvariant_iff_forall_coeff hτ]
  rintro x i _ ⟨h, hh, rfl⟩ n
  have : Nonempty (A.stableOpen x : A.X.Opens) := ⟨⟨x, A.mem_stableOpen x⟩⟩
  obtain ⟨h', e⟩ := coeff_mem_of_isGradedBy ((torusAxis i).comp τ) i (hτ.axis i) (A.graded x)
    ⟨h, rfl⟩ n
  refine ⟨h', mem_ideal_map_of_forall_stalkMap ρ I (A.stableOpen x) h' fun z hz => ?_, e⟩
  have hsec : ∀ t : Γ(A.X, A.stableOpen x),
      algebraMap _ A.X.functionField ((A.X.presheaf.germ _ (ρ z) hz).hom t) =
        sectionsToFunctionField (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x) t :=
    fun t => (sectionsToFunctionField_apply _ (ρ z) hz t).trans
      (sectionsToFunctionField_apply _ x (A.mem_stableOpen x) t).symm
  have hF : (ρ.stalkMap z).hom ((A.X.presheaf.germ _ (ρ z) hz).hom h) ∈ stalkIdeal I z := by
    have h1 := map_ideal_le_stalkIdeal (I.map ρ) (A.stableOpen x) hz (Ideal.mem_map_of_mem _ hh)
    have h2 : (ρ.stalkMap z).hom ((A.X.presheaf.germ _ (ρ z) hz).hom h) ∈
        pullbackIdealAt ρ (I.map ρ) z :=
      Ideal.mem_map_of_mem _ h1
    rw [← stalkIdeal_comap] at h2
    exact stalkIdeal_mono (Scheme.IdealSheafData.comap_map_le _ _) z h2
  obtain ⟨y, hy, ey⟩ := hI i z _ hF n
  convert hy
  apply IsFractionRing.injective (Z.presheaf.stalk z) Z.functionField
  rw [ey, ← hι z, ← hι z, hsec, hsec, e, hθ, coeff_map]

/-- Let `θ^Z` have coefficients in `𝒪_{Z,z}` on `𝒪_{Z,z}` and preserve the inverse image `s 𝒪_{Z,z}` and the stalk of `J` at `z`. Then it preserves the stalk of `(s 𝒪_Z)^d J` at `z`. -/
theorem coeffsIn_stalkIdeal_comap_pow_mul {s : A.X.IdealSheafData} {ρ : Z ⟶ A.X} {z : Z}
    (θ : Z.functionField →+* PowerSeries Z.functionField)
    (hR : ∀ F : Z.presheaf.stalk z,
      CoeffsIn (⊤ : Ideal (Z.presheaf.stalk z)) (θ (algebraMap _ Z.functionField F)))
    (hs : ∀ F ∈ pullbackIdealAt ρ s z,
      CoeffsIn (pullbackIdealAt ρ s z) (θ (algebraMap _ Z.functionField F)))
    {J : Z.IdealSheafData}
    (hJ : ∀ F ∈ stalkIdeal J z, CoeffsIn (stalkIdeal J z) (θ (algebraMap _ Z.functionField F)))
    (d : ℕ) {F : Z.presheaf.stalk z} (hF : F ∈ stalkIdeal (s.comap ρ ^ d * J) z) :
    CoeffsIn (stalkIdeal (s.comap ρ ^ d * J) z) (θ (algebraMap _ Z.functionField F)) := by
  rw [stalkIdeal_mul, stalkIdeal_pow, stalkIdeal_comap] at hF ⊢
  exact coeffsIn_mul_of_forall θ (fun a ha => coeffsIn_pow_of_forall θ hR hs d ha) hJ hF

/-- **The composite ideal is invariant** (item PC.4s.3b). Let `ρ : Z ⟶ X` be a normalized blowup along a stable ideal `s`, let `ι : K(X) → K(Z)` be compatible with the maps of stalks of `ρ`, and let `θ^Z_i` extend the axes `θ_i` of a torus expansion along `ι`, with constant term the identity. Let `J` be an ideal sheaf on `Z` whose stalks are preserved by every `θ^Z_i`. Then the ideal `compositeIdeal ρ s J d = ρ_*((s 𝒪_Z)^d J)` of Proposition 6.1.7 is invariant for every `d`. The `θ^Z_i` preserve `s 𝒪_Z` (`IsTorusExpansion.coeffsIn_pullbackIdealAt_lift`), so they preserve `(s 𝒪_Z)^d J`, and `IsTorusExpansion.isInvariant_map` applies. -/
theorem IsTorusExpansion.isInvariant_compositeIdeal (hτ : A.IsTorusExpansion τ)
    (hnorm : LocallyUniversallyFiniteNormalization A.X) {s : A.X.IdealSheafData}
    (hs : A.IsStable s) {ρ : Z ⟶ A.X} (hρ : IsNormalizedBlowup ρ s)
    (ι : A.X.functionField →+* Z.functionField)
    (hι : ∀ z f, ι (algebraMap (A.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    (θ : Fin A.rank → Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ i q, θ i (ι q) = PowerSeries.map ι ((torusAxis i).comp τ q))
    (hθ0 : ∀ i q, constantCoeff (θ i q) = q) {J : Z.IdealSheafData}
    (hJ : ∀ i z, ∀ F ∈ stalkIdeal J z,
      CoeffsIn (stalkIdeal J z) (θ i (algebraMap _ Z.functionField F))) (d : ℕ) :
    A.IsInvariant (compositeIdeal ρ s J d) := by
  have := hρ.isProper
  refine hτ.isInvariant_map ι hι θ hθ _ fun i z F hF => ?_
  have hR := hτ.coeffsIn_top_lift i hnorm hs hρ z ι (hι z) (θ i) (hθ i) (hθ0 i)
  exact coeffsIn_stalkIdeal_comap_pow_mul (θ i) hR
    (fun F' hF' => hτ.coeffsIn_pullbackIdealAt_lift hs.1 ι (hι z) (θ i) (hθ i) hR hF')
    (hJ i z) d hF

/-- **The step is invariant** (item PC.4s.3b). In the setting of `IsTorusExpansion.isInvariant_compositeIdeal`, the ideal `s · compositeIdeal ρ s J d` is invariant, as a product of invariant ideals. -/
theorem IsTorusExpansion.isInvariant_mul_compositeIdeal (hτ : A.IsTorusExpansion τ)
    (hnorm : LocallyUniversallyFiniteNormalization A.X) {s : A.X.IdealSheafData}
    (hs : A.IsStable s) {ρ : Z ⟶ A.X} (hρ : IsNormalizedBlowup ρ s)
    (ι : A.X.functionField →+* Z.functionField)
    (hι : ∀ z f, ι (algebraMap (A.X.presheaf.stalk (ρ z)) _ f) =
      algebraMap _ Z.functionField ((ρ.stalkMap z).hom f))
    (θ : Fin A.rank → Z.functionField →+* PowerSeries Z.functionField)
    (hθ : ∀ i q, θ i (ι q) = PowerSeries.map ι ((torusAxis i).comp τ q))
    (hθ0 : ∀ i q, constantCoeff (θ i q) = q) {J : Z.IdealSheafData}
    (hJ : ∀ i z, ∀ F ∈ stalkIdeal J z,
      CoeffsIn (stalkIdeal J z) (θ i (algebraMap _ Z.functionField F))) (d : ℕ) :
    A.IsInvariant (s * compositeIdeal ρ s J d) :=
  hs.1.mul (hτ.isInvariant_compositeIdeal hnorm hs hρ ι hι θ hθ hθ0 hJ d)

end LinkFrame

end Singularity

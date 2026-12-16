/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Singularity.Algebra.Normalization
import Singularity.Scheme.IdealComap
import Singularity.Statements.Frame

/-!
# The variety of a cube frame

Let `A = (X, π, c)` be a link frame and `S` a finite set of variables. Definition 11.1.7 of Volume 10 of the handbook builds the cube frame `A_S` on `X_S = X × 𝔸^S`. The paragraph "The graded pair" after it checks that `X_S` is a normal variety with the invertible boundary `π 𝒪_{X_S}`, regular off the boundary. This file proves these facts for `𝔸(n; X)` with `n` finite. They are the first stage of the construction of the cube frames.

## The proof

The projection `𝔸(n; X) ⟶ X` is smooth and affine, so `𝔸(n; X)` is a variety, and it is integral when `X` is (Mathlib). Let `z` be a point over `x ∈ X`, and let `U = Spec B` be an affine open set around `x`. Then `𝔸(n; U) = Spec B[t]` is an open subscheme of `𝔸(n; X)` that contains `z`, so the local ring at `z` is a local ring of `B[t]`.

* If the local rings of `X` are integrally closed, then so is `B`, and so is `B[t]` (the polynomial ring over an integrally closed domain is integrally closed), and so are its localizations.
* If `U` lies in the regular locus of `X`, then `B` is a regular ring, and so is `B[t]` (Mathlib), so its local rings are regular.
* The projection is flat, so its maps of local rings are flat local maps of local rings, which are injective. So the image of a nonzero generator of `π` at `x` is a nonzero generator of `π 𝒪` at `z`.

## Main results

* `Singularity.isVariety_affineSpace`: `𝔸(n; X)` is a variety over `k`.
* `Singularity.isIntegrallyClosed_stalk_affineSpace`: its local rings are integrally closed.
* `Singularity.compl_support_comap_subset_regularLocus`: it is regular off `π 𝒪`.
* `Singularity.exists_stalkIdeal_comap_eq_span`: `π 𝒪` is invertible.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory

universe u

namespace Singularity

variable {X : Scheme.{u}} {n : Type u}

/-- The maps of local rings of a flat morphism are injective: they are flat local maps of local rings. -/
theorem injective_stalkMap_of_flat {Y : Scheme.{u}} (f : Y ⟶ X) [Flat f] (y : Y) :
    Function.Injective (f.stalkMap y).hom := by
  algebraize [(f.stalkMap y).hom]
  have : Module.FaithfullyFlat (X.presheaf.stalk (f y)) (Y.presheaf.stalk y) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f y) (f.toLRSHom.prop y)
  exact ‹RingHom.FaithfullyFlat _›.injective

/-- The local ring of an affine scheme `Y` at the point of a prime `p` of `Γ(Y, ⊤)` is the localization at `p`. -/
noncomputable def stalkEquivLocalization (Y : Scheme.{u}) [IsAffine Y] (p : PrimeSpectrum Γ(Y, ⊤)) :
    Y.presheaf.stalk (Y.isoSpec.inv p) ≃+* Localization.AtPrime p.asIdeal :=
  (asIso (Y.isoSpec.inv.stalkMap (show Spec Γ(Y, ⊤) from p))).commRingCatIsoToRingEquiv.trans
    (Spec.stalkIso Γ(Y, ⊤) p).commRingCatIsoToRingEquiv

/-- The map `𝔸(n; Y) ⟶ 𝔸(n; X)` induced by an open immersion is an open immersion. -/
instance isOpenImmersion_affineSpace_map {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] :
    IsOpenImmersion (AffineSpace.map n f) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (AffineSpace.isPullback_map f).flip ‹_›

/-- A point of `𝔸(n; X)` over an open set `U` of `X` comes from `𝔸(n; U)`. -/
theorem exists_affineSpace_map_eq (U : X.Opens) {z : 𝔸(n; X)} (hz : (𝔸(n; X) ↘ X) z ∈ U) :
    ∃ y, AffineSpace.map n U.ι y = z := by
  have h := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback
    (AffineSpace.isPullback_map (n := n) U.ι).flip ⊤
  have hz' : z ∈ (𝔸(n; X) ↘ X) ⁻¹ᵁ (U.ι ''ᵁ ⊤) := by rwa [Scheme.Opens.ι_image_top]
  rw [← h] at hz'
  obtain ⟨y, -, hy⟩ := hz'
  exact ⟨y, hy⟩

/-- The local ring of `𝔸(n; X)` at a point over an affine open set `U = Spec B` is a localization of `B[t]` at a prime. -/
theorem exists_ringEquiv_stalk_affineSpace (U : X.Opens) [IsAffine U.toScheme] {z : 𝔸(n; X)}
    (hz : (𝔸(n; X) ↘ X) z ∈ U) :
    ∃ p : PrimeSpectrum (MvPolynomial n Γ(U.toScheme, ⊤)),
      Nonempty (𝔸(n; X).presheaf.stalk z ≃+* Localization.AtPrime p.asIdeal) := by
  obtain ⟨y, rfl⟩ := exists_affineSpace_map_eq U hz
  exact ⟨(AffineSpace.isoOfIsAffine n U.toScheme).hom y,
    ⟨(asIso ((AffineSpace.map n U.ι).stalkMap y)).commRingCatIsoToRingEquiv.trans
      ((asIso ((AffineSpace.isoOfIsAffine n U.toScheme).hom.stalkMap y)).commRingCatIsoToRingEquiv.symm.trans
        (Spec.stalkIso _ _).commRingCatIsoToRingEquiv)⟩⟩

/-- `𝔸(n; X)` is a variety over `k` if `X` is. -/
instance isVariety_affineSpace {k : Type u} [Field k] (f : X ⟶ Spec (.of k)) [IsVariety X f]
    [Finite n] : IsVariety 𝔸(n; X) (𝔸(n; X) ↘ X ≫ f) where
  reduced := haveI : IsReduced X := IsVariety.reduced (f := f); inferInstance
  finiteType := haveI : LocallyOfFiniteType f := IsVariety.finiteType; inferInstance
  quasiCompact := haveI : QuasiCompact f := IsVariety.quasiCompact; inferInstance
  separated := haveI : IsSeparated f := IsVariety.separated; inferInstance

/-- The local rings of `𝔸(n; X)` are integrally closed if those of the integral scheme `X` are. -/
theorem isIntegrallyClosed_stalk_affineSpace [IsIntegral X] [Finite n]
    (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) (z : 𝔸(n; X)) :
    IsIntegrallyClosed (𝔸(n; X).presheaf.stalk z) := by
  obtain ⟨U, hU, hzU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := (𝔸(n; X) ↘ X) z) (U := ⊤) trivial
  have : IsAffine U.toScheme := hU
  have : Nonempty U := ⟨⟨_, hzU⟩⟩
  have : IsIntegrallyClosed Γ(U.toScheme, ⊤) := by
    refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
    let q : PrimeSpectrum Γ(U.toScheme, ⊤) := ⟨p, hp.isPrime⟩
    have := hX (U.ι (U.toScheme.isoSpec.inv q))
    exact IsIntegrallyClosed.of_equiv
      ((asIso (U.ι.stalkMap (U.toScheme.isoSpec.inv q))).commRingCatIsoToRingEquiv.trans
        (stalkEquivLocalization U.toScheme q))
  have := Algebra.isIntegrallyClosed_mvPolynomial Γ(U.toScheme, ⊤) n
  obtain ⟨p, ⟨e⟩⟩ := exists_ringEquiv_stalk_affineSpace U hzU
  have := isIntegrallyClosed_of_isLocalization (Localization.AtPrime p.asIdeal) p.asIdeal.primeCompl
    p.asIdeal.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv e.symm

/-- The points of `𝔸(n; X)` over an open set `W` in the regular locus of `X` are regular. -/
theorem mem_regularLocus_affineSpace [IsLocallyNoetherian X] [Finite n] {W : X.Opens}
    (hW : (W : Set X) ⊆ regularLocus X) {z : 𝔸(n; X)} (hz : (𝔸(n; X) ↘ X) z ∈ W) :
    z ∈ regularLocus 𝔸(n; X) := by
  obtain ⟨U, hU, hzU, hUW⟩ := exists_isAffineOpen_mem_and_subset hz
  have : IsAffine U.toScheme := hU
  have : IsNoetherianRing Γ(U.toScheme, ⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  have : IsRegularRing Γ(U.toScheme, ⊤) := by
    refine isRegularRing_iff.mpr fun p hp => ?_
    let q : PrimeSpectrum Γ(U.toScheme, ⊤) := ⟨p, hp⟩
    have hreg : IsRegularLocalRing (X.presheaf.stalk (U.ι (U.toScheme.isoSpec.inv q))) :=
      hW (hUW (U.toScheme.isoSpec.inv q).2)
    exact IsRegularLocalRing.of_ringEquiv
      ((asIso (U.ι.stalkMap (U.toScheme.isoSpec.inv q))).commRingCatIsoToRingEquiv.trans
        (stalkEquivLocalization U.toScheme q))
  obtain ⟨p, ⟨e⟩⟩ := exists_ringEquiv_stalk_affineSpace U hzU
  have := isRegularRing_iff.mp (inferInstance : IsRegularRing (MvPolynomial n Γ(U.toScheme, ⊤)))
    p.asIdeal
  exact IsRegularLocalRing.of_ringEquiv e.symm

/-- `𝔸(n; X)` is regular off the pullback `π 𝒪` of an ideal sheaf `π` if `X` is regular off `π`. -/
theorem compl_support_comap_subset_regularLocus [IsLocallyNoetherian X] [Finite n]
    {π : X.IdealSheafData} (hπ : (π.support : Set X)ᶜ ⊆ regularLocus X) :
    ((π.comap (𝔸(n; X) ↘ X)).support : Set 𝔸(n; X))ᶜ ⊆ regularLocus 𝔸(n; X) := fun z hz =>
  mem_regularLocus_affineSpace (W := ⟨(π.support : Set X)ᶜ, π.support.isClosed.isOpen_compl⟩) hπ
    (by simpa using hz)

/-- The pullback `π 𝒪` to `𝔸(n; X)` of an invertible ideal sheaf `π` on the integral scheme `X` is invertible: the image of a generator of `π` at `x` generates `π 𝒪` at each point over `x`, and it is not zero since the projection is flat. -/
theorem exists_stalkIdeal_comap_eq_span [IsIntegral X] [Finite n] {π : X.IdealSheafData}
    (hπ : ∀ x : X, ∃ a ∈ nonZeroDivisors (X.presheaf.stalk x), stalkIdeal π x = Ideal.span {a})
    (z : 𝔸(n; X)) : ∃ a ∈ nonZeroDivisors (𝔸(n; X).presheaf.stalk z),
      stalkIdeal (π.comap (𝔸(n; X) ↘ X)) z = Ideal.span {a} := by
  obtain ⟨a, ha, h⟩ := hπ ((𝔸(n; X) ↘ X) z)
  refine ⟨((𝔸(n; X) ↘ X).stalkMap z).hom a, mem_nonZeroDivisors_of_ne_zero fun h0 =>
    nonZeroDivisors.ne_zero ha (injective_stalkMap_of_flat _ z (h0.trans (map_zero _).symm)), ?_⟩
  rw [stalkIdeal_comap, pullbackIdealAt, h, Ideal.map_span, Set.image_singleton]

end Singularity

/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.GaussChartIdeal
import Singularity.Frames.MaxGauss

/-!
# The closure of the kernel point of a maximal point is invariant

This file is leaf L2 of the closure frame plan for item PC.8 of Statement P on issue #1432. Let `m` be a point of the link that is maximal in its level fibre (`LinkFrame.IsMaximalInFibre`), with centre `c` and kernel point `ξ`, and let `Y` be the closure of `ξ`. The vanishing ideal of `Y` is invariant under the torus.

The kernel point lies in the chart `U_c`, and the sections of `U_c` that vanish at `ξ` form the prime `Q` of `ξ`: a section vanishes at `ξ` exactly when its germ at `c` has seminorm `0`. At a maximal point the homogeneous components of such a section have seminorm `0` too (`IsMaximalInFibre.seminorm_germ_decompose_eq_zero`), so `Q` is graded. The stalk at `ξ` is the localization of `Γ(U_c)` at `Q`, so the axes of a torus expansion preserve its maximal ideal, as for `IsTorusExpansion.coeffsIn_map_germ`.

On an affine open set `V`, a section lies in the ideal of `Y` exactly when it vanishes at `ξ`, since an open set that meets the closure of `ξ` contains `ξ`. On a chart `U_x` the coefficients of the axes applied to a section of the ideal are sections of `U_x`. Their germs at `ξ` lie in the maximal ideal, so they lie in the ideal, and the coefficient criterion `isGradedBy_of_forall_coeff` gives the grading.

## Main definitions

* `Singularity.LinkFrame.kernelSectionIdeal`: the prime of the kernel point in the sections of the chart at the centre.

## Main results

* `Singularity.mem_vanishingIdeal_closure_singleton_iff`: on an affine open set, the ideal of the closure of a point is the set of sections that vanish at the point.
* `Singularity.LinkFrame.IsMaximalInFibre.isGradedBy_kernelSectionIdeal`: at a maximal point the prime of the kernel point is graded.
* `Singularity.LinkFrame.IsMaximalInFibre.coeffsIn_maximalIdeal`: the axes preserve the maximal ideal of the local ring at the kernel point.
* `Singularity.LinkFrame.IsMaximalInFibre.isInvariant_vanishingIdeal`: the ideal of the closure of the kernel point is invariant.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

/-- On an affine open set `V`, a section lies in the ideal of the closure of a point `ξ` exactly when it vanishes at `ξ`. A point of `V` in the closure of `ξ` where the section does not vanish has a neighbourhood, the basic open set of the section, that contains `ξ`. -/
theorem mem_vanishingIdeal_closure_singleton_iff {X : Scheme.{u}} (ξ : X) (V : X.affineOpens)
    (t : Γ(X, V)) :
    t ∈ (Scheme.IdealSheafData.vanishingIdeal ⟨closure {ξ}, isClosed_closure⟩).ideal V ↔
      ξ ∉ X.basicOpen t := by
  have hV : IsAffineOpen (V : X.Opens) := V.2
  have key : ∀ p : Spec Γ(X, V), t ∈ PrimeSpectrum.asIdeal p ↔ hV.fromSpec p ∉ X.basicOpen t :=
    fun p => by
      rw [← Scheme.Hom.mem_preimage, hV.fromSpec_preimage_basicOpen]
      exact not_not.symm
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal, PrimeSpectrum.mem_vanishingIdeal]
  constructor
  · intro h hξ
    have hp := hV.fromSpec_primeIdealOf ⟨ξ, X.basicOpen_le t hξ⟩
    refine (key _).1 (h _ ?_) (by rw [hp]; exact hξ)
    show hV.fromSpec _ ∈ closure {ξ}
    rw [hp]
    exact subset_closure (Set.mem_singleton _)
  · intro h p hp
    refine (key p).2 fun hpt => ?_
    have hp' : hV.fromSpec p ∈ closure ({ξ} : Set X) := hp
    obtain ⟨y, hy, hyξ⟩ := mem_closure_iff.1 hp' _ (X.basicOpen t).isOpen hpt
    rw [Set.mem_singleton_iff.1 hyξ] at hy
    exact h hy

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k}

/-- Let `I` be an ideal of the sections of `U_x` such that the coefficients of `θ(a)`, for `a ∈ I`, are images of elements of `I`. Then for every point `y` of `U_x` and `a ∈ I`, the series `θ(a)` has coefficients in the image of `I` in `𝒪_{X,y}`. -/
theorem coeffsIn_map_germ_of_mem (θ : A.X.functionField →+* PowerSeries A.X.functionField)
    {x y : A.X} (hy : y ∈ (A.stableOpen x : A.X.Opens)) {I : Ideal Γ(A.X, A.stableOpen x)}
    (hI : ∀ a ∈ I, ∀ n, ∃ a' ∈ I,
      A.stableSectionsMap x a' = coeff n (θ (A.stableSectionsMap x a)))
    {a : Γ(A.X, A.stableOpen x)} (ha : a ∈ I) :
    CoeffsIn (I.map (A.X.presheaf.germ (A.stableOpen x) y hy).hom)
      (θ (algebraMap _ A.X.functionField ((A.X.presheaf.germ (A.stableOpen x) y hy).hom a))) :=
  fun n => by
    obtain ⟨a', ha', e⟩ := hI a ha n
    refine ⟨_, Ideal.mem_map_of_mem _ ha', ?_⟩
    change sectionsToFunctionField _ y hy a' = coeff n (θ (sectionsToFunctionField _ y hy a))
    rw [← sectionsToFunctionField_eq_of_mem _ (A.mem_stableOpen x) hy]
    exact e

variable (A) in
/-- The kernel point of a point of the link lies in the chart at its centre. -/
theorem kernelPoint_mem_stableOpen (m : A.Link) :
    m.kernelPoint ∈ (A.stableOpen m.centre : A.X.Opens) :=
  m.kernelPoint_mem (A.stableOpen m.centre).2 (A.mem_stableOpen m.centre)

variable (A) in
/-- The prime of the kernel point `ξ` of `m` in the sections of the chart `U_c` at the centre. -/
noncomputable abbrev kernelSectionIdeal (m : A.Link) : Ideal Γ(A.X, A.stableOpen m.centre) :=
  ((A.stableOpen m.centre).2.primeIdealOf ⟨m.kernelPoint, A.kernelPoint_mem_stableOpen m⟩).asIdeal

/-- A section of `U_c` lies in the prime of the kernel point exactly when its germ at the centre has seminorm `0`. -/
theorem mem_kernelSectionIdeal_iff (m : A.Link) (f : Γ(A.X, A.stableOpen m.centre)) :
    f ∈ A.kernelSectionIdeal m ↔
      m.seminorm (A.X.presheaf.germ _ m.centre (A.mem_stableOpen m.centre) f) = 0 := by
  have h : f ∉ A.kernelSectionIdeal m ↔ m.kernelPoint ∈ A.X.basicOpen f := by
    show f ∉ ((A.stableOpen m.centre).2.primeIdealOf
      ⟨_, A.kernelPoint_mem_stableOpen m⟩).asIdeal ↔ _
    rw [← PrimeSpectrum.mem_basicOpen, ← (A.stableOpen m.centre).2.fromSpec_preimage_basicOpen f]
    exact iff_of_eq (congrArg (fun y => y ∈ A.X.basicOpen f)
      ((A.stableOpen m.centre).2.fromSpec_primeIdealOf ⟨_, A.kernelPoint_mem_stableOpen m⟩))
  rw [← not_iff_not, h,
    m.kernelPoint_mem_basicOpen_iff (A.stableOpen m.centre).2 (A.mem_stableOpen m.centre)]

namespace IsMaximalInFibre

variable {m : A.Link} (hm : IsMaximalInFibre m)
  {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}
include hm

/-- **The prime of the kernel point is graded.** At a maximal point the homogeneous components of a section with germ of seminorm `0` at the centre have germs of seminorm `0` (`seminorm_germ_decompose_eq_zero`). -/
theorem isGradedBy_kernelSectionIdeal :
    IsGradedBy A.weight ((A.kernelSectionIdeal m).toAddSubgroup.map
      (A.stableSectionsMap m.centre).toAddMonoidHom) :=
  isGradedBy_map_stableSectionsMap fun f hf ℓ => (A.mem_kernelSectionIdeal_iff m _).2
    (hm.seminorm_germ_decompose_eq_zero ((A.mem_kernelSectionIdeal_iff m f).1 hf) ℓ)

/-- **The axes preserve the maximal ideal at the kernel point.** The local ring at the kernel point `ξ` is the localization of the sections of `U_c` at the prime `Q` of `ξ`, so an element of its maximal ideal is `a / b` with `a ∈ Q` and `b ∉ Q`. The coefficients of `θ_i(a)` are images of elements of `Q`, since `Q` is graded, those of `θ_i(b)` are images of sections of `U_c`, and `coeffsIn_of_mul_unit` divides by `b`. -/
theorem coeffsIn_maximalIdeal (hτ : A.IsTorusExpansion τ) (i : Fin A.rank)
    {F : A.X.presheaf.stalk m.kernelPoint} (hF : F ∈ IsLocalRing.maximalIdeal _) :
    CoeffsIn (IsLocalRing.maximalIdeal (A.X.presheaf.stalk m.kernelPoint))
      ((torusAxis i).comp τ (algebraMap _ A.X.functionField F)) := by
  have hξ := A.kernelPoint_mem_stableOpen m
  let _ := TopCat.Presheaf.algebra_section_stalk A.X.presheaf ⟨m.kernelPoint, hξ⟩
  have := (A.stableOpen m.centre).2.isLocalization_stalk ⟨m.kernelPoint, hξ⟩
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (A.kernelSectionIdeal m)
    (A.X.presheaf.stalk m.kernelPoint)] at hF ⊢
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, e⟩ := (IsLocalization.mem_map_algebraMap_iff
    (M := (A.kernelSectionIdeal m).primeCompl) (S := A.X.presheaf.stalk m.kernelPoint)).1 hF
  have htop := coeffsIn_map_germ_of_mem ((torusAxis i).comp τ) hξ (I := ⊤) (fun a' _ n => by
    obtain ⟨b', e'⟩ := coeff_mem_of_isGradedBy ((torusAxis i).comp τ) i (hτ.axis i)
      (A.graded m.centre) ⟨a', rfl⟩ n
    exact ⟨b', Submodule.mem_top, e'⟩) (Submodule.mem_top (x := b))
  rw [Ideal.map_top] at htop
  exact coeffsIn_of_mul_unit (IsFractionRing.injective _ _) _ (hτ.constantCoeff_axis i)
    (IsLocalization.map_units _ (⟨b, hb⟩ : (A.kernelSectionIdeal m).primeCompl)) e
    (coeffsIn_map_germ_of_mem _ hξ (fun a' ha' n => by
      obtain ⟨a'', ha'', e'⟩ := coeff_mem_of_isGradedBy ((torusAxis i).comp τ) i (hτ.axis i)
        hm.isGradedBy_kernelSectionIdeal ⟨a', ha', rfl⟩ n
      exact ⟨a'', ha'', e'⟩) ha) htop

/-- **The closure of the kernel point is invariant** (leaf L2). Let `m` be maximal in its level fibre and `Y` the closure of its kernel point `ξ`. On each chart `U_x`, the coefficients of the axes applied to a section `f` of the ideal of `Y` are sections `t` of `U_x`. If `t` did not vanish at `ξ`, then `ξ` would lie in `U_x`, the germ of `f` at `ξ` would lie in the maximal ideal, and so would the germ of `t` (`coeffsIn_maximalIdeal`). -/
theorem isInvariant_vanishingIdeal :
    A.IsInvariant (Scheme.IdealSheafData.vanishingIdeal
      ⟨closure {m.kernelPoint}, isClosed_closure⟩) := fun x => by
  obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
  have hV := A.graded x
  refine isGradedBy_of_forall_coeff (fun i => (torusAxis i).comp τ) (fun i => hτ.axis i) ?_ ?_
  · rintro _ ⟨a, -, rfl⟩
    have ha : sectionsToFunctionField (A.stableOpen x : A.X.Opens) x (A.mem_stableOpen x) a ∈
        (sectionsToFunctionField (A.stableOpen x : A.X.Opens) x
          (A.mem_stableOpen x)).range.toAddSubgroup := ⟨a, rfl⟩
    rw [hV] at ha
    exact (iSup_mono fun _ => inf_le_right : (⨆ ℓ, _ ⊓ A.weight ℓ) ≤ ⨆ ℓ, A.weight ℓ) ha
  · rintro i _ ⟨a, ha, rfl⟩ n
    obtain ⟨t, ht⟩ := coeff_mem_of_isGradedBy ((torusAxis i).comp τ) i (hτ.axis i) hV ⟨a, rfl⟩ n
    refine ⟨t, ?_, ht⟩
    show t ∈ (Scheme.IdealSheafData.vanishingIdeal _).ideal (A.stableOpen x)
    rw [mem_vanishingIdeal_closure_singleton_iff]
    intro hξt
    have hξ : m.kernelPoint ∈ (A.stableOpen x : A.X.Opens) := A.X.basicOpen_le t hξt
    have haξ : (A.X.presheaf.germ _ m.kernelPoint hξ).hom a ∈ IsLocalRing.maximalIdeal _ := by
      have h := (mem_vanishingIdeal_closure_singleton_iff _ _ a).1 ha
      rw [Scheme.mem_basicOpen _ _ _ hξ] at h
      exact (IsLocalRing.mem_maximalIdeal _).2 h
    obtain ⟨y, hy, e⟩ := hm.coeffsIn_maximalIdeal hτ i haξ n
    have hyt : y = (A.X.presheaf.germ _ m.kernelPoint hξ).hom t :=
      IsFractionRing.injective _ A.X.functionField (by
        rw [e]
        change coeff n ((torusAxis i).comp τ (sectionsToFunctionField _ _ hξ a)) =
          sectionsToFunctionField _ _ hξ t
        rw [← sectionsToFunctionField_eq_of_mem _ (A.mem_stableOpen x) hξ]
        exact ht.symm)
    rw [Scheme.mem_basicOpen _ _ _ hξ] at hξt
    exact (IsLocalRing.mem_maximalIdeal _).1 (hyt ▸ hy) hξt

end IsMaximalInFibre

end LinkFrame

end Singularity

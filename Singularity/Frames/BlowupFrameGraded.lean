/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.BlowupFrame
import Singularity.Frames.InvariantGraded

/-!
# Graded charts on a normalized blowup along a stable ideal

This file is item PC.10e of Statement P on issue #1432 (P6, Question 11.4.9). Let `A` be a link frame, `J` a stable ideal and `f : Y ⟶ X` the normalized blowup along `J`, with `e : K(X) ≅ K(Y)` (`LinkFrame.blowupFieldEquiv`). The frame `LinkFrame.blowupFrameOf` on `Y` needs a cover of `Y` by affine open sets whose rings of sections, and whose sections of `π 𝒪_Y`, are graded for the weights carried along `e`. Here both follow from the weaker condition that the sections lie in the sum of the carried weights.

Let `τ` be a torus expansion of `A` with axes `θ_i`, and let `θ^Y_i = e ∘ θ_i ∘ e⁻¹` be the axes carried to `K(Y)`. They send the local rings of `Y` into power series over themselves and preserve `π 𝒪_Y` (item PC.4s.3b, `IsTorusExpansion.coeffsIn_top_lift` and `IsTorusExpansion.coeffsIn_pullbackIdealAt_lift`). On an affine open set `V`, an element of `K(Y)` that lies in every local ring at a point of `V` is a section on `V`, so the image of `Γ(V)` is closed under the coefficients of every `θ^Y_i`; by the coefficient criterion it is graded once it lies in the sum of the weights. The sections of `π 𝒪_Y` then are graded by `isGradedBy_ideal_of_coeffsIn` (item PC.10d).

## Main results

* `Singularity.mem_range_sectionsToFunctionField_of_forall`: an element of the function field lying in every local ring at a point of an affine open set is a section there.
* `Singularity.LinkFrame.blowupAxis`: the axes of a torus expansion carried to `K(Y)`.
* `Singularity.LinkFrame.isGradedBy_blowup_of_le_iSup`: an affine open set of `Y` whose sections lie in the sum of the carried weights has graded sections and graded sections of `π 𝒪_Y`.
* `Singularity.LinkFrame.GradedChartCover.ofLeISup`: a graded chart cover from such affine open sets.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory PowerSeries

universe u

namespace Singularity

/-- **Sections as an intersection of local rings.** Let `V` be an affine open set of an integral scheme. An element `q` of the function field that is the image of a germ at every point of `V` is the image of a section on `V`. The sections `b` with `b q` a section form an ideal; at a point `z` of `V`, writing the germ as `a / b` with `b` a unit at `z` shows that this ideal is not in the maximal ideal at `z`, so it is the unit ideal. -/
theorem mem_range_sectionsToFunctionField_of_forall {X : Scheme.{u}} [IsIntegral X]
    (V : X.affineOpens) {x : X} (hx : x ∈ (V : X.Opens)) {q : X.functionField}
    (h : ∀ z, z ∈ (V : X.Opens) → ∃ F : X.presheaf.stalk z, algebraMap _ _ F = q) :
    q ∈ (sectionsToFunctionField (V : X.Opens) x hx).range := by
  set φ := sectionsToFunctionField (V : X.Opens) x hx
  let I : Ideal Γ(X, V) :=
    { carrier := {r | φ r * q ∈ φ.range}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, add_mul] at ha hb ⊢
        exact add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, zero_mul]; exact zero_mem _
      smul_mem' := fun c {a} ha => by
        obtain ⟨t, ht⟩ := ha
        exact ⟨c * t, by rw [smul_eq_mul, map_mul, map_mul, ht, mul_assoc]⟩ }
  have htop : (⊤ : Ideal Γ(X, V)) ≤ I := ideal_le_of_map_germ_le V.2 fun z hz => by
    let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨z, hz⟩
    have := V.2.isLocalization_stalk ⟨z, hz⟩
    obtain ⟨F, hF⟩ := h z hz
    obtain ⟨⟨a, b, hb⟩, e⟩ := IsLocalization.mk'_surjective
      (V.2.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl F
    have hφ : ∀ r, φ r = algebraMap _ X.functionField ((X.presheaf.germ V z hz).hom r) :=
      fun r => RingHom.congr_fun (sectionsToFunctionField_eq_of_mem (V : X.Opens) hx hz) r
    have hbI : b ∈ I := ⟨a, by
      change φ a = φ b * q
      rw [hφ, hφ, ← hF, ← e, ← map_mul]
      congr 1
      exact (IsLocalization.mk'_spec' _ a ⟨b, hb⟩).symm⟩
    have hu : IsUnit ((X.presheaf.germ V z hz).hom b) :=
      IsLocalization.map_units (X.presheaf.stalk z)
        (⟨b, hb⟩ : (V.2.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl)
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hbI) hu]
    exact le_top
  obtain ⟨t, ht⟩ := htop (Submodule.mem_top : (1 : Γ(X, V)) ∈ ⊤)
  exact ⟨t, by rw [ht, map_one, one_mul]⟩

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} {J : A.X.IdealSheafData} {Y : Scheme.{u}}
  {f : Y ⟶ A.X} [IsIntegral Y]
  {τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField}

/-- The axis `θ_i = torusAxis i ∘ τ` of a torus expansion carried to `K(Y)` along `e`: `θ^Y_i = e ∘ θ_i ∘ e⁻¹`. -/
noncomputable def blowupAxis (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (τ : A.X.functionField →+* MvPowerSeries (Fin A.rank) A.X.functionField) (i : Fin A.rank) :
    Y.functionField →+* PowerSeries Y.functionField :=
  ((PowerSeries.map (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)).comp
    ((torusAxis i).comp τ)).comp (blowupFieldEquiv hJ hf).symm.toRingHom

/-- The carried axis on the image of `q ∈ K(X)` is the image of `θ_i(q)`. -/
theorem blowupAxis_apply (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J) (i : Fin A.rank)
    (q : A.X.functionField) :
    blowupAxis hJ hf τ i (blowupFieldEquiv hJ hf q) =
      PowerSeries.map (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
        ((torusAxis i).comp τ q) := by
  simp [blowupAxis]

/-- The carried axes satisfy the axis relation for the carried weights. -/
theorem blowupAxis_weight (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (hτ : A.IsTorusExpansion τ) (i : Fin A.rank) (ℓ : Fin A.rank → ℤ) (g : Y.functionField)
    (hg : g ∈ blowupWeight hJ hf ℓ) :
    blowupAxis hJ hf τ i g * (1 + PowerSeries.X) ^ (-ℓ i).toNat =
      C g * (1 + PowerSeries.X) ^ (ℓ i).toNat := by
  obtain ⟨g, hg, rfl⟩ := hg
  have h := congrArg
    (PowerSeries.map (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField))
    (hτ.axis i ℓ g hg)
  simp only [map_mul, map_pow, map_add, map_one, map_X, map_C] at h
  exact (congrArg (· * _) (blowupAxis_apply hJ hf i g)).trans h

/-- The carried axes have constant term the identity. -/
theorem constantCoeff_blowupAxis (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (hτ : A.IsTorusExpansion τ) (i : Fin A.rank) (q : Y.functionField) :
    constantCoeff (blowupAxis hJ hf τ i q) = q := by
  obtain ⟨q, rfl⟩ := (blowupFieldEquiv hJ hf).surjective q
  rw [blowupAxis_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, hτ.constantCoeff_axis]
  try rfl

/-- The carried axes send the local rings of `Y` into power series over themselves. -/
theorem coeffsIn_top_blowupAxis (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (hτ : A.IsTorusExpansion τ) (i : Fin A.rank) (z : Y) (F : Y.presheaf.stalk z) :
    CoeffsIn (⊤ : Ideal (Y.presheaf.stalk z)) (blowupAxis hJ hf τ i (algebraMap _ _ F)) := by
  have : LocallyOfFiniteType A.toBase := IsVariety.finiteType
  exact hτ.coeffsIn_top_lift i (.of_field A.toBase) hJ hf z
    (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
    (blowupFieldEquiv_algebraMap hJ hf z) _ (blowupAxis_apply hJ hf i)
    (constantCoeff_blowupAxis hJ hf hτ i) F

/-- The carried axes preserve the stalks of `π 𝒪_Y`. -/
theorem coeffsIn_boundary_blowupAxis (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (hτ : A.IsTorusExpansion τ) (i : Fin A.rank) (z : Y) (F : Y.presheaf.stalk z)
    (hF : F ∈ stalkIdeal (A.boundary.comap f) z) :
    CoeffsIn (stalkIdeal (A.boundary.comap f) z) (blowupAxis hJ hf τ i (algebraMap _ _ F)) := by
  rw [stalkIdeal_comap] at hF ⊢
  exact hτ.coeffsIn_pullbackIdealAt_lift (fun x => A.boundary_graded x)
    (blowupFieldEquiv hJ hf : A.X.functionField →+* Y.functionField)
    (blowupFieldEquiv_algebraMap hJ hf z) _ (blowupAxis_apply hJ hf i)
    (coeffsIn_top_blowupAxis hJ hf hτ i z) hF

/-- **Graded charts on the normalized blowup** (item PC.10e). Let `V` be an affine open set of `Y` whose sections lie in the sum of the weights carried along `e`. Then the image of `Γ(V)` in `K(Y)` and the image of the sections of `π 𝒪_Y` on `V` are graded. -/
theorem isGradedBy_blowup_of_le_iSup (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (V : Y.affineOpens) {y : Y} (hy : y ∈ (V : Y.Opens))
    (hV : (sectionsToFunctionField (V : Y.Opens) y hy).range.toAddSubgroup ≤
      ⨆ ℓ, blowupWeight hJ hf ℓ) :
    IsGradedBy (blowupWeight hJ hf)
        (sectionsToFunctionField (V : Y.Opens) y hy).range.toAddSubgroup ∧
      IsGradedBy (blowupWeight hJ hf) (((A.boundary.comap f).ideal V).toAddSubgroup.map
        (sectionsToFunctionField (V : Y.Opens) y hy).toAddMonoidHom) := by
  obtain ⟨τ, hτ⟩ := A.exists_isTorusExpansion
  have h1 : IsGradedBy (blowupWeight hJ hf)
      (sectionsToFunctionField (V : Y.Opens) y hy).range.toAddSubgroup := by
    refine isGradedBy_of_forall_coeff (blowupAxis hJ hf τ) (blowupAxis_weight hJ hf hτ) hV ?_
    rintro i _ ⟨c, rfl⟩ n
    refine mem_range_sectionsToFunctionField_of_forall V hy fun z hz => ?_
    obtain ⟨F, -, e⟩ := coeffsIn_top_blowupAxis hJ hf hτ i z
      ((Y.presheaf.germ V z hz).hom c) n
    exact ⟨F, e.trans (congrArg (fun q => coeff n (blowupAxis hJ hf τ i q))
      (RingHom.congr_fun (sectionsToFunctionField_eq_of_mem (V : Y.Opens) hz hy) c))⟩
  exact ⟨h1, isGradedBy_ideal_of_coeffsIn (blowupAxis hJ hf τ) (blowupAxis_weight hJ hf hτ)
    (fun i z F hF => coeffsIn_boundary_blowupAxis hJ hf hτ i z F hF) V hy h1⟩

/-- **A graded chart cover from affine open sets with sections in the sum of the weights** (item PC.10e). -/
noncomputable def GradedChartCover.ofLeISup (hJ : A.IsStable J) (hf : IsNormalizedBlowup f J)
    (V : Y → Y.affineOpens) (mem : ∀ y, y ∈ (V y : Y.Opens))
    (hV : ∀ y, (sectionsToFunctionField (V y : Y.Opens) y (mem y)).range.toAddSubgroup ≤
      ⨆ ℓ, blowupWeight hJ hf ℓ) :
    GradedChartCover (blowupWeight hJ hf) (A.boundary.comap f) where
  V := V
  mem := mem
  graded y := (isGradedBy_blowup_of_le_iSup hJ hf (V y) (mem y) (hV y)).1
  boundary_graded y := (isGradedBy_blowup_of_le_iSup hJ hf (V y) (mem y) (hV y)).2

end LinkFrame

end Singularity

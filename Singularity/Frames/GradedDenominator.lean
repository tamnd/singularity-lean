/-
Copyright (c) 2026 The singularity authors. All rights reserved.
Released under the Apache 2.0 licence as described in the file LICENSE.
-/
import Singularity.Frames.TubeFrame

/-!
# Graded denominators and colons of chart ideals

This file is part of step 5 of item P6 of Statement P on issue #1432. It gives the two graded facts that the pre-scaling charts around a point need.

* The denominators of a homogeneous element `f` of `L`, the `t ∈ R` with `ψ(t) f ∈ ψ(R)`, form an ideal with graded image: for `t = ∑ t_ℓ` with homogeneous parts `t_ℓ`, the products `ψ(t_ℓ) f` lie in the distinct weights `ℓ + μ`, and their sum lies in the graded image of `R`.
* On the chart of a torus stable open set at `y`, a homogeneous rational function regular at `y` has a homogeneous denominator that is a unit at `y`. Two graded ideals of the chart with the same image in the stalk at `y` have a homogeneous section in their colon that is a unit at `y`. This is the chart form of `LinkFrame.exists_homogeneous_mem_colon`, for ideals of the chart that need not come from ideal sheaves on `X`.

## Main definitions

* `Singularity.denomIdeal`: the denominator ideal of an element of `L`.

## Main results

* `Singularity.isGradedBy_denomIdeal`: the denominator ideal of a homogeneous element has graded image.
* `LinkFrame.StableOpen.exists_homogeneous_mem_denomIdeal`: a homogeneous denominator that is a unit at the point.
* `LinkFrame.StableOpen.exists_homogeneous_mem_colon_of_map_eq`: a homogeneous unit in the colon of two chart ideals with the same stalk.

## Source

Parts of this file follow the anonymous Lean proof of resolution of singularities posted by Bhargav Bhatt and János
Kollár (https://www.math.ias.edu/~bhatt/resolutions/, December 2026). See `NOTICE.md`.
-/

open AlgebraicGeometry CategoryTheory Finset

universe u

namespace Singularity

section Graded

variable {R : Type*} [CommRing R] {L : Type*} [Field L] {r : ℕ}
  {W : (Fin r → ℤ) → AddSubgroup L} {ψ : R →+* L}

/-- The denominator ideal of `f ∈ L` for `ψ : R → L`: the `t ∈ R` with `ψ(t) f ∈ ψ(R)`. -/
def denomIdeal (ψ : R →+* L) (f : L) : Ideal R where
  carrier := {t | ∃ x, ψ x = ψ t * f}
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, map_add, hx, hy, add_mul]⟩
  zero_mem' := ⟨0, by rw [map_zero, zero_mul]⟩
  smul_mem' := by
    rintro c a ⟨x, hx⟩
    exact ⟨c * x, by rw [smul_eq_mul, map_mul, map_mul, hx, mul_assoc]⟩

theorem mem_denomIdeal {f : L} {t : R} : t ∈ denomIdeal ψ f ↔ ∃ x, ψ x = ψ t * f :=
  Iff.rfl

/-- Every element of `R` is a finite sum of elements with homogeneous images, when `ψ` is injective with graded image. -/
theorem exists_sum_homogeneous (hψ : Function.Injective ψ)
    (hR : IsGradedBy W ψ.range.toAddSubgroup) (s : R) : ∃ (F : Finset (Fin r → ℤ)) (b : (Fin r → ℤ) → R), (∀ ℓ, ψ (b ℓ) ∈ W ℓ) ∧
      s = ∑ ℓ ∈ F, b ℓ := by
  have hs : ψ s ∈ ⨆ ℓ, ψ.range.toAddSubgroup ⊓ W ℓ := by
    rw [← hR]
    exact ⟨s, rfl⟩
  obtain ⟨F, v, hv, hsv⟩ := exists_finset_sum_of_mem_iSup hs
  choose b hb using fun ℓ => RingHom.mem_range.1 (AddSubgroup.mem_inf.1 (hv ℓ)).1
  refine ⟨F, b, fun ℓ => (hb ℓ) ▸ (AddSubgroup.mem_inf.1 (hv ℓ)).2, hψ ?_⟩
  rw [map_sum, hsv]
  exact sum_congr rfl fun ℓ _ => (hb ℓ).symm

/-- **The denominator ideal of a homogeneous element is graded.** Let `ψ : R → L` be injective with graded image and `f ∈ W_μ`. For `t = ∑ t_ℓ` with `ψ(t) f ∈ ψ(R)`, the products `ψ(t_ℓ) f` lie in the distinct weights `ℓ + μ`, so each lies in the graded image `ψ(R)`. -/
theorem isGradedBy_denomIdeal (hψ : Function.Injective ψ) (hW : IsWeightFamily W)
    (hR : IsGradedBy W ψ.range.toAddSubgroup) (hind : iSupIndep W) {f : L} {μ : Fin r → ℤ}
    (hf : f ∈ W μ) : IsGradedBy W ((denomIdeal ψ f).toAddSubgroup.map ψ.toAddMonoidHom) := by
  classical
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_left)
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, ψ x = ψ s * f := hs
  obtain ⟨F, b, hb, rfl⟩ := exists_sum_homogeneous hψ hR s
  change ψ (∑ ℓ ∈ F, b ℓ) ∈ _
  rw [map_sum]
  refine sum_mem fun ℓ hℓ => AddSubgroup.mem_iSup_of_mem ℓ (AddSubgroup.mem_inf.2
    ⟨⟨b ℓ, ?_, rfl⟩, hb ℓ⟩)
  rw [map_sum, sum_mul, ← add_sum_erase F (fun ℓ' => ψ (b ℓ') * f) hℓ] at hx
  have hmem : ∀ ℓ', ψ (b ℓ') * f ∈ W (ℓ' + μ) := fun ℓ' => hW.mul_mem (hb ℓ') hf
  have hv : -∑ ℓ' ∈ F.erase ℓ, ψ (b ℓ') * f ∈ ⨆ (ν) (_ : ν ≠ ℓ + μ), W ν :=
    neg_mem (sum_mem fun ℓ' hℓ' => AddSubgroup.mem_iSup_of_mem _
      (AddSubgroup.mem_iSup_of_mem (fun h => ne_of_mem_erase hℓ' (add_right_cancel h))
        (hmem ℓ')))
  have huv : ψ (b ℓ) * f - -∑ ℓ' ∈ F.erase ℓ, ψ (b ℓ') * f ∈ ψ.range.toAddSubgroup := by
    have e : ψ (b ℓ) * f - -∑ ℓ' ∈ F.erase ℓ, ψ (b ℓ') * f = ψ x := by
      rw [sub_neg_eq_add, hx]
    rw [e]
    exact RingHom.mem_range_self ψ x
  obtain ⟨q, hq⟩ := IsWeightFamily.mem_of_isGradedBy hind hR (hmem ℓ) hv huv
  exact ⟨q, hq⟩

end Graded

namespace LinkFrame

variable {k : Type u} [Field k] {A : LinkFrame.{u} k} (O : A.StableOpen) {y : A.X} (hy : y ∈ O.U)

/-- **A homogeneous denominator that is a unit at the point.** Let `O` be a torus stable open set, `y ∈ O` and `f` a homogeneous rational function regular at `y`. Then some homogeneous section `t` on the chart of `O` at `y` is a unit at `y` and has `t f` a section on the chart. -/
theorem StableOpen.exists_homogeneous_mem_denomIdeal {f : A.X.functionField}
    {μ : Fin A.rank → ℤ} (hf : f ∈ A.weight μ) (hreg : A.IsRegularRatAt y f) :
    ∃ t ∈ denomIdeal (sectionsToFunctionField (O.chart y hy : A.X.Opens) y (O.mem_chart y hy)) f,
      (∃ m, sectionsToFunctionField (O.chart y hy : A.X.Opens) y (O.mem_chart y hy) t ∈
        A.weight m) ∧ y ∈ A.X.basicOpen t := by
  set V := O.chart y hy
  have hyV : y ∈ (V : A.X.Opens) := O.mem_chart y hy
  obtain ⟨a, rfl⟩ := hreg
  let _ : Algebra Γ(A.X, V) (A.X.presheaf.stalk y) := A.X.presheaf.algebra_section_stalk ⟨y, hyV⟩
  have : IsLocalization.AtPrime (A.X.presheaf.stalk y) (V.2.primeIdealOf ⟨y, hyV⟩).asIdeal :=
    V.2.isLocalization_stalk ⟨y, hyV⟩
  obtain ⟨⟨g, s⟩, e⟩ := IsLocalization.surj (V.2.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl a
  have hs : y ∈ A.X.basicOpen (s : Γ(A.X, V)) :=
    (Scheme.mem_basicOpen _ _ _ hyV).2 (IsLocalization.map_units (A.X.presheaf.stalk y) s)
  have hsI : (s : Γ(A.X, V)) ∈
      denomIdeal (sectionsToFunctionField (V : A.X.Opens) y hyV) (algebraMap _ _ a) := by
    refine mem_denomIdeal.2 ⟨g, ?_⟩
    change algebraMap _ A.X.functionField ((A.X.presheaf.germ _ y hyV).hom g) =
      algebraMap _ A.X.functionField ((A.X.presheaf.germ _ y hyV).hom s) * algebraMap _ _ a
    rw [mul_comm, ← map_mul]
    exact congrArg (algebraMap _ A.X.functionField) e.symm
  exact exists_homogeneous_mem_basicOpen V hyV
    (isGradedBy_denomIdeal (sectionsToFunctionField_injective _ y hyV) A.isWeightFamily
      (O.graded y hy) A.independent hf) hsI hs

/-- **A homogeneous unit in the colon of two chart ideals with the same stalk.** Let `O` be a torus stable open set, `y ∈ O`, and `I`, `J` ideals of the sections on the chart of `O` at `y` with graded images, `J` finitely generated, with the same image in the stalk at `y`. Then `(I : J)` has a homogeneous section that is a unit at `y`: localization at `y` commutes with the colon by `J`, so the colon is everything at `y`. -/
theorem StableOpen.exists_homogeneous_mem_colon_of_map_eq {I J : Ideal Γ(A.X, O.chart y hy)}
    (hI : IsGradedBy A.weight (I.toAddSubgroup.map
      (sectionsToFunctionField (O.chart y hy : A.X.Opens) y (O.mem_chart y hy)).toAddMonoidHom))
    (hJ : IsGradedBy A.weight (J.toAddSubgroup.map
      (sectionsToFunctionField (O.chart y hy : A.X.Opens) y (O.mem_chart y hy)).toAddMonoidHom))
    (hJfg : J.FG)
    (h : I.map (A.X.presheaf.germ _ y (O.mem_chart y hy)).hom =
      J.map (A.X.presheaf.germ _ y (O.mem_chart y hy)).hom) :
    ∃ t ∈ I.colon (J : Set Γ(A.X, O.chart y hy)),
      (∃ m, sectionsToFunctionField (O.chart y hy : A.X.Opens) y (O.mem_chart y hy) t ∈
        A.weight m) ∧ y ∈ A.X.basicOpen t := by
  have hyV : y ∈ (O.chart y hy : A.X.Opens) := O.mem_chart y hy
  let _ : Algebra Γ(A.X, O.chart y hy) (A.X.presheaf.stalk y) :=
    A.X.presheaf.algebra_section_stalk ⟨y, hyV⟩
  have : IsLocalization.AtPrime (A.X.presheaf.stalk y)
      ((O.chart y hy).2.primeIdealOf ⟨y, hyV⟩).asIdeal :=
    (O.chart y hy).2.isLocalization_stalk ⟨y, hyV⟩
  have htop : (I.colon (J : Set _)).map
      (A.X.presheaf.germ (O.chart y hy : A.X.Opens) y hyV).hom = ⊤ := by
    refine (map_colon_algebraMap_of_fg
      ((O.chart y hy).2.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl
      (A.X.presheaf.stalk y) I J hJfg).trans ?_
    change (I.map (A.X.presheaf.germ _ y hyV).hom).colon
      ((J.map (A.X.presheaf.germ _ y hyV).hom : Ideal _) : Set _) = ⊤
    rw [h, eq_top_iff]
    exact fun g _ => Submodule.mem_colon.2 fun a ha => by
      rw [smul_eq_mul]
      exact Ideal.mul_mem_left _ g ha
  obtain ⟨a, ha, hau⟩ := exists_mem_isUnit_germ_of_map_eq_top hyV htop
  exact exists_homogeneous_mem_basicOpen (O.chart y hy) hyV
    (isGradedBy_colon A.isWeightFamily (sectionsToFunctionField_injective _ y hyV) (O.graded y hy)
      A.independent hI hJ) ha ((Scheme.mem_basicOpen _ _ _ hyV).2 hau)

end LinkFrame

end Singularity
